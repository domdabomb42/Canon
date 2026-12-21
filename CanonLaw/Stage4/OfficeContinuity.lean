import CanonLaw.Stage4.Offices
import CanonLaw.Sources.Identity

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.184 §§2–3. Authority expiry and office loss are different events; notice
after an effective loss is owed to every identified provision-right holder. -/
namespace CanonLaw.Stage4.OfficeContinuity

open CanonLaw.Ontology

structure GrantorExpiryCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  grantor : SubjectId
  tenure : ActId
  grantEvent : Event
  actualGrantEvent : eventCoherent facts grantEvent
  grantEventLink : facts.actEvent tenure = some grantEvent.id
  grantedOffice : ActId → SubjectId → PhysicalPersonId → OfficeId → Prop
  actualGrant : grantedOffice tenure grantor holder office
  grantorAuthorityRight : ActId
  grantedUnderRight : ActId → ActId → SubjectId → OfficeId → Prop
  authorityForGrant : grantedUnderRight tenure grantorAuthorityRight grantor office
  authorityExpiry : Event
  occurred : eventCoherent facts authorityExpiry
  authorityEnds : EventId → ActId → SubjectId → Prop
  actualExpiry : authorityEnds authorityExpiry.id grantorAuthorityRight grantor
  priorTime : Instant
  priorAfterGrant : grantEvent.occurredAt.tick ≤ priorTime.tick
  priorToExpiry : priorTime.tick ≤ authorityExpiry.occurredAt.tick
  heldBeforeExpiry : facts.facts.officeHeld holder office priorTime
  tenureHeldAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualPriorTenure : tenureHeldAt tenure holder office priorTime
  exceptionSurveyComplete : Prop
  lawProvidesLossFromExpiry : VersionId → ActId → ActId → EventId → PhysicalPersonId → OfficeId → Instant → Prop

def ApplicableLossExceptionByCanon184p2 (c : GrantorExpiryCase) : Prop :=
  ∃ law, c.lawProvidesLossFromExpiry law c.tenure c.grantorAuthorityRight c.authorityExpiry.id
    c.holder c.office c.authorityExpiry.occurredAt

/-- The grantor's authority ending is not itself a cause of loss unless
applicable law provides otherwise. Other independently effective loss
grounds under c.184 §1 are not precluded. -/
inductive NotLostByGrantorExpiryByCanon184p2 (c : GrantorExpiryCase) : Prop where
  | default :
      c.exceptionSurveyComplete → ¬ ApplicableLossExceptionByCanon184p2 c →
      NotLostByGrantorExpiryByCanon184p2 c

theorem grantor_authority_expiry_alone_does_not_end_office
    (c : GrantorExpiryCase) (review : c.exceptionSurveyComplete)
    (noException : ¬ ApplicableLossExceptionByCanon184p2 c) :
    NotLostByGrantorExpiryByCanon184p2 c :=
  .default review noException

theorem express_law_exception_blocks_canon184_default_continuity
    (c : GrantorExpiryCase) (law : VersionId)
    (otherwise : c.lawProvidesLossFromExpiry law c.tenure c.grantorAuthorityRight c.authorityExpiry.id
    c.holder c.office c.authorityExpiry.occurredAt) :
    ¬ NotLostByGrantorExpiryByCanon184p2 c := by
  intro continuity
  cases continuity with
  | default _ noException => exact noException ⟨law,otherwise⟩

/-- Publicity concerns an already legally effective loss of an identified
office tenure; no communication of a mere prospective vacancy suffices. -/
structure OfficeLossPublicityCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  loss : Event
  lossOccurred : eventCoherent facts loss
  lossEffective : EventId → ActId → PhysicalPersonId → OfficeId → Prop
  effective : lossEffective loss.id tenure holder office
  assessmentAt : Instant
  assessedAfterLoss : loss.occurredAt.tick ≤ assessmentAt.tick
  provisionRight : SubjectId → OfficeId → EventId → Instant → Prop
  rightHolders : List SubjectId
  distinct : rightHolders.Nodup
  completeRoster : ∀ p, provisionRight p office loss.id loss.occurredAt ↔ p ∈ rightHolders
  madeLossKnownTo : EventId → EventId → ActId → PhysicalPersonId → OfficeId → SubjectId → Prop
  feasibleAt : SubjectId → EventId → Instant → Prop
  feasibilityReviewComplete : SubjectId → Instant → Prop

def PromptNoticeOwedByCanon184p3 (c : OfficeLossPublicityCase) (p : SubjectId) : Prop :=
  c.provisionRight p c.office c.loss.id c.loss.occurredAt

def EarliestFeasibleNotice (c : OfficeLossPublicityCase)
    (p : SubjectId) (t : Instant) : Prop :=
  c.loss.occurredAt.tick ≤ t.tick ∧ c.feasibleAt p c.loss.id t ∧
  ∀ earlier, c.loss.occurredAt.tick ≤ earlier.tick →
    earlier.tick < t.tick → ¬ c.feasibleAt p c.loss.id earlier

def ActualNoticeOfEffectiveLossByCanon184p3 (c : OfficeLossPublicityCase) (p : SubjectId) (t : Instant) : Prop :=
  ∃ notice, c.facts.facts.eventOccurred notice t ∧
    c.madeLossKnownTo notice c.loss.id c.tenure c.holder c.office p ∧
    c.loss.occurredAt.tick ≤ t.tick ∧ t.tick ≤ c.assessmentAt.tick

/-- Confirm actual fulfillment for each recipient for whom prompt notice
has become feasible. The duty exists before this feasibility instant;
an unknown feasibility assessment cannot itself establish violation. -/
def Canon184PromptNoticeDutySatisfied (c : OfficeLossPublicityCase) : Prop :=
  ∀ p ∈ c.rightHolders, c.feasibilityReviewComplete p c.assessmentAt ∧
    ∀ t, EarliestFeasibleNotice c p t → t.tick ≤ c.assessmentAt.tick →
      ActualNoticeOfEffectiveLossByCanon184p3 c p t

theorem every_provision_right_holder_must_receive_prompt_notice
    (c : OfficeLossPublicityCase)
    (satisfied : Canon184PromptNoticeDutySatisfied c)
    (p : SubjectId) (right : PromptNoticeOwedByCanon184p3 c p) (t : Instant)
    (earliest : EarliestFeasibleNotice c p t) (due : t.tick ≤ c.assessmentAt.tick) :
    ActualNoticeOfEffectiveLossByCanon184p3 c p t :=
  (satisfied p ((c.completeRoster p).1 right)).2 t earliest due

theorem missing_notice_to_one_right_holder_violates_canon184p3
    (c : OfficeLossPublicityCase) (p : SubjectId)
    (right : PromptNoticeOwedByCanon184p3 c p) (t : Instant)
    (earliest : EarliestFeasibleNotice c p t) (due : t.tick ≤ c.assessmentAt.tick)
    (notNotified : ¬ ActualNoticeOfEffectiveLossByCanon184p3 c p t) :
    ¬ Canon184PromptNoticeDutySatisfied c :=
  fun satisfied => notNotified (every_provision_right_holder_must_receive_prompt_notice c satisfied p right t earliest due)

theorem notice_before_effective_loss_cannot_satisfy_canon184p3
    (c : OfficeLossPublicityCase) (p : SubjectId) (t : Instant)
    (early : t.tick < c.loss.occurredAt.tick) :
    ¬ EarliestFeasibleNotice c p t :=
  fun prompt => (Nat.not_lt_of_ge prompt.1) early

end CanonLaw.Stage4.OfficeContinuity
