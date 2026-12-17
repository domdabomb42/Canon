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
  grantedOffice : SubjectId → PhysicalPersonId → OfficeId → Prop
  actualGrant : grantedOffice grantor holder office
  authorityExpiry : Event
  occurred : eventCoherent facts authorityExpiry
  authorityEnds : EventId → SubjectId → Prop
  actualExpiry : authorityEnds authorityExpiry.id grantor
  heldAtExpiry : facts.facts.officeHeld holder office authorityExpiry.occurredAt
  lawException : Option VersionId
  expresslyEndsOffice : VersionId → PhysicalPersonId → OfficeId → Prop

inductive NotLostByGrantorExpiryByCanon184p2 (c : GrantorExpiryCase) : Prop where
  | default :
      (∀ law, c.lawException = some law →
        ¬ c.expresslyEndsOffice law c.holder c.office) →
      NotLostByGrantorExpiryByCanon184p2 c

theorem grantor_authority_expiry_alone_does_not_end_office
    (c : GrantorExpiryCase)
    (noException : c.lawException = none) :
    NotLostByGrantorExpiryByCanon184p2 c := by
  refine .default ?_
  intro law selected
  rw [noException] at selected
  cases selected

theorem express_law_exception_blocks_canon184_default_continuity
    (c : GrantorExpiryCase) (law : VersionId)
    (selected : c.lawException = some law)
    (express : c.expresslyEndsOffice law c.holder c.office) :
    ¬ NotLostByGrantorExpiryByCanon184p2 c := by
  intro continuity
  cases continuity with
  | default noException => exact noException law selected express

/-- Feasibility is indexed by the particular right holder and instant.
The duty begins only after the identified office loss takes effect. -/
structure OfficeLossPublicityCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  loss : Event
  lossOccurred : eventCoherent facts loss
  lossEffective : EventId → PhysicalPersonId → OfficeId → Prop
  effective : lossEffective loss.id holder office
  provisionRight : SubjectId → OfficeId → Prop
  rightHolders : List SubjectId
  distinct : rightHolders.Nodup
  completeRoster : ∀ p, provisionRight p office ↔ p ∈ rightHolders
  notificationAt : SubjectId → Instant → Prop
  feasibleAt : SubjectId → Instant → Prop

def EarliestFeasibleNotice (c : OfficeLossPublicityCase)
    (p : SubjectId) (t : Instant) : Prop :=
  c.loss.occurredAt.tick ≤ t.tick ∧ c.feasibleAt p t ∧
  ∀ earlier, c.loss.occurredAt.tick ≤ earlier.tick →
    earlier.tick < t.tick → ¬ c.feasibleAt p earlier

def Canon184PromptNoticeDutySatisfied (c : OfficeLossPublicityCase) : Prop :=
  ∀ p ∈ c.rightHolders, ∃ t,
    c.notificationAt p t ∧ EarliestFeasibleNotice c p t

theorem every_provision_right_holder_must_receive_prompt_notice
    (c : OfficeLossPublicityCase)
    (satisfied : Canon184PromptNoticeDutySatisfied c)
    (p : SubjectId) (right : c.provisionRight p c.office) :
    ∃ t, c.notificationAt p t ∧ EarliestFeasibleNotice c p t :=
  satisfied p ((c.completeRoster p).1 right)

theorem missing_notice_to_one_right_holder_violates_canon184p3
    (c : OfficeLossPublicityCase) (p : SubjectId)
    (right : c.provisionRight p c.office)
    (notNotified : ∀ t, ¬ c.notificationAt p t) :
    ¬ Canon184PromptNoticeDutySatisfied c := by
  intro satisfied
  rcases every_provision_right_holder_must_receive_prompt_notice
    c satisfied p right with ⟨t, notified, _⟩
  exact notNotified t notified

theorem notice_before_effective_loss_cannot_satisfy_canon184p3
    (c : OfficeLossPublicityCase) (p : SubjectId) (t : Instant)
    (early : t.tick < c.loss.occurredAt.tick) :
    ¬ EarliestFeasibleNotice c p t := by
  intro prompt
  exact (Nat.not_le_of_gt early) prompt.1

end CanonLaw.Stage4.OfficeContinuity
