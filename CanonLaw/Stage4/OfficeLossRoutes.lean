import CanonLaw.Stage4.OfficeRemoval
import CanonLaw.Stage4.OfficeTransfer
import CanonLaw.Stage4.OfficeResignationProcedure

/-! C.184 §1, local witness in
`data/processed/reconciled-candidate-inventory.json`. Five routes reuse
the existing c.186, c.189, c.191 and c.192 effects for the same holder and
office. The privation route has an explicit penal-norm interface because
the referenced penal-effect rules are not formalized in Book I. -/
namespace CanonLaw.Stage4.OfficeLossRoutes

open CanonLaw.Ontology
open CanonLaw.Stage4.OfficeNoticeAndEmeritus
open CanonLaw.Stage4.OfficeTransfer
open CanonLaw.Stage4.OfficeRemoval
open CanonLaw.Stage4.OfficeResignationProcedure

inductive PenalDeprivationMode where
  | judicialSentence
  | extrajudicialDecree
  deriving Repr, DecidableEq

/-- Local conditions imposed by c.196 section 1 for a contemplated
privation. The specific operative penal law, delict determination and
procedure are evidence for the case, rather than inferred here. -/
structure PenalDeprivationCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  penalLaw : VersionId
  delict : Act
  delictEvent : Event
  coherentDelict : actCoherent facts delict
  delictOccurred : eventCoherent facts delictEvent
  delictEventMatches : delict.event = delictEvent.id
  committedBy : ActId → PhysicalPersonId → Prop
  identifiedActor : committedBy delict.id holder
  proposedDeprivation : ActId
  authority : SubjectId
  mode : PenalDeprivationMode
  proposedAt : Instant
  delictBeforeDeprivation : delictEvent.occurredAt.tick ≤ proposedAt.tick
  heldDuringDeprivation : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualHeldTenure : heldDuringDeprivation tenure holder office proposedAt
  penalNormAppliesToDelict : VersionId → ActId → PhysicalPersonId → Instant → Instant → Prop
  legalDelictEstablished : VersionId → ActId → PhysicalPersonId → Instant → Prop
  prescribedByPenalLaw : VersionId → ActId → ActId → ActId → PhysicalPersonId → OfficeId → PenalDeprivationMode → Instant → Prop
  competentToDeprive : SubjectId → ActId → OfficeId → Instant → Prop
  proceduralNormApplies : VersionId → ActId → ActId → PenalDeprivationMode → Instant → Prop
  proceduralSurveyComplete : Prop
  penalProcedureObserved : VersionId → ActId → SubjectId → Instant → Prop

structure PenalOfficeDeprivation extends PenalDeprivationCase where
  sentence : Act
  sentenceEvent : Event
  coherentSentence : actCoherent facts sentence
  occurred : eventCoherent facts sentenceEvent
  sameEvent : sentence.event = sentenceEvent.id
  actualProposedAct : proposedDeprivation = sentence.id
  actualTime : proposedAt = sentenceEvent.occurredAt
  issuer : facts.facts.participant sentence.id authority .actor
  deprivedBy : ActId → ActId → ActId → PhysicalPersonId → OfficeId → PenalDeprivationMode → Prop
  identifiedDeprivation : deprivedBy sentence.id delict.id tenure holder office mode
  effectEventFor : EventId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  penalEffectNormApplies : VersionId → ActId → ActId → PenalDeprivationMode → Instant → Prop
  penalEffectNormSatisfied : VersionId → ActId → EventId → Instant → Prop
  effectNormSurveyComplete : Instant → Prop
  appealOrRecourseOf : ActId → ActId → PenalDeprivationMode → Prop
  challengeHasSuspensiveEffect : VersionId → ActId → ActId → Instant → Prop
  challengeSurveyComplete : Instant → Prop

def DeprivationPermittedByCanon196p1 (c : PenalDeprivationCase) : Prop :=
  c.penalNormAppliesToDelict c.penalLaw c.delict.id c.holder c.delictEvent.occurredAt c.proposedAt ∧
  c.legalDelictEstablished c.penalLaw c.delict.id c.holder c.proposedAt ∧
  c.prescribedByPenalLaw c.penalLaw c.delict.id c.proposedDeprivation c.tenure c.holder c.office c.mode c.proposedAt ∧
  c.competentToDeprive c.authority c.tenure c.office c.proposedAt ∧
  c.proceduralSurveyComplete ∧
  ∀ law, c.proceduralNormApplies law c.delict.id c.proposedDeprivation c.mode c.proposedAt →
    c.penalProcedureObserved law c.proposedDeprivation c.authority c.proposedAt

/-- C.1353 supplies a cross-reference concerning an actual suspensive
appeal or recourse. Its operative status under the relevant penal norm at
the proposed effect instant is independently evidenced. -/
def HasSuspensiveChallengeByCanon196p2 (c : PenalOfficeDeprivation) (time : Instant) : Prop :=
  ∃ challenge event filedAt law, c.facts.actEvent challenge = some event ∧
    c.facts.facts.eventOccurred event filedAt ∧ filedAt.tick ≤ time.tick ∧
    c.appealOrRecourseOf challenge c.sentence.id c.mode ∧
    c.challengeHasSuspensiveEffect law challenge c.sentence.id time

def ActualPenalDeprivationEffectAt (c : PenalOfficeDeprivation) (event : EventId) (time : Instant) : Prop :=
  DeprivationPermittedByCanon196p1 c.toPenalDeprivationCase ∧
  c.facts.facts.eventOccurred event time ∧
  c.sentenceEvent.occurredAt.tick ≤ time.tick ∧
  c.effectEventFor event c.sentence.id c.tenure c.holder c.office ∧
  c.effectNormSurveyComplete time ∧
  (∀ law, c.penalEffectNormApplies law c.sentence.id c.tenure c.mode time →
    c.penalEffectNormSatisfied law c.sentence.id event time) ∧
  c.challengeSurveyComplete time ∧ ¬ HasSuspensiveChallengeByCanon196p2 c time

/-- Evidence of the historical deprivation event by the query instant,
not a conclusion that the holder can never receive a new title. -/
def EffectByCanon196p2 (c : PenalOfficeDeprivation) (time : Instant) : Prop :=
  ∃ event start, ActualPenalDeprivationEffectAt c event start ∧ start.tick ≤ time.tick

theorem penal_deprivation_without_effective_start_has_no_effect
    (c : PenalOfficeDeprivation)
    (none : ∀ event time, ¬ ActualPenalDeprivationEffectAt c event time)
    (time : Instant) : ¬ EffectByCanon196p2 c time := by
  intro effect
  obtain ⟨event, start, actual, _⟩ := effect
  exact none event start actual

theorem penal_deprivation_effect_recorded_by_later_time
    (c : PenalOfficeDeprivation) (earlier later : Instant)
    (effect : EffectByCanon196p2 c earlier)
    (ordered : earlier.tick ≤ later.tick) :
    EffectByCanon196p2 c later := by
  obtain ⟨event, start, actual, before⟩ := effect
  exact ⟨event, start, actual, Nat.le_trans before ordered⟩

theorem no_applicable_penal_norm_blocks_canon196_deprivation_route
    (c : PenalDeprivationCase)
    (noNorm : ¬ c.penalNormAppliesToDelict c.penalLaw c.delict.id c.holder c.delictEvent.occurredAt c.proposedAt) :
    ¬ DeprivationPermittedByCanon196p1 c :=
  fun permission => noNorm permission.1

inductive OfficeLossGround where
  | expiredTerm | attainedLegalAge | resignation | transfer | removal | privation
  deriving DecidableEq, Repr

/-- A loss concerns an identified title of tenure, not every tenure of the
same person in the same office. The event and legally effective cause are
independent case evidence. The downstream cause-specific canons constrain
the respective route and will not be certified merely by this listing. -/
structure OfficeLossEffectCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  priorTime : Instant
  titleForTenureAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualTitle : titleForTenureAt tenure holder office priorTime
  heldBefore : facts.facts.officeHeld holder office priorTime
  lossEvent : Event
  actualLossEvent : eventCoherent facts lossEvent
  chronological : priorTime.tick ≤ lossEvent.occurredAt.tick
  legallyEffectiveLossOf : EventId → ActId → PhysicalPersonId → OfficeId → OfficeLossGround → Prop
  lossTracesToAct : EventId → ActId → Prop

def EffectiveOfficeLossGroundByCanon184p1 (c : OfficeLossEffectCase) (ground : OfficeLossGround) : Prop :=
  c.legallyEffectiveLossOf c.lossEvent.id c.tenure c.holder c.office ground

inductive OfficeLostByCanon184p1 (loss : OfficeLossEffectCase) : OfficeLossGround → Prop where
  | expiredTerm (c : OfficeExpiryCase) :
      c.person = loss.holder → c.office = loss.office → c.facts = loss.facts →
      c.reason = .term → c.tenure = loss.tenure →
      (∃ act, FirstWrittenExpiryNoticeByCanon186 c act loss.lossEvent.id loss.lossEvent.occurredAt) →
      EffectiveOfficeLossGroundByCanon184p1 loss .expiredTerm →
      OfficeLostByCanon184p1 loss .expiredTerm
  | attainedLegalAge (c : OfficeExpiryCase) :
      c.person = loss.holder → c.office = loss.office → c.facts = loss.facts →
      c.reason = .age → c.tenure = loss.tenure →
      (∃ act, FirstWrittenExpiryNoticeByCanon186 c act loss.lossEvent.id loss.lossEvent.occurredAt) →
      EffectiveOfficeLossGroundByCanon184p1 loss .attainedLegalAge →
      OfficeLostByCanon184p1 loss .attainedLegalAge
  | resignation (c : OfficeResignationProcedure) :
      c.holder = loss.holder → c.office = loss.office → c.facts = loss.facts.facts →
      c.actualResignation.tenure = loss.tenure → loss.lossTracesToAct loss.lossEvent.id c.resignationAct →
      EffectByCanon189p3 c loss.lossEvent.occurredAt →
      EffectiveOfficeLossGroundByCanon184p1 loss .resignation →
      OfficeLostByCanon184p1 loss .resignation
  | transfer (c : TransferPossessionCase) :
      c.transfer.holder = loss.holder → c.transfer.priorOffice = loss.office → c.transfer.facts = loss.facts →
      c.transfer.priorTenure = loss.tenure → loss.lossTracesToAct loss.lossEvent.id c.transfer.transfer.id →
      PriorOfficeVacatedAtByCanon191 c loss.lossEvent.occurredAt →
      EffectiveOfficeLossGroundByCanon184p1 loss .transfer →
      OfficeLostByCanon184p1 loss .transfer
  | removal (subject : RemovalSubjectCase) :
      subject.person = loss.holder → subject.office = loss.office → subject.facts = loss.facts →
      subject.officeTenure = loss.tenure → subject.assessmentAt = loss.lossEvent.occurredAt →
      RemovalByCanon192 subject →
      EffectiveOfficeLossGroundByCanon184p1 loss .removal →
      OfficeLostByCanon184p1 loss .removal
  | privation (c : PenalOfficeDeprivation) :
      c.holder = loss.holder → c.office = loss.office → c.facts = loss.facts →
      c.tenure = loss.tenure → loss.lossTracesToAct loss.lossEvent.id c.sentence.id →
      ActualPenalDeprivationEffectAt c loss.lossEvent.id loss.lossEvent.occurredAt →
      EffectiveOfficeLossGroundByCanon184p1 loss .privation →
      OfficeLostByCanon184p1 loss .privation

theorem communicated_term_expiry_loses_identified_office
    (loss : OfficeLossEffectCase) (c : OfficeExpiryCase)
    (person : c.person = loss.holder) (office : c.office = loss.office) (facts : c.facts = loss.facts)
    (term : c.reason = .term) (tenure : c.tenure = loss.tenure)
    (effective : ∃ act, FirstWrittenExpiryNoticeByCanon186 c act loss.lossEvent.id loss.lossEvent.occurredAt)
    (ground : EffectiveOfficeLossGroundByCanon184p1 loss .expiredTerm) :
    OfficeLostByCanon184p1 loss .expiredTerm :=
  .expiredTerm c person office facts term tenure effective ground

theorem effective_resignation_loses_same_office
    (loss : OfficeLossEffectCase) (c : OfficeResignationProcedure)
    (holder : c.holder = loss.holder) (office : c.office = loss.office) (facts : c.facts = loss.facts.facts)
    (tenure : c.actualResignation.tenure = loss.tenure) (traces : loss.lossTracesToAct loss.lossEvent.id c.resignationAct)
    (effective : EffectByCanon189p3 c loss.lossEvent.occurredAt)
    (ground : EffectiveOfficeLossGroundByCanon184p1 loss .resignation) :
    OfficeLostByCanon184p1 loss .resignation :=
  .resignation c holder office facts tenure traces effective ground

end CanonLaw.Stage4.OfficeLossRoutes
