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

structure PenalOfficeDeprivation where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  penalLaw : VersionId
  delict : Act
  delictEvent : Event
  coherentDelict : actCoherent facts delict
  delictOccurred : eventCoherent facts delictEvent
  delictEventMatches : delict.event = delictEvent.id
  committedBy : ActId → PhysicalPersonId → Prop
  identifiedActor : committedBy delict.id holder
  sentence : Act
  sentenceEvent : Event
  coherentSentence : actCoherent facts sentence
  occurred : eventCoherent facts sentenceEvent
  sameEvent : sentence.event = sentenceEvent.id
  deprivedBy : ActId → PhysicalPersonId → OfficeId → Prop
  identifiedDeprivation : deprivedBy sentence.id holder office
  penalNormAppliesToDelict : VersionId → ActId → Prop
  prescribedByPenalLaw : VersionId → ActId → Prop
  penalProcedureObserved : VersionId → ActId → Prop
  penalEffectStart : VersionId → ActId → Option Instant

def DeprivationPermittedByCanon196p1 (c : PenalOfficeDeprivation) : Prop :=
  c.penalNormAppliesToDelict c.penalLaw c.delict.id ∧
  c.prescribedByPenalLaw c.penalLaw c.sentence.id ∧
  c.penalProcedureObserved c.penalLaw c.sentence.id

def EffectByCanon196p2 (c : PenalOfficeDeprivation)
    (time : Instant) : Prop :=
  DeprivationPermittedByCanon196p1 c ∧
  ∃ start, c.penalEffectStart c.penalLaw c.sentence.id = some start ∧
    start.tick ≤ time.tick

theorem penal_deprivation_without_effective_start_has_no_effect
    (c : PenalOfficeDeprivation)
    (none : c.penalEffectStart c.penalLaw c.sentence.id = none)
    (time : Instant) : ¬ EffectByCanon196p2 c time := by
  intro effect
  rcases effect.2 with ⟨start, selected, _⟩
  rw [none] at selected
  cases selected

theorem penal_deprivation_effect_persists_after_identified_start
    (c : PenalOfficeDeprivation) (earlier later : Instant)
    (effect : EffectByCanon196p2 c earlier)
    (ordered : earlier.tick ≤ later.tick) :
    EffectByCanon196p2 c later := by
  rcases effect with ⟨permitted, start, selected, before⟩
  exact ⟨permitted, start, selected, Nat.le_trans before ordered⟩

theorem no_applicable_penal_norm_blocks_canon196_deprivation_route
    (c : PenalOfficeDeprivation)
    (noNorm : ¬ c.penalNormAppliesToDelict c.penalLaw c.delict.id) :
    ¬ DeprivationPermittedByCanon196p1 c :=
  fun permission => noNorm permission.1

inductive OfficeLostByCanon184p1
    (holder : PhysicalPersonId) (office : OfficeId) : Prop where
  | termOrAge (c : OfficeExpiryCase) (time : Instant) :
      c.person = holder → c.office = office →
      OfficeLossEffectiveAtByCanon186 c time →
      OfficeLostByCanon184p1 holder office
  | resignation (c : OfficeResignationProcedure) (time : Instant) :
      c.holder = holder → c.office = office →
      EffectByCanon189p3 c time →
      OfficeLostByCanon184p1 holder office
  | transfer (c : TransferPossessionCase) :
      c.transfer.holder = holder → c.transfer.priorOffice = office →
      PriorOfficeVacatedByCanon191 c →
      OfficeLostByCanon184p1 holder office
  | removal (decree : Option DecreeRemovalCase)
      (automatic : CanonLaw.Stage4.SimpleOfficeNorms.RemovalCase) :
      automatic.person = holder → automatic.office = office →
      RemovalByCanon192 decree automatic →
      OfficeLostByCanon184p1 holder office
  | privation (c : PenalOfficeDeprivation) (time : Instant) :
      c.holder = holder → c.office = office →
      EffectByCanon196p2 c time →
      OfficeLostByCanon184p1 holder office

theorem communicated_term_expiry_loses_identified_office
    (c : OfficeExpiryCase) (time : Instant)
    (effective : OfficeLossEffectiveAtByCanon186 c time) :
    OfficeLostByCanon184p1 c.person c.office :=
  .termOrAge c time rfl rfl effective

theorem effective_resignation_loses_same_office
    (c : OfficeResignationProcedure) (time : Instant)
    (effective : EffectByCanon189p3 c time) :
    OfficeLostByCanon184p1 c.holder c.office :=
  .resignation c time rfl rfl effective

end CanonLaw.Stage4.OfficeLossRoutes
