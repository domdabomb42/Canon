import CanonLaw.Stage4.OfficeContinuity

/-! C.143 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Office loss, ordinary
power attached to that office, and a legitimate appeal or recourse are
distinct. A law exception is identified rather than inferred from silence. -/
namespace CanonLaw.Stage4.OrdinaryPowerContinuity

open CanonLaw.Ontology
open CanonLaw.Stage4.OfficeContinuity

structure OrdinaryPowerCase where
  officeLoss : OfficeLossPublicityCase
  power : ActId
  ordinaryPowerOf : ActId → PhysicalPersonId → Prop
  actualPower : ordinaryPowerOf power officeLoss.holder
  attachedTo : ActId → OfficeId → Prop
  actualAttachment : attachedTo power officeLoss.office

def CeasedByCanon143p1 (c : OrdinaryPowerCase) : Prop :=
  c.officeLoss.lossEffective c.officeLoss.loss.id
    c.officeLoss.holder c.officeLoss.office

theorem effective_loss_of_attached_office_ends_ordinary_power
    (c : OrdinaryPowerCase) : CeasedByCanon143p1 c :=
  c.officeLoss.effective

inductive ChallengedOfficeAction where | removal | privation
  deriving DecidableEq
inductive ChallengeKind where | appeal | recourse
  deriving DecidableEq

structure OrdinaryPowerChallengeCase where
  power : OrdinaryPowerCase
  challengedAction : ActId
  actionKind : ChallengedOfficeAction
  challenge : ActId
  challengeKind : ChallengeKind
  lodgedBy : ActId → PhysicalPersonId → Prop
  holderLodged : lodgedBy challenge power.officeLoss.holder
  againstAction : ActId → ActId → Prop
  relevantChallenge : againstAction challenge challengedAction
  actionAgainstOffice : ActId → OfficeId → Prop
  relevantOffice : actionAgainstOffice challengedAction power.officeLoss.office
  legitimate : ActId → Prop
  lawException : Option VersionId
  exceptsSuspension : VersionId → ActId → Prop
  surveyComplete : Prop

def DefaultSuspensionByCanon143p2
    (c : OrdinaryPowerChallengeCase) : Prop :=
  c.legitimate c.challenge ∧ c.surveyComplete ∧
  ∀ law, c.lawException = some law →
    ¬ c.exceptsSuspension law c.power.power

theorem legitimate_appeal_without_exception_suspends_ordinary_power
    (c : OrdinaryPowerChallengeCase)
    (legitimate : c.legitimate c.challenge)
    (survey : c.surveyComplete)
    (none : c.lawException = none) :
    DefaultSuspensionByCanon143p2 c := by
  refine ⟨legitimate, survey, ?_⟩
  intro law selected
  rw [none] at selected
  cases selected

theorem identified_exception_blocks_default_suspension
    (c : OrdinaryPowerChallengeCase) (law : VersionId)
    (selected : c.lawException = some law)
    (exception : c.exceptsSuspension law c.power.power) :
    ¬ DefaultSuspensionByCanon143p2 c := by
  intro suspended
  exact suspended.2.2 law selected exception

end CanonLaw.Stage4.OrdinaryPowerContinuity
