import CanonLaw.Stage4.OfficeContinuity

/-! C.143 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Office loss, ordinary
power attached to that office, and a legitimate appeal or recourse are
distinct. A law exception is identified rather than inferred from silence. -/
namespace CanonLaw.Stage4.OrdinaryPowerContinuity

open CanonLaw.Ontology
open CanonLaw.Stage4.OfficeContinuity

structure OrdinaryPowerCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  office : OfficeId
  power : ActId
  jurisdiction : JurisdictionId
  assessment : Instant
  ordinaryPowerOf : ActId → PhysicalPersonId → OfficeId → JurisdictionId → Prop
  actualPower : ordinaryPowerOf power holder office jurisdiction
  actualLossOfOffice : EventId → PhysicalPersonId → OfficeId → Prop

def CeasedByCanon143p1 (c : OrdinaryPowerCase) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧
    time.tick ≤ c.assessment.tick ∧ c.actualLossOfOffice event c.holder c.office

theorem effective_loss_of_attached_office_ends_ordinary_power
    (c : OrdinaryPowerCase) (loss : OfficeLossPublicityCase)
    (sameHolder : loss.holder = c.holder) (sameOffice : loss.office = c.office)
    (actual : c.actualLossOfOffice loss.loss.id loss.holder loss.office)
    (occurred : c.facts.facts.eventOccurred loss.loss.id loss.loss.occurredAt)
    (before : loss.loss.occurredAt.tick ≤ c.assessment.tick) :
    CeasedByCanon143p1 c := by
  rw [sameHolder,sameOffice] at actual
  exact ⟨loss.loss.id,loss.loss.occurredAt,occurred,before,actual⟩

inductive ChallengedOfficeAction where | removal | privation
  deriving DecidableEq
inductive ChallengeKind where | appeal | recourse
  deriving DecidableEq

structure OrdinaryPowerChallengeCase where
  power : OrdinaryPowerCase
  challengedAction : ActId
  actionKind : ChallengedOfficeAction
  challenge : ActId
  challengeEvent : Event
  challengeOccurred : eventCoherent power.facts challengeEvent
  challengeActEvent : ActId → EventId → Prop
  actualChallengeEvent : challengeActEvent challenge challengeEvent.id
  challengeKind : ChallengeKind
  lodgedBy : ActId → PhysicalPersonId → Prop
  holderLodged : lodgedBy challenge power.holder
  againstAction : ActId → ActId → Prop
  relevantChallenge : againstAction challenge challengedAction
  actionAgainstOffice : ActId → OfficeId → ChallengedOfficeAction → Prop
  relevantOffice : actionAgainstOffice challengedAction power.office actionKind
  legitimate : ActId → ChallengeKind → Prop
  challengeStillPending : ActId → Instant → Prop
  lawException : Option VersionId
  applicableException : VersionId → ActId → ActId → Instant → Prop
  exceptsSuspension : VersionId → ActId → ActId → Prop
  surveyComplete : Prop

def SuspensionExceptionByCanon143p2 (c : OrdinaryPowerChallengeCase) : Prop :=
  ∃ law, c.applicableException law c.challenge c.power.power c.power.assessment ∧
    c.exceptsSuspension law c.challenge c.power.power

def DefaultSuspensionByCanon143p2 (c : OrdinaryPowerChallengeCase) : Prop :=
  c.legitimate c.challenge c.challengeKind ∧
  c.challengeEvent.occurredAt.tick ≤ c.power.assessment.tick ∧
  c.challengeStillPending c.challenge c.power.assessment ∧
  c.surveyComplete ∧ ¬ SuspensionExceptionByCanon143p2 c

theorem legitimate_appeal_without_exception_suspends_ordinary_power
    (c : OrdinaryPowerChallengeCase)
    (legitimate : c.legitimate c.challenge c.challengeKind)
    (before : c.challengeEvent.occurredAt.tick ≤ c.power.assessment.tick)
    (pending : c.challengeStillPending c.challenge c.power.assessment)
    (survey : c.surveyComplete)
    (none : ¬ SuspensionExceptionByCanon143p2 c) :
    DefaultSuspensionByCanon143p2 c :=
  ⟨legitimate,before,pending,survey,none⟩

theorem identified_exception_blocks_default_suspension
    (c : OrdinaryPowerChallengeCase) (law : VersionId)
    (applies : c.applicableException law c.challenge c.power.power c.power.assessment)
    (exception : c.exceptsSuspension law c.challenge c.power.power) :
    ¬ DefaultSuspensionByCanon143p2 c :=
  fun suspended => suspended.2.2.2.2 ⟨law,applies,exception⟩

end CanonLaw.Stage4.OrdinaryPowerContinuity
