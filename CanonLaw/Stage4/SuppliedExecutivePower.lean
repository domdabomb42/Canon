import CanonLaw.Stage4.GovernancePowerKinds

/-! C.144 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. The common-error and
positive-probable-doubt predicates are supplied contextual findings about
an identified act. The rule supplies executive power in either forum; it
does not infer that error or doubt from an unsupported report. -/
namespace CanonLaw.Stage4.SuppliedExecutivePower

open CanonLaw.Ontology

inductive Forum where | external | internal deriving DecidableEq
inductive ErrorKind where | fact | law deriving DecidableEq
inductive Faculty where
  | canon882 | canon883 | canon966 | canon1111p1
  deriving DecidableEq

inductive SupplyTarget where
  | executivePower
  | specifiedFaculty (faculty : Faculty)
  deriving DecidableEq

inductive CommonErrorReading where
  | actualCommunityErrorOnly
  | actualOrVirtualCommunityError
  deriving DecidableEq

structure SupplyQuestionId where
  key : String
  deriving DecidableEq

structure SupplyCase where
  facts : CoherentFacts
  actor : SubjectId
  action : ActId
  actionTime : Instant
  jurisdiction : JurisdictionId
  performedAct : Act
  event : Event
  actIdentity : performedAct.id = action
  actEvent : performedAct.event = event.id
  coherentAct : actCoherent facts performedAct
  coherentEvent : eventCoherent facts event
  eventTime : event.occurredAt = actionTime
  acts : facts.facts.participant action actor .actor
  target : SupplyTarget
  commonErrorReading : CommonErrorReading
  concernsCompetenceForAct : SupplyQuestionId → ErrorKind → SupplyTarget → ActId → SubjectId → JurisdictionId → Instant → Prop
  actualCommunityError : SupplyQuestionId → ErrorKind → ActId → SubjectId → JurisdictionId → Instant → Prop
  objectiveBasisAptForCommunityError : SupplyQuestionId → ErrorKind → ActId → SubjectId → JurisdictionId → Instant → Prop
  positiveDoubt : SupplyQuestionId → ErrorKind → ActId → SubjectId → JurisdictionId → Instant → Prop
  probableDoubt : SupplyQuestionId → ErrorKind → ActId → SubjectId → JurisdictionId → Instant → Prop

def CommonErrorByCanon144 (c : SupplyCase) (question : SupplyQuestionId)
    (kind : ErrorKind) : Prop :=
  c.concernsCompetenceForAct question kind c.target c.action c.actor c.jurisdiction c.actionTime ∧
  (c.actualCommunityError question kind c.action c.actor c.jurisdiction c.actionTime ∨
   (c.commonErrorReading = .actualOrVirtualCommunityError ∧
    c.objectiveBasisAptForCommunityError question kind c.action c.actor c.jurisdiction c.actionTime))

def PositiveProbableDoubtByCanon144 (c : SupplyCase) (question : SupplyQuestionId)
    (kind : ErrorKind) : Prop :=
  c.concernsCompetenceForAct question kind c.target c.action c.actor c.jurisdiction c.actionTime ∧
  c.positiveDoubt question kind c.action c.actor c.jurisdiction c.actionTime ∧
  c.probableDoubt question kind c.action c.actor c.jurisdiction c.actionTime

inductive SupplyGroundByCanon144 (c : SupplyCase) : Prop where
  | commonError (question : SupplyQuestionId) (kind : ErrorKind) :
      CommonErrorByCanon144 c question kind → SupplyGroundByCanon144 c
  | probablePositiveDoubt (question : SupplyQuestionId) (kind : ErrorKind) :
      PositiveProbableDoubtByCanon144 c question kind → SupplyGroundByCanon144 c

def ExecutivePowerSuppliedByCanon144p1
    (c : SupplyCase) (_forum : Forum) : Prop :=
  c.target = .executivePower ∧ SupplyGroundByCanon144 c

def FacultySuppliedByCanon144p2
    (c : SupplyCase) (_forum : Forum) (faculty : Faculty) : Prop :=
  c.target = .specifiedFaculty faculty ∧ SupplyGroundByCanon144 c

theorem factual_common_error_supplies_both_forums
    (c : SupplyCase) (question : SupplyQuestionId)
    (executive : c.target = .executivePower)
    (error : CommonErrorByCanon144 c question .fact) :
    ExecutivePowerSuppliedByCanon144p1 c .external ∧
      ExecutivePowerSuppliedByCanon144p1 c .internal :=
  ⟨⟨executive,.commonError question .fact error⟩,⟨executive,.commonError question .fact error⟩⟩

theorem improbable_doubt_alone_cannot_supply_power
    (c : SupplyCase)
    (noError : ∀ question kind, ¬ CommonErrorByCanon144 c question kind)
    (noProbable : ∀ question kind,
      ¬ c.probableDoubt question kind c.action c.actor c.jurisdiction c.actionTime)
    (forum : Forum) : ¬ ExecutivePowerSuppliedByCanon144p1 c forum := by
  intro supplied
  cases supplied.2 with
  | commonError question kind error => exact noError question kind error
  | probablePositiveDoubt question kind doubt => exact noProbable question kind doubt.2.2

theorem canon966_faculty_uses_same_supply_ground
    (c : SupplyCase) (forum : Forum)
    (target : c.target = .specifiedFaculty .canon966)
    (ground : SupplyGroundByCanon144 c) :
    FacultySuppliedByCanon144p2 c forum .canon966 := ⟨target,ground⟩

theorem specified_faculty_uses_same_supply_ground
    (c : SupplyCase) (faculty : Faculty)
    (target : c.target = .specifiedFaculty faculty)
    (ground : SupplyGroundByCanon144 c) :
    FacultySuppliedByCanon144p2 c .external faculty ∧
      FacultySuppliedByCanon144p2 c .internal faculty :=
  ⟨⟨target,ground⟩,⟨target,ground⟩⟩

theorem different_faculty_not_supplied_by_this_case
    (c : SupplyCase) (forum : Forum) (faculty : Faculty)
    (different : c.target ≠ .specifiedFaculty faculty) :
    ¬ FacultySuppliedByCanon144p2 c forum faculty :=
  fun supplied => different supplied.1

end CanonLaw.Stage4.SuppliedExecutivePower
