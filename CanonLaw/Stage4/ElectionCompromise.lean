import CanonLaw.Stage4.ElectionBasics

/-! Cc.174 §§1,3 and 175, local witness in
`data/processed/reconciled-candidate-inventory.json`. Commission, consent,
conditions, action and cessation refer to one identified election. -/
namespace CanonLaw.Stage4.ElectionCompromise

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

structure ConditionId where key : String deriving DecidableEq, Repr

/-- A transfer can be evaluated before the commissioners have performed an
 election. The elective faculty is restricted to one office and occasion. -/
structure CompromiseTransferCase where
  facts : CoherentFacts
  college : InstitutionId
  office : OfficeId
  occasion : EventId
  transferAct : ActId
  transferTime : Instant
  electors : List PhysicalPersonId
  electorsDistinct : electors.Nodup
  memberOfBody : PhysicalPersonId → InstitutionId → Instant → Prop
  legalElector : PhysicalPersonId → InstitutionId → OfficeId → EventId → Instant → Prop
  electorsExactly : ∀ p, p ∈ electors ↔ legalElector p college office occasion transferTime
  commissioners : List PhysicalPersonId
  commissionersDistinct : commissioners.Nodup
  suitable : PhysicalPersonId → OfficeId → EventId → Instant → Prop
  writtenConsentTo : ActId → PhysicalPersonId → ActId → InstitutionId → OfficeId → EventId → List PhysicalPersonId → Prop
  transfersElectoralRight : ActId → InstitutionId → OfficeId → EventId → List PhysicalPersonId → Instant → Prop
  facultyHeldFromTransferAt : ActId → PhysicalPersonId → InstitutionId → OfficeId → EventId → Instant → Prop
  applicableContraryLaw : VersionId → InstitutionId → OfficeId → EventId → Instant → Prop
  applicableLegitimateContraryStatute : VersionId → InstitutionId → OfficeId → EventId → Instant → Prop
  contrarySurveyComplete : Prop

def ContraryCompromiseRuleByCanon174p1 (c : CompromiseTransferCase) : Prop :=
  ∃ version, c.applicableContraryLaw version c.college c.office c.occasion c.transferTime ∨
    c.applicableLegitimateContraryStatute version c.college c.office c.occasion c.transferTime

def ActualWrittenConsentByCanon174p1 (c : CompromiseTransferCase) (voter : PhysicalPersonId) : Prop :=
  ∃ act event time, c.facts.actEvent act = some event ∧ c.facts.facts.eventOccurred event time ∧
    c.facts.facts.participant act (.physical voter) .actor ∧
    c.writtenConsentTo act voter c.transferAct c.college c.office c.occasion c.commissioners ∧
    time.tick ≤ c.transferTime.tick

def WrittenUnanimousTransferByCanon174p1 (c : CompromiseTransferCase) : Prop :=
  c.electors ≠ [] ∧ c.commissioners ≠ [] ∧
  (∀ voter, voter ∈ c.electors → ActualWrittenConsentByCanon174p1 c voter) ∧
  (∃ event, c.facts.actEvent c.transferAct = some event ∧ c.facts.facts.eventOccurred event c.transferTime) ∧
  c.transfersElectoralRight c.transferAct c.college c.office c.occasion c.commissioners c.transferTime

def AuthorizedCompromiseByCanon174p1 (c : CompromiseTransferCase) : Prop :=
  c.contrarySurveyComplete ∧ ¬ ContraryCompromiseRuleByCanon174p1 c ∧
  WrittenUnanimousTransferByCanon174p1 c ∧
  ∀ person, person ∈ c.commissioners → c.suitable person c.office c.occasion c.transferTime ∧
    c.facultyHeldFromTransferAt c.transferAct person c.college c.office c.occasion c.transferTime

theorem missing_one_electors_written_consent_blocks_compromise
    (c : CompromiseTransferCase) (voter : PhysicalPersonId) (member : voter ∈ c.electors)
    (unwritten : ¬ ActualWrittenConsentByCanon174p1 c voter) : ¬ AuthorizedCompromiseByCanon174p1 c :=
  fun authorized => unwritten (authorized.2.2.1.2.2.1 voter member)

theorem outsider_commissioner_is_not_excluded_merely_as_outsider
    (c : CompromiseTransferCase) (person : PhysicalPersonId)
    (_outsider : ¬ c.memberOfBody person c.college c.transferTime) (authorized : AuthorizedCompromiseByCanon174p1 c)
    (commissioned : person ∈ c.commissioners) :
    c.suitable person c.office c.occasion c.transferTime ∧
      c.facultyHeldFromTransferAt c.transferAct person c.college c.office c.occasion c.transferTime :=
  authorized.2.2.2 person commissioned

structure CompromiseCase where
  election : ElectionCase
  transfer : CompromiseTransferCase
  transferFacts : transfer.facts = election.facts
  transferCollege : transfer.college = election.college
  transferOccasion : transfer.occasion = election.event.id
  assessmentAt : Instant
  exerciseEvent : EventId
  conditionList : List ConditionId
  conditionDistinct : conditionList.Nodup
  attachedCondition : ActId → ConditionId → ActId → EventId → Instant → Prop
  conditionsExactly : ∀ condition, condition ∈ conditionList ↔ ∃ act event time,
    election.facts.actEvent act = some event ∧ election.facts.facts.eventOccurred event time ∧
    attachedCondition act condition transfer.transferAct transfer.occasion time ∧ time.tick ≤ assessmentAt.tick
  contraryToLawAt : ConditionId → ActId → Instant → Prop
  nonContraryToLawAt : ConditionId → ActId → Instant → Prop
  conditionClassificationExclusive : ∀ condition time,
    contraryToLawAt condition transfer.transferAct time → ¬ nonContraryToLawAt condition transfer.transferAct time
  conditionLawSurveyComplete : Prop
  actualConditionObserved : ConditionId → ActId → EventId → Instant → Prop
  conditionDueForPerformance : ConditionId → ActId → EventId → Instant → Prop
  conditionPerformanceReviewComplete : ConditionId → EventId → Instant → Prop
  applicableElectionNorm : VersionId → PhysicalPersonId → EventId → EventId → Instant → Prop
  electionNormSurveyComplete : Prop
  observedElectionNorm : VersionId → PhysicalPersonId → EventId → EventId → Instant → Prop
  exerciseOfCommissionedFaculty : ActId → PhysicalPersonId → ActId → EventId → Instant → Prop
  exerciseSurveyCompleteThrough : Instant → Prop
  revokesCompromise : ActId → InstitutionId → ActId → EventId → Instant → Prop
  authorizedCollectiveAct : ActId → InstitutionId → Instant → Prop
  completionOfCompromiseElection : EventId → ActId → EventId → Instant → Prop
  nullityOfCompromiseElection : EventId → ActId → EventId → Instant → Prop

def CompromiseCase.commissioners (c : CompromiseCase) : List PhysicalPersonId := c.transfer.commissioners

/-- Actual commissioners' exercise of the conferred faculty on behalf of
all electors. The particular legally governing election procedure and the
later c.174 §§2–3 and 175 qualifications remain separate. -/
structure CompromiseExerciseCase where
  transfer : CompromiseTransferCase
  actualElection : EventId
  electedAt : Instant
  candidate : PhysicalPersonId
  actualResult : EventId → OfficeId → PhysicalPersonId → Instant → Prop
  electsOnBehalf : EventId → ActId → InstitutionId → OfficeId → EventId → List PhysicalPersonId → List PhysicalPersonId → Prop

def ActualCompromiseElectionByCanon174p1 (c : CompromiseExerciseCase) : Prop :=
  AuthorizedCompromiseByCanon174p1 c.transfer ∧
  c.transfer.facts.facts.eventOccurred c.actualElection c.electedAt ∧
  c.transfer.transferTime.tick ≤ c.electedAt.tick ∧
  c.actualResult c.actualElection c.transfer.office c.candidate c.electedAt ∧
  c.electsOnBehalf c.actualElection c.transfer.transferAct c.transfer.college c.transfer.office
    c.transfer.occasion c.transfer.electors c.transfer.commissioners ∧
  ∀ person, person ∈ c.transfer.commissioners →
    c.transfer.facultyHeldFromTransferAt c.transfer.transferAct person c.transfer.college c.transfer.office c.transfer.occasion c.electedAt

def ElectionLawObservanceDutyByCanon174p3 (c : CompromiseCase) (person : PhysicalPersonId)
    (version : VersionId) : Prop :=
  person ∈ c.commissioners ∧ c.applicableElectionNorm version person c.transfer.occasion c.exerciseEvent c.assessmentAt

def ElectionLawObservedByCanon174p3 (c : CompromiseCase) : Prop :=
  c.electionNormSurveyComplete ∧ ∀ person version, ElectionLawObservanceDutyByCanon174p3 c person version →
    c.observedElectionNorm version person c.transfer.occasion c.exerciseEvent c.assessmentAt

def CompromiseCase.contraryToLaw (c : CompromiseCase) (condition : ConditionId) : Prop :=
  c.contraryToLawAt condition c.transfer.transferAct c.assessmentAt

def CompromiseCase.conditionFulfilled (c : CompromiseCase) (condition : ConditionId) : Prop :=
  c.actualConditionObserved condition c.transfer.transferAct c.exerciseEvent c.assessmentAt

def EffectiveConditionsByCanon174p3 (c : CompromiseCase) (condition : ConditionId) : Prop :=
  condition ∈ c.conditionList ∧ c.nonContraryToLawAt condition c.transfer.transferAct c.assessmentAt

/-- The validity qualification is made expressly for effective conditions.
General election-law observance is a separate duty; its own invalidating
provisions are not inferred from every procedural breach. -/
def ValidAgainstConditionsByCanon174p3 (c : CompromiseCase) : Prop :=
  c.conditionLawSurveyComplete ∧
  (∀ condition ∈ c.conditionList, c.contraryToLaw condition ∨ EffectiveConditionsByCanon174p3 c condition) ∧
  ∀ condition, EffectiveConditionsByCanon174p3 c condition → c.conditionFulfilled condition

def InvalidByCanon174p3 (c : CompromiseCase) : Prop :=
  c.election.facts.facts.eventOccurred c.exerciseEvent c.assessmentAt ∧
  ∃ condition, EffectiveConditionsByCanon174p3 c condition ∧ ¬ c.conditionFulfilled condition

theorem condition_contrary_to_law_is_treated_as_unattached (c : CompromiseCase)
    (condition : ConditionId) (contrary : c.contraryToLaw condition) :
    ¬ EffectiveConditionsByCanon174p3 c condition :=
  fun included => c.conditionClassificationExclusive condition c.assessmentAt contrary included.2

theorem unfulfilled_lawful_condition_blocks_compromise_validity_route (c : CompromiseCase)
    (condition : ConditionId) (effective : EffectiveConditionsByCanon174p3 c condition)
    (unfulfilled : ¬ c.conditionFulfilled condition) : ¬ ValidAgainstConditionsByCanon174p3 c :=
  fun valid => unfulfilled (valid.2.2 condition effective)

def ActualCommissionerExercise (c : CompromiseCase) (act : ActId) (person : PhysicalPersonId) (time : Instant) : Prop :=
  person ∈ c.commissioners ∧ c.election.facts.facts.participant act (.physical person) .actor ∧
  ∃ event, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    c.transfer.transferTime.tick ≤ time.tick ∧
    c.exerciseOfCommissionedFaculty act person c.transfer.transferAct c.transfer.occasion time

def MatterIntactByCanon175n1 (c : CompromiseCase) (time : Instant) : Prop :=
  c.exerciseSurveyCompleteThrough time ∧
  ∀ act person when, ActualCommissionerExercise c act person when → time.tick < when.tick

def ActualRevocationBeforeExerciseByCanon175n1 (c : CompromiseCase) : Prop :=
  ∃ act event time, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    c.revokesCompromise act c.transfer.college c.transfer.transferAct c.transfer.occasion time ∧
    c.authorizedCollectiveAct act c.transfer.college time ∧
    c.transfer.transferTime.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick ∧ MatterIntactByCanon175n1 c time

def UnfulfilledConditionByCanon175n2 (c : CompromiseCase) (condition : ConditionId) : Prop :=
  EffectiveConditionsByCanon174p3 c condition ∧
  c.conditionDueForPerformance condition c.transfer.transferAct c.transfer.occasion c.assessmentAt ∧
  c.conditionPerformanceReviewComplete condition c.transfer.occasion c.assessmentAt ∧
  ¬ c.conditionFulfilled condition

def NullCompletedCompromiseElectionByCanon175n3 (c : CompromiseCase) : Prop :=
  ∃ time, c.election.facts.facts.eventOccurred c.exerciseEvent time ∧
    c.completionOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion time ∧
    c.transfer.transferTime.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick ∧
    c.nullityOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion c.assessmentAt

inductive CessationGroundByCanon175 (c : CompromiseCase) : Prop where
  | priorRevocation : ActualRevocationBeforeExerciseByCanon175n1 c → CessationGroundByCanon175 c
  | unmetCondition (condition : ConditionId) :
      UnfulfilledConditionByCanon175n2 c condition → CessationGroundByCanon175 c
  | nullCompletedElection : NullCompletedCompromiseElectionByCanon175n3 c → CessationGroundByCanon175 c

def CompromiseCeasedByCanon175 (c : CompromiseCase) : Prop :=
  AuthorizedCompromiseByCanon174p1 c.transfer ∧ CessationGroundByCanon175 c

/-- Return of the right concerns only the electors who actually transferred
it for this particular office and occasion, independently of any later vote. -/
def VoteRightReturnsByCanon175 (c : CompromiseCase) (voter : PhysicalPersonId) : Prop :=
  CompromiseCeasedByCanon175 c ∧ voter ∈ c.transfer.electors

theorem ceased_compromise_returns_right_to_actual_transferor
    (c : CompromiseCase) (voter : PhysicalPersonId) (ceased : CompromiseCeasedByCanon175 c)
    (transferor : voter ∈ c.transfer.electors) : VoteRightReturnsByCanon175 c voter := ⟨ceased,transferor⟩

theorem prior_group_revocation_returns_electoral_right (c : CompromiseCase)
    (revoked : ActualRevocationBeforeExerciseByCanon175n1 c)
    (authorized : AuthorizedCompromiseByCanon174p1 c.transfer) (voter : PhysicalPersonId)
    (transferor : voter ∈ c.transfer.electors) : VoteRightReturnsByCanon175 c voter :=
  ⟨⟨authorized,.priorRevocation revoked⟩,transferor⟩

theorem prior_or_simultaneous_exercise_prevents_matter_intact (c : CompromiseCase)
    (act : ActId) (person : PhysicalPersonId) (exercisedAt revokedAt : Instant)
    (actual : ActualCommissionerExercise c act person exercisedAt)
    (before : exercisedAt.tick ≤ revokedAt.tick) : ¬ MatterIntactByCanon175n1 c revokedAt :=
  fun intact => (Nat.not_lt_of_ge before) (intact.2 act person exercisedAt actual)

theorem unlawful_condition_cannot_trigger_canon175_unmet_condition_route (c : CompromiseCase)
    (condition : ConditionId) (contrary : c.contraryToLaw condition) : ¬ UnfulfilledConditionByCanon175n2 c condition :=
  fun failure => condition_contrary_to_law_is_treated_as_unattached c condition contrary failure.1

theorem unmet_lawful_condition_returns_electoral_right (c : CompromiseCase) (condition : ConditionId)
    (unmet : UnfulfilledConditionByCanon175n2 c condition)
    (authorized : AuthorizedCompromiseByCanon174p1 c.transfer) (voter : PhysicalPersonId)
    (transferor : voter ∈ c.transfer.electors) : VoteRightReturnsByCanon175 c voter :=
  ⟨⟨authorized,.unmetCondition condition unmet⟩,transferor⟩

theorem completed_null_election_returns_electoral_right (c : CompromiseCase)
    (nullCompleted : NullCompletedCompromiseElectionByCanon175n3 c)
    (authorized : AuthorizedCompromiseByCanon174p1 c.transfer) (voter : PhysicalPersonId)
    (transferor : voter ∈ c.transfer.electors) : VoteRightReturnsByCanon175 c voter :=
  ⟨⟨authorized,.nullCompletedElection nullCompleted⟩,transferor⟩

end CanonLaw.Stage4.ElectionCompromise
