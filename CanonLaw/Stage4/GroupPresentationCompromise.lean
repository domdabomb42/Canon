import CanonLaw.Stage4.GroupPresentationElection
import CanonLaw.Stage4.ElectionCompromise

/-! C.158 §2 with cc.174–176, local witness in
`data/processed/reconciled-candidate-inventory.json`. This separate route
models a written unanimous transfer to commissioners. It does not assert
that compromise is available when an identified law or statute excludes it. -/
namespace CanonLaw.Stage4.GroupPresentationCompromise

open CanonLaw.Ontology
open CanonLaw.Stage4.GroupPresentationElection

structure CompromisePresentationCase where
  presentation : PresentationAndElectionTime.PresentationCase
  body : PresentingBody
  bodyHasPresentationRight : PresentingBody → OfficeId → Prop
  representativeActsFor : SubjectId → PresentingBody → Prop
  agentAuthorized : representativeActsFor presentation.presenter body
  compromise : ElectionCompromise.CompromiseCase
  commissionerElection : ElectionBasics.ElectionCase
  exercise : ElectionCompromise.CompromiseExerciseCase
  exerciseTransfer : exercise.transfer = compromise.transfer
  exerciseOffice : compromise.transfer.office = presentation.office
  commissionerResultFor : EventId → EventId → Prop
  exerciseResult : commissionerResultFor exercise.actualElection commissionerElection.event.id
  exerciseAfterOpening : commissionerElection.event.occurredAt.tick ≤ exercise.electedAt.tick
  exerciseCandidate : exercise.candidate = presentation.candidate
  assessmentMatchesExercise : compromise.assessmentAt = exercise.electedAt
  eventMatchesExercise : compromise.exerciseEvent = exercise.actualElection
  response : ElectionResponse.ElectionResponseCase
  bodyElection : body.institution = compromise.election.college
  commissionerRoster : commissionerElection.electorRoster = compromise.commissioners
  commissionerFacts : commissionerElection.facts = compromise.election.facts
  samePresentationFacts : presentation.facts = commissionerElection.facts.facts
  responseElection : response.election = commissionerElection
  candidate : presentation.candidate = response.elected
  office : presentation.office = response.office
  /-- One commissioner and several commissioners may have different lawful
  procedures. Require the actual applicable procedure rather than forcing
  an ordinary college-ballot meeting on a single delegated elector. -/
  commissionerProcedureObserved : EventId → EventId → Prop
  proclamation : Act
  proclamationEvent : EventId
  proclamationAt : Instant
  proclamationLinked : commissionerElection.facts.actEvent proclamation.id = some proclamationEvent
  proclamationOccurred : commissionerElection.facts.facts.eventOccurred proclamationEvent proclamationAt
  presider : PhysicalPersonId
  presidentOf : PhysicalPersonId → PresentingBody → Prop
  proclaimerIsPresident : presidentOf presider body
  proclamationActor : commissionerElection.facts.facts.participant proclamation.id (.physical presider) .actor
  announces : ActId → PhysicalPersonId → InstitutionId → Prop
  proclamationAfterSelection : exercise.electedAt.tick ≤ proclamationAt.tick
  responseBody : response.responseBody = body.institution
  responseResult : response.resultEvent = exercise.actualElection
  responseResultTime : response.resultAt = exercise.electedAt
  deadline : PresentationAndElectionTime.ElectionDeadlineCase
  deadlineBody : deadline.college = body.institution
  deadlineOffice : deadline.office = presentation.office
  deadlineFacts : deadline.facts = presentation.facts
  deadlineNotice : deadline.vacancyNotice = presentation.vacancyNotice
  completedWithinDeadlineContext : PresentationAndElectionTime.ActualCompletedElectionByCanon165
    deadline exercise.actualElection exercise.electedAt
  alternateElectionDeadline : VersionId → InstitutionId → OfficeId → EventId → Instant → Prop

  clericalCheck : ElectionBasics.ClericalCompromiseCase
  clericalCheckElection : clericalCheck.election = compromise.election
  clericalCheckCommissioners : clericalCheck.commissioners = compromise.commissioners
  clericalCheckResult : clericalCheck.result = exercise.actualElection
  clericalCheckTime : clericalCheck.resultAt = exercise.electedAt

def CompromiseElectionTimely (c : CompromisePresentationCase) : Prop :=
  (PresentationAndElectionTime.DefaultElectionRuleByCanon164 c.deadline ⟨165,none,none⟩ ∧
    c.deadline.contraryStatuteSurveyComplete ∧ ¬ PresentationAndElectionTime.ContraryStatuteByCanon165 c.deadline ∧
    c.deadline.electionClock.withinDays c.exercise.electedAt 90) ∨
  ∃ version endpoint, c.alternateElectionDeadline version c.deadline.college c.deadline.office c.deadline.vacancyNotice endpoint ∧
    (c.deadline.applicableContraryLaw version ⟨165,none,none⟩ c.deadline.college c.deadline.office c.deadline.vacancyNotice c.deadline.assessmentAt ∨
      c.deadline.legitimateContraryStatute version c.deadline.college c.deadline.office c.deadline.vacancyNotice c.deadline.assessmentAt) ∧
    c.exercise.electedAt.tick ≤ endpoint.tick

def CompromiseSelectionRequirements (c : CompromisePresentationCase) : Prop :=
  c.bodyHasPresentationRight c.body c.presentation.office ∧
  c.commissionerProcedureObserved c.exercise.actualElection c.compromise.transfer.occasion ∧
  ElectionCompromise.ActualCompromiseElectionByCanon174p1 c.exercise ∧
  (ElectionCompromise.ElectionLawObservedByCanon174p3 c.compromise ∧
    ElectionCompromise.ValidAgainstConditionsByCanon174p3 c.compromise) ∧
  ¬ ElectionCompromise.CompromiseCeasedByCanon175 c.compromise ∧
  ElectionBasics.Canon168OneVote c.commissionerElection ∧
  ¬ ElectionBasics.InvalidByCanon170 c.commissionerElection ∧
  ¬ ElectionBasics.InvalidByCanon174p2 c.clericalCheck ∧
  (c.announces c.proclamation.id c.presentation.candidate c.body.institution ∧ CompromiseElectionTimely c)

theorem unordained_commissioner_blocks_clerical_compromise (c : CompromisePresentationCase)
    (allClerics : ElectionBasics.AllClericalBodyByCanon174p2 c.clericalCheck)
    (p : PhysicalPersonId) (commissioned : p ∈ c.compromise.commissioners)
    (unordained : ¬ c.compromise.election.facts.facts.ordainedAt p c.exercise.electedAt) :
    ¬ CompromiseSelectionRequirements c := by
  intro valid
  have member : p ∈ c.clericalCheck.commissioners := by rw [c.clericalCheckCommissioners]; exact commissioned
  have notOrdained : ¬ c.clericalCheck.election.facts.facts.ordainedAt p c.clericalCheck.resultAt := by
    rw [c.clericalCheckElection,c.clericalCheckTime]
    exact unordained
  exact valid.2.2.2.2.2.2.2.1 (ElectionBasics.unordained_compromise_elector_invalidates
    c.clericalCheck p allClerics member notOrdained)

theorem revoked_compromise_cannot_designate_candidate
    (c : CompromisePresentationCase)
    (revoked : ElectionCompromise.CompromiseCeasedByCanon175 c.compromise) :
    ¬ CompromiseSelectionRequirements c := by
  intro valid
  exact valid.2.2.2.2.1 revoked

theorem invalid_commissioner_procedure_blocks_compromise_designation
    (c : CompromisePresentationCase)
    (invalid : ¬ c.commissionerProcedureObserved c.exercise.actualElection c.compromise.transfer.occasion) :
    ¬ CompromiseSelectionRequirements c := fun valid => invalid valid.2.1

theorem compromise_candidate_matches_actual_commission_election
    (c : CompromisePresentationCase) (valid : CompromiseSelectionRequirements c) :
    c.exercise.actualResult c.exercise.actualElection c.exercise.transfer.office c.presentation.candidate c.exercise.electedAt := by
  rw [← c.exerciseCandidate]
  exact valid.2.2.1.2.2.2.1

end CanonLaw.Stage4.GroupPresentationCompromise
