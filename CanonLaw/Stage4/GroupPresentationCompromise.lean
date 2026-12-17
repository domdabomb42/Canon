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
  selection : ElectionProclamation.ProclamationCase
  response : ElectionResponse.ElectionResponseCase
  procedure : OrdinaryGroupCase
  procedurePresentation : procedure.presentation = presentation
  procedureBody : procedure.body = body
  procedureElection : procedure.convocation.election = commissionerElection
  procedureSelection : procedure.proclamation = selection
  procedureResponse : procedure.response = response
  bodyElection : body.institution = compromise.election.college
  commissionerRoster : commissionerElection.electorRoster =
    compromise.commissioners
  commissionerFacts : commissionerElection.facts = compromise.election.facts
  commissionerSelectionFor : EventId → EventId → Prop
  actualCommission : commissionerSelectionFor
    commissionerElection.event.id compromise.election.event.id
  selectionCollege : selection.election.meeting.college =
    commissionerElection.college
  sameEvent : selection.election.eventId = commissionerElection.event.id
  sameFacts : selection.facts = commissionerElection.facts
  responseElection : response.election = commissionerElection
  candidate : presentation.candidate = response.elected
  office : presentation.office = response.office
  commissionElectorate :
    selection.election.meeting.membersToConvoke = compromise.commissioners
  selectionBallotsByCommissioners : ∀ pair,
    pair ∈ selection.election.first.votes ∨
      pair ∈ selection.election.second.votes ∨
      pair ∈ selection.election.third.votes →
        pair.1 ∈ compromise.commissioners
  /-- The president who proclaims belongs to the presenting body. -/
  presidentOf : PhysicalPersonId → PresentingBody → Prop
  proclaimerIsPresident : presidentOf selection.election.meeting.chair body
  allMembersClerics : Prop
  allMembersClericsIff : allMembersClerics ↔
    ∀ p, compromise.election.member p compromise.election.college →
      compromise.election.facts.facts.hasStatus p .cleric
        compromise.election.event.occurredAt
  clericalCheck : Option ElectionBasics.ClericalCompromiseCase
  clericalCheckPresent : allMembersClerics →
    ∃ check, clericalCheck = some check ∧
      check.election = compromise.election ∧
      check.commissioners = compromise.commissioners

def CompromiseSelectionRequirements (c : CompromisePresentationCase) : Prop :=
  c.bodyHasPresentationRight c.body c.presentation.office ∧
  OrdinaryDesignationRequirements c.procedure ∧
  ElectionCompromise.AuthorizedCompromiseByCanon174p1 c.compromise ∧
  ElectionCompromise.ValidAgainstConditionsByCanon174p3 c.compromise ∧
  ¬ ElectionCompromise.CompromiseCeasedByCanon175 c.compromise ∧
  ElectionBasics.Canon168OneVote c.commissionerElection ∧
  ¬ ElectionBasics.InvalidByCanon170 c.commissionerElection ∧
  (∀ check, c.clericalCheck = some check →
    ¬ ElectionBasics.InvalidByCanon174p2 check) ∧
  ElectionProclamation.ProclamationDutySatisfiedByCanon176 c.selection
    c.presentation.candidate ∧
  ElectionResponse.TimelyAcceptanceByCanon177p1 c.response

theorem unordained_commissioner_blocks_clerical_compromise
    (c : CompromisePresentationCase)
    (allClerics : c.allMembersClerics)
    (p : PhysicalPersonId)
    (commissioned : p ∈ c.compromise.commissioners)
    (unordained : ¬ c.compromise.election.facts.facts.ordainedAt p
      c.compromise.election.event.occurredAt) :
    ¬ CompromiseSelectionRequirements c := by
  intro valid
  obtain ⟨check, selected, sameElection, sameCommissioners⟩ :=
    c.clericalCheckPresent allClerics
  have member : p ∈ check.commissioners := by
    rw [sameCommissioners]
    exact commissioned
  have notOrdained : ¬ check.election.facts.facts.ordainedAt p
      check.election.event.occurredAt := by
    rw [sameElection]
    exact unordained
  exact (valid.2.2.2.2.2.2.2.1 check selected)
    (ElectionBasics.unordained_compromise_elector_invalidates
      check p member notOrdained)

theorem revoked_compromise_cannot_designate_candidate
    (c : CompromisePresentationCase)
    (revoked : ElectionCompromise.CompromiseCeasedByCanon175 c.compromise) :
    ¬ CompromiseSelectionRequirements c := by
  intro valid
  exact valid.2.2.2.2.1 revoked

theorem invalid_commissioner_procedure_blocks_compromise_designation
    (c : CompromisePresentationCase)
    (invalid : ¬ OrdinaryDesignationRequirements c.procedure) :
    ¬ CompromiseSelectionRequirements c := by
  intro valid
  exact invalid valid.2.1

theorem compromise_candidate_matches_counted_election
    (c : CompromisePresentationCase)
    (valid : CompromiseSelectionRequirements c) :
    CollegialVoting.ElectedByCanon119n1 c.selection.election
      c.presentation.candidate := by
  have elected := ordinary_group_designation_has_same_candidate_as_election
    c.procedure valid.2.1
  rw [c.procedureSelection, c.procedureResponse] at elected
  rw [c.candidate]
  exact elected

end CanonLaw.Stage4.GroupPresentationCompromise
