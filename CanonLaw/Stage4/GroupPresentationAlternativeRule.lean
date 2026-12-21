import CanonLaw.Stage4.GroupPresentationElection

/-! C.158 §2 with the express contrary-law possibilities of cc.164 and 176.
The applicable rule and its source identities are supplied; this module does
not certify that the rule is an operative statute or interpret its text. -/
namespace CanonLaw.Stage4.GroupPresentationAlternativeRule

open CanonLaw.Ontology
open CanonLaw.Stage4.GroupPresentationElection

structure RecordedChoice where
  act : ActId
  voter : PhysicalPersonId
  candidate : PhysicalPersonId

structure AlternativeElectionRule where
  version : VersionId
  witness : WitnessId
  /-- The identified contrary rule computes a selection from actual choices.
  Its legal authority and substantive terms remain explicit external premises. -/
  select : List (PhysicalPersonId × PhysicalPersonId) →
    Option PhysicalPersonId

structure AlternativeGroupCase extends GroupElectionContext where
  baseline : OrdinaryGroupCase
  baselinePresentation : baseline.presentation = presentation
  baselineConvocation : baseline.convocation = convocation
  baselineResponse : baseline.response = response
  baselineBody : baseline.body = body
  rule : AlternativeElectionRule
  versionGoverns : VersionId → InstitutionId → OfficeId → EventId → Instant → Prop
  actualVersion : versionGoverns rule.version convocation.election.college
    presentation.office convocation.election.event.id convocation.election.event.occurredAt
  ruleWitnessMatches : rule.witness.version = rule.version
  expresslyAuthorizesSelection : VersionId → InstitutionId → OfficeId → EventId → Prop
  actualAlternative : expresslyAuthorizesSelection rule.version convocation.election.college
    presentation.office convocation.election.event.id
  timingRuleSurveyComplete : Prop
  actualAlternateTimingRule : VersionId → InstitutionId → OfficeId → EventId → Instant → Prop
  recordedChoices : List RecordedChoice
  choicesMatchBallots : recordedChoices =
    (baseline.proclamation.election.first.votes.map
      (fun pair => ⟨baseline.ballotAct 1 pair.1, pair.1, pair.2⟩)) ++
    (baseline.proclamation.election.second.votes.map
      (fun pair => ⟨baseline.ballotAct 2 pair.1, pair.1, pair.2⟩)) ++
    (baseline.proclamation.election.third.votes.map
      (fun pair => ⟨baseline.ballotAct 3 pair.1, pair.1, pair.2⟩))
  choicesDistinct : (recordedChoices.map RecordedChoice.act).Nodup
  choiceActors : ∀ choice ∈ recordedChoices,
    choice.act ∈ convocation.election.ballotActsBy choice.voter
  choicesComplete : ∀ voter act,
    act ∈ convocation.election.ballotActsBy voter →
      ∃ choice, choice ∈ recordedChoices ∧
        choice.act = act ∧ choice.voter = voter
  choiceOfActFunctional : ∀ first second,
    first ∈ recordedChoices → second ∈ recordedChoices →
      first.act = second.act → first = second

def SelectionByAlternativeRule (c : AlternativeGroupCase) : Prop :=
  c.rule.select (c.recordedChoices.map
    (fun choice => (choice.voter, choice.candidate))) =
      some c.presentation.candidate

def AlternativeElectionTiming (c : AlternativeGroupCase) : Prop :=
  (c.timingRuleSurveyComplete ∧
    (¬ ∃ law endpoint, c.actualAlternateTimingRule law c.convocation.election.college
      c.presentation.office c.convocation.election.event.id endpoint) ∧
    c.electionClock.withinDays c.selectionResultTime 90) ∨
  ∃ law endpoint, c.actualAlternateTimingRule law c.convocation.election.college
    c.presentation.office c.convocation.election.event.id endpoint ∧
    c.selectionResultTime.tick ≤ endpoint.tick

def AlternativeSelectionRequirements (c : AlternativeGroupCase) : Prop :=
  TimingAndConvocationBy c.baseline
    (c.expresslyAuthorizesSelection c.rule.version c.convocation.election.college
      c.presentation.office c.convocation.election.event.id)
    (AlternativeElectionTiming c) ∧
  OrdinaryBallotIntegrity c.baseline ∧
  OrdinaryTallyAndRecord c.baseline ∧
  SelectionByAlternativeRule c ∧
  c.baseline.proclamation.announces
    c.baseline.proclamation.proclamation.id c.presentation.candidate
    c.baseline.proclamation.election.meeting.college

theorem notified_candidate_is_computed_by_identified_rule
    (c : AlternativeGroupCase)
    (requirements : AlternativeSelectionRequirements c) :
    SelectionByAlternativeRule c :=
  requirements.2.2.2.1

theorem different_selected_candidate_cannot_be_presented
    (c : AlternativeGroupCase) (other : PhysicalPersonId)
    (selected : c.rule.select (c.recordedChoices.map
      (fun choice => (choice.voter, choice.candidate))) = some other)
    (different : other ≠ c.presentation.candidate)
    (requirements : AlternativeSelectionRequirements c) : False := by
  have actual := notified_candidate_is_computed_by_identified_rule c requirements
  rw [SelectionByAlternativeRule, selected] at actual
  have equal : other = c.presentation.candidate := by
    cases actual
    rfl
  exact different equal

end CanonLaw.Stage4.GroupPresentationAlternativeRule
