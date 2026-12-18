import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.ElectionProclamation
import CanonLaw.Stage4.OriginAndSpousalHomeReadings
import CanonLaw.Stage4.GroupPresentationElection

/-! Research probes over substantive Stage 4 models. A constructive Lean
countermodel identifies behavior of the *formal model*, not a legal holding. -/
namespace Book1Research

open CanonLaw.Ontology
open CanonLaw.Stage4.CollegialVoting

private def older : PhysicalPersonId := ⟨"older"⟩
private def younger : PhysicalPersonId := ⟨"younger"⟩
private def thirdVoter : PhysicalPersonId := ⟨"third"⟩
private def college : InstitutionId := ⟨"sample-college"⟩
private def electionId : EventId := ⟨"sample-election"⟩
private def announcementId : ActId := ⟨"sample-announcement"⟩

private def meeting : CollegialMeeting where
  college := college
  membersToConvoke := [older, younger, thirdVoter]
  distinctConvoked := by decide
  present := [older, younger, thirdVoter]
  distinctPresent := by decide
  presentWereConvoked := by intro p h; exact h
  chair := older
  chairPresent := by decide
  contraryLawOrStatutes := none
  explicitlyChangesVotingRule := fun _ _ => False
  contrarySurveyComplete := True

private def emptyBallot : ElectionBallot meeting [older, younger] where
  votes := []
  votersDistinct := by decide
  votersPresent := by intro pair h; cases h
  candidatesListed := by intro pair h; cases h

private def noVoteElection : ElectionCase where
  meeting := meeting
  eventId := electionId
  candidates := [older, younger]
  distinctCandidates := by decide
  first := emptyBallot
  second := emptyBallot
  third := emptyBallot
  birthInstant := fun p => if p = older then ⟨0⟩ else ⟨1⟩
  bornAt := fun p t => t = (if p = older then ⟨0⟩ else ⟨1⟩)
  verifiedBirth := by intro p _; rfl
  birthFunctional := by intro p t h; exact h

private theorem defaultApplies : DefaultCanon119RuleApplies meeting := by
  refine ⟨trivial, ?_⟩
  intro h
  obtain ⟨_, impossible, _⟩ := h
  cases impossible

private theorem hasQuorum : QuorumByCanon119 meeting := by
  change 2 * 3 > 3
  decide

private theorem emptyFirst : Indecisive noVoteElection noVoteElection.first := by
  intro candidate _
  change ¬ (2 * 0 > 3)
  decide

private theorem emptySecond : Indecisive noVoteElection noVoteElection.second := by
  intro candidate _
  change ¬ (2 * 0 > 3)
  decide

private theorem finalists : TopTwoAfterTwoBallots noVoteElection older younger := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro other listed notOlder notYounger
    have alternatives : other = older ∨ other = younger := by
      simpa [noVoteElection] using listed
    rcases alternatives with h | h
    · exact False.elim (notOlder h)
    · exact False.elim (notYounger h)
  · intro pair listed
    cases listed

theorem zero_ballots_select_older_in_current_canon119_model :
    ElectedByCanon119n1 noVoteElection older := by
  apply ElectedByCanon119n1.thirdTieOlder older younger
  · exact defaultApplies
  · exact hasQuorum
  · exact emptyFirst
  · exact emptySecond
  · exact finalists
  · decide
  · decide

private def factualModel : FactualModel where
  memberOf := fun _ _ _ => False
  hasStatus := fun _ _ _ => False
  officeHeld := fun _ _ _ => False
  ordainedAt := fun _ _ => False
  delegatedBy := fun _ _ _ _ => False
  residesIn := fun _ _ _ => False
  relatedByBlood := fun _ _ _ => False
  marriedAt := fun _ _ _ => False
  participant := fun a s role =>
    a = announcementId ∧ s = .physical older ∧ role = .actor
  eventOccurred := fun e t => e = electionId ∧ t = ⟨0⟩

private def coherentFacts : CoherentFacts where
  facts := factualModel
  ageAt := fun _ _ => none
  eventAt := fun e => if e = electionId then some ⟨0⟩ else none
  actEvent := fun act => if act = announcementId then some electionId else none
  relatedEvent := fun _ _ => False
  occurrence_iff := by
    intro e t
    change (e = electionId ∧ t = ⟨0⟩) ↔
      (if e = electionId then some ⟨0⟩ else none) = some t
    by_cases h : e = electionId
    · simp [h, eq_comm]
    · simp [h]

private theorem election_event_is_recorded :
    coherentFacts.facts.eventOccurred electionId ⟨0⟩ :=
  ⟨rfl, rfl⟩

private def proclamation : CanonLaw.Stage4.ElectionProclamation.ProclamationCase where
  election := noVoteElection
  facts := coherentFacts
  proclamation := ⟨announcementId, electionId⟩
  occurred := by simp [actCoherent, coherentFacts]
  chairActs := by exact ⟨rfl, rfl, rfl⟩
  announces := fun act p body =>
    act = announcementId ∧ p = older ∧ body = college

theorem zero_ballots_also_pass_canon176_wrapper :
    CanonLaw.Stage4.ElectionProclamation.ProclamationDutySatisfiedByCanon176
      proclamation older := by
  exact ⟨zero_ballots_select_older_in_current_canon119_model,
    ⟨rfl, rfl, rfl⟩⟩

theorem no_quorum_and_canon176_election_cannot_coexist
    (c : CanonLaw.Stage4.ElectionProclamation.ProclamationCase)
    (p : PhysicalPersonId) :
    ¬ (¬ QuorumByCanon119 c.election.meeting ∧
      CanonLaw.Stage4.ElectionProclamation.ElectedByCanon176 c p) := by
  intro both
  exact CanonLaw.Stage4.ElectionProclamation.no_quorum_blocks_canon176_default_result
    c p both.1 both.2

private def oneBallot : ElectionBallot meeting [older, younger] where
  votes := [(older, younger)]
  votersDistinct := by decide
  votersPresent := by
    intro pair h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    decide
  candidatesListed := by
    intro pair h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    decide

private def twoBallots : ElectionBallot meeting [older, younger] where
  votes := [(older, younger), (younger, younger)]
  votersDistinct := by decide
  votersPresent := by
    intro pair h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h <;> decide
  candidatesListed := by
    intro pair h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h <;> decide

private def oneVoteElection : ElectionCase :=
  { noVoteElection with first := oneBallot }

private def twoVoteElection : ElectionCase :=
  { noVoteElection with first := twoBallots }

private theorem oneVoteIndecisive :
    Indecisive oneVoteElection oneVoteElection.first := by
  intro candidate listed
  have alternatives : candidate = older ∨ candidate = younger := by
    simpa [oneVoteElection, noVoteElection] using listed
  rcases alternatives with h | h
  · subst candidate
    change ¬ (2 * 0 > 3)
    decide
  · subst candidate
    change ¬ (2 * 1 > 3)
    decide

private theorem oneVoteTopTwo :
    TopTwoAfterTwoBallots oneVoteElection older younger := by
  change TopTwoAfterTwoBallots noVoteElection older younger
  exact finalists

theorem one_vote_for_younger_still_leaves_older_third_tie_result :
    ElectedByCanon119n1 oneVoteElection older := by
  apply ElectedByCanon119n1.thirdTieOlder older younger
  · exact defaultApplies
  · exact hasQuorum
  · exact oneVoteIndecisive
  · change Indecisive noVoteElection noVoteElection.second
    exact emptySecond
  · exact oneVoteTopTwo
  · decide
  · decide

theorem adding_one_ballot_makes_younger_first_round_winner :
    ElectedByCanon119n1 twoVoteElection younger := by
  apply ElectedByCanon119n1.firstMajority younger
  · exact defaultApplies
  · exact hasQuorum
  · decide
  · change 2 * 2 > 3
    decide

theorem older_is_not_elected_after_the_added_ballot :
    ¬ ElectedByCanon119n1 twoVoteElection older := by
  intro elected
  have youngerMajority : HasAbsoluteMajority
      (twoVoteElection.first.votesFor younger)
      twoVoteElection.meeting.present.length := by
    change 2 * 2 > 3
    decide
  cases elected with
  | firstMajority _ _ _ majority =>
      have noOlder : ¬ HasAbsoluteMajority
          (twoVoteElection.first.votesFor older)
          twoVoteElection.meeting.present.length := by
        change ¬ (2 * 0 > 3)
        decide
      exact noOlder majority
  | secondMajority _ _ indecisive _ _ =>
      exact (indecisive younger (by decide)) youngerMajority
  | thirdHigher _ _ _ indecisive _ _ _ =>
      exact (indecisive younger (by decide)) youngerMajority
  | thirdTieOlder _ _ _ indecisive _ _ _ _ =>
      exact (indecisive younger (by decide)) youngerMajority

private def oneVoteProclamation :
    CanonLaw.Stage4.ElectionProclamation.ProclamationCase :=
  { proclamation with election := oneVoteElection }

private def twoVoteProclamation :
    CanonLaw.Stage4.ElectionProclamation.ProclamationCase :=
  { proclamation with election := twoVoteElection }

theorem one_added_ballot_changes_demonstrated_canon176_winner :
    CanonLaw.Stage4.ElectionProclamation.ElectedByCanon176
      oneVoteProclamation older ∧
    CanonLaw.Stage4.ElectionProclamation.ElectedByCanon176
      twoVoteProclamation younger ∧
    ¬ CanonLaw.Stage4.ElectionProclamation.ElectedByCanon176
      twoVoteProclamation older :=
  ⟨one_vote_for_younger_still_leaves_older_third_tie_result,
    adding_one_ballot_makes_younger_first_round_winner,
    older_is_not_elected_after_the_added_ballot⟩

private def spouseOne : PhysicalPersonId := ⟨"spouse-one"⟩
private def spouseTwo : PhysicalPersonId := ⟨"spouse-two"⟩
private def place : TerritoryId := ⟨"shared-place"⟩

private def homeFacts : CanonLaw.Stage4.PersonsAndDomicile.PlaceFacts where
  domicile := fun p _ _ => p = spouseOne
  quasiDomicile := fun p _ _ => p = spouseTwo
  resides := fun _ _ _ => False
  intendsPermanent := fun _ _ _ => False
  intendsThreeMonths := fun _ _ _ => False
  completedFiveYears := fun _ _ _ => False
  completedThreeMonths := fun _ _ _ => False

private def spouses : CanonLaw.Stage4.DomicileDerivation.SpousesHomeCase where
  facts := homeFacts
  spouseOne := spouseOne
  spouseTwo := spouseTwo
  distinct := by decide
  validMarriage := fun a b => a = spouseOne ∧ b = spouseTwo
  married := ⟨rfl, rfl⟩
  instant := ⟨0⟩
  legitimateSeparation := False
  otherJustCause := False

private def readingCase :
    CanonLaw.Stage4.OriginAndSpousalHomeReadings.SpousalHomeReadingCase where
  spouses := spouses
  reading := .sameKind

theorem mixed_home_kinds_separate_canon104_readings :
    ¬ CanonLaw.Stage4.OriginAndSpousalHomeReadings.CommonHomeByCanon104
        { readingCase with reading := .sameKind } place ∧
      CanonLaw.Stage4.OriginAndSpousalHomeReadings.CommonHomeByCanon104
        { readingCase with reading := .eitherKind } place := by
  constructor
  · intro same
    rcases same with ⟨_, spouseTwoDomicile⟩ | ⟨spouseOneQuasi, _⟩
    · exact (by decide : ¬ spouseTwo = spouseOne) spouseTwoDomicile
    · exact (by decide : ¬ spouseOne = spouseTwo) spouseOneQuasi
  · exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem duplicate_same_round_blocks_linked_group_route
    (c : CanonLaw.Stage4.GroupPresentationElection.OrdinaryGroupCase)
    (voter : PhysicalPersonId) (a b : ActId)
    (ballots : c.convocation.election.ballotActsBy voter = [a, b])
    (round : c.convocation.election.ballotRound a =
      c.convocation.election.ballotRound b) :
    ¬ CanonLaw.Stage4.GroupPresentationElection.OrdinaryDesignationRequirements c :=
  CanonLaw.Stage4.GroupPresentationElection.ordinary_group_presentation_rejects_two_votes_in_one_round
    c voter a b ballots round

end Book1Research
