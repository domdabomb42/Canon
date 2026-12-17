import CanonLaw.Stage4.PresentationAndElectionTime
import CanonLaw.Stage4.ElectionConvocation
import CanonLaw.Stage4.ElectionProclamation
import CanonLaw.Stage4.ElectionResponse
import CanonLaw.Stage4.ElectionRecord

/-! C.158 §2, local witness in
`data/processed/reconciled-candidate-inventory.json`. This is the ordinary
ballot route for a college with a right of presentation. Election procedure
and the later presentation are distinct acts. The other lawful election
routes and the whole c.165–179 procedure still require integration. -/
namespace CanonLaw.Stage4.GroupPresentationElection

open CanonLaw.Ontology

inductive PresentingBody where
  | college : JuridicPersonId → PresentingBody
  | group : InstitutionId → PresentingBody

def PresentingBody.institution : PresentingBody → InstitutionId
  | .college id => ⟨id.key⟩
  | .group id => id

structure GroupElectionContext where
  presentation : PresentationAndElectionTime.PresentationCase
  convocation : ElectionConvocation.ConvocationCase
  response : ElectionResponse.ElectionResponseCase
  body : PresentingBody
  bodyCollege : body.institution = convocation.election.college
  representative : SubjectId
  representativeActsFor : SubjectId → PresentingBody → Prop
  authorizedRepresentative : representativeActsFor representative body
  presentationActor : presentation.presenter = representative
  bodyHasPresentationRight : PresentingBody → OfficeId → Prop
  agentExercisesBodyRight : bodyHasPresentationRight body presentation.office →
    presentation.rightOfPresentation representative presentation.office
  deadline : PresentationAndElectionTime.ElectionDeadlineCase
  sameElection : response.election = convocation.election
  deadlineCollege : deadline.college = convocation.election.college
  deadlineOffice : deadline.office = presentation.office
  deadlineElectionTime : deadline.electionAt =
    some convocation.election.event.occurredAt
  deadlineNotice : deadline.vacancyNotice = presentation.vacancyNotice
  deadlineNoticeTime : deadline.vacantNoticeAt = presentation.noticedAt
  deadlineFacts : deadline.facts = convocation.election.facts.facts
  samePresentationFacts : presentation.facts =
    convocation.election.facts.facts
  sameOffice : presentation.office = response.office
  sameCandidate : presentation.candidate = response.elected
  electionBeforePresentation :
    convocation.election.event.occurredAt.tick ≤ presentation.presentedAt.tick

/-- C.119's collective identity is institutional, so the same voting
arithmetic applies to a college or a group without imputing juridic status. -/
structure OrdinaryGroupCase extends GroupElectionContext where
  proclamation : ElectionProclamation.ProclamationCase
  bodyVotingIdentity : body.institution =
    proclamation.election.meeting.college
  sameFacts : proclamation.facts = convocation.election.facts
  sameEvent : proclamation.election.eventId =
    convocation.election.event.id
  /-- For each listed ballot pair there is an identified ballot act by that
  voter in the indicated round and for the indicated candidate. -/
  ballotAct : Nat → PhysicalPersonId → ActId
  ballotChooses : ActId → PhysicalPersonId → Prop
  firstBallotsLinked : ∀ pair ∈ proclamation.election.first.votes,
    ballotAct 1 pair.1 ∈ convocation.election.ballotActsBy pair.1 ∧
    convocation.election.ballotRound (ballotAct 1 pair.1) = 1 ∧
    ballotChooses (ballotAct 1 pair.1) pair.2
  secondBallotsLinked : ∀ pair ∈ proclamation.election.second.votes,
    ballotAct 2 pair.1 ∈ convocation.election.ballotActsBy pair.1 ∧
    convocation.election.ballotRound (ballotAct 2 pair.1) = 2 ∧
    ballotChooses (ballotAct 2 pair.1) pair.2
  thirdBallotsLinked : ∀ pair ∈ proclamation.election.third.votes,
    ballotAct 3 pair.1 ∈ convocation.election.ballotActsBy pair.1 ∧
    convocation.election.ballotRound (ballotAct 3 pair.1) = 3 ∧
    ballotChooses (ballotAct 3 pair.1) pair.2
  ballotChoiceFunctional : ∀ act a b,
    ballotChooses act a → ballotChooses act b → a = b
  noUnrecordedBallots : ∀ voter act,
    act ∈ convocation.election.ballotActsBy voter →
      (∃ candidate, (voter, candidate) ∈ proclamation.election.first.votes ∧
        act = ballotAct 1 voter) ∨
      (∃ candidate, (voter, candidate) ∈ proclamation.election.second.votes ∧
        act = ballotAct 2 voter) ∨
      (∃ candidate, (voter, candidate) ∈ proclamation.election.third.votes ∧
        act = ballotAct 3 voter)
  firstTally : ElectionRecord.TallyProcedureCase
  firstTallyElection : firstTally.tally.election = convocation.election
  firstTallyBallots : firstTally.tally.ballots =
    proclamation.election.first.votes.map (fun pair => ballotAct 1 pair.1)
  secondTally : ElectionRecord.TallyProcedureCase
  secondTallyElection : secondTally.tally.election = convocation.election
  secondTallyBallots : secondTally.tally.ballots =
    proclamation.election.second.votes.map (fun pair => ballotAct 2 pair.1)
  thirdTally : ElectionRecord.TallyProcedureCase
  thirdTallyElection : thirdTally.tally.election = convocation.election
  thirdTallyBallots : thirdTally.tally.ballots =
    proclamation.election.third.votes.map (fun pair => ballotAct 3 pair.1)
  archive : ElectionRecord.ElectionRecordCase
  archiveElection : archive.tellers.election = convocation.election
  eligibility : ElectionBasics.VoterEligibilityFacts
  eligibilityElection : eligibility.election = convocation.election
  voteCase : ActId → ElectionBasics.VoteCase
  voteCaseElection : ∀ act, (voteCase act).election = convocation.election
  voteCaseBallot : ∀ act, (voteCase act).ballot = act
  voteCaseVoter : ∀ voter act,
    act ∈ convocation.election.ballotActsBy voter →
      (voteCase act).voter = voter
  /-- The excluded-vote review removes every ineligible voter who cast a
  ballot, retaining the same meeting and candidate identities. -/
  excludedVoters : List PhysicalPersonId
  excludedDistinct : excludedVoters.Nodup
  excludedExactly : ∀ p, p ∈ excludedVoters ↔
    ElectionBasics.ExcludedByCanon171 eligibility p ∧
      convocation.election.ballotActsBy p ≠ []
  withoutExcluded : CollegialVoting.ElectionCase
  sameMeetingAfterRemoval : withoutExcluded.meeting = proclamation.election.meeting
  sameCandidatesAfterRemoval : withoutExcluded.candidates =
    proclamation.election.candidates
  sameEventAfterRemoval : withoutExcluded.eventId =
    proclamation.election.eventId
  firstAfterRemoval : withoutExcluded.first.votes =
    proclamation.election.first.votes.filter
      (fun pair => pair.1 ∉ excludedVoters)
  secondAfterRemoval : withoutExcluded.second.votes =
    proclamation.election.second.votes.filter
      (fun pair => pair.1 ∉ excludedVoters)
  thirdAfterRemoval : withoutExcluded.third.votes =
    proclamation.election.third.votes.filter
      (fun pair => pair.1 ∉ excludedVoters)
  evidentInsufficiencyFinding : Prop
  findingSound : evidentInsufficiencyFinding →
    ¬ CollegialVoting.ElectedByCanon119n1 withoutExcluded
      presentation.candidate

theorem ordinary_college_identity_agrees (c : OrdinaryGroupCase) :
    c.convocation.election.college =
      c.proclamation.election.meeting.college :=
  c.bodyCollege.symm.trans c.bodyVotingIdentity

def OrdinaryTimingAndConvocation (c : OrdinaryGroupCase) : Prop :=
  c.bodyHasPresentationRight c.body c.presentation.office ∧
  PresentationAndElectionTime.DefaultElectionRulesByCanon164 c.deadline ∧
  c.convocation.election.event.occurredAt.tick ≤
    (c.deadline.deadlines.threeUsefulMonthsAfter c.deadline.college
      c.deadline.vacantNoticeAt).tick ∧
  ElectionConvocation.ConvocationDutyByCanon166p1 c.convocation ∧
  (∀ p, ¬ ElectionConvocation.MustRescindByCanon166p2 c.convocation p) ∧
  ¬ ElectionBasics.InvalidByCanon166p3 c.convocation.election ∧
  ElectionConvocation.MeetsWrittenVoteDutyByCanon167p2 c.convocation ∧
  (∀ p, ElectionConvocation.VoteModePermittedByCanon167p1 c.convocation p) ∧
  (∀ p, c.convocation.election.ballotActsBy p ≠ [] →
    ElectionConvocation.VoteRightByCanon167p1 c.convocation p ∨
    (c.convocation.statutoryLetterOrProxyVote ∧
      (c.convocation.ballotByLetter p ∨ c.convocation.ballotByProxy p)))

def OrdinaryBallotIntegrity (c : OrdinaryGroupCase) : Prop :=
  ElectionBasics.Canon168OneVote c.convocation.election ∧
  ElectionBasics.Canon169MemberAdmission c.convocation.election ∧
  ¬ ElectionBasics.InvalidByCanon170 c.convocation.election ∧
  (c.excludedVoters = [] ∨ ¬ c.evidentInsufficiencyFinding) ∧
  (∀ p act, act ∈ c.convocation.election.ballotActsBy p →
    ElectionBasics.Canon172ValidForm (c.voteCase act))

def OrdinaryTallyAndRecord (c : OrdinaryGroupCase) : Prop :=
  ElectionRecord.TellerDutyByCanon173p2 c.firstTally ∧
  ElectionRecord.TellerDutyByCanon173p2 c.secondTally ∧
  ElectionRecord.TellerDutyByCanon173p2 c.thirdTally ∧
  ¬ ElectionBasics.IneffectiveByCanon173p3 c.firstTally.tally ∧
  ¬ ElectionBasics.IneffectiveByCanon173p3 c.secondTally.tally ∧
  ¬ ElectionBasics.IneffectiveByCanon173p3 c.thirdTally.tally ∧
  ElectionRecord.ElectionArchiveDutyByCanon173p4 c.archive

def OrdinaryElectionOutcome (c : OrdinaryGroupCase) : Prop :=
  ElectionProclamation.ElectedByCanon176 c.proclamation
    c.presentation.candidate ∧
  ElectionProclamation.ProclamationDutySatisfiedByCanon176 c.proclamation
    c.presentation.candidate ∧
  ElectionResponse.TimelyAcceptanceByCanon177p1 c.response

/-- An ordinary route records concrete prerequisites. This predicate does
not purport to decide exceptional election procedures or later confirmation. -/
def OrdinaryDesignationRequirements (c : OrdinaryGroupCase) : Prop :=
  OrdinaryTimingAndConvocation c ∧
  OrdinaryBallotIntegrity c ∧
  OrdinaryTallyAndRecord c ∧
  OrdinaryElectionOutcome c

theorem first_ballot_majority_with_observed_procedure_designates
    (c : OrdinaryGroupCase)
    (timing : OrdinaryTimingAndConvocation c)
    (ballots : OrdinaryBallotIntegrity c)
    (record : OrdinaryTallyAndRecord c)
    (default : CollegialVoting.DefaultCanon119RuleApplies
      c.proclamation.election.meeting)
    (quorum : CollegialVoting.QuorumByCanon119
      c.proclamation.election.meeting)
    (listed : c.presentation.candidate ∈ c.proclamation.election.candidates)
    (majority : CollegialVoting.HasAbsoluteMajority
      (c.proclamation.election.first.votesFor c.presentation.candidate)
      c.proclamation.election.meeting.present.length)
    (announced : c.proclamation.announces c.proclamation.proclamation.id
      c.presentation.candidate c.proclamation.election.meeting.college)
    (accepted : ElectionResponse.TimelyAcceptanceByCanon177p1 c.response) :
    OrdinaryDesignationRequirements c := by
  have elected := ElectionProclamation.first_ballot_winner_is_canon176_winner
    c.proclamation c.presentation.candidate default quorum listed majority
  exact ⟨timing, ballots, record, elected, ⟨elected, announced⟩, accepted⟩

theorem ordinary_group_election_and_timely_agent_act_fit_canon158p1
    (c : OrdinaryGroupCase)
    (requirements : OrdinaryDesignationRequirements c)
    (toInstaller : c.presentation.presentedTo c.presentation.presentation
      c.presentation.installer)
    (afterNotice : c.presentation.noticedAt.tick ≤
      c.presentation.presentedAt.tick)
    (noAlternate : c.presentation.alternateDeadline = none)
    (withinPresentationDeadline : c.presentation.presentedAt.tick ≤
      (c.presentation.deadlines.threeMonthsAfter
        c.presentation.noticedAt).tick) :
    PresentationAndElectionTime.TimelyByCanon158p1 c.presentation := by
  have bodyRight := requirements.1.1
  have agentRight := c.agentExercisesBodyRight bodyRight
  rw [← c.presentationActor] at agentRight
  exact ⟨agentRight, toInstaller, afterNotice,
    Or.inl ⟨noAlternate, withinPresentationDeadline⟩⟩

theorem ordinary_group_designation_has_same_candidate_as_election
    (c : OrdinaryGroupCase)
    (requirements : OrdinaryDesignationRequirements c) :
    CollegialVoting.ElectedByCanon119n1 c.proclamation.election
      c.response.elected := by
  rw [← c.sameCandidate]
  exact requirements.2.2.2.1

theorem presented_candidate_is_on_election_ballot
    (c : OrdinaryGroupCase)
    (requirements : OrdinaryDesignationRequirements c) :
    c.presentation.candidate ∈ c.proclamation.election.candidates := by
  exact CollegialVoting.elected_person_is_listed_candidate
    c.proclamation.election c.presentation.candidate
    requirements.2.2.2.1

theorem ordinary_group_presentation_without_election_result_fails
    (c : OrdinaryGroupCase)
    (noElection : ¬ CollegialVoting.ElectedByCanon119n1
      c.proclamation.election c.presentation.candidate) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  exact noElection requirements.2.2.2.1

theorem ordinary_group_presentation_rejects_two_votes_in_one_round
    (c : OrdinaryGroupCase) (p : PhysicalPersonId)
    (first second : ActId)
    (two : c.convocation.election.ballotActsBy p = [first, second])
    (sameRound : c.convocation.election.ballotRound first =
      c.convocation.election.ballotRound second) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  exact ElectionBasics.two_ballots_violate_canon168
    c.convocation.election p first second two sameRound
    requirements.2.1.1

theorem ordinary_group_presentation_rejects_excluded_voter
    (c : OrdinaryGroupCase) (p : PhysicalPersonId)
    (cast : c.convocation.election.ballotActsBy p ≠ [])
    (excluded : ElectionBasics.ExcludedByCanon171 c.eligibility p)
    (finding : c.evidentInsufficiencyFinding) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  have listed : p ∈ c.excludedVoters :=
    (c.excludedExactly p).2 ⟨excluded, cast⟩
  rcases requirements.2.1.2.2.2.1 with none | noFinding
  · rw [none] at listed
    cases listed
  · exact noFinding finding

theorem no_accepted_insufficiency_finding_keeps_canon171_route_open
    (c : OrdinaryGroupCase)
    (noFinding : ¬ c.evidentInsufficiencyFinding) :
    c.excludedVoters = [] ∨ ¬ c.evidentInsufficiencyFinding :=
  Or.inr noFinding

theorem successful_election_after_exclusion_refutes_insufficiency_finding
    (c : OrdinaryGroupCase)
    (sufficient : CollegialVoting.ElectedByCanon119n1 c.withoutExcluded
      c.presentation.candidate) :
    ¬ c.evidentInsufficiencyFinding := by
  intro finding
  exact c.findingSound finding sufficient

theorem ordinary_group_presentation_rejects_invalid_vote
    (c : OrdinaryGroupCase) (p : PhysicalPersonId) (act : ActId)
    (cast : act ∈ c.convocation.election.ballotActsBy p)
    (invalid : ElectionBasics.InvalidByCanon172 (c.voteCase act)) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  have valid := requirements.2.1.2.2.2.2 p act cast
  exact ElectionBasics.canon172_form_excludes_its_invalidity_routes
    (c.voteCase act) valid invalid

theorem election_after_useful_deadline_blocks_ordinary_designation
    (c : OrdinaryGroupCase)
    (late : (c.deadline.deadlines.threeUsefulMonthsAfter c.deadline.college
      c.deadline.vacantNoticeAt).tick <
        c.convocation.election.event.occurredAt.tick) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  exact (Nat.not_le_of_gt late) requirements.1.2.2.1

theorem one_act_cannot_be_counted_in_two_rounds
    (c : OrdinaryGroupCase)
    (first second : PhysicalPersonId × PhysicalPersonId)
    (inFirst : first ∈ c.proclamation.election.first.votes)
    (inSecond : second ∈ c.proclamation.election.second.votes)
    (sameAct : c.ballotAct 1 first.1 = c.ballotAct 2 second.1) : False := by
  have firstRound := (c.firstBallotsLinked first inFirst).2.1
  have secondRound := (c.secondBallotsLinked second inSecond).2.1
  rw [sameAct, secondRound] at firstRound
  cases firstRound

end CanonLaw.Stage4.GroupPresentationElection
