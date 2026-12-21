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

def PresentingBody.rightHolder : PresentingBody → PresentationAndElectionTime.PresentationRightHolder
  | .college id => .subject (.juridic id)
  | .group id => .group id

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
  sameRightHolder : presentation.rightHolder = body.rightHolder
  agentExercisesBodyRight : bodyHasPresentationRight body presentation.office →
    presentation.rightOfPresentation presentation.rightHolder presentation.office presentation.presentedAt ∧
    presentation.authorizedPresenter representative presentation.rightHolder presentation.office presentation.presentedAt
  deadline : PresentationAndElectionTime.ElectionDeadlineCase
  sameElection : response.election = convocation.election
  deadlineCollege : deadline.college = convocation.election.college
  deadlineOffice : deadline.office = presentation.office
  selectionResultEvent : EventId
  selectionResultTime : Instant
  resultMatchesConvocation : selectionResultEvent = convocation.resultEvent
  resultTimeMatchesConvocation : selectionResultTime = convocation.resultAt
  resultFromElection : EventId → EventId → Prop
  actualResultFromElection : resultFromElection selectionResultEvent convocation.election.event.id
  deadlineCompletedElection : PresentationAndElectionTime.ActualCompletedElectionByCanon165
    deadline selectionResultEvent selectionResultTime
  selectionAfterOpening : convocation.election.event.occurredAt.tick ≤ selectionResultTime.tick
  responseBody : response.responseBody = body.institution
  responseResult : response.resultEvent = selectionResultEvent
  responseResultTime : response.resultAt = selectionResultTime
  deadlineNotice : deadline.vacancyNotice = presentation.vacancyNotice
  deadlineNoticeTime : deadline.vacantNoticeAt = presentation.noticedAt
  deadlineFacts : deadline.facts = convocation.election.facts.facts
  electionClock : PresentationAndElectionTime.UsefulTimeClock
  clockStartsAtNotice : electionClock.start = deadline.vacantNoticeAt
  clockMatchesDeadline : electionClock = deadline.electionClock
  awareOfDesignationRightAt : PresentingBody → OfficeId → Instant → Prop
  ableToDesignateAt : PresentingBody → OfficeId → Instant → Prop
  designationClockAwareness : ∀ t, electionClock.awareAt t ↔
    awareOfDesignationRightAt body presentation.office t
  designationClockAbility : ∀ t, electionClock.ableAt t ↔
    ableToDesignateAt body presentation.office t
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
  sameProclamationResult : proclamation.resultEvent = selectionResultEvent
  sameProclamationResultTime : proclamation.resultAt = selectionResultTime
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
  firstTellersSame : firstTally.tellers = convocation.tellerAppointments
  firstTallyRound : convocation.election.roundOfScrutiny firstTally.tally.scrutiny = 1
  firstChoicesMatch : ∀ pair ∈ proclamation.election.first.votes,
    firstTally.examinedChoice (ballotAct 1 pair.1) = some pair.2
  firstTallyBallots : ElectionRecord.CreditedBallotPapers firstTally =
    proclamation.election.first.votes.map (fun pair => ballotAct 1 pair.1)
  secondTally : Option ElectionRecord.TallyProcedureCase
  secondTallyLinked : ∀ tally, secondTally = some tally →
    tally.tally.election = convocation.election ∧
    ElectionRecord.CreditedBallotPapers tally = proclamation.election.second.votes.map (fun pair => ballotAct 2 pair.1) ∧
    proclamation.election.scrutinyHeld proclamation.election.eventId 2 proclamation.election.second.votes
  secondTallyRound : ∀ tally, secondTally = some tally → convocation.election.roundOfScrutiny tally.tally.scrutiny = 2
  secondChoicesMatch : ∀ tally, secondTally = some tally → ∀ pair ∈ proclamation.election.second.votes,
    tally.examinedChoice (ballotAct 2 pair.1) = some pair.2
  secondTellersSame : ∀ tally, secondTally = some tally → tally.tellers = convocation.tellerAppointments
  secondTallyRequired : proclamation.election.scrutinyHeld proclamation.election.eventId 2
    proclamation.election.second.votes → ∃ tally, secondTally = some tally
  thirdTally : Option ElectionRecord.TallyProcedureCase
  thirdTallyLinked : ∀ tally, thirdTally = some tally →
    tally.tally.election = convocation.election ∧
    ElectionRecord.CreditedBallotPapers tally = proclamation.election.third.votes.map (fun pair => ballotAct 3 pair.1) ∧
    proclamation.election.scrutinyHeld proclamation.election.eventId 3 proclamation.election.third.votes
  thirdTallyRound : ∀ tally, thirdTally = some tally → convocation.election.roundOfScrutiny tally.tally.scrutiny = 3
  thirdChoicesMatch : ∀ tally, thirdTally = some tally → ∀ pair ∈ proclamation.election.third.votes,
    tally.examinedChoice (ballotAct 3 pair.1) = some pair.2
  thirdTellersSame : ∀ tally, thirdTally = some tally → tally.tellers = convocation.tellerAppointments
  thirdTallyRequired : proclamation.election.scrutinyHeld proclamation.election.eventId 3
    proclamation.election.third.votes → ∃ tally, thirdTally = some tally
  archive : ElectionRecord.ElectionRecordCase
  archiveElection : archive.tellers.election = convocation.election
  archiveTellersSame : archive.tellers = convocation.tellerAppointments
  eligibility : ElectionBasics.VoterEligibilityFacts
  eligibilityElection : eligibility.election = convocation.election
  voteCase : ActId → ElectionBasics.VoteCase
  voteCaseElection : ∀ act, (voteCase act).election = convocation.election
  voteCaseBallot : ∀ act, (voteCase act).ballot = act
  voteCaseVoter : ∀ voter act,
    act ∈ convocation.election.ballotActsBy voter →
      (voteCase act).voter = voter
  /-- Review only actual null ballots in the determining scrutiny. A voter
  may be eligible at one scrutiny but ineligible at another. -/
  exclusionReview : ElectionBasics.ExcludedVoteTally
  sameEligibilityReview : exclusionReview.eligibility = eligibility
  sameReviewWinner : exclusionReview.winner = presentation.candidate
  sameReviewResult : exclusionReview.resultEvent = selectionResultEvent
  sameReviewResultTime : exclusionReview.resultTime = selectionResultTime
  decisiveRound : Nat
  decisiveRoundMatches : convocation.election.roundOfScrutiny exclusionReview.scrutiny = decisiveRound
  decisiveRoundValid : 1 ≤ decisiveRound ∧ decisiveRound ≤ 3
  firstReviewBallots : decisiveRound = 1 → exclusionReview.ballots =
    proclamation.election.first.votes.map (fun pair => ballotAct 1 pair.1)
  secondReviewBallots : decisiveRound = 2 → exclusionReview.ballots =
    proclamation.election.second.votes.map (fun pair => ballotAct 2 pair.1)
  thirdReviewBallots : decisiveRound = 3 → exclusionReview.ballots =
    proclamation.election.third.votes.map (fun pair => ballotAct 3 pair.1)
  reviewChoiceMatchesBallot : ∀ act, act ∈ exclusionReview.ballots →
    ballotChooses act (exclusionReview.creditedTo act)

theorem ordinary_college_identity_agrees (c : OrdinaryGroupCase) :
    c.convocation.election.college =
      c.proclamation.election.meeting.college :=
  c.bodyCollege.symm.trans c.bodyVotingIdentity

def TimingAndConvocationBy (c : OrdinaryGroupCase) (ruleScope withinDeadline : Prop) : Prop :=
  c.bodyHasPresentationRight c.body c.presentation.office ∧
  ruleScope ∧ withinDeadline ∧
  ElectionConvocation.ConvocationDutyFulfilledByCanon166p1 c.convocation ∧
  (∀ p, ¬ ElectionConvocation.MustRescindByCanon166p2 c.convocation p) ∧
  ¬ ElectionBasics.InvalidByCanon166p3 c.convocation.election ∧
  ElectionConvocation.MeetsWrittenVoteDutyByCanon167p2 c.convocation ∧
  (∀ p act, act ∈ c.convocation.election.ballotActsBy p →
    c.convocation.voteModeOf act = .writtenInHouse ∨
    ElectionConvocation.ActualPermittedVoteByCanon167p1 c.convocation p act) ∧
  (∀ p act, act ∈ c.convocation.election.ballotActsBy p → c.convocation.voteModeOf act = .writtenInHouse →
    ElectionConvocation.ActualWrittenVoteByCanon167p2 c.convocation p act)

def OrdinaryTimingAndConvocation (c : OrdinaryGroupCase) : Prop :=
  TimingAndConvocationBy c
    (PresentationAndElectionTime.DefaultElectionRulesByCanon164 c.deadline ∧
      c.deadline.contraryStatuteSurveyComplete ∧ ¬ PresentationAndElectionTime.ContraryStatuteByCanon165 c.deadline)
    (c.electionClock.withinDays c.selectionResultTime 90)

def OrdinaryBallotIntegrity (c : OrdinaryGroupCase) : Prop :=
  ElectionBasics.Canon168OneVote c.convocation.election ∧
  ElectionBasics.Canon169MemberAdmission c.convocation.election ∧
  ¬ ElectionBasics.InvalidByCanon170 c.convocation.election ∧
  ElectionBasics.Canon171NoEvidentException c.exclusionReview ∧
  (∀ p act, act ∈ c.convocation.election.ballotActsBy p →
    ElectionBasics.Canon172ValidForm (c.voteCase act))

def OrdinaryTallyAndRecord (c : OrdinaryGroupCase) : Prop :=
  ElectionRecord.TellerDutyFulfilledByCanon173p2 c.firstTally ∧
  ¬ ElectionBasics.IneffectiveByCanon173p3 c.firstTally.tally ∧
  (∀ tally, c.secondTally = some tally →
    ElectionRecord.TellerDutyFulfilledByCanon173p2 tally ∧ ¬ ElectionBasics.IneffectiveByCanon173p3 tally.tally) ∧
  (∀ tally, c.thirdTally = some tally →
    ElectionRecord.TellerDutyFulfilledByCanon173p2 tally ∧ ¬ ElectionBasics.IneffectiveByCanon173p3 tally.tally) ∧
  ElectionRecord.ElectionArchiveDutyFulfilledByCanon173p4 c.archive

def OrdinaryElectionOutcome (c : OrdinaryGroupCase) : Prop :=
  ElectionProclamation.ElectedByCanon176 c.proclamation
    c.presentation.candidate ∧
  ElectionProclamation.ProclamationDutySatisfiedByCanon176 c.proclamation
    c.presentation.candidate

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
    (outcomeRule : ElectionProclamation.DefaultProclamationRuleByCanon176 c.proclamation)
    (default : CollegialVoting.DefaultCanon119RuleApplies
      c.proclamation.election.meeting)
    (quorum : CollegialVoting.QuorumByCanon119
      c.proclamation.election.meeting)
    (listed : c.presentation.candidate ∈ c.proclamation.election.candidates)
    (majority : CollegialVoting.HasAbsoluteMajority
      (c.proclamation.election.first.votesFor c.presentation.candidate)
      c.proclamation.election.meeting.present.length)
    (announced : ElectionProclamation.ActualProclamationByCanon176 c.proclamation c.presentation.candidate) :
    OrdinaryDesignationRequirements c := by
  have elected := ElectionProclamation.first_ballot_winner_is_canon176_winner
    c.proclamation c.presentation.candidate outcomeRule default quorum listed majority
  exact ⟨timing, ballots, record, elected, ⟨elected, announced⟩⟩

theorem ordinary_group_election_and_timely_agent_act_fit_canon158p1
    (c : OrdinaryGroupCase)
    (requirements : OrdinaryDesignationRequirements c)
    (actual : PresentationAndElectionTime.ActualPresentationByCanon158p1 c.presentation)
    (toInstaller : c.presentation.presentedTo c.presentation.presentation
      c.presentation.installer)
    (competent : c.presentation.competentToInstitute c.presentation.installer
      c.presentation.office c.presentation.presentedAt)
    (afterNotice : c.presentation.noticedAt.tick ≤ c.presentation.presentedAt.tick)
    (review : c.presentation.alternateSurveyComplete)
    (noAlternate : ¬ PresentationAndElectionTime.HasAlternateDeadlineByCanon158p1 c.presentation)
    (withinPresentationDeadline : PresentationAndElectionTime.WithinDefaultUsefulPresentationPeriod c.presentation) :
    PresentationAndElectionTime.TimelyByCanon158p1 c.presentation := by
  obtain ⟨right,agent⟩ := c.agentExercisesBodyRight requirements.1.1
  rw [← c.presentationActor] at agent
  exact ⟨actual,⟨right,agent,competent⟩,toInstaller,afterNotice,
    Or.inl ⟨review,noAlternate,withinPresentationDeadline⟩⟩

theorem ordinary_group_designation_has_same_candidate_as_election
    (c : OrdinaryGroupCase)
    (requirements : OrdinaryDesignationRequirements c) :
    CollegialVoting.ElectedByCanon119n1 c.proclamation.election
      c.response.elected := by
  rw [← c.sameCandidate]
  exact requirements.2.2.2.1.2

theorem presented_candidate_is_on_election_ballot
    (c : OrdinaryGroupCase)
    (requirements : OrdinaryDesignationRequirements c) :
    c.presentation.candidate ∈ c.proclamation.election.candidates := by
  exact CollegialVoting.elected_person_is_listed_candidate
    c.proclamation.election c.presentation.candidate
    requirements.2.2.2.1.2

theorem ordinary_group_presentation_without_election_result_fails
    (c : OrdinaryGroupCase)
    (noElection : ¬ CollegialVoting.ElectedByCanon119n1
      c.proclamation.election c.presentation.candidate) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  exact noElection requirements.2.2.2.1.2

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
    (c : OrdinaryGroupCase) (null : c.exclusionReview.nullBallots ≠ [])
    (finding : c.exclusionReview.evidentInsufficiencyFinding) : ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  have rejected := ElectionBasics.sound_evident_insufficiency_triggers_canon171_exception
    c.exclusionReview null finding
  exact rejected.2.1 requirements.2.1.2.2.2.1

theorem no_accepted_insufficiency_finding_keeps_canon171_route_open
    (c : OrdinaryGroupCase) (review : c.exclusionReview.evidenceReviewComplete)
    (noFinding : ¬ c.exclusionReview.evidentInsufficiencyFinding) :
    ElectionBasics.Canon171NoEvidentException c.exclusionReview := Or.inr (Or.inr ⟨review,noFinding⟩)

theorem successful_election_after_exclusion_refutes_insufficiency_finding
    (c : OrdinaryGroupCase)
    (sufficient : c.exclusionReview.required ≤ ElectionBasics.RemainingWinnerVotesByCanon171 c.exclusionReview) :
    ¬ c.exclusionReview.evidentInsufficiencyFinding :=
  fun finding => (Nat.not_lt_of_ge sufficient) (c.exclusionReview.findingSound finding)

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
    (late : 90 * 24 * c.electionClock.ticksPerHour ≤
      c.electionClock.counted c.selectionResultTime) :
    ¬ OrdinaryDesignationRequirements c := by
  intro requirements
  exact (Nat.not_lt_of_ge late) requirements.1.2.2.1.2.2.2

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
