import CanonLaw.Stage4.ElectionBasics
import CanonLaw.Stage4.PresentationAndElectionTime

/-! Cc.166 §§1–2 and 167 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. This module shares the
identified college, roster, occurrence and ballots with `ElectionBasics`. -/
namespace CanonLaw.Stage4.ElectionConvocation

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

inductive VoteMode where | present | letter | proxy | writtenInHouse
  deriving DecidableEq

structure ConvocationPlan where
  election : EventId
  college : InstitutionId
  presider : PhysicalPersonId
  planningTime : Instant
  presidesOver : PhysicalPersonId → InstitutionId → Instant → Prop
  plannedConvocation : EventId → InstitutionId → Instant → Prop
  memberAt : PhysicalPersonId → InstitutionId → Instant → Prop

def ConvocationDutyByCanon166p1 (c : ConvocationPlan) (p : PhysicalPersonId) : Prop :=
  c.plannedConvocation c.election c.college c.planningTime ∧
  c.presidesOver c.presider c.college c.planningTime ∧ c.memberAt p c.college c.planningTime

structure ConvocationCase where
  election : ElectionCase
  presider : PhysicalPersonId
  place : TerritoryId
  house : TerritoryId
  houseContainsElectionPlace : TerritoryId → TerritoryId → Prop
  houseVerified : houseContainsElectionPlace house place
  planningTime : Instant
  presidesOver : PhysicalPersonId → InstitutionId → Instant → Prop
  plannedConvocation : EventId → InstitutionId → Instant → Prop
  memberAtPlanning : PhysicalPersonId → InstitutionId → Instant → Prop
  planningBeforeElection : planningTime.tick ≤ election.event.occurredAt.tick
  assessmentAt : Instant
  assessmentAfterElection : election.event.occurredAt.tick ≤ assessmentAt.tick
  resultEvent : EventId
  resultAt : Instant
  resultOccurred : election.facts.facts.eventOccurred resultEvent resultAt
  resultOfElection : EventId → EventId → Prop
  resultIdentified : resultOfElection resultEvent election.event.id
  resultAfterOpening : election.event.occurredAt.tick ≤ resultAt.tick
  resultBeforeAssessment : resultAt.tick ≤ assessmentAt.tick
  notifiedBy : EventId → PhysicalPersonId → PhysicalPersonId → Prop
  notifiedPerson : EventId → PhysicalPersonId → Prop
  personallyRequired : PhysicalPersonId → Prop
  callForElection : EventId → EventId → InstitutionId → Prop
  noticePlace : EventId → PhysicalPersonId → TerritoryId → Prop
  domicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  quasiDomicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  residenceAt : PhysicalPersonId → TerritoryId → Instant → Prop
  atElectionPlace : PhysicalPersonId → TerritoryId → Instant → Prop
  presentMatchesElection : ∀ p,
    election.actuallyPresent p ↔
      atElectionPlace p place election.event.occurredAt
  callSurveyComplete : PhysicalPersonId → Prop
  absenceCausedByOversight : PhysicalPersonId → Prop
  proofOfOversightAndAbsence : PhysicalPersonId → EventId → Prop
  noticeOfResult : EventId → PhysicalPersonId → EventId → Prop
  resultNoticeSurveyComplete : PhysicalPersonId → Prop
  isMidnight : Instant → Prop
  firstCountedMidnight : Instant → Instant
  midnightVerified : ∀ t, isMidnight (firstCountedMidnight t)
  midnightForward : ∀ t, t.tick ≤ (firstCountedMidnight t).tick
  earliestMidnight : ∀ t u, t.tick ≤ u.tick → u.tick < (firstCountedMidnight t).tick → ¬ isMidnight u
  ticksPerHour : Nat
  positiveTicksPerHour : 0 < ticksPerHour
  timeCalibrationVerified : Prop
  recourseBy : ActId → PhysicalPersonId → EventId → Prop
  recourseTransmitted : EventId → ActId → Prop
  agentFor : SubjectId → PhysicalPersonId → ActId → Prop
  recourseJuridicallyEvident : ActId → EventId → Instant → Prop
  competentRescindingAuthority : SubjectId
  competentToRescind : SubjectId → EventId → Instant → Prop
  confirmed : Prop
  actEvent : ActId → Option EventId
  rescinds : ActId → SubjectId → EventId → Instant → Prop
  legalConvocationForElection : EventId → EventId → InstitutionId → Prop
  dayOf : Instant → Nat
  specifiesDayAndPlace : EventId → Nat → TerritoryId → Prop
  applicableVotingStatute : VersionId → InstitutionId → EventId → PhysicalPersonId → VoteMode → Instant → Prop
  statutoryModeSurveyComplete : PhysicalPersonId → VoteMode → Prop
  voteModeOf : ActId → VoteMode
  proxyAuthorizedForVote : SubjectId → PhysicalPersonId → ActId → EventId → Prop
  inHouse : PhysicalPersonId → TerritoryId → Instant → Prop
  illnessPreventsAttendance : PhysicalPersonId → EventId → Instant → Prop
  tellerDesignation : ActId → PhysicalPersonId → EventId → Instant → Prop
  designatedByCompetentElectionBody : ActId → InstitutionId → Instant → Prop
  tellerActsForTeam : PhysicalPersonId → ActId → EventId → Prop
  seeksWrittenVote : ActId → PhysicalPersonId → PhysicalPersonId → EventId → Prop
  writtenBallotRespondsTo : ActId → ActId → PhysicalPersonId → EventId → Prop

/-- The personal-notice place concerns the actual particular delivery; each
member may receive a different notice at a different lawful location. -/
def PersonalNoticePlaceValidByCanon166p1 (c : ConvocationCase) (p : PhysicalPersonId)
    (event : EventId) (time : Instant) : Prop :=
  ∃ place, c.noticePlace event p place ∧
    (c.domicileAt p place time ∨ c.quasiDomicileAt p place time ∨ c.residenceAt p place time)

def ActualCallToMemberByCanon166p1 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  ∃ event time, c.election.facts.facts.eventOccurred event time ∧
    time.tick ≤ c.election.event.occurredAt.tick ∧
    c.callForElection event c.election.event.id c.election.college ∧
    c.presidesOver c.presider c.election.college time ∧
    c.notifiedBy event c.presider p ∧ c.notifiedPerson event p ∧
    (c.personallyRequired p → PersonalNoticePlaceValidByCanon166p1 c p event time)

def ConvocationCase.plan (c : ConvocationCase) : ConvocationPlan where
  election := c.election.event.id
  college := c.election.college
  presider := c.presider
  planningTime := c.planningTime
  presidesOver := c.presidesOver
  plannedConvocation := c.plannedConvocation
  memberAt := c.memberAtPlanning

def ConvocationDutyFulfilledByCanon166p1 (c : ConvocationCase) : Prop :=
  c.plannedConvocation c.election.event.id c.election.college c.planningTime ∧
  c.presidesOver c.presider c.election.college c.planningTime ∧
  ∀ p, c.memberAtPlanning p c.election.college c.planningTime → ActualCallToMemberByCanon166p1 c p

theorem member_not_called_violates_convocation_duty
    (c : ConvocationCase) (p : PhysicalPersonId)
    (member : c.memberAtPlanning p c.election.college c.planningTime) (notCalled : ¬ ActualCallToMemberByCanon166p1 c p) :
    ¬ ConvocationDutyFulfilledByCanon166p1 c :=
  fun fulfilled => notCalled (fulfilled.2.2 p member)

theorem valid_personal_notice_needs_identified_home_or_residence
    (c : ConvocationCase) (p : PhysicalPersonId) (event : EventId) (time : Instant)
    (noPlace : ∀ place, ¬ c.domicileAt p place time ∧
      ¬ c.quasiDomicileAt p place time ∧ ¬ c.residenceAt p place time) :
    ¬ PersonalNoticePlaceValidByCanon166p1 c p event time := by
  rintro ⟨place,_,home⟩
  rcases home with h | h | h
  · exact (noPlace place).1 h
  · exact (noPlace place).2.1 h
  · exact (noPlace place).2.2 h

def OmittedAbsentByCanon166p2 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.election.electorRoster ∧ p ∈ c.election.overlookedRoster ∧
  c.callSurveyComplete p ∧ ¬ ActualCallToMemberByCanon166p1 c p ∧
  c.absenceCausedByOversight p ∧ ¬ c.election.actuallyPresent p

def FirstElectionNoticeByCanon166p2 (c : ConvocationCase) (p : PhysicalPersonId)
    (notice : EventId) (time : Instant) : Prop :=
  c.election.facts.facts.eventOccurred notice time ∧
  c.noticeOfResult notice p c.resultEvent ∧ c.resultAt.tick ≤ time.tick ∧
  c.resultNoticeSurveyComplete p ∧
  ∀ other when, c.election.facts.facts.eventOccurred other when →
    c.noticeOfResult other p c.resultEvent → time.tick ≤ when.tick

/-- C.166 §2 uses a continuous three-day period from acquired notice, with
cc.201–203's ordinary exclusion of an incomplete initial day. -/
def RecourseWithinThreeDaysByCanon166p2 (c : ConvocationCase) (notice sent : Instant) : Prop :=
  c.timeCalibrationVerified ∧ notice.tick ≤ sent.tick ∧
  sent.tick < (c.firstCountedMidnight notice).tick + 3 * 24 * c.ticksPerHour

def TimelyProvedRecourseByCanon166p2 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  ∃ notice noticedAt act transmission sent actor,
    FirstElectionNoticeByCanon166p2 c p notice noticedAt ∧
    c.recourseBy act p c.election.event.id ∧
    c.election.facts.facts.participant act actor .actor ∧
    (actor = .physical p ∨ c.agentFor actor p act) ∧
    c.election.facts.facts.eventOccurred transmission sent ∧ c.recourseTransmitted transmission act ∧
    c.recourseJuridicallyEvident act c.election.event.id sent ∧
    RecourseWithinThreeDaysByCanon166p2 c noticedAt sent ∧ sent.tick ≤ c.assessmentAt.tick

def ValidAgainstOmissionByCanon166p2 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  OmittedAbsentByCanon166p2 c p ∧ ¬ InvalidByCanon166p3 c.election

def MustRescindByCanon166p2 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  ValidAgainstOmissionByCanon166p2 c p ∧
  c.proofOfOversightAndAbsence p c.election.event.id ∧
  c.competentToRescind c.competentRescindingAuthority c.election.event.id c.assessmentAt ∧
  TimelyProvedRecourseByCanon166p2 c p

def ActualRescissionByCanon166p2 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  MustRescindByCanon166p2 c p ∧ ∃ act event time,
    c.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    c.election.facts.facts.participant act c.competentRescindingAuthority .actor ∧
    c.competentToRescind c.competentRescindingAuthority c.election.event.id time ∧
    c.assessmentAt.tick ≤ time.tick ∧ c.rescinds act c.competentRescindingAuthority c.election.event.id time

theorem omission_below_one_third_preserves_this_validity_route
    (c : ConvocationCase) (p : PhysicalPersonId) (omitted : OmittedAbsentByCanon166p2 c p)
    (limited : ¬ MoreThanOneThirdOverlooked c.election) : ValidAgainstOmissionByCanon166p2 c p := by
  refine ⟨omitted, ?_⟩
  intro invalid
  cases invalid with
  | excessiveOmission many _ => exact limited many

theorem confirmation_does_not_remove_timely_rescission_duty
    (c : ConvocationCase) (p : PhysicalPersonId) (_confirmed : c.confirmed)
    (validAgainstOmission : ValidAgainstOmissionByCanon166p2 c p)
    (proved : c.proofOfOversightAndAbsence p c.election.event.id)
    (competent : c.competentToRescind c.competentRescindingAuthority c.election.event.id c.assessmentAt)
    (recourse : TimelyProvedRecourseByCanon166p2 c p) : MustRescindByCanon166p2 c p :=
  ⟨validAgainstOmission,proved,competent,recourse⟩

theorem late_recourses_do_not_trigger_canon166p2 (c : ConvocationCase) (p : PhysicalPersonId)
    (late : ∀ notice noticedAt act transmission sent,
      FirstElectionNoticeByCanon166p2 c p notice noticedAt → c.recourseBy act p c.election.event.id →
      c.election.facts.facts.eventOccurred transmission sent → c.recourseTransmitted transmission act →
      (c.firstCountedMidnight noticedAt).tick + 3 * 24 * c.ticksPerHour ≤ sent.tick) :
    ¬ MustRescindByCanon166p2 c p := by
  rintro ⟨_,_,_,notice,noticedAt,act,transmission,sent,actor,first,recourse,_,_,occurred,transmitted,_,within,_⟩
  exact (Nat.not_lt_of_ge (late notice noticedAt act transmission sent first recourse occurred transmitted)) within.2.2

/-- The legitimate convocation concerns the meeting's actual announced date
and place. A particular elector's separate omission does not automatically
negate a lawfully constituted meeting or the right of an elector who attends. -/
def LegitimateConvocationForCanon167p1 (c : ConvocationCase) : Prop :=
  ∃ notice time, c.election.facts.facts.eventOccurred notice time ∧
    time.tick ≤ c.election.event.occurredAt.tick ∧
    c.callForElection notice c.election.event.id c.election.college ∧
    c.presidesOver c.presider c.election.college time ∧
    c.legalConvocationForElection notice c.election.event.id c.election.college ∧
    c.specifiesDayAndPlace notice (c.dayOf c.election.event.occurredAt) c.place

def VoteRightByCanon167p1 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.election.electorRoster ∧ LegitimateConvocationForCanon167p1 c ∧
  c.atElectionPlace p c.place c.election.event.occurredAt

def StatutoryVotePermissionByCanon167p1 (c : ConvocationCase) (p : PhysicalPersonId)
    (mode : VoteMode) : Prop :=
  p ∈ c.election.electorRoster ∧ LegitimateConvocationForCanon167p1 c ∧
  (mode = .letter ∨ mode = .proxy) ∧
  ∃ version, c.applicableVotingStatute version c.election.college c.election.event.id p mode c.election.event.occurredAt

def VoteModePermittedByCanon167p1 (c : ConvocationCase) (p : PhysicalPersonId) (mode : VoteMode) : Prop :=
  (mode = .present ∧ VoteRightByCanon167p1 c p) ∨ StatutoryVotePermissionByCanon167p1 c p mode

def ActualPermittedVoteByCanon167p1 (c : ConvocationCase) (p : PhysicalPersonId) (act : ActId) : Prop :=
  act ∈ c.election.ballotActsBy p ∧ VoteModePermittedByCanon167p1 c p (c.voteModeOf act) ∧
  ∃ actor, c.election.facts.facts.participant act actor .actor ∧ c.election.ballotActorFor act actor p ∧
    ((c.voteModeOf act = .proxy ∧ c.proxyAuthorizedForVote actor p act c.election.event.id) ∨
      (c.voteModeOf act ≠ .proxy ∧ actor = .physical p))

def VoteModeExcludedByCanon167p1 (c : ConvocationCase) (p : PhysicalPersonId) (mode : VoteMode) : Prop :=
  (mode = .letter ∨ mode = .proxy) ∧ c.statutoryModeSurveyComplete p mode ∧
  ¬ ∃ version, c.applicableVotingStatute version c.election.college c.election.event.id p mode c.election.event.occurredAt

theorem legitimate_call_and_presence_establish_vote_right
    (c : ConvocationCase) (p : PhysicalPersonId) (member : p ∈ c.election.electorRoster)
    (called : LegitimateConvocationForCanon167p1 c) (present : c.election.actuallyPresent p) :
    VoteRightByCanon167p1 c p := ⟨member,called,(c.presentMatchesElection p).mp present⟩

theorem proxy_without_statutory_exception_is_excluded
    (c : ConvocationCase) (p : PhysicalPersonId)
    (noStatute : ¬ ∃ version, c.applicableVotingStatute version c.election.college c.election.event.id p
      .proxy c.election.event.occurredAt) : ¬ VoteModePermittedByCanon167p1 c p .proxy := by
  rintro (⟨equal,_⟩ | ⟨_,_,_,statute⟩)
  · cases equal
  · exact noStatute statute

def WrittenVoteDutyByCanon167p2 (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.election.electorRoster ∧ c.inHouse p c.house c.election.event.occurredAt ∧
  c.illnessPreventsAttendance p c.election.event.id c.election.event.occurredAt ∧
  ¬ c.election.actuallyPresent p

def ActualTellerByCanon167p2 (c : ConvocationCase) (teller : PhysicalPersonId) (atTime : Instant) : Prop :=
  ∃ designation event time, c.actEvent designation = some event ∧
    c.election.facts.facts.eventOccurred event time ∧
    c.tellerDesignation designation teller c.election.event.id time ∧
    c.designatedByCompetentElectionBody designation c.election.college time ∧
    time.tick < c.election.event.occurredAt.tick ∧ time.tick ≤ atTime.tick

def ActualWrittenVoteRequestByCanon167p2 (c : ConvocationCase) (p : PhysicalPersonId)
    (request : ActId) (time : Instant) : Prop :=
  ∃ teller event, c.actEvent request = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    ActualTellerByCanon167p2 c teller time ∧ c.tellerActsForTeam teller request c.election.event.id ∧
    c.election.facts.facts.participant request (.physical teller) .actor ∧
    c.seeksWrittenVote request teller p c.election.event.id ∧
    time.tick ≤ c.resultAt.tick

def MeetsWrittenVoteDutyByCanon167p2 (c : ConvocationCase) : Prop :=
  ∀ p, WrittenVoteDutyByCanon167p2 c p → ∃ request time, ActualWrittenVoteRequestByCanon167p2 c p request time

/-- A solicited vote still requires the elector's actual written ballot from
this election; the teller's request does not itself supply a ballot. -/
def ActualWrittenVoteByCanon167p2 (c : ConvocationCase) (p : PhysicalPersonId) (ballot : ActId) : Prop :=
  WrittenVoteDutyByCanon167p2 c p ∧ ballot ∈ c.election.ballotActsBy p ∧
  c.voteModeOf ballot = .writtenInHouse ∧
  c.election.facts.facts.participant ballot (.physical p) .actor ∧
  ∃ request requestedAt event time, ActualWrittenVoteRequestByCanon167p2 c p request requestedAt ∧
    c.actEvent ballot = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    c.writtenBallotRespondsTo ballot request p c.election.event.id ∧
    requestedAt.tick ≤ time.tick ∧ time.tick ≤ c.resultAt.tick

theorem sick_elector_in_house_requires_teller_request
    (c : ConvocationCase) (p : PhysicalPersonId) (duty : WrittenVoteDutyByCanon167p2 c p)
    (compliant : MeetsWrittenVoteDutyByCanon167p2 c) :
    ∃ request time, ActualWrittenVoteRequestByCanon167p2 c p request time := compliant p duty

end CanonLaw.Stage4.ElectionConvocation
