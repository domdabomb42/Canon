import CanonLaw.Stage4.PresentationAndElectionTime
import CanonLaw.Stage4.TimeComputation
import CanonLaw.Stage4.ElectionBasics
import CanonLaw.Stage4.RightsAdapters

/-! C.177 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Notification,
acceptance, rejection, rights, and a new election have separate identities. -/
namespace CanonLaw.Stage4.ElectionResponse

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics
open CanonLaw.Stage4.PresentationAndElectionTime

inductive ResponseKind where | accepts | rejects deriving DecidableEq

structure ElectionResponseCase where
  election : ElectionCase
  elected : PhysicalPersonId
  office : OfficeId
  resultEvent : EventId
  resultAt : Instant
  resultOccurred : election.facts.facts.eventOccurred resultEvent resultAt
  resultOfElection : EventId → EventId → Prop
  sameResult : resultOfElection resultEvent election.event.id
  resultAfterOpening : election.event.occurredAt.tick ≤ resultAt.tick
  electedBy : EventId → PhysicalPersonId → OfficeId → Prop
  actualElection : electedBy resultEvent elected office
  assessmentAt : Instant
  assessmentAfterResult : resultAt.tick ≤ assessmentAt.tick
  noticeReceivedFor : EventId → PhysicalPersonId → EventId → OfficeId → Prop
  noticeSurveyComplete : Prop
  earliestFeasibleNotice : Instant
  feasibleNoticeAt : Instant → Prop
  earliestFeasibleActual : feasibleNoticeAt earliestFeasibleNotice
  feasibleAfterElection : resultAt.tick ≤ earliestFeasibleNotice.tick
  noEarlierFeasibleNotice : ∀ time, feasibleNoticeAt time → resultAt.tick ≤ time.tick → earliestFeasibleNotice.tick ≤ time.tick
  responseBody : InstitutionId
  responsibleBodyFor : InstitutionId → EventId → Prop
  actualResponsibleBody : responsibleBodyFor responseBody resultEvent
  presiderAt : PhysicalPersonId → InstitutionId → Instant → Prop
  communicatesResponse : ActId → PhysicalPersonId → PhysicalPersonId → EventId → OfficeId → ResponseKind → Prop
  responseSurveyComplete : Prop
  responseClock : UsefulTimeClock
  awareOfResponseDutyAt : PhysicalPersonId → EventId → Instant → Prop
  ableToRespondAt : PhysicalPersonId → EventId → Instant → Prop
  clockAwareness : ∀ t, responseClock.awareAt t ↔ awareOfResponseDutyAt elected resultEvent t
  clockAbility : ∀ t, responseClock.ableAt t ↔ ableToRespondAt elected resultEvent t
  rightOtherwiseEstablished : EventId → PhysicalPersonId → OfficeId → CanonLaw.Stage4.Pilot98.RightId → Prop
  nonacceptanceKnownAt : EventId → InstitutionId → EventId → OfficeId → Instant → Prop
  knowledgeSurveyComplete : Prop
  newElectionOfCollege : EventId → InstitutionId → OfficeId → EventId → Prop
  otherwiseEligibleForReelection : PhysicalPersonId → OfficeId → Prop
  calendar : CanonLaw.Stage4.TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  calendarVerified : Prop
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)

def NotificationDutyByCanon177p1 (c : ElectionResponseCase) : Prop :=
  c.electedBy c.resultEvent c.elected c.office

def FirstReceivedNoticeByCanon177p1 (c : ElectionResponseCase) (notice : EventId) (time : Instant) : Prop :=
  c.election.facts.facts.eventOccurred notice time ∧ c.noticeReceivedFor notice c.elected c.resultEvent c.office ∧
  c.resultAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick ∧ c.noticeSurveyComplete ∧
  ∀ other when, c.election.facts.facts.eventOccurred other when →
    c.noticeReceivedFor other c.elected c.resultEvent c.office → time.tick ≤ when.tick

def ImmediateNotificationByCanon177p1 (c : ElectionResponseCase) : Prop :=
  NotificationDutyByCanon177p1 c ∧ ∃ notice time,
    FirstReceivedNoticeByCanon177p1 c notice time ∧ time = c.earliestFeasibleNotice

def ResponseDutyByCanon177p1 (c : ElectionResponseCase) : Prop :=
  ∃ notice time, FirstReceivedNoticeByCanon177p1 c notice time

def ActualResponseByCanon177p1 (c : ElectionResponseCase) (act : ActId) (kind : ResponseKind) (time : Instant) : Prop :=
  ∃ event presider, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    c.election.facts.facts.participant act (.physical c.elected) .actor ∧
    c.presiderAt presider c.responseBody time ∧
    c.communicatesResponse act c.elected presider c.resultEvent c.office kind ∧
    c.resultAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def TimelyResponseActByCanon177p1 (c : ElectionResponseCase) (act : ActId) (kind : ResponseKind) (time : Instant) : Prop :=
  ActualResponseByCanon177p1 c act kind time ∧ ∃ notice noticedAt,
    FirstReceivedNoticeByCanon177p1 c notice noticedAt ∧ c.responseClock.start = noticedAt ∧
    c.responseClock.withinDays time 8

def TimelyResponseByCanon177p1 (c : ElectionResponseCase) : Prop :=
  ∃ act kind time, TimelyResponseActByCanon177p1 c act kind time

def TimelyAcceptanceByCanon177p1 (c : ElectionResponseCase) : Prop :=
  ∃ act time, TimelyResponseActByCanon177p1 c act .accepts time

def ElectionWithoutEffectByCanon177p1 (c : ElectionResponseCase) : Prop :=
  (∃ notice noticedAt, FirstReceivedNoticeByCanon177p1 c notice noticedAt ∧ c.responseClock.start = noticedAt ∧
    c.responseClock.elapsedDays c.assessmentAt 8) ∧ c.responseSurveyComplete ∧ ¬ TimelyResponseByCanon177p1 c

theorem silence_through_eight_useful_days_leaves_election_without_effect (c : ElectionResponseCase)
    (elapsed : ∃ notice noticedAt, FirstReceivedNoticeByCanon177p1 c notice noticedAt ∧
      c.responseClock.start = noticedAt ∧ c.responseClock.elapsedDays c.assessmentAt 8)
    (review : c.responseSurveyComplete) (silent : ¬ TimelyResponseByCanon177p1 c) : ElectionWithoutEffectByCanon177p1 c :=
  ⟨elapsed,review,silent⟩

theorem late_response_does_not_restore_timely_acceptance (c : ElectionResponseCase)
    (late : ∀ act time, ActualResponseByCanon177p1 c act .accepts time →
      8 * 24 * c.responseClock.ticksPerHour ≤ c.responseClock.counted time) : ¬ TimelyAcceptanceByCanon177p1 c := by
  rintro ⟨act,time,actual,_,_,_,_,within⟩
  exact (Nat.not_lt_of_ge (late act time actual)) within.2.2.2

/-- A rejection is an actual timely response while acceptance of the same
election has not already occurred. A later changed mind cannot erase it. -/
def RejectedAtByCanon177p2 (c : ElectionResponseCase) (atTime : Instant) : Prop :=
  (∃ act, TimelyResponseActByCanon177p1 c act .rejects atTime) ∧
  c.responseSurveyComplete ∧ ¬ ∃ act time,
    TimelyResponseActByCanon177p1 c act .accepts time ∧ time.tick ≤ atTime.tick

def RejectedByCanon177p2 (c : ElectionResponseCase) : Prop :=
  ∃ time, RejectedAtByCanon177p2 c time

def ExpiredUnacceptedAtByCanon177p2 (c : ElectionResponseCase) (atTime : Instant) : Prop :=
  atTime.tick ≤ c.assessmentAt.tick ∧
  (∃ notice time, FirstReceivedNoticeByCanon177p1 c notice time ∧
    c.responseClock.start = time ∧ c.responseClock.elapsedDays atTime 8) ∧
  c.responseSurveyComplete ∧ ¬ TimelyAcceptanceByCanon177p1 c

def NonacceptanceAtByCanon177p2 (c : ElectionResponseCase) (atTime : Instant) : Prop :=
  RejectedAtByCanon177p2 c atTime ∨ ExpiredUnacceptedAtByCanon177p2 c atTime

def NotAcceptedByCanon177p2 (c : ElectionResponseCase) : Prop :=
  ∃ time, NonacceptanceAtByCanon177p2 c time

/-- Canon 177 §2 excludes rights deriving from the identified election
after nonacceptance. It alone does not determine that any title arose. -/
def RightFromElectionByCanon177p2 (c : ElectionResponseCase) (right : CanonLaw.Stage4.Pilot98.RightId) : Prop :=
  c.rightOtherwiseEstablished c.resultEvent c.elected c.office right ∧ ¬ NotAcceptedByCanon177p2 c

theorem nonacceptance_excludes_right_from_that_election
    (c : ElectionResponseCase) (notAccepted : NotAcceptedByCanon177p2 c) :
    ∀ right, ¬ RightFromElectionByCanon177p2 c right := fun _ established => established.2 notAccepted

theorem rejection_excludes_right_from_that_election
    (c : ElectionResponseCase) (rejected : RejectedByCanon177p2 c) :
    ∀ right, ¬ RightFromElectionByCanon177p2 c right := by
  obtain ⟨time,refused⟩ := rejected
  exact nonacceptance_excludes_right_from_that_election c ⟨time,Or.inl refused⟩

theorem later_acceptance_cannot_reverse_rejection_of_same_election
    (c : ElectionResponseCase) (refusalTime : Instant)
    (rejected : RejectedAtByCanon177p2 c refusalTime)
    (_later : ∃ act time, ActualResponseByCanon177p1 c act .accepts time ∧ refusalTime.tick < time.tick) :
    ∀ right, ¬ RightFromElectionByCanon177p2 c right :=
  rejection_excludes_right_from_that_election c ⟨refusalTime,rejected⟩

def MayBeReelectedByCanon177p2 (c : ElectionResponseCase) : Prop :=
  NotAcceptedByCanon177p2 c ∧ c.otherwiseEligibleForReelection c.elected c.office

theorem previous_nonacceptance_does_not_bar_an_otherwise_eligible_candidate
    (c : ElectionResponseCase)
    (notAccepted : NotAcceptedByCanon177p2 c)
    (eligible : c.otherwiseEligibleForReelection c.elected c.office) :
    MayBeReelectedByCanon177p2 c := ⟨notAccepted, eligible⟩

def FirstKnowledgeOfNonacceptanceByCanon177p2 (c : ElectionResponseCase) (event : EventId) (time : Instant) : Prop :=
  c.election.facts.facts.eventOccurred event time ∧
  c.nonacceptanceKnownAt event c.responseBody c.resultEvent c.office time ∧
  (∃ lossTime, NonacceptanceAtByCanon177p2 c lossTime ∧ lossTime.tick ≤ time.tick) ∧
  time.tick ≤ c.assessmentAt.tick ∧ c.knowledgeSurveyComplete ∧
  ∀ other when, c.election.facts.facts.eventOccurred other when →
    c.nonacceptanceKnownAt other c.responseBody c.resultEvent c.office when → time.tick ≤ when.tick

def NewElectionDutyByCanon177p2 (c : ElectionResponseCase) : Prop :=
  ∃ event time, FirstKnowledgeOfNonacceptanceByCanon177p2 c event time

/-- The continuous month from actual knowledge uses the corresponding
calendar day or last day of the next month under cc.202–203. -/
def NewElectionDeadlineByCanon177p2 (c : ElectionResponseCase) (knownAt : Instant) : CalendarDate :=
  (CanonLaw.Stage4.TimeComputation.defaultFinalEndpoint c.calendar.model (c.dateAt knownAt) (.months 1)).date

def ActualTimelyNewElectionByCanon177p2 (c : ElectionResponseCase) (knownAt : Instant) (event : EventId) (time : Instant) : Prop :=
  c.election.facts.facts.eventOccurred event time ∧ event ≠ c.resultEvent ∧
  c.newElectionOfCollege event c.responseBody c.office c.resultEvent ∧
  knownAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick ∧ c.calendarVerified ∧
  c.calendar.ordinalDay (c.dateAt time) ≤ c.calendar.ordinalDay (NewElectionDeadlineByCanon177p2 c knownAt)

def MeetsNewElectionDutyByCanon177p2 (c : ElectionResponseCase) : Prop :=
  ∀ notice knownAt, FirstKnowledgeOfNonacceptanceByCanon177p2 c notice knownAt →
    ∃ election time, ActualTimelyNewElectionByCanon177p2 c knownAt election time

theorem late_new_election_does_not_meet_canon177_deadline
    (c : ElectionResponseCase) (triggered : NewElectionDutyByCanon177p2 c)
    (late : ∀ event time knownAt, c.newElectionOfCollege event c.responseBody c.office c.resultEvent →
      c.calendar.ordinalDay (NewElectionDeadlineByCanon177p2 c knownAt) < c.calendar.ordinalDay (c.dateAt time)) :
    ¬ MeetsNewElectionDutyByCanon177p2 c := by
  intro met
  obtain ⟨notice,knownAt,knowledge⟩ := triggered
  obtain ⟨event,time,actual⟩ := met notice knownAt knowledge
  exact (Nat.not_lt_of_ge actual.2.2.2.2.2.2) (late event time knownAt actual.2.2.1)

end CanonLaw.Stage4.ElectionResponse
