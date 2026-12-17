import CanonLaw.Stage4.PresentationAndElectionTime
import CanonLaw.Stage4.ElectionAcceptance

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
  electedBy : EventId → PhysicalPersonId → OfficeId → Prop
  actualElection : electedBy election.event.id elected office
  notification : EventId
  notifiedAt : Instant
  notificationOccurred : election.facts.facts.eventOccurred
    notification notifiedAt
  notificationTo : EventId → PhysicalPersonId → Prop
  electedNotified : notificationTo notification elected
  earliestFeasibleNotice : Instant
  feasibleAfterElection : election.event.occurredAt.tick ≤
    earliestFeasibleNotice.tick
  noticeNoEarlierThanFeasible : earliestFeasibleNotice.tick ≤ notifiedAt.tick
  response : Option (ActId × ResponseKind × Instant)
  responseActor : ∀ act kind time,
    response = some (act, kind, time) →
      election.facts.facts.participant act (.physical elected) .actor
  informsPresider : ActId → ResponseKind → Prop
  presider : PhysicalPersonId
  presiderInformed : ∀ act kind time,
    response = some (act, kind, time) →
      informsPresider act kind
  usefulDays : PhysicalPersonId → Instant → Instant → Nat
  rejectionNotice : Option (EventId × Instant)
  rejectionNoticeOccurred : ∀ event time,
    rejectionNotice = some (event, time) →
      election.facts.facts.eventOccurred event time
  notifiedCollegeOfRejection : EventId → InstitutionId → Prop
  laterAcceptance : Option (ActId × Instant)
  newElection : Option (EventId × Instant)
  newElectionOccurred : ∀ event time,
    newElection = some (event, time) →
      election.facts.facts.eventOccurred event time
  newElectionOfCollege : EventId → InstitutionId → OfficeId → Prop
  otherwiseEligibleForReelection : PhysicalPersonId → OfficeId → Prop
  monthAfter : Instant → Instant

def ImmediateNotificationByCanon177p1 (c : ElectionResponseCase) : Prop :=
  c.notifiedAt = c.earliestFeasibleNotice

def TimelyResponseByCanon177p1 (c : ElectionResponseCase) : Prop :=
  ∃ act kind time, c.response = some (act, kind, time) ∧
    c.notifiedAt.tick ≤ time.tick ∧
    c.usefulDays c.elected c.notifiedAt time ≤ 8

def TimelyAcceptanceByCanon177p1 (c : ElectionResponseCase) : Prop :=
  ∃ act time, c.response = some (act, .accepts, time) ∧
    c.notifiedAt.tick ≤ time.tick ∧
    c.usefulDays c.elected c.notifiedAt time ≤ 8

def ElectionWithoutEffectByCanon177p1 (c : ElectionResponseCase) : Prop :=
  ¬ TimelyResponseByCanon177p1 c

theorem silence_through_eight_useful_days_leaves_election_without_effect
    (c : ElectionResponseCase) (silent : c.response = none) :
    ElectionWithoutEffectByCanon177p1 c := by
  intro timely
  rcases timely with ⟨act, kind, time, response, _, _⟩
  rw [silent] at response
  cases response

theorem late_response_does_not_restore_timely_acceptance
    (c : ElectionResponseCase)
    (late : ∀ act kind time, c.response = some (act, kind, time) →
      8 < c.usefulDays c.elected c.notifiedAt time) :
    ¬ TimelyAcceptanceByCanon177p1 c := by
  intro timely
  rcases timely with ⟨act, time, response, _, within⟩
  exact (Nat.not_lt_of_ge within) (late act .accepts time response)

def RejectedByCanon177p2 (c : ElectionResponseCase) : Prop :=
  ∃ act time, c.response = some (act, .rejects, time) ∧
    c.notifiedAt.tick ≤ time.tick

def NotAcceptedByCanon177p2 (c : ElectionResponseCase) : Prop :=
  ¬ TimelyAcceptanceByCanon177p1 c

inductive RightFromElectionByCanon177p2
    (c : ElectionResponseCase) : Prop where
  | timelyAcceptance : TimelyAcceptanceByCanon177p1 c →
      ¬ RejectedByCanon177p2 c → RightFromElectionByCanon177p2 c

theorem rejection_excludes_right_from_that_election
    (c : ElectionResponseCase) (rejected : RejectedByCanon177p2 c) :
    ¬ RightFromElectionByCanon177p2 c := by
  intro right
  cases right with
  | timelyAcceptance _ noRejection => exact noRejection rejected

theorem nonacceptance_excludes_right_from_that_election
    (c : ElectionResponseCase)
    (notAccepted : NotAcceptedByCanon177p2 c) :
    ¬ RightFromElectionByCanon177p2 c := by
  intro right
  cases right with
  | timelyAcceptance accepted _ => exact notAccepted accepted

theorem later_acceptance_cannot_reverse_rejection_of_same_election
    (c : ElectionResponseCase)
    (rejected : RejectedByCanon177p2 c)
    (_later : c.laterAcceptance.isSome) :
    ¬ RightFromElectionByCanon177p2 c :=
  rejection_excludes_right_from_that_election c rejected

def MayBeReelectedByCanon177p2 (c : ElectionResponseCase) : Prop :=
  NotAcceptedByCanon177p2 c ∧
    c.otherwiseEligibleForReelection c.elected c.office

theorem previous_nonacceptance_does_not_bar_an_otherwise_eligible_candidate
    (c : ElectionResponseCase)
    (notAccepted : NotAcceptedByCanon177p2 c)
    (eligible : c.otherwiseEligibleForReelection c.elected c.office) :
    MayBeReelectedByCanon177p2 c := ⟨notAccepted, eligible⟩

def NewElectionDutyByCanon177p2 (c : ElectionResponseCase) : Prop :=
  NotAcceptedByCanon177p2 c ∧
  ∃ notice time, c.rejectionNotice = some (notice, time) ∧
    c.notifiedCollegeOfRejection notice c.election.college

def MeetsNewElectionDutyByCanon177p2 (c : ElectionResponseCase) : Prop :=
  NewElectionDutyByCanon177p2 c →
    ∃ notice time nextElection electionTime,
      c.rejectionNotice = some (notice, time) ∧
      c.newElection = some (nextElection, electionTime) ∧
      c.newElectionOfCollege nextElection c.election.college c.office ∧
      time.tick ≤ electionTime.tick ∧
      electionTime.tick ≤ (c.monthAfter time).tick

theorem late_new_election_does_not_meet_canon177_deadline
    (c : ElectionResponseCase)
    (triggered : NewElectionDutyByCanon177p2 c)
    (late : ∀ notice time nextElection electionTime,
      c.rejectionNotice = some (notice, time) →
      c.newElection = some (nextElection, electionTime) →
      (c.monthAfter time).tick < electionTime.tick) :
    ¬ MeetsNewElectionDutyByCanon177p2 c := by
  intro met
  rcases met triggered with ⟨notice, time, nextElection,
    electionTime, received, elected, _, _, within⟩
  exact (Nat.not_lt_of_ge within)
    (late notice time nextElection electionTime received elected)

end CanonLaw.Stage4.ElectionResponse
