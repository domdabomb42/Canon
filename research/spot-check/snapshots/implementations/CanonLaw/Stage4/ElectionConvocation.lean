import CanonLaw.Stage4.ElectionBasics

/-! Cc.166 §§1–2 and 167 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. This module shares the
identified college, roster, occurrence and ballots with `ElectionBasics`. -/
namespace CanonLaw.Stage4.ElectionConvocation

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

structure ConvocationCase where
  election : ElectionCase
  presider : PhysicalPersonId
  place : TerritoryId
  house : TerritoryId
  houseIsElectionPlace : house = place
  callEvent : EventId
  callAt : Instant
  callOccurred : election.facts.facts.eventOccurred callEvent callAt
  callBeforeElection : callAt.tick ≤ election.event.occurredAt.tick
  noticeOfElection : EventId
  noticeAt : Instant
  noticeOccurred : election.facts.facts.eventOccurred noticeOfElection noticeAt
  notifiedBy : EventId → PhysicalPersonId → PhysicalPersonId → Prop
  notifiedPerson : EventId → PhysicalPersonId → Prop
  personallyRequired : PhysicalPersonId → Prop
  noticePlace : PhysicalPersonId → TerritoryId → Prop
  domicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  quasiDomicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  residenceAt : PhysicalPersonId → TerritoryId → Instant → Prop
  atElectionPlace : PhysicalPersonId → TerritoryId → Instant → Prop
  presentMatchesElection : ∀ p,
    election.actuallyPresent p ↔
      atElectionPlace p place election.event.occurredAt
  overlookedBecauseNotCalled : PhysicalPersonId → Prop
  absenceCausedByOversight : PhysicalPersonId → Prop
  proofOfOversightAndAbsence : PhysicalPersonId → Prop
  recourseBy : PhysicalPersonId → Instant → Prop
  recourseJuridicallyEvident : PhysicalPersonId → Instant → Prop
  competentRescindingAuthority : SubjectId
  competentToRescind : SubjectId → EventId → Prop
  confirmed : Prop
  daysFromElectionNotice : Instant → Nat
  recourseAfterNotice : ∀ p t, recourseBy p t →
    noticeAt.tick ≤ t.tick
  statutoryLetterOrProxyVote : Prop
  ballotByLetter : PhysicalPersonId → Prop
  ballotByProxy : PhysicalPersonId → Prop
  inHouse : PhysicalPersonId → TerritoryId → Instant → Prop
  illAtElection : PhysicalPersonId → Prop
  tellerSeeksWrittenVote : PhysicalPersonId → Prop

def PersonalNoticePlaceValidByCanon166p1
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  ∃ place, c.noticePlace p place ∧
    (c.domicileAt p place c.callAt ∨
      c.quasiDomicileAt p place c.callAt ∨
      c.residenceAt p place c.callAt)

def ConvocationDutyByCanon166p1 (c : ConvocationCase) : Prop :=
  ∀ p, p ∈ c.election.electorRoster →
    c.notifiedBy c.callEvent c.presider p ∧
    c.notifiedPerson c.callEvent p ∧
    (c.personallyRequired p → PersonalNoticePlaceValidByCanon166p1 c p)

theorem member_not_called_violates_convocation_duty
    (c : ConvocationCase) (p : PhysicalPersonId)
    (member : p ∈ c.election.electorRoster)
    (notCalled : ¬ c.notifiedPerson c.callEvent p) :
    ¬ ConvocationDutyByCanon166p1 c := by
  intro duty
  exact notCalled (duty p member).2.1

theorem valid_personal_notice_needs_identified_home_or_residence
    (c : ConvocationCase) (p : PhysicalPersonId)
    (noPlace : ∀ place,
      ¬ c.domicileAt p place c.callAt ∧
      ¬ c.quasiDomicileAt p place c.callAt ∧
      ¬ c.residenceAt p place c.callAt) :
    ¬ PersonalNoticePlaceValidByCanon166p1 c p := by
  intro valid
  rcases valid with ⟨place, _, home⟩
  rcases home with h | h | h
  · exact (noPlace place).1 h
  · exact (noPlace place).2.1 h
  · exact (noPlace place).2.2 h

def OmittedAbsentByCanon166p2
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.election.electorRoster ∧
  c.overlookedBecauseNotCalled p ∧
  c.absenceCausedByOversight p ∧
  ¬ c.election.actuallyPresent p

def MustRescindByCanon166p2
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  OmittedAbsentByCanon166p2 c p ∧
  c.proofOfOversightAndAbsence p ∧
  c.competentToRescind c.competentRescindingAuthority c.election.event.id ∧
  ∃ t, c.recourseBy p t ∧ c.recourseJuridicallyEvident p t ∧
    c.noticeAt.tick ≤ t.tick ∧ c.daysFromElectionNotice t ≤ 3

def ValidAgainstOmissionByCanon166p2
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  OmittedAbsentByCanon166p2 c p ∧
    ¬ InvalidByCanon166p3 c.election

theorem omission_below_one_third_preserves_this_validity_route
    (c : ConvocationCase) (p : PhysicalPersonId)
    (omitted : OmittedAbsentByCanon166p2 c p)
    (limited : ¬ MoreThanOneThirdOverlooked c.election) :
    ValidAgainstOmissionByCanon166p2 c p := by
  refine ⟨omitted, ?_⟩
  intro invalid
  cases invalid with
  | excessiveOmission many _ => exact limited many

theorem confirmation_does_not_remove_timely_rescission_duty
    (c : ConvocationCase) (p : PhysicalPersonId)
    (_confirmed : c.confirmed)
    (omitted : OmittedAbsentByCanon166p2 c p)
    (proved : c.proofOfOversightAndAbsence p)
    (competent : c.competentToRescind
      c.competentRescindingAuthority c.election.event.id)
    (t : Instant) (recourse : c.recourseBy p t)
    (evident : c.recourseJuridicallyEvident p t)
    (after : c.noticeAt.tick ≤ t.tick)
    (within : c.daysFromElectionNotice t ≤ 3) :
    MustRescindByCanon166p2 c p :=
  ⟨omitted, proved, competent, t, recourse, evident, after, within⟩

theorem late_recourses_do_not_trigger_canon166p2
    (c : ConvocationCase) (p : PhysicalPersonId)
    (late : ∀ t, c.recourseBy p t →
      3 < c.daysFromElectionNotice t) :
    ¬ MustRescindByCanon166p2 c p := by
  intro duty
  rcases duty.2.2.2 with ⟨t, recourse, _, _, within⟩
  exact Nat.not_lt_of_ge within (late t recourse)

def VoteRightByCanon167p1
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.election.electorRoster ∧
  c.notifiedBy c.callEvent c.presider p ∧
  c.notifiedPerson c.callEvent p ∧
  (c.personallyRequired p → PersonalNoticePlaceValidByCanon166p1 c p) ∧
  c.atElectionPlace p c.place c.election.event.occurredAt

def VoteModePermittedByCanon167p1
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  (c.ballotByLetter p ∨ c.ballotByProxy p) →
    c.statutoryLetterOrProxyVote

theorem legitimate_call_and_presence_establish_vote_right
    (c : ConvocationCase) (p : PhysicalPersonId)
    (member : p ∈ c.election.electorRoster)
    (called : ConvocationDutyByCanon166p1 c)
    (present : c.election.actuallyPresent p) :
    VoteRightByCanon167p1 c p :=
  ⟨member, (called p member).1, (called p member).2.1,
    (called p member).2.2, (c.presentMatchesElection p).mp present⟩

theorem proxy_without_statutory_exception_is_excluded
    (c : ConvocationCase) (p : PhysicalPersonId)
    (proxy : c.ballotByProxy p)
    (noStatute : ¬ c.statutoryLetterOrProxyVote) :
    ¬ VoteModePermittedByCanon167p1 c p := by
  intro permitted
  exact noStatute (permitted (Or.inr proxy))

def WrittenVoteDutyByCanon167p2
    (c : ConvocationCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.election.electorRoster ∧
  c.inHouse p c.house c.election.event.occurredAt ∧
  c.illAtElection p ∧ ¬ c.election.actuallyPresent p

def MeetsWrittenVoteDutyByCanon167p2 (c : ConvocationCase) : Prop :=
  ∀ p, WrittenVoteDutyByCanon167p2 c p →
    c.tellerSeeksWrittenVote p

theorem sick_elector_in_house_requires_teller_request
    (c : ConvocationCase) (p : PhysicalPersonId)
    (duty : WrittenVoteDutyByCanon167p2 c p)
    (compliant : MeetsWrittenVoteDutyByCanon167p2 c) :
    c.tellerSeeksWrittenVote p := compliant p duty

end CanonLaw.Stage4.ElectionConvocation
