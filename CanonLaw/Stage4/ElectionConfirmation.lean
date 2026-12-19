import CanonLaw.Stage4.ElectionAcceptance
import CanonLaw.Stage4.OfficeSuitability

/-! C.179 §§1–5, local witness in
`data/processed/reconciled-candidate-inventory.json`. Acceptance, seeking,
confirmation, its writing, notice, and office administration are distinct. -/
namespace CanonLaw.Stage4.ElectionConfirmation

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionAcceptance
open CanonLaw.Stage4.OfficeSuitability

structure ConfirmationCase where
  accepted : AcceptedElectionCase
  confirmationRequired : accepted.confirmationRequired
  suitability : SuitabilityCase
  samePerson : suitability.provision.candidate = accepted.person
  sameOffice : suitability.provision.office.identity = accepted.office
  competentAuthority : SubjectId
  competentToConfirm : SubjectId → OfficeId → Prop
  actualCompetence : competentToConfirm competentAuthority accepted.office
  electionAccordingToLaw : EventId → Prop
  request : Option (ActId × Instant × SubjectId)
  requestActor : ∀ act time actor,
    request = some (act, time, actor) →
      accepted.election.facts.facts.participant act actor .actor
  agentFor : SubjectId → PhysicalPersonId → Prop
  seeksConfirmation : ActId → EventId → SubjectId → Prop
  usefulDaysFromAcceptance : Instant → Nat
  justImpedimentProved : Prop
  decision : Option (ActId × Instant)
  confirms : ActId → EventId → Prop
  denies : ActId → EventId → Prop
  decisionBy : ActId → SubjectId → Prop
  written : ActId → Prop
  notification : Option (EventId × Instant)
  noticeOccurred : ∀ event time,
    notification = some (event, time) →
      accepted.election.facts.facts.eventOccurred event time
  notifiesElected : EventId → PhysicalPersonId → ActId → Prop
  contraryLaw : Option VersionId
  contraryLawSurveyComplete : Prop
  administrationAct : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  spiritualMatter : ActId → Prop
  temporalMatter : ActId → Prop

def TimelyConfirmationRequestByCanon179p1 (c : ConfirmationCase) : Prop :=
  ∃ act time actor, c.request = some (act, time, actor) ∧
    (actor = .physical c.accepted.person ∨
      c.agentFor actor c.accepted.person) ∧
    c.seeksConfirmation act c.accepted.election.event.id
      c.competentAuthority ∧
    c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick ∧
    c.usefulDaysFromAcceptance time ≤ 8

def DeprivedOfElectionRightsByCanon179p1 (c : ConfirmationCase) : Prop :=
  ¬ TimelyConfirmationRequestByCanon179p1 c ∧
    ¬ c.justImpedimentProved

theorem just_impediment_blocks_canon179_deprivation
    (c : ConfirmationCase) (proved : c.justImpedimentProved) :
    ¬ DeprivedOfElectionRightsByCanon179p1 c := by
  intro deprived
  exact deprived.2 proved

theorem no_request_without_proved_impediment_forfeits_rights
    (c : ConfirmationCase) (none : c.request = none)
    (noImpediment : ¬ c.justImpedimentProved) :
    DeprivedOfElectionRightsByCanon179p1 c := by
  refine ⟨?_, noImpediment⟩
  intro request
  rcases request with ⟨act, time, actor, selected, _, _, _, _⟩
  rw [none] at selected
  cases selected

def MustNotDenyByCanon179p2 (c : ConfirmationCase) : Prop :=
  PromotableByCanon149p1 c.suitability ∧
    c.electionAccordingToLaw c.accepted.election.event.id

def DenialViolatesCanon179p2 (c : ConfirmationCase) : Prop :=
  MustNotDenyByCanon179p2 c ∧
  ∃ act time, c.decision = some (act, time) ∧
    c.denies act c.accepted.election.event.id ∧
    c.decisionBy act c.competentAuthority

theorem suitability_and_lawful_election_bar_denial
    (c : ConfirmationCase)
    (suitable : PromotableByCanon149p1 c.suitability)
    (lawful : c.electionAccordingToLaw c.accepted.election.event.id) :
    MustNotDenyByCanon179p2 c := ⟨suitable, lawful⟩

theorem denying_suitable_lawful_election_violates_canon179
    (c : ConfirmationCase)
    (suitable : PromotableByCanon149p1 c.suitability)
    (lawful : c.electionAccordingToLaw c.accepted.election.event.id)
    (act : ActId) (time : Instant)
    (decision : c.decision = some (act, time))
    (denied : c.denies act c.accepted.election.event.id)
    (actor : c.decisionBy act c.competentAuthority) :
    DenialViolatesCanon179p2 c :=
  ⟨⟨suitable, lawful⟩, act, time, decision, denied, actor⟩

def ConfirmationWritingDutyByCanon179p3 (c : ConfirmationCase) : Prop :=
  ∀ act time, c.decision = some (act, time) →
    c.confirms act c.accepted.election.event.id → c.written act

def WrittenConfirmationByCanon179p3 (c : ConfirmationCase) : Prop :=
  ∃ act time, c.decision = some (act, time) ∧
    c.confirms act c.accepted.election.event.id ∧
    c.decisionBy act c.competentAuthority ∧ c.written act

theorem oral_confirmation_does_not_meet_writing_duty
    (c : ConfirmationCase)
    (act : ActId) (time : Instant)
    (decision : c.decision = some (act, time))
    (confirms : c.confirms act c.accepted.election.event.id)
    (oral : ¬ c.written act) :
    ¬ ConfirmationWritingDutyByCanon179p3 c := by
  intro duty
  exact oral (duty act time decision confirms)

def NotifiedConfirmationByCanon179 (c : ConfirmationCase)
    (time : Instant) : Prop :=
  ∃ act decisionTime event,
    c.decision = some (act, decisionTime) ∧
    c.confirms act c.accepted.election.event.id ∧
    c.decisionBy act c.competentAuthority ∧ c.written act ∧
    c.notification = some (event, time) ∧
    c.notifiesElected event c.accepted.person act ∧
    decisionTime.tick ≤ time.tick

inductive NullAdministrationByCanon179p4 (c : ConfirmationCase)
    (act : ActId) (time : Instant) : Prop where
  | beforeNotice :
      c.administrationAct act c.accepted.person c.accepted.office time →
      (c.spiritualMatter act ∨ c.temporalMatter act) →
      (∀ notifiedAt, ¬ NotifiedConfirmationByCanon179 c notifiedAt ∨
        time.tick < notifiedAt.tick) →
      NullAdministrationByCanon179p4 c act time

def MayAdministerByCanon179p4 (c : ConfirmationCase)
    (time : Instant) : Prop :=
  ∃ noticeTime, NotifiedConfirmationByCanon179 c noticeTime ∧
    noticeTime.tick ≤ time.tick

theorem administration_before_confirmation_notice_is_null
    (c : ConfirmationCase) (act : ActId) (time : Instant)
    (administers : c.administrationAct act c.accepted.person
      c.accepted.office time)
    (matter : c.spiritualMatter act ∨ c.temporalMatter act)
    (before : ∀ notifiedAt,
      ¬ NotifiedConfirmationByCanon179 c notifiedAt ∨
        time.tick < notifiedAt.tick) :
    NullAdministrationByCanon179p4 c act time :=
  .beforeNotice administers matter before

theorem absence_of_notice_blocks_administration_permission
    (c : ConfirmationCase) (time : Instant)
    (noNotice : ∀ noticeTime, ¬ NotifiedConfirmationByCanon179 c noticeTime) :
    ¬ MayAdministerByCanon179p4 c time := by
  intro permission
  rcases permission with ⟨noticeTime, notified, _⟩
  exact noNotice noticeTime notified

inductive IdentifiedAdministrationNoticeByCanon179p4
    (c : ConfirmationCase) (time : Instant) : Prop where
  | documented (act : ActId) (decisionTime : Instant)
      (event : EventId) (noticeTime : Instant) :
      c.decision = some (act, decisionTime) →
      c.confirms act c.accepted.election.event.id →
      c.decisionBy act c.competentAuthority →
      c.written act →
      c.notification = some (event, noticeTime) →
      c.notifiesElected event c.accepted.person act →
      decisionTime.tick ≤ noticeTime.tick →
      noticeTime.tick ≤ time.tick →
      IdentifiedAdministrationNoticeByCanon179p4 c time

theorem identified_written_confirmation_notice_opens_administration_route
    (c : ConfirmationCase) (time : Instant)
    (act : ActId) (decisionTime : Instant) (event : EventId)
    (noticeTime : Instant)
    (decision : c.decision = some (act, decisionTime))
    (confirms : c.confirms act c.accepted.election.event.id)
    (competent : c.decisionBy act c.competentAuthority)
    (written : c.written act)
    (selected : c.notification = some (event, noticeTime))
    (notifies : c.notifiesElected event c.accepted.person act)
    (afterDecision : decisionTime.tick ≤ noticeTime.tick)
    (beforeAdministration : noticeTime.tick ≤ time.tick) :
    IdentifiedAdministrationNoticeByCanon179p4 c time :=
  .documented act decisionTime event noticeTime decision confirms competent written
    selected notifies afterDecision beforeAdministration

theorem identified_canon179_notice_matches_existing_administration_prerequisite
    (c : ConfirmationCase) (time : Instant) :
    IdentifiedAdministrationNoticeByCanon179p4 c time ↔
      MayAdministerByCanon179p4 c time := by
  constructor
  · intro witness
    cases witness with
    | documented act decisionTime event noticeTime decision confirms competent written selected notifies afterDecision beforeAdministration =>
        exact ⟨noticeTime, ⟨act, decisionTime, event, decision, confirms,
          competent, written, selected, notifies, afterDecision⟩,
          beforeAdministration⟩
  · rintro ⟨noticeTime, ⟨act, decisionTime, event, decision, confirms,
      competent, written, selected, notifies, afterDecision⟩,
      beforeAdministration⟩
    exact .documented act decisionTime event noticeTime decision confirms competent
      written selected notifies afterDecision beforeAdministration

inductive FullOfficeByCanon179p5 (c : ConfirmationCase)
    (time : Instant) : Prop where
  | afterNotice :
      NotifiedConfirmationByCanon179 c time →
      c.contraryLawSurveyComplete →
      c.contraryLaw = none → FullOfficeByCanon179p5 c time

theorem notified_confirmation_confers_full_office_by_default
    (c : ConfirmationCase) (time : Instant)
    (notified : NotifiedConfirmationByCanon179 c time)
    (surveyed : c.contraryLawSurveyComplete)
    (noOtherLaw : c.contraryLaw = none) :
    FullOfficeByCanon179p5 c time :=
  .afterNotice notified surveyed noOtherLaw

theorem unnnoticed_confirmation_cannot_confer_by_canon179p5
    (c : ConfirmationCase) (time : Instant)
    (noNotice : ¬ NotifiedConfirmationByCanon179 c time) :
    ¬ FullOfficeByCanon179p5 c time := by
  intro office
  cases office with
  | afterNotice notified _ _ => exact noNotice notified

end CanonLaw.Stage4.ElectionConfirmation
