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
  suitabilityFacts : suitability.facts = accepted.election.facts
  foundSuitableFor : ActId → SubjectId → PhysicalPersonId → EventId → OfficeId → Prop
  electionAccordingToLaw : EventId → PhysicalPersonId → OfficeId → Prop
  deniesConfirmationFor : ActId → EventId → OfficeId → PhysicalPersonId → Prop
  assessmentAt : Instant
  assessedAfterAcceptance : accepted.acceptanceEvent.occurredAt.tick ≤ assessmentAt.tick
  authorizedAgentAt : SubjectId → PhysicalPersonId → EventId → Instant → Prop
  seeksConfirmation : ActId → EventId → OfficeId → SubjectId → Prop
  competentForResultAt : SubjectId → EventId → OfficeId → Instant → Prop
  requestSurveyComplete : Prop
  impedimentSurveyComplete : Prop
  requestClock : PresentationAndElectionTime.UsefulTimeClock
  requestClockStart : requestClock.start = accepted.acceptanceEvent.occurredAt
  awareOfRightAt : PhysicalPersonId → EventId → Instant → Prop
  ableToSeekConfirmationAt : PhysicalPersonId → EventId → Instant → Prop
  clockAwareness : ∀ t, requestClock.awareAt t ↔ awareOfRightAt accepted.person accepted.resultEvent t
  clockAbility : ∀ t, requestClock.ableAt t ↔ ableToSeekConfirmationAt accepted.person accepted.resultEvent t
  provedPreventedTimelyRequestByJustImpediment : EventId → PhysicalPersonId → EventId → OfficeId → Instant → Instant → Prop
  confirmsResultFor : ActId → EventId → OfficeId → PhysicalPersonId → Prop
  givenInWriting : ActId → ActId → EventId → OfficeId → PhysicalPersonId → Prop
  noticeOfConfirmationFor : EventId → PhysicalPersonId → ActId → EventId → OfficeId → Prop
  legallyRecognizedConfirmationNotice : EventId → ActId → EventId → OfficeId → PhysicalPersonId → Prop
  confirmationNoticeReviewComplete : Instant → Prop
  contraryOfficeAcquisitionLaw : VersionId → EventId → OfficeId → PhysicalPersonId → Instant → Prop
  contraryLawSurveyComplete : Instant → Prop
  rightToOfficeSubsistsAt : EventId → OfficeId → PhysicalPersonId → Instant → Prop
  administrationAct : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  spiritualMatter : ActId → Prop
  temporalMatter : ActId → Prop

def ConfirmationRequestDutyByCanon179p1 (c : ConfirmationCase) : Prop :=
  c.accepted.confirmationRequired ∧ c.accepted.response.responseSurveyComplete ∧
  ¬ ∃ time, ElectionResponse.NonacceptanceAtByCanon177p2 c.accepted.response time ∧
    time.tick ≤ c.accepted.acceptanceEvent.occurredAt.tick

def ActualConfirmationRequestByCanon179p1 (c : ConfirmationCase) (act : ActId) (time : Instant) : Prop :=
  ∃ actor event, c.accepted.election.facts.actEvent act = some event ∧
    c.accepted.election.facts.facts.eventOccurred event time ∧
    c.accepted.election.facts.facts.participant act actor .actor ∧
    (actor = .physical c.accepted.person ∨ c.authorizedAgentAt actor c.accepted.person c.accepted.resultEvent time) ∧
    c.seeksConfirmation act c.accepted.resultEvent c.accepted.office c.competentAuthority ∧
    c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time ∧
    c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def TimelyConfirmationRequestByCanon179p1 (c : ConfirmationCase) : Prop :=
  ∃ act time, ActualConfirmationRequestByCanon179p1 c act time ∧ c.requestClock.withinDays time 8

/-- Evidence of just impediment identifies an actual proof event, person,
election, office and the interval during which seeking was prevented. -/
def JustImpedimentProvedByCanon179p1 (c : ConfirmationCase) : Prop :=
  ∃ proofEvent proofTime preventedFrom preventedUntil,
    c.accepted.election.facts.facts.eventOccurred proofEvent proofTime ∧
    proofTime.tick ≤ c.assessmentAt.tick ∧
    c.accepted.acceptanceEvent.occurredAt.tick ≤ preventedFrom.tick ∧
    preventedFrom.tick ≤ preventedUntil.tick ∧ preventedUntil.tick ≤ proofTime.tick ∧
    c.requestClock.withinDays preventedFrom 8 ∧
    c.provedPreventedTimelyRequestByJustImpediment proofEvent c.accepted.person c.accepted.resultEvent c.accepted.office preventedFrom preventedUntil

def DeprivedOfElectionRightsByCanon179p1 (c : ConfirmationCase) : Prop :=
  ConfirmationRequestDutyByCanon179p1 c ∧
  c.requestClock.elapsedDays c.assessmentAt 8 ∧
  c.requestSurveyComplete ∧ ¬ TimelyConfirmationRequestByCanon179p1 c ∧
  c.impedimentSurveyComplete ∧ ¬ JustImpedimentProvedByCanon179p1 c

theorem just_impediment_blocks_canon179_deprivation
    (c : ConfirmationCase) (proved : JustImpedimentProvedByCanon179p1 c) :
    ¬ DeprivedOfElectionRightsByCanon179p1 c := fun deprived => deprived.2.2.2.2.2 proved

theorem no_request_without_proved_impediment_forfeits_rights
    (c : ConfirmationCase)
    (duty : ConfirmationRequestDutyByCanon179p1 c)
    (elapsed : c.requestClock.elapsedDays c.assessmentAt 8)
    (requestReview : c.requestSurveyComplete) (none : ¬ TimelyConfirmationRequestByCanon179p1 c)
    (impedimentReview : c.impedimentSurveyComplete) (noImpediment : ¬ JustImpedimentProvedByCanon179p1 c) :
    DeprivedOfElectionRightsByCanon179p1 c := ⟨duty,elapsed,requestReview,none,impedimentReview,noImpediment⟩

def ActualSuitabilityFindingByCanon179p2 (c : ConfirmationCase) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.accepted.election.facts.actEvent act = some event ∧
    c.accepted.election.facts.facts.eventOccurred event time) ∧
  c.accepted.election.facts.facts.participant act c.competentAuthority .actor ∧
  c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time ∧
  c.foundSuitableFor act c.competentAuthority c.accepted.person c.accepted.resultEvent c.accepted.office ∧
  c.suitability.assessmentTime = time ∧ PromotableByCanon149p1 c.suitability ∧
  c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick

def MustNotDenyAtByCanon179p2 (c : ConfirmationCase) (time : Instant) : Prop :=
  c.accepted.confirmationRequired ∧
  c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time ∧
  (∃ act findingTime, ActualSuitabilityFindingByCanon179p2 c act findingTime ∧ findingTime.tick ≤ time.tick) ∧
  c.electionAccordingToLaw c.accepted.resultEvent c.accepted.person c.accepted.office ∧
  time.tick ≤ c.assessmentAt.tick

def MustNotDenyByCanon179p2 (c : ConfirmationCase) : Prop :=
  MustNotDenyAtByCanon179p2 c c.assessmentAt

def ActualDenialByCanon179p2 (c : ConfirmationCase) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.accepted.election.facts.actEvent act = some event ∧
    c.accepted.election.facts.facts.eventOccurred event time) ∧
  c.accepted.election.facts.facts.participant act c.competentAuthority .actor ∧
  c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time ∧
  c.deniesConfirmationFor act c.accepted.resultEvent c.accepted.office c.accepted.person ∧
  c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def DenialViolatesCanon179p2 (c : ConfirmationCase) : Prop :=
  ∃ act time, MustNotDenyAtByCanon179p2 c time ∧ ActualDenialByCanon179p2 c act time

theorem suitability_and_lawful_election_bar_denial
    (c : ConfirmationCase) (act : ActId) (findingTime : Instant)
    (finding : ActualSuitabilityFindingByCanon179p2 c act findingTime)
    (before : findingTime.tick ≤ c.assessmentAt.tick)
    (competent : c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office c.assessmentAt)
    (lawful : c.electionAccordingToLaw c.accepted.resultEvent c.accepted.person c.accepted.office) :
    MustNotDenyByCanon179p2 c :=
  ⟨c.confirmationRequired,competent,⟨act,findingTime,finding,before⟩,lawful,Nat.le_refl _⟩

theorem denying_suitable_lawful_election_violates_canon179
    (c : ConfirmationCase) (act : ActId) (time : Instant)
    (prohibited : MustNotDenyAtByCanon179p2 c time)
    (actual : ActualDenialByCanon179p2 c act time) : DenialViolatesCanon179p2 c :=
  ⟨act,time,prohibited,actual⟩

def ActualConfirmationByCanon179p3 (c : ConfirmationCase) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.accepted.election.facts.actEvent act = some event ∧
    c.accepted.election.facts.facts.eventOccurred event time) ∧
  c.accepted.election.facts.facts.participant act c.competentAuthority .actor ∧
  c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time ∧
  c.confirmsResultFor act c.accepted.resultEvent c.accepted.office c.accepted.person ∧
  c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def WrittenFormOfConfirmationByCanon179p3 (c : ConfirmationCase) (act : ActId) (givenAt : Instant) : Prop :=
  ∃ instrument event, c.accepted.election.facts.actEvent instrument = some event ∧
    c.accepted.election.facts.facts.eventOccurred event givenAt ∧
    c.givenInWriting instrument act c.accepted.resultEvent c.accepted.office c.accepted.person

def DutyToGiveConfirmationInWritingByCanon179p3 (c : ConfirmationCase) (act : ActId) (time : Instant) : Prop :=
  ActualConfirmationByCanon179p3 c act time

/-- Compliance of all actual confirmation acts with their writing duty. -/
def ConfirmationWritingDutyByCanon179p3 (c : ConfirmationCase) : Prop :=
  ∀ act time, DutyToGiveConfirmationInWritingByCanon179p3 c act time →
    WrittenFormOfConfirmationByCanon179p3 c act time

def WrittenConfirmationByCanon179p3 (c : ConfirmationCase) : Prop :=
  ∃ act time, ActualConfirmationByCanon179p3 c act time ∧ WrittenFormOfConfirmationByCanon179p3 c act time

theorem oral_confirmation_does_not_meet_writing_duty
    (c : ConfirmationCase) (act : ActId) (time : Instant)
    (actual : ActualConfirmationByCanon179p3 c act time)
    (oral : ¬ WrittenFormOfConfirmationByCanon179p3 c act time) :
    ¬ ConfirmationWritingDutyByCanon179p3 c := fun duty => oral (duty act time actual)

/-- Recognition of an actual intimation is a legal premise. C.179 §3
imposes writing, but does not itself say that every orally given
confirmation is invalid. Do not infer absence of notice solely from the
absence of evidence of written form. -/
def ActualNotificationByCanon179 (c : ConfirmationCase) (act : ActId) (decisionTime : Instant)
    (event : EventId) (noticeTime : Instant) : Prop :=
  ActualConfirmationByCanon179p3 c act decisionTime ∧
  c.accepted.election.facts.facts.eventOccurred event noticeTime ∧
  c.noticeOfConfirmationFor event c.accepted.person act c.accepted.resultEvent c.accepted.office ∧
  c.legallyRecognizedConfirmationNotice event act c.accepted.resultEvent c.accepted.office c.accepted.person ∧
  decisionTime.tick ≤ noticeTime.tick ∧ noticeTime.tick ≤ c.assessmentAt.tick

def NotifiedConfirmationByCanon179 (c : ConfirmationCase) (time : Instant) : Prop :=
  ∃ act decisionTime event, ActualNotificationByCanon179 c act decisionTime event time

def AdministrationForbiddenByCanon179p4 (c : ConfirmationCase) (time : Instant) : Prop :=
  c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person ∧
  c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick ∧
  c.confirmationNoticeReviewComplete time ∧
  ¬ ∃ notifiedAt, NotifiedConfirmationByCanon179 c notifiedAt ∧ notifiedAt.tick ≤ time.tick

def ActualAdministrationByCanon179p4 (c : ConfirmationCase) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.accepted.election.facts.actEvent act = some event ∧
    c.accepted.election.facts.facts.eventOccurred event time) ∧
  c.accepted.election.facts.facts.participant act (.physical c.accepted.person) .actor ∧
  c.administrationAct act c.accepted.person c.accepted.office time ∧
  (c.spiritualMatter act ∨ c.temporalMatter act)

inductive NullAdministrationByCanon179p4 (c : ConfirmationCase)
    (act : ActId) (time : Instant) : Prop where
  | beforeNotice :
      ActualAdministrationByCanon179p4 c act time →
      AdministrationForbiddenByCanon179p4 c time →
      NullAdministrationByCanon179p4 c act time

/-- This is absence of the specific pre-intimation bar; general authority
to administer and actual possession remain independently established. -/
def MayAdministerByCanon179p4 (c : ConfirmationCase) (time : Instant) : Prop :=
  c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person ∧
  ∃ noticeTime, NotifiedConfirmationByCanon179 c noticeTime ∧ noticeTime.tick ≤ time.tick

theorem administration_before_confirmation_notice_is_null
    (c : ConfirmationCase) (act : ActId) (time : Instant)
    (administers : ActualAdministrationByCanon179p4 c act time)
    (before : AdministrationForbiddenByCanon179p4 c time) :
    NullAdministrationByCanon179p4 c act time :=
  .beforeNotice administers before

theorem absence_of_notice_blocks_administration_permission
    (c : ConfirmationCase) (time : Instant)
    (noNotice : ∀ noticeTime, ¬ NotifiedConfirmationByCanon179 c noticeTime) :
    ¬ MayAdministerByCanon179p4 c time := by
  rintro ⟨_,noticeTime,notified,_⟩
  exact noNotice noticeTime notified

inductive IdentifiedAdministrationNoticeByCanon179p4
    (c : ConfirmationCase) (time : Instant) : Prop where
  | documented (act : ActId) (decisionTime : Instant) (event : EventId) (noticeTime : Instant) :
      c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person →
      ActualNotificationByCanon179 c act decisionTime event noticeTime →
      noticeTime.tick ≤ time.tick →
      IdentifiedAdministrationNoticeByCanon179p4 c time

theorem identified_written_confirmation_notice_opens_administration_route
    (c : ConfirmationCase) (time : Instant)
    (act : ActId) (decisionTime : Instant) (event : EventId) (noticeTime : Instant)
    (title : c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person)
    (notified : ActualNotificationByCanon179 c act decisionTime event noticeTime)
    (_written : WrittenFormOfConfirmationByCanon179p3 c act decisionTime)
    (beforeAdministration : noticeTime.tick ≤ time.tick) :
    IdentifiedAdministrationNoticeByCanon179p4 c time :=
  .documented act decisionTime event noticeTime title notified beforeAdministration

theorem identified_canon179_notice_matches_existing_administration_prerequisite
    (c : ConfirmationCase) (time : Instant) :
    IdentifiedAdministrationNoticeByCanon179p4 c time ↔ MayAdministerByCanon179p4 c time := by
  constructor
  · rintro ⟨act,decisionTime,event,noticeTime,title,notified,before⟩
    exact ⟨title,noticeTime,⟨act,decisionTime,event,notified⟩,before⟩
  · rintro ⟨title,noticeTime,⟨act,decisionTime,event,notified⟩,before⟩
    exact .documented act decisionTime event noticeTime title notified before

def FirstConfirmationNoticeByCanon179p5 (c : ConfirmationCase) (time : Instant) : Prop :=
  NotifiedConfirmationByCanon179 c time ∧
  c.confirmationNoticeReviewComplete time ∧
  ∀ earlier, NotifiedConfirmationByCanon179 c earlier → time.tick ≤ earlier.tick

def DefaultOfficeAcquisitionByCanon179p5 (c : ConfirmationCase) (time : Instant) : Prop :=
  c.contraryLawSurveyComplete time ∧
  ¬ ∃ source, c.contraryOfficeAcquisitionLaw source c.accepted.resultEvent c.accepted.office c.accepted.person time

inductive FullOfficeByCanon179p5 (c : ConfirmationCase)
    (time : Instant) : Prop where
  | afterNotice :
      FirstConfirmationNoticeByCanon179p5 c time →
      AcceptedElectionTitleByCanon178 c.accepted →
      c.rightToOfficeSubsistsAt c.accepted.resultEvent c.accepted.office c.accepted.person time →
      DefaultOfficeAcquisitionByCanon179p5 c time →
      FullOfficeByCanon179p5 c time

theorem notified_confirmation_confers_full_office_by_default
    (c : ConfirmationCase) (time : Instant)
    (notified : FirstConfirmationNoticeByCanon179p5 c time)
    (title : AcceptedElectionTitleByCanon178 c.accepted)
    (subsisting : c.rightToOfficeSubsistsAt c.accepted.resultEvent c.accepted.office c.accepted.person time)
    (default : DefaultOfficeAcquisitionByCanon179p5 c time) :
    FullOfficeByCanon179p5 c time :=
  .afterNotice notified title subsisting default

theorem unnnoticed_confirmation_cannot_confer_by_canon179p5
    (c : ConfirmationCase) (time : Instant)
    (noNotice : ¬ NotifiedConfirmationByCanon179 c time) :
    ¬ FullOfficeByCanon179p5 c time := by
  intro office
  cases office with
  | afterNotice notified _ _ _ => exact noNotice notified.1

end CanonLaw.Stage4.ElectionConfirmation
