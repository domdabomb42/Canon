import CanonLaw.Stage4.ElectionCompromise
import CanonLaw.Stage4.ElectionResponse

/-! Cc.180, 182–183, local witness in
`data/processed/reconciled-candidate-inventory.json`. The impediment,
votes, submission, dispensation authority, admission and response are kept
separate for one postulation. -/
namespace CanonLaw.Stage4.PostulationProcedure

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

inductive PostulationDecision where | admitted | notAdmitted
  deriving DecidableEq

structure PostulationCase where
  election : ElectionCase
  candidate : PhysicalPersonId
  office : OfficeId
  impediment : String
  canonicalImpediment : PhysicalPersonId → OfficeId → String → Prop
  actualImpediment : canonicalImpediment candidate office impediment
  dispensationPossible : String → Prop
  dispensationCustomarilyGranted : String → Prop
  electorBelievesMoreSuitable : PhysicalPersonId → PhysicalPersonId → Prop
  ballotPostulates : ActId → PhysicalPersonId → Prop
  ballotChoiceCoherent : ∀ voter ballot,
    ballot ∈ election.ballotActsBy voter →
      ballotPostulates ballot candidate →
      electorBelievesMoreSuitable voter candidate
  postulationAct : ActId
  postulationEvent : EventId
  postulationAt : Instant
  postulationOccurred : election.facts.facts.eventOccurred
    postulationEvent postulationAt
  postulationOfElection : EventId → EventId → Prop
  eventLinkedToElection : postulationOfElection postulationEvent
    election.event.id
  postulationActEvent : ActId → EventId → Prop
  actLinkedToEvent : postulationActEvent postulationAct postulationEvent
  postulationAfterElection : election.event.occurredAt.tick ≤
    postulationAt.tick
  postulationFor : ActId → EventId → PhysicalPersonId → OfficeId → Prop
  actualPostulation : postulationFor postulationAct election.event.id
    candidate office
  lawProvidesOtherwise : Prop
  compromise : Option CanonLaw.Stage4.ElectionCompromise.CompromiseCase
  compromiseElection : ∀ c, compromise = some c → c.election = election
  expressedPermissionInCompromise : ActId → Prop
  presider : PhysicalPersonId
  submission : Option (ActId × Instant × SubjectId)
  submissionActor : ∀ act time receiver,
    submission = some (act, time, receiver) →
      election.facts.facts.participant act (.physical presider) .actor
  transmitsPostulation : ActId → ActId → Prop
  competentToConfirm : SubjectId → OfficeId → Prop
  competentToDispense : SubjectId → String → Prop
  petitionToSuperior : ActId → SubjectId → Prop
  confirmationRequired : Prop
  usefulDaysFromPostulation : Instant → Nat
  justImpedimentOfPresiderProved : Prop
  maliceOfPresiderProved : Prop
  negligenceOfPresiderProved : Prop
  authority : SubjectId
  decision : Option (ActId × Instant × PostulationDecision)
  decisionBy : ActId → SubjectId → Prop
  decisionOf : ActId → ActId → Prop
  notification : Option (EventId × Instant)
  notificationOccurred : ∀ event time,
    notification = some (event, time) →
      election.facts.facts.eventOccurred event time
  notifiesCandidate : EventId → PhysicalPersonId → Prop
  response : Option (ActId × Instant × Bool)
  responseActor : ∀ act time choice,
    response = some (act, time, choice) →
      election.facts.facts.participant act (.physical candidate) .actor
  responseToPostulation : ActId → ActId → Prop
  usefulDaysFromNotice : Instant → Nat
  revocation : Option ActId
  electorsRevoke : ActId → ActId → Prop
  authorityConsentsToRevocation : SubjectId → ActId → Prop

def PostulableByCanon180p1 (c : PostulationCase) : Prop :=
  c.dispensationPossible c.impediment ∧
  c.dispensationCustomarilyGranted c.impediment ∧
  ¬ c.lawProvidesOtherwise ∧
  ∃ voter ballot,
    c.election.member voter c.election.college ∧
    ballot ∈ c.election.ballotActsBy voter ∧
    c.ballotPostulates ballot c.candidate ∧
    c.electorBelievesMoreSuitable voter c.candidate

theorem noncustomary_dispensation_blocks_canon180_postulation_route
    (c : PostulationCase)
    (unusual : ¬ c.dispensationCustomarilyGranted c.impediment) :
    ¬ PostulableByCanon180p1 c := by
  intro postulable
  exact unusual postulable.2.1

def CommissionerPostulationAllowedByCanon180p2
    (c : PostulationCase) : Prop :=
  ∀ agreement, c.compromise = some agreement →
    c.expressedPermissionInCompromise c.postulationAct

theorem unexpressed_compromise_cannot_authorize_postulation
    (c : PostulationCase)
    (agreement : CanonLaw.Stage4.ElectionCompromise.CompromiseCase)
    (selected : c.compromise = some agreement)
    (notExpressed : ¬ c.expressedPermissionInCompromise c.postulationAct) :
    ¬ CommissionerPostulationAllowedByCanon180p2 c := by
  intro allowed
  exact notExpressed (allowed agreement selected)

def CorrectRecipientByCanon182p1
    (c : PostulationCase) (act : ActId) (receiver : SubjectId) : Prop :=
  (c.confirmationRequired ∧
    c.competentToConfirm receiver c.office ∧
    (c.competentToDispense receiver c.impediment ∨
      (¬ c.competentToDispense receiver c.impediment ∧
        c.petitionToSuperior act receiver))) ∨
  (¬ c.confirmationRequired ∧
    c.competentToDispense receiver c.impediment)

def TimelySubmissionByCanon182p1 (c : PostulationCase) : Prop :=
  ∃ act time receiver,
    c.submission = some (act, time, receiver) ∧
    c.transmitsPostulation act c.postulationAct ∧
    CorrectRecipientByCanon182p1 c act receiver ∧
    c.postulationAt.tick ≤ time.tick ∧
    c.usefulDaysFromPostulation time ≤ 8

theorem wrong_recipient_blocks_canon182_submission
    (c : PostulationCase)
    (wrong : ∀ act time receiver,
      c.submission = some (act, time, receiver) →
      ¬ CorrectRecipientByCanon182p1 c act receiver) :
    ¬ TimelySubmissionByCanon182p1 c := by
  intro timely
  rcases timely with ⟨act, time, receiver, selected, _, correct, _, _⟩
  exact wrong act time receiver selected correct

def NullPostulationByCanon182p2 (c : PostulationCase) : Prop :=
  ¬ TimelySubmissionByCanon182p1 c

def CollegeLosesRightByCanon182p2 (c : PostulationCase) : Prop :=
  NullPostulationByCanon182p2 c ∧
  ¬ c.justImpedimentOfPresiderProved ∧
  ¬ c.maliceOfPresiderProved ∧
  ¬ c.negligenceOfPresiderProved

theorem proved_presider_negligence_avoids_college_forfeiture
    (c : PostulationCase)
    (proved : c.negligenceOfPresiderProved) :
    ¬ CollegeLosesRightByCanon182p2 c := by
  intro lost
  exact lost.2.2.2 proved

theorem late_postulation_remains_null_despite_proved_excuse
    (c : PostulationCase)
    (late : ¬ TimelySubmissionByCanon182p1 c)
    (_excuse : c.justImpedimentOfPresiderProved ∨
      c.maliceOfPresiderProved ∨ c.negligenceOfPresiderProved) :
    NullPostulationByCanon182p2 c := late

/-- Postulation alone supplies no right; admission and acceptance have
separate effects below. -/
inductive RightFromPostulationAloneByCanon182p3
    (_c : PostulationCase) : Prop

theorem postulation_alone_confers_no_office_right
    (c : PostulationCase) :
    ¬ RightFromPostulationAloneByCanon182p3 c := by
  intro right
  cases right

def RevocationPermittedByCanon182p4 (c : PostulationCase) : Prop :=
  (∃ send time receiver,
    c.submission = some (send, time, receiver) ∧
    CorrectRecipientByCanon182p1 c send receiver) ∧
  ∃ act, c.revocation = some act ∧
    c.electorsRevoke act c.postulationAct ∧
    c.authorityConsentsToRevocation c.authority act

theorem unconsented_postulation_revocation_is_unavailable
    (c : PostulationCase)
    (noConsent : ∀ act, ¬ c.authorityConsentsToRevocation c.authority act) :
    ¬ RevocationPermittedByCanon182p4 c := by
  intro permitted
  rcases permitted.2 with ⟨act, _, _, consent⟩
  exact noConsent act consent

inductive IdentifiedRevocationByCanon182p4 (c : PostulationCase) : Prop where
  | consented (send : ActId) (time : Instant) (receiver : SubjectId)
      (act : ActId) :
      c.submission = some (send, time, receiver) →
      CorrectRecipientByCanon182p1 c send receiver →
      c.revocation = some act →
      c.electorsRevoke act c.postulationAct →
      c.authorityConsentsToRevocation c.authority act →
      IdentifiedRevocationByCanon182p4 c

theorem identified_submission_and_consented_revocation_enters_canon182_route
    (c : PostulationCase) (send : ActId) (time : Instant)
    (receiver : SubjectId) (act : ActId)
    (submitted : c.submission = some (send, time, receiver))
    (recipient : CorrectRecipientByCanon182p1 c send receiver)
    (selected : c.revocation = some act)
    (revoked : c.electorsRevoke act c.postulationAct)
    (consent : c.authorityConsentsToRevocation c.authority act) :
    IdentifiedRevocationByCanon182p4 c :=
  .consented send time receiver act submitted recipient selected revoked consent

theorem identified_canon182_revocation_matches_existing_permission
    (c : PostulationCase) :
    IdentifiedRevocationByCanon182p4 c ↔ RevocationPermittedByCanon182p4 c := by
  constructor
  · intro witness
    cases witness with
    | consented send time receiver act submitted recipient selected revoked consent =>
        exact ⟨⟨send, time, receiver, submitted, recipient⟩,
          ⟨act, selected, revoked, consent⟩⟩
  · rintro ⟨⟨send, time, receiver, submitted, recipient⟩,
      ⟨act, selected, revoked, consent⟩⟩
    exact .consented send time receiver act submitted recipient selected revoked consent

def NotAdmittedByCanon183p1 (c : PostulationCase) : Prop :=
  ∃ act time, c.decision = some (act, time, .notAdmitted) ∧
    c.decisionBy act c.authority ∧
    c.decisionOf act c.postulationAct

inductive ElectoralRightReturnsByCanon183p1
    (c : PostulationCase) : Prop where
  | denied : NotAdmittedByCanon183p1 c →
      ElectoralRightReturnsByCanon183p1 c

theorem competent_nonadmission_returns_right_to_college
    (c : PostulationCase) (denied : NotAdmittedByCanon183p1 c) :
    ElectoralRightReturnsByCanon183p1 c := .denied denied

def AdmittedByCanon183p2 (c : PostulationCase) : Prop :=
  ∃ act time, c.decision = some (act, time, .admitted) ∧
    c.decisionBy act c.authority ∧
    c.decisionOf act c.postulationAct

def AdmittedAndNotifiedByCanon183p2 (c : PostulationCase) : Prop :=
  AdmittedByCanon183p2 c ∧
  ∃ event time, c.notification = some (event, time) ∧
    c.notifiesCandidate event c.candidate

def TimelyResponseByCanon183p2 (c : PostulationCase) : Prop :=
  AdmittedAndNotifiedByCanon183p2 c ∧
  ∃ event noticeTime act responseTime choice,
    c.notification = some (event, noticeTime) ∧
    c.response = some (act, responseTime, choice) ∧
    c.responseToPostulation act c.postulationAct ∧
    noticeTime.tick ≤ responseTime.tick ∧
    c.usefulDaysFromNotice responseTime ≤ 8

def TimelyAcceptanceByCanon183p2 (c : PostulationCase) : Prop :=
  AdmittedAndNotifiedByCanon183p2 c ∧
  ∃ event noticeTime act responseTime,
    c.notification = some (event, noticeTime) ∧
    c.response = some (act, responseTime, true) ∧
    c.responseToPostulation act c.postulationAct ∧
    noticeTime.tick ≤ responseTime.tick ∧
    c.usefulDaysFromNotice responseTime ≤ 8

theorem notification_without_timely_response_does_not_establish_acceptance
    (c : PostulationCase) (none : c.response = none) :
    ¬ TimelyAcceptanceByCanon183p2 c := by
  intro accepted
  rcases accepted.2 with ⟨_, _, act, responseTime, _, selected, _, _, _⟩
  rw [none] at selected
  cases selected

inductive FullOfficeByCanon183p3 (c : PostulationCase)
    (time : Instant) : Prop where
  | accepted : TimelyAcceptanceByCanon183p2 c →
      (∃ act, c.response = some (act, time, true)) →
      FullOfficeByCanon183p3 c time

theorem admitted_postulation_accepted_on_time_confers_full_office
    (c : PostulationCase) (time : Instant)
    (accepted : TimelyAcceptanceByCanon183p2 c)
    (act : ActId) (atTime : c.response = some (act, time, true)) :
    FullOfficeByCanon183p3 c time :=
  .accepted accepted ⟨act, atTime⟩

end CanonLaw.Stage4.PostulationProcedure
