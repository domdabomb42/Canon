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

inductive PresiderFailureCause where | justImpediment | dolus | negligence
  deriving DecidableEq

inductive ElectiveRightKind where | election | postulation
  deriving DecidableEq

structure PostulationEligibilityCase where
  election : ElectionCase
  candidate : PhysicalPersonId
  office : OfficeId
  assessmentAt : Instant
  impediment : String
  impedimentPreventsElection : String → PhysicalPersonId → OfficeId → EventId → Instant → Prop
  dispensationPossible : String → PhysicalPersonId → OfficeId → Instant → Prop
  dispensationCustomarilyGranted : String → PhysicalPersonId → OfficeId → Instant → Prop
  electorMayVoteAt : PhysicalPersonId → EventId → OfficeId → Instant → Prop
  electorBelievesMoreSuitable : PhysicalPersonId → PhysicalPersonId → OfficeId → Instant → Prop
  electorPrefers : PhysicalPersonId → PhysicalPersonId → OfficeId → Instant → Prop
  competentPostulationAuthority : SubjectId → EventId → OfficeId → String → Instant → Prop
  contraryLawSurveyComplete : Prop
  contraryPostulationLaw : VersionId → EventId → OfficeId → PhysicalPersonId → Instant → Prop
  ballotPostulates : ActId → PhysicalPersonId → OfficeId → Prop

structure PostulationCase extends PostulationEligibilityCase where
  postulationAct : ActId
  postulationEvent : EventId
  postulationAt : Instant
  postulationOccurred : election.facts.facts.eventOccurred
    postulationEvent postulationAt
  postulationOfElection : EventId → EventId → Prop
  eventLinkedToElection : postulationOfElection postulationEvent
    election.event.id
  actLinkedToEvent : election.facts.actEvent postulationAct = some postulationEvent
  postulationAfterElection : election.event.occurredAt.tick ≤
    postulationAt.tick
  postulationFor : ActId → EventId → PhysicalPersonId → OfficeId → Prop
  actualPostulation : postulationFor postulationAct election.event.id
    candidate office
  tally : PostulationTally
  sameTallyElection : tally.election = election
  sameTallyCandidate : tally.candidate = candidate
  sameTallyOffice : tally.office = office
  postulationFromScrutiny : EventId → EventId → Prop
  actualScrutinyResult : postulationFromScrutiny postulationEvent tally.scrutiny
  postulationAfterScrutiny : tally.scrutinyAt.tick ≤ postulationAt.tick
  assessedAfterPostulation : postulationAt.tick ≤ assessmentAt.tick
  presider : PhysicalPersonId
  presiderAt : PhysicalPersonId → InstitutionId → Instant → Prop
  transmitsPostulationTo : ActId → ActId → SubjectId → OfficeId → PhysicalPersonId → Prop
  competentToConfirm : SubjectId → OfficeId → EventId → Instant → Prop
  competentToDispense : SubjectId → String → PhysicalPersonId → OfficeId → Instant → Prop
  confirmationRequiredBy : VersionId → EventId → OfficeId → Instant → Prop
  confirmationRequirementReviewComplete : Prop
  dispensationCompetenceReviewComplete : SubjectId → Instant → Prop
  petitionForDispensation : ActId → SubjectId → SubjectId → ActId → String → PhysicalPersonId → OfficeId → Prop
  superiorAuthorityAt : SubjectId → SubjectId → Instant → Prop
  submissionClock : PresentationAndElectionTime.UsefulTimeClock
  submissionClockStart : submissionClock.start = postulationAt
  presidingBodyAwareAt : InstitutionId → ActId → Instant → Prop
  presidingBodyAbleAt : InstitutionId → ActId → Instant → Prop
  clockAwareness : ∀ time, submissionClock.awareAt time ↔ presidingBodyAwareAt election.college postulationAct time
  clockAbility : ∀ time, submissionClock.ableAt time ↔ presidingBodyAbleAt election.college postulationAct time
  submissionReviewComplete : Prop
  recipientClassificationComplete : Prop
  failureProofReviewComplete : Prop
  provedPresiderFailureCause : EventId → PresiderFailureCause → PhysicalPersonId → ActId → InstitutionId → EventId → OfficeId → Prop
  authority : SubjectId
  competentToAdmitAt : SubjectId → ActId → EventId → OfficeId → PhysicalPersonId → Instant → Prop
  postulationLegallyPendingAt : ActId → EventId → OfficeId → PhysicalPersonId → Instant → Prop
  decidesPostulation : ActId → ActId → SubjectId → EventId → OfficeId → PhysicalPersonId → PostulationDecision → Prop
  canonicalOfficePostulation : ActId → EventId → OfficeId → PhysicalPersonId → Prop
  admissionOperativeAt : ActId → ActId → String → OfficeId → PhysicalPersonId → Instant → Prop
  admissionNoticeFor : EventId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  admissionNoticeSurveyComplete : Prop
  communicatesPostulationResponse : ActId → ActId → ActId → PhysicalPersonId → PhysicalPersonId → OfficeId → ElectionResponse.ResponseKind → Prop
  responseSurveyComplete : Prop
  responseClock : PresentationAndElectionTime.UsefulTimeClock
  awareOfAdmissionAt : PhysicalPersonId → ActId → Instant → Prop
  ableToRespondAt : PhysicalPersonId → ActId → Instant → Prop
  responseClockAwareness : ∀ time, responseClock.awareAt time ↔ awareOfAdmissionAt candidate postulationAct time
  responseClockAbility : ∀ time, responseClock.ableAt time ↔ ableToRespondAt candidate postulationAct time
  presentedToAuthority : EventId → ActId → ActId → SubjectId → OfficeId → PhysicalPersonId → Prop
  authorityConsentsToRevocation : ActId → SubjectId → ActId → InstitutionId → EventId → OfficeId → Prop
  competentToConsentAt : SubjectId → ActId → EventId → OfficeId → Instant → Prop
  consentReviewComplete : Instant → Prop
  electorsRevoke : ActId → ActId → InstitutionId → EventId → OfficeId → Prop
  authorizedElectoralBodyAct : ActId → InstitutionId → EventId → Instant → Prop

def ElectorMayPostulateByCanon180p1 (c : PostulationEligibilityCase)
    (voter : PhysicalPersonId) (receiver : SubjectId) : Prop :=
  c.impedimentPreventsElection c.impediment c.candidate c.office c.election.event.id c.assessmentAt ∧
  c.dispensationPossible c.impediment c.candidate c.office c.assessmentAt ∧
  c.dispensationCustomarilyGranted c.impediment c.candidate c.office c.assessmentAt ∧
  c.contraryLawSurveyComplete ∧
  (¬ ∃ law, c.contraryPostulationLaw law c.election.event.id c.office c.candidate c.assessmentAt) ∧
  c.electorMayVoteAt voter c.election.event.id c.office c.assessmentAt ∧
  c.electorBelievesMoreSuitable voter c.candidate c.office c.assessmentAt ∧
  c.electorPrefers voter c.candidate c.office c.assessmentAt ∧
  c.competentPostulationAuthority receiver c.election.event.id c.office c.impediment c.assessmentAt

/-- Eligibility to cast a postulating vote. The actual vote, the required
number of votes (c.181), and the postulation itself are separate. -/
def PostulableByCanon180p1 (c : PostulationEligibilityCase) : Prop :=
  ∃ voter receiver, ElectorMayPostulateByCanon180p1 c voter receiver

def ActualPostulatingVoteByCanon180p1 (c : PostulationEligibilityCase)
    (voter : PhysicalPersonId) (receiver : SubjectId) (ballot : ActId) : Prop :=
  ElectorMayPostulateByCanon180p1 c voter receiver ∧ ballot ∈ c.election.ballotActsBy voter ∧
  c.ballotPostulates ballot c.candidate c.office ∧
  ∃ event, c.election.facts.actEvent ballot = some event ∧
    c.election.facts.facts.eventOccurred event c.assessmentAt

theorem noncustomary_dispensation_blocks_canon180_postulation_route
    (c : PostulationEligibilityCase)
    (unusual : ¬ c.dispensationCustomarilyGranted c.impediment c.candidate c.office c.assessmentAt) :
    ¬ PostulableByCanon180p1 c := by
  rintro ⟨voter,receiver,eligible⟩
  exact unusual eligible.2.2.1

structure CommissionerPostulationCase where
  eligibility : PostulationEligibilityCase
  compromise : CanonLaw.Stage4.ElectionCompromise.CompromiseCase
  commissioner : PhysicalPersonId
  sameFacts : compromise.election.facts = eligibility.election.facts
  sameOffice : compromise.transfer.office = eligibility.office
  electionForCompromiseOccasion : EventId → EventId → Prop
  sameOccasion : electionForCompromiseOccasion eligibility.election.event.id compromise.transfer.occasion
  assessmentMatches : compromise.assessmentAt = eligibility.assessmentAt
  expressedPostulationPower : ActId → EventId → OfficeId → Prop

/-- The express authorization concerns the actual original compromise
transfer, not an optional selected legal label or a later postulation act. -/
def CommissionerPostulationAllowedByCanon180p2 (c : CommissionerPostulationCase) : Prop :=
  CanonLaw.Stage4.ElectionCompromise.AuthorizedCompromiseByCanon174p1 c.compromise.transfer ∧
  c.commissioner ∈ c.compromise.transfer.commissioners ∧
  c.compromise.transfer.facultyHeldFromTransferAt c.compromise.transfer.transferAct c.commissioner
    c.compromise.transfer.college c.compromise.transfer.office c.compromise.transfer.occasion c.eligibility.assessmentAt ∧
  c.expressedPostulationPower c.compromise.transfer.transferAct c.compromise.transfer.occasion c.compromise.transfer.office

theorem unexpressed_compromise_cannot_authorize_postulation
    (c : CommissionerPostulationCase)
    (notExpressed : ¬ c.expressedPostulationPower c.compromise.transfer.transferAct
      c.compromise.transfer.occasion c.compromise.transfer.office) :
    ¬ CommissionerPostulationAllowedByCanon180p2 c := fun allowed => notExpressed allowed.2.2.2

def ConfirmationRequiredForPostulation (c : PostulationCase) (time : Instant) : Prop :=
  ∃ source, c.confirmationRequiredBy source c.election.event.id c.office time

def CorrectRecipientByCanon182p1 (c : PostulationCase) (receiver : SubjectId) (time : Instant) : Prop :=
  (ConfirmationRequiredForPostulation c time ∧ c.competentToConfirm receiver c.office c.election.event.id time) ∨
  (c.confirmationRequirementReviewComplete ∧ ¬ ConfirmationRequiredForPostulation c time ∧
    c.competentToDispense receiver c.impediment c.candidate c.office time)

def PostulationSubmissionDutyByCanon182p1 (c : PostulationCase) : Prop :=
  Canon181PostulationHasForce c.tally ∧ c.presiderAt c.presider c.election.college c.postulationAt

def ActualSubmissionByCanon182p1 (c : PostulationCase) (act : ActId) (receiver : SubjectId) (time : Instant) : Prop :=
  (∃ event, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time) ∧
  c.election.facts.facts.participant act (.physical c.presider) .actor ∧
  c.presiderAt c.presider c.election.college time ∧
  c.transmitsPostulationTo act c.postulationAct receiver c.office c.candidate ∧
  c.postulationAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def TimelySubmissionByCanon182p1 (c : PostulationCase) : Prop :=
  ∃ act time receiver, ActualSubmissionByCanon182p1 c act receiver time ∧
    CorrectRecipientByCanon182p1 c receiver time ∧ c.submissionClock.withinDays time 8

/-- A confirming authority lacking dispensing power must seek dispensation
from a superior authority; the president's duty is to transmit to the
correct authority and does not depend on that subsequent performance. -/
def SuperiorDispensationPetitionDutyByCanon182p1 (c : PostulationCase) (receiver : SubjectId) (receivedAt : Instant) : Prop :=
  (∃ act, ActualSubmissionByCanon182p1 c act receiver receivedAt) ∧
  ConfirmationRequiredForPostulation c receivedAt ∧
  c.competentToConfirm receiver c.office c.election.event.id receivedAt ∧
  c.dispensationCompetenceReviewComplete receiver receivedAt ∧
  ¬ c.competentToDispense receiver c.impediment c.candidate c.office receivedAt

def SuperiorDispensationPetitionFulfilledByCanon182p1 (c : PostulationCase) (receiver : SubjectId) (receivedAt : Instant) : Prop :=
  ∃ act event time superior, c.election.facts.actEvent act = some event ∧
    c.election.facts.facts.eventOccurred event time ∧
    c.election.facts.facts.participant act receiver .actor ∧
    c.superiorAuthorityAt superior receiver time ∧
    c.competentToDispense superior c.impediment c.candidate c.office time ∧
    c.petitionForDispensation act receiver superior c.postulationAct c.impediment c.candidate c.office ∧
    receivedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

theorem wrong_recipient_blocks_canon182_submission
    (c : PostulationCase)
    (wrong : ∀ act time receiver, ActualSubmissionByCanon182p1 c act receiver time →
      ¬ CorrectRecipientByCanon182p1 c receiver time) :
    ¬ TimelySubmissionByCanon182p1 c := by
  rintro ⟨act,time,receiver,actual,correct,within⟩
  exact wrong act time receiver actual correct

def PresiderFailureProvedByCanon182p2 (c : PostulationCase) (cause : PresiderFailureCause) : Prop :=
  ∃ proofEvent proofTime, c.election.facts.facts.eventOccurred proofEvent proofTime ∧
    c.postulationAt.tick ≤ proofTime.tick ∧ proofTime.tick ≤ c.assessmentAt.tick ∧
    c.provedPresiderFailureCause proofEvent cause c.presider c.postulationAct c.election.college c.election.event.id c.office

def NullPostulationByCanon182p2 (c : PostulationCase) : Prop :=
  PostulationSubmissionDutyByCanon182p1 c ∧ c.submissionClock.elapsedDays c.assessmentAt 8 ∧
  c.submissionReviewComplete ∧ c.recipientClassificationComplete ∧ ¬ TimelySubmissionByCanon182p1 c

def CollegeLosesRightByCanon182p2 (c : PostulationCase) : Prop :=
  NullPostulationByCanon182p2 c ∧ c.failureProofReviewComplete ∧
  ¬ ∃ cause, PresiderFailureProvedByCanon182p2 c cause

/-- Both elective rights are lost only for the original body and this
identified electoral occasion. This is a local deprivation, not a bar
to any later election or postulation. -/
def CollegeLosesSpecifiedRightByCanon182p2 (c : PostulationCase)
    (college : InstitutionId) (occasion : EventId) (_right : ElectiveRightKind) : Prop :=
  CollegeLosesRightByCanon182p2 c ∧ college = c.election.college ∧ occasion = c.election.event.id

theorem proved_presider_negligence_avoids_college_forfeiture
    (c : PostulationCase)
    (proved : PresiderFailureProvedByCanon182p2 c .negligence) :
    ¬ CollegeLosesRightByCanon182p2 c :=
  fun lost => lost.2.2 ⟨.negligence,proved⟩

theorem late_postulation_remains_null_despite_proved_excuse
    (c : PostulationCase)
    (late : NullPostulationByCanon182p2 c)
    (_excuse : ∃ cause, PresiderFailureProvedByCanon182p2 c cause) :
    NullPostulationByCanon182p2 c := late

/-- No right of the named person derives merely from this postulation.
The claim is source-specific; independent titles and later admission are
not denied by this negative rule. -/
inductive RightFromPostulationAloneByCanon182p3
    (_c : PostulationCase) (_right : CanonLaw.Stage4.Pilot98.RightId) : Prop

theorem postulation_alone_confers_no_office_right
    (c : PostulationCase) (right : CanonLaw.Stage4.Pilot98.RightId) :
    ¬ RightFromPostulationAloneByCanon182p3 c right := by
  intro acquired
  cases acquired

inductive AdmissionObligationFromPostulationAloneByCanon182p3
    (_c : PostulationCase) (_authority : SubjectId) : Prop

def AuthorityNotObligedToAdmitByCanon182p3 (c : PostulationCase)
    (authority : SubjectId) (time : Instant) : Prop :=
  c.competentToAdmitAt authority c.postulationAct c.election.event.id c.office c.candidate time ∧
  ¬ AdmissionObligationFromPostulationAloneByCanon182p3 c authority

theorem mere_postulation_does_not_bind_competent_authority_to_admit
    (c : PostulationCase) (authority : SubjectId) (time : Instant)
    (competent : c.competentToAdmitAt authority c.postulationAct c.election.event.id c.office c.candidate time) :
    AuthorityNotObligedToAdmitByCanon182p3 c authority time := by
  refine ⟨competent,?_⟩
  intro obligation
  cases obligation

/-- The source concerns a postulation made to the competent authority.
Identify the actual legally recognized presentation, distinct from mere
preparation or the dispatch of an incorrectly addressed act. -/
def PostulationMadeToAuthorityByCanon182p4 (c : PostulationCase)
    (send : ActId) (sentAt : Instant) (receiver : SubjectId) (presentation : EventId) (presentedAt : Instant) : Prop :=
  ActualSubmissionByCanon182p1 c send receiver sentAt ∧
  CorrectRecipientByCanon182p1 c receiver sentAt ∧
  c.election.facts.facts.eventOccurred presentation presentedAt ∧
  c.presentedToAuthority presentation send c.postulationAct receiver c.office c.candidate ∧
  sentAt.tick ≤ presentedAt.tick ∧ presentedAt.tick ≤ c.assessmentAt.tick

def ActualRevocationConsentByCanon182p4 (c : PostulationCase)
    (authority : SubjectId) (consent : ActId) (consentedAt : Instant) : Prop :=
  (∃ event, c.election.facts.actEvent consent = some event ∧ c.election.facts.facts.eventOccurred event consentedAt) ∧
  c.election.facts.facts.participant consent authority .actor ∧
  c.competentToConsentAt authority c.postulationAct c.election.event.id c.office consentedAt ∧
  c.authorityConsentsToRevocation consent authority c.postulationAct c.election.college c.election.event.id c.office ∧
  consentedAt.tick ≤ c.assessmentAt.tick

def RevocationPermittedByCanon182p4 (c : PostulationCase) : Prop :=
  ∃ send sentAt receiver presentation presentedAt consent consentedAt,
    PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt ∧
    ActualRevocationConsentByCanon182p4 c receiver consent consentedAt ∧
    presentedAt.tick ≤ consentedAt.tick

def RevocationWithoutConsentForbiddenByCanon182p4 (c : PostulationCase)
    (receiver : SubjectId) (time : Instant) : Prop :=
  (∃ send sentAt presentation presentedAt,
    PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt ∧ presentedAt.tick ≤ time.tick) ∧
  c.consentReviewComplete time ∧ time.tick ≤ c.assessmentAt.tick ∧
  ¬ ∃ consent consentedAt, ActualRevocationConsentByCanon182p4 c receiver consent consentedAt ∧ consentedAt.tick ≤ time.tick

def ActualConsentedRevocationByCanon182p4 (c : PostulationCase) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time) ∧
  c.authorizedElectoralBodyAct act c.election.college c.election.event.id time ∧
  c.electorsRevoke act c.postulationAct c.election.college c.election.event.id c.office ∧
  time.tick ≤ c.assessmentAt.tick ∧
  ∃ send sentAt receiver presentation presentedAt consent consentedAt,
    PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt ∧
    ActualRevocationConsentByCanon182p4 c receiver consent consentedAt ∧
    presentedAt.tick ≤ consentedAt.tick ∧ consentedAt.tick ≤ time.tick

theorem unconsented_postulation_revocation_is_unavailable
    (c : PostulationCase)
    (noConsent : ∀ authority consent consentedAt, ¬ ActualRevocationConsentByCanon182p4 c authority consent consentedAt) :
    ¬ RevocationPermittedByCanon182p4 c := by
  rintro ⟨send,sentAt,receiver,presentation,presentedAt,consent,consentedAt,_,actual,_⟩
  exact noConsent receiver consent consentedAt actual

inductive IdentifiedRevocationByCanon182p4 (c : PostulationCase) : Prop where
  | consented (send : ActId) (sentAt : Instant) (receiver : SubjectId)
      (presentation : EventId) (presentedAt : Instant) (consent : ActId) (consentedAt : Instant) :
      PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt →
      ActualRevocationConsentByCanon182p4 c receiver consent consentedAt →
      presentedAt.tick ≤ consentedAt.tick →
      IdentifiedRevocationByCanon182p4 c

theorem identified_submission_and_consented_revocation_enters_canon182_route
    (c : PostulationCase) (send : ActId) (sentAt : Instant) (receiver : SubjectId)
    (presentation : EventId) (presentedAt : Instant) (consent : ActId) (consentedAt : Instant)
    (made : PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt)
    (actual : ActualRevocationConsentByCanon182p4 c receiver consent consentedAt)
    (after : presentedAt.tick ≤ consentedAt.tick) :
    IdentifiedRevocationByCanon182p4 c :=
  .consented send sentAt receiver presentation presentedAt consent consentedAt made actual after

theorem identified_canon182_revocation_matches_existing_permission
    (c : PostulationCase) :
    IdentifiedRevocationByCanon182p4 c ↔ RevocationPermittedByCanon182p4 c := by
  constructor
  · rintro ⟨send,sentAt,receiver,presentation,presentedAt,consent,consentedAt,made,actual,after⟩
    exact ⟨send,sentAt,receiver,presentation,presentedAt,consent,consentedAt,made,actual,after⟩
  · rintro ⟨send,sentAt,receiver,presentation,presentedAt,consent,consentedAt,made,actual,after⟩
    exact .consented send sentAt receiver presentation presentedAt consent consentedAt made actual after

def ActualDispositionByCanon183 (c : PostulationCase) (act : ActId) (time : Instant)
    (decision : PostulationDecision) : Prop :=
  (∃ event, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time) ∧
  c.election.facts.facts.participant act c.authority .actor ∧
  c.competentToAdmitAt c.authority c.postulationAct c.election.event.id c.office c.candidate time ∧
  c.decidesPostulation act c.postulationAct c.authority c.election.event.id c.office c.candidate decision ∧
  c.postulationLegallyPendingAt c.postulationAct c.election.event.id c.office c.candidate time ∧
  (∃ send sentAt receiver presentation presentedAt,
    PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt ∧ presentedAt.tick ≤ time.tick) ∧
  time.tick ≤ c.assessmentAt.tick

/-- Actual final nonadmission, distinct from still-unresolved silence. -/
def NotAdmittedByCanon183p1 (c : PostulationCase) : Prop :=
  ∃ act time, ActualDispositionByCanon183 c act time .notAdmitted

inductive ElectoralRightReturnsByCanon183p1
    (c : PostulationCase) : Prop where
  | denied : NotAdmittedByCanon183p1 c →
      ElectoralRightReturnsByCanon183p1 c

def ElectoralRightReturnsToByCanon183p1 (c : PostulationCase) (college : InstitutionId) (occasion : EventId) : Prop :=
  ElectoralRightReturnsByCanon183p1 c ∧ college = c.election.college ∧ occasion = c.election.event.id

theorem competent_nonadmission_returns_right_to_college
    (c : PostulationCase) (denied : NotAdmittedByCanon183p1 c) :
    ElectoralRightReturnsByCanon183p1 c := .denied denied

def AdmittedByCanon183p2 (c : PostulationCase) : Prop :=
  ∃ act time, ActualDispositionByCanon183 c act time .admitted

def AdmissionNotificationDutyByCanon183p2 (c : PostulationCase) : Prop :=
  AdmittedByCanon183p2 c

def ActualReceivedAdmissionNoticeByCanon183p2 (c : PostulationCase)
    (admission : ActId) (admittedAt : Instant) (notice : EventId) (noticeTime : Instant) : Prop :=
  ActualDispositionByCanon183 c admission admittedAt .admitted ∧
  c.election.facts.facts.eventOccurred notice noticeTime ∧
  c.admissionNoticeFor notice admission c.postulationAct c.candidate c.office ∧
  admittedAt.tick ≤ noticeTime.tick ∧ noticeTime.tick ≤ c.assessmentAt.tick

def FirstReceivedAdmissionNoticeByCanon183p2 (c : PostulationCase)
    (admission : ActId) (admittedAt : Instant) (notice : EventId) (noticeTime : Instant) : Prop :=
  ActualReceivedAdmissionNoticeByCanon183p2 c admission admittedAt notice noticeTime ∧
  c.admissionNoticeSurveyComplete ∧
  ∀ actualAdmission actualAdmissionAt other when,
    ActualReceivedAdmissionNoticeByCanon183p2 c actualAdmission actualAdmissionAt other when →
      noticeTime.tick ≤ when.tick

def AdmittedAndNotifiedByCanon183p2 (c : PostulationCase) : Prop :=
  ∃ admission admittedAt notice noticeTime,
    ActualReceivedAdmissionNoticeByCanon183p2 c admission admittedAt notice noticeTime

def PostulationResponseDutyByCanon183p2 (c : PostulationCase) : Prop :=
  AdmittedAndNotifiedByCanon183p2 c

def ActualPostulationResponseByCanon183p2 (c : PostulationCase) (admission act : ActId)
    (kind : ElectionResponse.ResponseKind) (time : Instant) : Prop :=
  ∃ event chair, c.election.facts.actEvent act = some event ∧
    c.election.facts.facts.eventOccurred event time ∧
    c.election.facts.facts.participant act (.physical c.candidate) .actor ∧
    c.presiderAt chair c.election.college time ∧
    c.communicatesPostulationResponse act admission c.postulationAct c.candidate chair c.office kind ∧
    time.tick ≤ c.assessmentAt.tick

def TimelyPostulationResponseActByCanon183p2 (c : PostulationCase) (admission act : ActId)
    (kind : ElectionResponse.ResponseKind) (time : Instant) : Prop :=
  ActualPostulationResponseByCanon183p2 c admission act kind time ∧
  ∃ admittedAt notice noticeTime,
    FirstReceivedAdmissionNoticeByCanon183p2 c admission admittedAt notice noticeTime ∧
    c.responseClock.start = noticeTime ∧ c.responseClock.withinDays time 8

def TimelyResponseByCanon183p2 (c : PostulationCase) : Prop :=
  ∃ admission act kind time, TimelyPostulationResponseActByCanon183p2 c admission act kind time

def TimelyAcceptanceByCanon183p2 (c : PostulationCase) : Prop :=
  ∃ admission act time, TimelyPostulationResponseActByCanon183p2 c admission act .accepts time

def AdmittedPostulationWithoutEffectByCanon183p2 (c : PostulationCase) : Prop :=
  (∃ admission admittedAt notice noticeTime,
    FirstReceivedAdmissionNoticeByCanon183p2 c admission admittedAt notice noticeTime ∧
    c.responseClock.start = noticeTime ∧ c.responseClock.elapsedDays c.assessmentAt 8) ∧
  c.responseSurveyComplete ∧ ¬ TimelyResponseByCanon183p2 c

theorem notification_without_timely_response_does_not_establish_acceptance
    (c : PostulationCase) (none : ¬ TimelyResponseByCanon183p2 c) :
    ¬ TimelyAcceptanceByCanon183p2 c := by
  rintro ⟨admission,act,time,accepted⟩
  exact none ⟨admission,act,.accepts,time,accepted⟩

def FirstTimelyAcceptanceByCanon183p3 (c : PostulationCase)
    (admission act : ActId) (time : Instant) : Prop :=
  TimelyPostulationResponseActByCanon183p2 c admission act .accepts time ∧
  c.responseSurveyComplete ∧
  ∀ priorAdmission priorAct priorTime,
    TimelyPostulationResponseActByCanon183p2 c priorAdmission priorAct .accepts priorTime →
      time.tick ≤ priorTime.tick

def AdmittedOfficePostulationTitleByCanon183p3 (c : PostulationCase) (admission : ActId) (time : Instant) : Prop :=
  c.canonicalOfficePostulation c.postulationAct c.election.event.id c.office c.candidate ∧
  c.admissionOperativeAt admission c.postulationAct c.impediment c.office c.candidate time

inductive FullOfficeByCanon183p3 (c : PostulationCase)
    (time : Instant) : Prop where
  | accepted (admission act : ActId) :
      FirstTimelyAcceptanceByCanon183p3 c admission act time →
      AdmittedOfficePostulationTitleByCanon183p3 c admission time →
      FullOfficeByCanon183p3 c time

theorem admitted_postulation_accepted_on_time_confers_full_office
    (c : PostulationCase) (time : Instant) (admission act : ActId)
    (atTime : FirstTimelyAcceptanceByCanon183p3 c admission act time)
    (title : AdmittedOfficePostulationTitleByCanon183p3 c admission time) :
    FullOfficeByCanon183p3 c time :=
  .accepted admission act atTime title

end CanonLaw.Stage4.PostulationProcedure
