import CanonLaw.Stage4.SimpleOfficeNorms
import CanonLaw.Stage4.TimeComputation

/-! C.189 §§1–4, local witness in
`data/processed/reconciled-candidate-inventory.json`. The resignation act,
acceptance, communication, revocation and any later title are separate. -/
namespace CanonLaw.Stage4.OfficeResignationProcedure

open CanonLaw.Ontology

inductive ResignationForm where | writing | oral deriving DecidableEq

inductive AcceptanceEffectReading where | onAcceptance | onNotification | deferred
  deriving DecidableEq, Repr

structure OfficeResignationProcedure where
  facts : FactualModel
  holder : PhysicalPersonId
  office : OfficeId
  resignedAt : Instant
  resignationAct : ActId
  actor : facts.participant resignationAct (.physical holder) .actor
  holdsAtResignation : facts.officeHeld holder office resignedAt
  actualResignation : SimpleOfficeNorms.ResignationCase
  sameFacts : actualResignation.facts.facts = facts
  sameHolder : actualResignation.person = holder
  sameOffice : actualResignation.office = office
  sameAct : actualResignation.act = resignationAct
  sameTime : actualResignation.instant = resignedAt
  provisionAuthority : SubjectId
  competentForProvision : SubjectId → OfficeId → Instant → Prop
  madeToAuthority : ActId → ActId → PhysicalPersonId → OfficeId → SubjectId → Instant → Prop
  form : ResignationForm
  actualForm : ActId → ResignationForm → Prop
  formRecorded : actualForm resignationAct form
  written : ActId → Prop
  witnessedActualOralResignation : PhysicalPersonId → EventId → ActId → Instant → Prop
  assessmentAt : Instant
  assessedAfterResignation : resignedAt.tick ≤ assessmentAt.tick
  causeReviewComplete : Prop
  proportionateCauseFor : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  acceptsResignation : ActId → ActId → ActId → SubjectId → PhysicalPersonId → OfficeId → Prop
  acceptanceRequirementBy : VersionId → ActId → OfficeId → Instant → Prop
  acceptanceRequirementReviewComplete : Prop
  acceptanceReviewComplete : Prop
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  calendarVerified : Prop
  defectReviewComplete : Prop
  resignationLegallyLiveAt : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  acceptanceEffectReading : ActId → AcceptanceEffectReading
  acceptanceEffectRuleEstablished : ActId → ActId → OfficeId → AcceptanceEffectReading → Prop
  noticeOfAcceptance : EventId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  acceptanceNoticeReviewComplete : Prop
  lawfulDeferredEffectOf : ActId → ActId → OfficeId → Instant → Prop
  communicationByHolder : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  lawfulCommunication : ActId → ActId → SubjectId → Instant → Prop
  communicationReviewComplete : Prop
  effectReviewCompleteThrough : Instant → Prop
  revocationOfResignation : ActId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  newCanonicalProvision : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop

def ResignationMadeToProperAuthorityByCanon189p1 (c : OfficeResignationProcedure) : Prop :=
  c.competentForProvision c.provisionAuthority c.office c.resignedAt ∧
  c.madeToAuthority c.resignationAct c.actualResignation.tenure c.holder c.office c.provisionAuthority c.resignedAt

def OralResignationWithTwoWitnessesByCanon189p1 (c : OfficeResignationProcedure) : Prop :=
  ∃ first second, first ≠ second ∧
    c.witnessedActualOralResignation first c.actualResignation.actualEvent c.resignationAct c.resignedAt ∧
    c.witnessedActualOralResignation second c.actualResignation.actualEvent c.resignationAct c.resignedAt

def FormValidByCanon189p1 (c : OfficeResignationProcedure) : Prop :=
  ResignationMadeToProperAuthorityByCanon189p1 c ∧
  (match c.form with
   | .writing => c.written c.resignationAct
   | .oral => OralResignationWithTwoWitnessesByCanon189p1 c)

theorem oral_resignation_with_one_witness_lacks_valid_form
    (c : OfficeResignationProcedure) (witness : PhysicalPersonId)
    (oral : c.form = .oral)
    (atMostOne : ∀ other, c.witnessedActualOralResignation other c.actualResignation.actualEvent c.resignationAct c.resignedAt →
      other = witness) :
    ¬ FormValidByCanon189p1 c := by
  intro valid
  have pair : OralResignationWithTwoWitnessesByCanon189p1 c := by
    have form := valid.2
    rw [oral] at form
    exact form
  obtain ⟨first,second,distinct,firstHeard,secondHeard⟩ := pair
  exact distinct ((atMostOne first firstHeard).trans (atMostOne second secondHeard).symm)

theorem writing_still_requires_correct_provision_authority
    (c : OfficeResignationProcedure)
    (wrong : ¬ c.competentForProvision c.provisionAuthority c.office c.resignedAt) :
    ¬ FormValidByCanon189p1 c :=
  fun valid => wrong valid.1.1

/-- Both cause conditions are required. This clears only the specific
cause-related bar; it does not determine a general right or duty to accept. -/
def AcceptanceAllowedByCanon189p2 (c : OfficeResignationProcedure) : Prop :=
  c.actualResignation.justCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt ∧
  c.proportionateCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt

def AcceptanceForbiddenByCanon189p2 (c : OfficeResignationProcedure) : Prop :=
  c.causeReviewComplete ∧ ¬ AcceptanceAllowedByCanon189p2 c

def ActualAcceptanceByCanon189p2 (c : OfficeResignationProcedure) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.actualResignation.facts.actEvent act = some event ∧ c.facts.eventOccurred event time) ∧
  c.facts.participant act c.provisionAuthority .actor ∧
  c.competentForProvision c.provisionAuthority c.office time ∧
  c.acceptsResignation act c.resignationAct c.actualResignation.tenure c.provisionAuthority c.holder c.office ∧
  c.resignedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

/-- Actual acceptances must satisfy the prescribed cause condition; the
source does not assert an acceptance act occurred. -/
def AcceptanceDutyByCanon189p2 (c : OfficeResignationProcedure) : Prop :=
  ∀ act time, ActualAcceptanceByCanon189p2 c act time → AcceptanceAllowedByCanon189p2 c

theorem acceptance_without_proportionate_cause_violates_canon189
    (c : OfficeResignationProcedure) (act : ActId) (time : Instant)
    (accepted : ActualAcceptanceByCanon189p2 c act time)
    (notProportionate : ¬ c.proportionateCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt) :
    ¬ AcceptanceDutyByCanon189p2 c :=
  fun duty => notProportionate (duty act time accepted).2

def ResignationRequiresAcceptanceByCanon189p3 (c : OfficeResignationProcedure) : Prop :=
  ∃ source, c.acceptanceRequirementBy source c.actualResignation.tenure c.office c.resignedAt

def ThreeMonthAcceptanceDeadlineByCanon189p3 (c : OfficeResignationProcedure) : CalendarDate :=
  (TimeComputation.defaultFinalEndpoint c.calendar.model (c.dateAt c.resignedAt) (.months 3)).date

def TimelyAcceptanceActByCanon189p3 (c : OfficeResignationProcedure) (act : ActId) (time : Instant) : Prop :=
  ActualAcceptanceByCanon189p2 c act time ∧ c.calendarVerified ∧
  c.calendar.ordinalDay (c.dateAt time) ≤ c.calendar.ordinalDay (ThreeMonthAcceptanceDeadlineByCanon189p3 c)

def TimelyAcceptanceByCanon189p3 (c : OfficeResignationProcedure) : Prop :=
  ∃ act time, TimelyAcceptanceActByCanon189p3 c act time

def ResignationWithoutForceByCanon189p3 (c : OfficeResignationProcedure) : Prop :=
  ResignationRequiresAcceptanceByCanon189p3 c ∧ c.calendarVerified ∧
  c.calendar.ordinalDay (ThreeMonthAcceptanceDeadlineByCanon189p3 c) <
    c.calendar.ordinalDay (c.dateAt c.assessmentAt) ∧
  c.acceptanceReviewComplete ∧ ¬ TimelyAcceptanceByCanon189p3 c

def LegallyOperativeResignationByCanon189p3 (c : OfficeResignationProcedure) (t : Instant) : Prop :=
  FormValidByCanon189p1 c ∧ c.defectReviewComplete ∧
  ¬ SimpleOfficeNorms.InvalidByCanon188 c.actualResignation ∧
  c.resignationLegallyLiveAt c.resignationAct c.actualResignation.tenure c.holder c.office t

def ActualAcceptanceNotificationByCanon189p3 (c : OfficeResignationProcedure) (act : ActId) (acceptedAt : Instant)
    (event : EventId) (notifiedAt : Instant) : Prop :=
  c.facts.eventOccurred event notifiedAt ∧
  c.noticeOfAcceptance event act c.resignationAct c.holder c.office ∧
  acceptedAt.tick ≤ notifiedAt.tick ∧ notifiedAt.tick ≤ c.assessmentAt.tick

def FirstAcceptanceNotificationByCanon189p3 (c : OfficeResignationProcedure) (act : ActId) (acceptedAt notifiedAt : Instant) : Prop :=
  (∃ event, ActualAcceptanceNotificationByCanon189p3 c act acceptedAt event notifiedAt) ∧
  c.acceptanceNoticeReviewComplete ∧
  ∀ event other, ActualAcceptanceNotificationByCanon189p3 c act acceptedAt event other → notifiedAt.tick ≤ other.tick

/-- The acceptance deadline and effect date are distinct. The applicable
legal effect-reading and any authorized deferred term must be established,
not selected as an implicit default of the 1983 sentence. -/
inductive EffectDateOfAcceptanceByCanon189p3 (c : OfficeResignationProcedure)
    (act : ActId) (acceptedAt : Instant) : Instant → Prop where
  | onAcceptance :
      c.acceptanceEffectReading act = .onAcceptance →
      c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office .onAcceptance →
      EffectDateOfAcceptanceByCanon189p3 c act acceptedAt acceptedAt
  | onNotification (t : Instant) :
      c.acceptanceEffectReading act = .onNotification →
      c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office .onNotification →
      FirstAcceptanceNotificationByCanon189p3 c act acceptedAt t →
      EffectDateOfAcceptanceByCanon189p3 c act acceptedAt t
  | deferred (t : Instant) :
      c.acceptanceEffectReading act = .deferred →
      c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office .deferred →
      c.lawfulDeferredEffectOf act c.actualResignation.tenure c.office t →
      acceptedAt.tick ≤ t.tick → t.tick ≤ c.assessmentAt.tick →
      EffectDateOfAcceptanceByCanon189p3 c act acceptedAt t

def ActualCommunicationByResignantByCanon189p3 (c : OfficeResignationProcedure) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.actualResignation.facts.actEvent act = some event ∧ c.facts.eventOccurred event time) ∧
  c.facts.participant act (.physical c.holder) .actor ∧
  c.communicationByHolder act c.resignationAct c.holder c.office time ∧
  c.lawfulCommunication act c.resignationAct c.provisionAuthority time ∧
  c.resignedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def FirstCommunicationByResignantByCanon189p3 (c : OfficeResignationProcedure) (act : ActId) (time : Instant) : Prop :=
  ActualCommunicationByResignantByCanon189p3 c act time ∧ c.communicationReviewComplete ∧
  ∀ other when, ActualCommunicationByResignantByCanon189p3 c other when → time.tick ≤ when.tick

inductive EffectByCanon189p3 (c : OfficeResignationProcedure) : Instant → Prop where
  | accepted (act : ActId) (acceptedAt effectiveAt : Instant) :
      LegallyOperativeResignationByCanon189p3 c effectiveAt →
      ResignationRequiresAcceptanceByCanon189p3 c →
      TimelyAcceptanceActByCanon189p3 c act acceptedAt →
      EffectDateOfAcceptanceByCanon189p3 c act acceptedAt effectiveAt →
      EffectByCanon189p3 c effectiveAt
  | communicated (act : ActId) (t : Instant) :
      LegallyOperativeResignationByCanon189p3 c t →
      c.acceptanceRequirementReviewComplete → ¬ ResignationRequiresAcceptanceByCanon189p3 c →
      FirstCommunicationByResignantByCanon189p3 c act t → EffectByCanon189p3 c t

theorem acceptance_after_three_months_has_no_canon189_effect
    (c : OfficeResignationProcedure)
    (late : ∀ act time, ActualAcceptanceByCanon189p2 c act time →
      c.calendar.ordinalDay (ThreeMonthAcceptanceDeadlineByCanon189p3 c) < c.calendar.ordinalDay (c.dateAt time))
    (required : ResignationRequiresAcceptanceByCanon189p3 c) :
    ¬ ∃ time, EffectByCanon189p3 c time := by
  rintro ⟨time,effect⟩
  cases effect with
  | accepted act acceptedAt effectiveAt _ _ timely _ =>
    exact (Nat.not_lt_of_ge timely.2.2) (late act acceptedAt timely.1)
  | communicated _ _ _ _ noAcceptance _ => exact noAcceptance required

theorem identified_timely_acceptance_gives_resignation_effect_under_canon189p3
    (c : OfficeResignationProcedure) (act : ActId) (acceptedAt effectiveAt : Instant)
    (operative : LegallyOperativeResignationByCanon189p3 c effectiveAt)
    (required : ResignationRequiresAcceptanceByCanon189p3 c)
    (timely : TimelyAcceptanceActByCanon189p3 c act acceptedAt)
    (effective : EffectDateOfAcceptanceByCanon189p3 c act acceptedAt effectiveAt) :
    EffectByCanon189p3 c effectiveAt :=
  .accepted act acceptedAt effectiveAt operative required timely effective

def RevocableAtByCanon189p4 (c : OfficeResignationProcedure) (time : Instant) : Prop :=
  c.resignedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick ∧
  c.resignationLegallyLiveAt c.resignationAct c.actualResignation.tenure c.holder c.office time ∧
  c.effectReviewCompleteThrough time ∧
  ¬ ∃ effectTime, EffectByCanon189p3 c effectTime ∧ effectTime.tick ≤ time.tick

/-- The faculty to revoke is prospective, not evidence of exercise. -/
def RevocableByCanon189p4 (c : OfficeResignationProcedure) : Prop :=
  RevocableAtByCanon189p4 c c.assessmentAt

def ActualLawfulRevocationByCanon189p4 (c : OfficeResignationProcedure) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.actualResignation.facts.actEvent act = some event ∧ c.facts.eventOccurred event time) ∧
  c.facts.participant act (.physical c.holder) .actor ∧
  c.revocationOfResignation act c.resignationAct c.actualResignation.tenure c.holder c.office ∧
  RevocableAtByCanon189p4 c time

def RevocationForbiddenAtByCanon189p4 (c : OfficeResignationProcedure) (time : Instant) : Prop :=
  ∃ effectTime, EffectByCanon189p3 c effectTime ∧ effectTime.tick ≤ time.tick

theorem revocation_after_effect_is_unavailable
    (c : OfficeResignationProcedure) (effectTime time : Instant)
    (effect : EffectByCanon189p3 c effectTime)
    (late : effectTime.tick ≤ time.tick) :
    ¬ RevocableAtByCanon189p4 c time :=
  fun revocable => revocable.2.2.2.2 ⟨effectTime,effect,late⟩

/-- A prior effective resignation does not bar a new canonical title to
the same office. The actual acquisition requires independently effective
new provision, distinct from the title resigned. -/
def PriorResignationDoesNotBarOtherTitleByCanon189p4 (c : OfficeResignationProcedure) : Prop :=
  ∃ time, EffectByCanon189p3 c time

def ReacquiredByOtherTitleByCanon189p4 (c : OfficeResignationProcedure) : Prop :=
  ∃ lossTime act event time, EffectByCanon189p3 c lossTime ∧
    c.actualResignation.facts.actEvent act = some event ∧ c.facts.eventOccurred event time ∧
    act ≠ c.actualResignation.tenure ∧ act ≠ c.resignationAct ∧
    c.newCanonicalProvision act c.actualResignation.tenure c.holder c.office time ∧
    lossTime.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

theorem no_other_title_no_canon189_reacquisition_route
    (c : OfficeResignationProcedure)
    (none : ∀ act time, ¬ c.newCanonicalProvision act c.actualResignation.tenure c.holder c.office time) :
    ¬ ReacquiredByOtherTitleByCanon189p4 c := by
  rintro ⟨lossTime,act,event,time,_,_,_,_,_,newTitle,_,_⟩
  exact none act time newTitle

end CanonLaw.Stage4.OfficeResignationProcedure
