import CanonLaw.Stage4.SimpleOfficeNorms
import CanonLaw.Stage4.TimeComputation

/-! Cc.158–165, local witness in
`data/processed/reconciled-candidate-inventory.json`. Deadline conversion is
supplied by a calendar and useful-time model. No month length or counting
convention is selected here. -/
namespace CanonLaw.Stage4.PresentationAndElectionTime

open CanonLaw.Ontology

structure DeadlineModel where
  monthAfter : Instant → Instant
  threeMonthsAfter : Instant → Instant
  threeUsefulMonthsAfter : InstitutionId → Instant → Instant
  usefulDays : PhysicalPersonId → Instant → Instant → Nat
  monthForward : ∀ t, t.tick ≤ (monthAfter t).tick
  threeMonthsForward : ∀ t, t.tick ≤ (threeMonthsAfter t).tick
  threeUsefulMonthsForward : ∀ college t,
    t.tick ≤ (threeUsefulMonthsAfter college t).tick
  usefulDaysZero : ∀ p t, usefulDays p t t = 0
  usefulDaysMonotone : ∀ p a b c,
    a.tick ≤ b.tick → b.tick ≤ c.tick →
      usefulDays p a b ≤ usefulDays p a c

/-- A calibrated useful-time clock for an identified right and trigger.
Status is recorded for each discrete tick; unknown evidence cannot certify an
unelapsed period. The context supplies the holder's awareness and ability. -/
structure UsefulTimeClock where
  start : Instant
  firstCountedDay : Instant
  isMidnight : Instant → Prop
  countedDayIsMidnight : isMidnight firstCountedDay
  startsAfterTrigger : start.tick ≤ firstCountedDay.tick
  earliestMidnight : ∀ t, start.tick ≤ t.tick → t.tick < firstCountedDay.tick → ¬ isMidnight t
  ticksPerHour : Nat
  positiveTicksPerHour : 0 < ticksPerHour
  timeCalibrationVerified : Prop
  awareAt : Instant → Prop
  ableAt : Instant → Prop
  status : Instant → Option Bool
  statusSound : ∀ t b, status t = some b → (b = true ↔ awareAt t ∧ ableAt t)

def UsefulTimeClock.offsets (clock : UsefulTimeClock) (finish : Instant) : List Nat :=
  List.range (finish.tick - clock.firstCountedDay.tick)

def UsefulTimeClock.counted (clock : UsefulTimeClock) (finish : Instant) : Nat :=
  (clock.offsets finish).countP
    (fun offset => clock.status ⟨clock.firstCountedDay.tick + offset⟩ == some true)

def UsefulTimeClock.withinDays (clock : UsefulTimeClock) (finish : Instant) (days : Nat) : Prop :=
  clock.start.tick ≤ finish.tick ∧ clock.timeCalibrationVerified ∧
  (∀ offset ∈ clock.offsets finish, clock.status ⟨clock.firstCountedDay.tick + offset⟩ ≠ none) ∧
  clock.counted finish < days * 24 * clock.ticksPerHour

def UsefulTimeClock.elapsedDays (clock : UsefulTimeClock) (finish : Instant) (days : Nat) : Prop :=
  clock.start.tick ≤ finish.tick ∧ clock.timeCalibrationVerified ∧
  (∀ offset ∈ clock.offsets finish, clock.status ⟨clock.firstCountedDay.tick + offset⟩ ≠ none) ∧
  days * 24 * clock.ticksPerHour ≤ clock.counted finish

inductive PresentationRightHolder where
  | subject (holder : SubjectId)
  | group (holder : InstitutionId)
  deriving DecidableEq

structure PresentationCase where
  facts : FactualModel
  office : OfficeId
  vacancyNotice : EventId
  noticedAt : Instant
  noticeOccurred : facts.eventOccurred vacancyNotice noticedAt
  presenter : SubjectId
  rightHolder : PresentationRightHolder
  noticedBy : EventId → SubjectId → Prop
  presenterNotified : noticedBy vacancyNotice presenter
  noticeOfVacancy : EventId → OfficeId → PresentationRightHolder → Prop
  identifiedVacancyNotice : noticeOfVacancy vacancyNotice office rightHolder
  presentation : ActId
  candidate : PhysicalPersonId
  presentedAt : Instant
  installer : SubjectId
  rightOfPresentation : PresentationRightHolder → OfficeId → Instant → Prop
  authorizedPresenter : SubjectId → PresentationRightHolder → OfficeId → Instant → Prop
  presentationFor : ActId → OfficeId → PhysicalPersonId → Prop
  actualPresentation : presentationFor presentation office candidate
  presenterActor : facts.participant presentation presenter .actor
  presentationEvent : ActId → Option EventId
  presentedTo : ActId → SubjectId → Prop
  competentToInstitute : SubjectId → OfficeId → Instant → Prop
  alternateDeadline : Option (VersionId × Instant)
  legitimateAlternate : VersionId → Instant → PresentationRightHolder → OfficeId → EventId → Prop
  alternateSurveyComplete : Prop
  deadlines : DeadlineModel
  ticksPerHour : Nat
  positiveTicksPerHour : 0 < ticksPerHour
  timeCalibrationVerified : Prop
  firstCountedDay : Instant
  isMidnight : Instant → Prop
  countedDayIsMidnight : isMidnight firstCountedDay
  startsAfterNotice : noticedAt.tick ≤ firstCountedDay.tick
  earliestMidnight : ∀ t, noticedAt.tick ≤ t.tick → t.tick < firstCountedDay.tick →
    ¬ isMidnight t
  awareOfRightAt : PresentationRightHolder → OfficeId → Instant → Prop
  ableToExerciseAt : PresentationRightHolder → OfficeId → Instant → Prop
  usefulTickStatus : Instant → Option Bool
  statusSound : ∀ t b, usefulTickStatus t = some b →
    (b = true ↔ awareOfRightAt rightHolder office t ∧ ableToExerciseAt rightHolder office t)

def ActualPresentationByCanon158p1 (c : PresentationCase) : Prop :=
  ∃ event, c.presentationEvent c.presentation = some event ∧
    c.facts.eventOccurred event c.presentedAt

def PresentationRightAndRecipientByCanon158p1 (c : PresentationCase) : Prop :=
  c.rightOfPresentation c.rightHolder c.office c.presentedAt ∧
  c.authorizedPresenter c.presenter c.rightHolder c.office c.presentedAt ∧
  c.competentToInstitute c.installer c.office c.presentedAt

def HasAlternateDeadlineByCanon158p1 (c : PresentationCase) : Prop :=
  ∃ law endpoint, c.legitimateAlternate law endpoint c.rightHolder c.office c.vacancyNotice

def PresentationTickOffsets (c : PresentationCase) : List Nat :=
  List.range (c.presentedAt.tick - c.firstCountedDay.tick)

def ActualUsefulPresentationTicks (c : PresentationCase) : Nat :=
  (PresentationTickOffsets c).countP
    (fun offset => c.usefulTickStatus ⟨c.firstCountedDay.tick + offset⟩ == some true)

theorem unaware_or_unable_ticks_do_not_count
    (c : PresentationCase)
    (unable : ∀ offset ∈ PresentationTickOffsets c,
      ¬ (c.awareOfRightAt c.rightHolder c.office ⟨c.firstCountedDay.tick + offset⟩ ∧
        c.ableToExerciseAt c.rightHolder c.office ⟨c.firstCountedDay.tick + offset⟩)) :
    ActualUsefulPresentationTicks c = 0 := by
  unfold ActualUsefulPresentationTicks
  have countZero (offsets : List Nat)
      (rejected : ∀ offset ∈ offsets, ¬ (c.usefulTickStatus ⟨c.firstCountedDay.tick + offset⟩ == some true) = true) :
      offsets.countP (fun offset => c.usefulTickStatus ⟨c.firstCountedDay.tick + offset⟩ == some true) = 0 := by
    induction offsets with
    | nil => rfl
    | cons offset rest ih =>
        have rejectHead := rejected offset (by simp)
        have rejectRest : ∀ x ∈ rest, ¬ (c.usefulTickStatus ⟨c.firstCountedDay.tick + x⟩ == some true) = true :=
          fun x member => rejected x (List.mem_cons_of_mem _ member)
        rw [List.countP_cons, ih rejectRest, if_neg rejectHead]
  apply countZero
  intro offset member counted
  have yes : c.usefulTickStatus ⟨c.firstCountedDay.tick + offset⟩ = some true := by
    simpa using counted
  exact unable offset member ((c.statusSound _ true yes).mp rfl)

/-- Canon 162 expressly calls the period in c.158 §1 useful time. Under
cc.201–203 the default therefore counts three thirty-day canonical months,
excluding an incomplete initial day and stopping when the right holder is
unaware or unable to exercise the right. -/
def WithinDefaultUsefulPresentationPeriod (c : PresentationCase) : Prop :=
  c.timeCalibrationVerified ∧
  (∀ offset ∈ PresentationTickOffsets c,
    c.usefulTickStatus ⟨c.firstCountedDay.tick + offset⟩ ≠ none) ∧
  ActualUsefulPresentationTicks c < 90 * 24 * c.ticksPerHour

def TimelyByCanon158p1 (c : PresentationCase) : Prop :=
  ActualPresentationByCanon158p1 c ∧
  PresentationRightAndRecipientByCanon158p1 c ∧
  c.presentedTo c.presentation c.installer ∧
  c.noticedAt.tick ≤ c.presentedAt.tick ∧
  ((c.alternateSurveyComplete ∧ ¬ HasAlternateDeadlineByCanon158p1 c ∧
    WithinDefaultUsefulPresentationPeriod c) ∨
   ∃ law endpoint, c.legitimateAlternate law endpoint c.rightHolder c.office c.vacancyNotice ∧
    c.presentedAt.tick ≤ endpoint.tick)

theorem wrong_installer_blocks_canon158_presentation
    (c : PresentationCase)
    (wrong : ¬ c.presentedTo c.presentation c.installer) :
    ¬ TimelyByCanon158p1 c :=
  fun timely => wrong timely.2.2.1

theorem late_without_contrary_law_blocks_canon158_presentation
    (c : PresentationCase)
    (late : 90 * 24 * c.ticksPerHour ≤ ActualUsefulPresentationTicks c)
    (noOther : ¬ HasAlternateDeadlineByCanon158p1 c) :
    ¬ TimelyByCanon158p1 c := by
  intro timely
  rcases timely.2.2.2.2 with ⟨_,_,within⟩ | ⟨law,endpoint,applies,_⟩
  · exact (Nat.not_lt_of_ge late) within.2.2
  · exact noOther ⟨law,endpoint,applies⟩

structure CandidateIntentionCase where
  presentation : PresentationCase
  question : EventId
  questionedAt : Instant
  questionOccurred : presentation.facts.eventOccurred question questionedAt
  questionedCandidate : EventId → ActId → OfficeId → PhysicalPersonId → Prop
  identifiedQuestion : questionedCandidate question presentation.presentation
    presentation.office presentation.candidate
  responseEvent : ActId → Option EventId
  declinedByAct : ActId → EventId → PhysicalPersonId → Instant → Prop
  consentedByAct : ActId → EventId → PhysicalPersonId → Instant → Prop
  unwillingAtPresentation : PhysicalPersonId → ActId → Instant → Prop
  willingnessSurveyComplete : Prop
  responseSurveyComplete : Prop
  declinedAt : Option Instant
  refusalAct : Option ActId
  responseClock : UsefulTimeClock
  clockStartsAtQuestion : responseClock.start = questionedAt
  awareOfQuestionAt : PhysicalPersonId → EventId → Instant → Prop
  ableToRespondAt : PhysicalPersonId → EventId → Instant → Prop
  clockAwareness : ∀ t, responseClock.awareAt t ↔
    awareOfQuestionAt presentation.candidate question t
  clockAbility : ∀ t, responseClock.ableAt t ↔
    ableToRespondAt presentation.candidate question t

def ActualRefusalByCanon159 (c : CandidateIntentionCase) (act : ActId) (time : Instant) : Prop :=
  (∃ event, c.responseEvent act = some event ∧ c.presentation.facts.eventOccurred event time) ∧
  c.presentation.facts.participant act (.physical c.presentation.candidate) .actor ∧
  c.declinedByAct act c.question c.presentation.candidate time ∧
  c.questionedAt.tick ≤ time.tick ∧ time.tick ≤ c.presentation.presentedAt.tick

def DeclinedWithinEightUsefulDays (c : CandidateIntentionCase) : Prop :=
  ∃ act time, ActualRefusalByCanon159 c act time ∧ c.responseClock.withinDays time 8

def RefusalTimingReviewedByCanon159 (c : CandidateIntentionCase) : Prop :=
  ∀ act time, ActualRefusalByCanon159 c act time →
    c.responseClock.timeCalibrationVerified ∧
    ∀ offset ∈ c.responseClock.offsets time,
      c.responseClock.status ⟨c.responseClock.firstCountedDay.tick + offset⟩ ≠ none

def ExpressConsentByCanon159 (c : CandidateIntentionCase) : Prop :=
  ∃ act event time, c.responseEvent act = some event ∧
    c.presentation.facts.eventOccurred event time ∧
    c.presentation.facts.participant act (.physical c.presentation.candidate) .actor ∧
    c.consentedByAct act c.question c.presentation.candidate time ∧
    c.questionedAt.tick ≤ time.tick ∧ time.tick ≤ c.presentation.presentedAt.tick

def PresentableByCanon159 (c : CandidateIntentionCase) : Prop :=
  c.questionedAt.tick ≤ c.presentation.presentedAt.tick ∧
  c.willingnessSurveyComplete ∧
  ¬ c.unwillingAtPresentation c.presentation.candidate c.presentation.presentation c.presentation.presentedAt ∧
  c.responseSurveyComplete ∧ RefusalTimingReviewedByCanon159 c ∧ ¬ DeclinedWithinEightUsefulDays c ∧
  (ExpressConsentByCanon159 c ∨ c.responseClock.elapsedDays c.presentation.presentedAt 8)

theorem willing_candidate_with_no_declination_is_presentable
    (c : CandidateIntentionCase)
    (after : c.questionedAt.tick ≤ c.presentation.presentedAt.tick)
    (willingnessReview : c.willingnessSurveyComplete)
    (notUnwilling : ¬ c.unwillingAtPresentation c.presentation.candidate
      c.presentation.presentation c.presentation.presentedAt)
    (responseReview : c.responseSurveyComplete)
    (timingReview : RefusalTimingReviewedByCanon159 c)
    (none : ¬ DeclinedWithinEightUsefulDays c)
    (consent : ExpressConsentByCanon159 c) : PresentableByCanon159 c :=
  ⟨after,willingnessReview,notUnwilling,responseReview,timingReview,none,Or.inl consent⟩

theorem consulted_candidate_without_refusal_after_period_is_presentable
    (c : CandidateIntentionCase)
    (after : c.questionedAt.tick ≤ c.presentation.presentedAt.tick)
    (willingnessReview : c.willingnessSurveyComplete)
    (notUnwilling : ¬ c.unwillingAtPresentation c.presentation.candidate
      c.presentation.presentation c.presentation.presentedAt)
    (responseReview : c.responseSurveyComplete)
    (timingReview : RefusalTimingReviewedByCanon159 c)
    (none : ¬ DeclinedWithinEightUsefulDays c)
    (elapsed : c.responseClock.elapsedDays c.presentation.presentedAt 8) :
    PresentableByCanon159 c :=
  ⟨after,willingnessReview,notUnwilling,responseReview,timingReview,none,Or.inr elapsed⟩

theorem unwilling_candidate_cannot_be_presented
    (c : CandidateIntentionCase)
    (unwilling : c.unwillingAtPresentation c.presentation.candidate
      c.presentation.presentation c.presentation.presentedAt) :
    ¬ PresentableByCanon159 c :=
  fun presentable => presentable.2.2.1 unwilling

theorem timely_refusal_blocks_canon159_presentation
    (c : CandidateIntentionCase) (declined : DeclinedWithinEightUsefulDays c) :
    ¬ PresentableByCanon159 c :=
  fun presentable => presentable.2.2.2.2.2.1 declined

structure ReplacementCase where
  presentation : PresentationCase
  replacementAct : ActId
  replacementCandidate : PhysicalPersonId
  replacementAt : Instant
  replacementFor : ActId → PresentationRightHolder → OfficeId → EventId → PhysicalPersonId → Instant → Prop
  replacementEvent : ActId → Option EventId
  firstUnsuitable : Prop
  secondUnsuitable : Prop
  firstFindingAct : ActId
  firstFindingAt : Instant
  findingEvent : ActId → Option EventId
  foundUnsuitable : ActId → SubjectId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  priorUnsuitabilityReplacement : ActId → PresentationRightHolder → OfficeId → EventId → Instant → Prop
  priorReplacementSurveyComplete : Prop
  lawProvidesOtherwise : Prop
  applicableReplacementLaw : VersionId → PresentationRightHolder → OfficeId → EventId → Instant → Prop
  authorizesProposedReplacement : VersionId → ActId → PhysicalPersonId → Prop
  replacementDeadlineForLaw : VersionId → PresentationRightHolder → OfficeId → EventId → Instant → Prop
  replacementLawSurveyComplete : Prop
  findingClock : UsefulTimeClock
  findingClockStartsAtFinding : findingClock.start = firstFindingAt
  awareOfFindingAt : PresentationRightHolder → ActId → Instant → Prop
  ableToReplaceAt : PresentationRightHolder → OfficeId → EventId → Instant → Prop
  findingClockAwareness : ∀ t, findingClock.awareAt t ↔
    awareOfFindingAt presentation.rightHolder firstFindingAct t
  findingClockAbility : ∀ t, findingClock.ableAt t ↔
    ableToReplaceAt presentation.rightHolder presentation.office presentation.vacancyNotice t
  renouncedAt : Option Instant
  diedAt : Option Instant
  noticeOfRenunciationOrDeathAt : Option Instant
  installationAt : Option Instant
  withdrawsFromPresentation : EventId → ActId → PhysicalPersonId → OfficeId → Prop
  deathOf : EventId → PhysicalPersonId → Prop
  candidateStillPresentedBefore : EventId → ActId → PhysicalPersonId → Prop
  institutionFor : ActId → ActId → OfficeId → PhysicalPersonId → Instant → Prop
  institutionSurveyComplete : EventId → Prop
  noticeOfTermination : EventId → EventId → PresentationRightHolder → ActId → Prop
  terminationNoticeSurveyComplete : EventId → Prop
  terminationClock : UsefulTimeClock
  awareOfTerminationAt : PresentationRightHolder → ActId → Instant → Prop
  terminationClockAwareness : ∀ t, terminationClock.awareAt t ↔
    awareOfTerminationAt presentation.rightHolder presentation.presentation t
  terminationClockAbility : ∀ t, terminationClock.ableAt t ↔
    ableToReplaceAt presentation.rightHolder presentation.office presentation.vacancyNotice t

def IdentifiedReplacementProposal (c : ReplacementCase) : Prop :=
  c.replacementFor c.replacementAct c.presentation.rightHolder c.presentation.office
    c.presentation.vacancyNotice c.replacementCandidate c.replacementAt

def ActualReplacementOccurred (c : ReplacementCase) : Prop :=
  IdentifiedReplacementProposal c ∧
  ∃ event, c.replacementEvent c.replacementAct = some event ∧
    c.presentation.facts.eventOccurred event c.replacementAt

def ActualFirstUnsuitabilityFinding (c : ReplacementCase) : Prop :=
  TimelyByCanon158p1 c.presentation ∧
  (∃ event, c.findingEvent c.firstFindingAct = some event ∧
    c.presentation.facts.eventOccurred event c.firstFindingAt) ∧
  c.presentation.facts.participant c.firstFindingAct c.presentation.installer .actor ∧
  c.presentation.competentToInstitute c.presentation.installer c.presentation.office c.firstFindingAt ∧
  c.foundUnsuitable c.firstFindingAct c.presentation.installer c.presentation.presentation
    c.presentation.candidate c.presentation.office c.firstFindingAt ∧
  c.presentation.presentedAt.tick ≤ c.firstFindingAt.tick

def EarlierUnsuitabilityReplacement (c : ReplacementCase) : Prop :=
  ∃ act event time, act ≠ c.replacementAct ∧ c.replacementEvent act = some event ∧
    c.presentation.facts.eventOccurred event time ∧ time.tick ≤ c.replacementAt.tick ∧
    c.priorUnsuitabilityReplacement act c.presentation.rightHolder c.presentation.office
      c.presentation.vacancyNotice time

def HasReplacementOverrideByCanon161p1 (c : ReplacementCase) : Prop :=
  ∃ law, c.applicableReplacementLaw law c.presentation.rightHolder
    c.presentation.office c.presentation.vacancyNotice c.replacementAt

def FirstReplacementByCanon161p1 (c : ReplacementCase) : Prop :=
  IdentifiedReplacementProposal c ∧
  ActualFirstUnsuitabilityFinding c ∧
  c.firstFindingAt.tick ≤ c.replacementAt.tick ∧
  ((c.replacementCandidate ≠ c.presentation.candidate ∧
    c.replacementLawSurveyComplete ∧ ¬ HasReplacementOverrideByCanon161p1 c ∧
    c.priorReplacementSurveyComplete ∧ ¬ EarlierUnsuitabilityReplacement c ∧
    c.findingClock.withinDays c.replacementAt 30) ∨
   ∃ law, c.applicableReplacementLaw law c.presentation.rightHolder
    c.presentation.office c.presentation.vacancyNotice c.replacementAt ∧
    c.authorizesProposedReplacement law c.replacementAct c.replacementCandidate)

def InstitutionAlreadyOccurredBy (c : ReplacementCase) (time : Instant) : Prop :=
  ∃ act event when, c.replacementEvent act = some event ∧
    c.presentation.facts.eventOccurred event when ∧
    c.institutionFor act c.presentation.presentation c.presentation.office c.presentation.candidate when ∧
    when.tick ≤ time.tick

def ActualTerminationBeforeInstitution (c : ReplacementCase) (trigger : EventId)
    (time : Instant) : Prop :=
  TimelyByCanon158p1 c.presentation ∧
  c.presentation.facts.eventOccurred trigger time ∧
  c.presentation.presentedAt.tick ≤ time.tick ∧
  c.candidateStillPresentedBefore trigger c.presentation.presentation c.presentation.candidate ∧
  (c.withdrawsFromPresentation trigger c.presentation.presentation c.presentation.candidate
    c.presentation.office ∨ c.deathOf trigger c.presentation.candidate) ∧
  c.institutionSurveyComplete trigger ∧ ¬ InstitutionAlreadyOccurredBy c time

def ActualFirstTerminationNotice (c : ReplacementCase) (trigger notice : EventId)
    (time : Instant) : Prop :=
  c.presentation.facts.eventOccurred notice time ∧
  c.noticeOfTermination notice trigger c.presentation.rightHolder c.presentation.presentation ∧
  c.terminationNoticeSurveyComplete trigger ∧
  ∀ other when, c.presentation.facts.eventOccurred other when →
    c.noticeOfTermination other trigger c.presentation.rightHolder c.presentation.presentation →
    time.tick ≤ when.tick

def RenunciationOrDeathReplacementByCanon161p2 (c : ReplacementCase) : Prop :=
  IdentifiedReplacementProposal c ∧
  ∃ trigger time notice noticedAt, ActualTerminationBeforeInstitution c trigger time ∧
    ActualFirstTerminationNotice c trigger notice noticedAt ∧
    time.tick ≤ noticedAt.tick ∧ c.terminationClock.start = noticedAt ∧
    c.terminationClock.withinDays c.replacementAt 30

theorem renunciation_or_death_replacement_stays_within_notice_month
    (c : ReplacementCase) (replacement : RenunciationOrDeathReplacementByCanon161p2 c) :
    ∃ trigger time notice noticedAt, ActualTerminationBeforeInstitution c trigger time ∧
      ActualFirstTerminationNotice c trigger notice noticedAt ∧
      c.terminationClock.start = noticedAt ∧ c.terminationClock.withinDays c.replacementAt 30 := by
  obtain ⟨_,trigger,time,notice,noticedAt,termination,first,_,start,within⟩ := replacement
  exact ⟨trigger,time,notice,noticedAt,termination,first,start,within⟩

theorem replacement_after_known_notice_month_is_unavailable
    (c : ReplacementCase)
    (late : 30 * 24 * c.terminationClock.ticksPerHour ≤ c.terminationClock.counted c.replacementAt) :
    ¬ RenunciationOrDeathReplacementByCanon161p2 c := by
  rintro ⟨_,_,_,_,_,_,_,_,_,within⟩
  exact (Nat.not_lt_of_ge late) within.2.2.2

theorem second_unsuitability_exhausts_canon161p1_replacement
    (c : ReplacementCase) (_second : c.secondUnsuitable) :
    ¬ (FirstReplacementByCanon161p1 c ∧ ¬ c.secondUnsuitable) := by
  intro h
  exact h.2 _second

theorem late_replacement_after_unsuitability_is_unavailable
    (c : ReplacementCase)
    (late : 30 * 24 * c.findingClock.ticksPerHour ≤ c.findingClock.counted c.replacementAt)
    (noOverride : ¬ HasReplacementOverrideByCanon161p1 c) :
    ¬ FirstReplacementByCanon161p1 c := by
  intro replacement
  rcases replacement.2.2.2 with ⟨_,_,_,_,_,within⟩ | ⟨law,applies,_⟩
  · exact (Nat.not_lt_of_ge late) within.2.2.2
  · exact noOverride ⟨law,applies⟩

/-- Canonical institution concerns conferral of the office itself. The duty
is triggered by qualified presentations; its fulfillment requires a separate
actual institution. Several qualified candidates do not each receive title. -/
structure InstallationCase where
  facts : FactualModel
  office : OfficeId
  vacancyNotice : EventId
  installer : SubjectId
  assessment : Instant
  competentToInstitute : SubjectId → OfficeId → Instant → Prop
  vacantByLaw : OfficeId → Instant → Prop
  presentations : List PresentationCase
  scopedPresentation : ∀ p, p ∈ presentations → p.office = office ∧
    p.vacancyNotice = vacancyNotice ∧ p.installer = installer ∧ p.facts = facts ∧
    p.presentedAt.tick ≤ assessment.tick
  completePresentations : ∀ p, p.office = office → p.vacancyNotice = vacancyNotice →
    p.installer = installer → p.facts = facts → p.presentedAt.tick ≤ assessment.tick →
    TimelyByCanon158p1 p → p ∈ presentations
  legitimatePresentation : ActId → OfficeId → PhysicalPersonId → Instant → Prop
  remainsPresented : ActId → OfficeId → PhysicalPersonId → Instant → Prop
  suitableFinding : ActId → SubjectId → ActId → OfficeId → PhysicalPersonId → Instant → Prop
  accepts : ActId → PhysicalPersonId → ActId → OfficeId → Instant → Prop
  institutionFor : ActId → SubjectId → ActId → OfficeId → PhysicalPersonId → Instant → Prop
  actEvent : ActId → Option EventId

def SuitablePresentedByCanon163 (c : InstallationCase) (p : PresentationCase) : Prop :=
  p ∈ c.presentations ∧ TimelyByCanon158p1 p ∧
  c.legitimatePresentation p.presentation c.office p.candidate p.presentedAt ∧
  c.remainsPresented p.presentation c.office p.candidate c.assessment ∧
  ∃ finding event time, c.actEvent finding = some event ∧ c.facts.eventOccurred event time ∧
    c.facts.participant finding c.installer .actor ∧ c.competentToInstitute c.installer c.office time ∧
    c.suitableFinding finding c.installer p.presentation c.office p.candidate time ∧
    p.presentedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessment.tick

def ActualAcceptanceByCanon163 (c : InstallationCase) (p : PresentationCase) : Prop :=
  ∃ acceptance event time, c.actEvent acceptance = some event ∧ c.facts.eventOccurred event time ∧
    c.facts.participant acceptance (.physical p.candidate) .actor ∧
    c.accepts acceptance p.candidate p.presentation c.office time ∧ time.tick ≤ c.assessment.tick

def EligibleByCanon163 (c : InstallationCase) (p : PresentationCase) : Prop :=
  SuitablePresentedByCanon163 c p ∧ ActualAcceptanceByCanon163 c p

def SeveralSuitableByCanon163 (c : InstallationCase) : Prop :=
  ∃ first second, SuitablePresentedByCanon163 c first ∧ SuitablePresentedByCanon163 c second ∧
    first.candidate ≠ second.candidate

def InstallationDutyByCanon163 (c : InstallationCase) : Prop :=
  c.competentToInstitute c.installer c.office c.assessment ∧ c.vacantByLaw c.office c.assessment ∧
    ((∃ p, EligibleByCanon163 c p) ∨ SeveralSuitableByCanon163 c)

/-- The actual institution of an eligible candidate fulfils the duty. The
source's multiple-candidate choice does not itself appoint anyone. -/
def ActualInstitutionByCanon163 (c : InstallationCase) (p : PresentationCase) : Prop :=
  ∃ institution event time, c.actEvent institution = some event ∧ c.facts.eventOccurred event time ∧
    c.facts.participant institution c.installer .actor ∧ c.competentToInstitute c.installer c.office time ∧
    c.institutionFor institution c.installer p.presentation c.office p.candidate time ∧
    c.assessment.tick ≤ time.tick

def InstallationDutyFulfilledByCanon163 (c : InstallationCase) : Prop :=
  InstallationDutyByCanon163 c ∧ ∃ p, EligibleByCanon163 c p ∧ ActualInstitutionByCanon163 c p

theorem no_eligible_and_no_several_suitable_no_canon163_duty
    (c : InstallationCase) (none : ∀ p, ¬ EligibleByCanon163 c p)
    (notSeveral : ¬ SeveralSuitableByCanon163 c) : ¬ InstallationDutyByCanon163 c := by
  rintro ⟨_,_,⟨p,eligible⟩ | several⟩
  · exact none p eligible
  · exact notSeveral several

theorem installing_unpresented_candidate_does_not_fulfill_canon163
    (c : InstallationCase)
    (none : ∀ p, ActualInstitutionByCanon163 c p → ¬ SuitablePresentedByCanon163 c p) :
    ¬ InstallationDutyFulfilledByCanon163 c := by
  rintro ⟨_,p,eligible,institution⟩
  exact none p institution eligible.1

structure ElectionDeadlineCase where
  facts : FactualModel
  college : InstitutionId
  office : OfficeId
  vacancyNotice : EventId
  vacantNoticeAt : Instant
  noticeOccurred : facts.eventOccurred vacancyNotice vacantNoticeAt
  collegeNotified : EventId → InstitutionId → Prop
  actualNotice : collegeNotified vacancyNotice college
  assessmentAt : Instant
  assessmentAfterNotice : vacantNoticeAt.tick ≤ assessmentAt.tick
  noticeOfOfficeVacancy : EventId → InstitutionId → OfficeId → Prop
  identifiedNotice : noticeOfOfficeVacancy vacancyNotice college office
  electionClock : UsefulTimeClock
  clockStartsAtNotice : electionClock.start = vacantNoticeAt
  awareOfElectionRightAt : InstitutionId → OfficeId → EventId → Instant → Prop
  ableToElectAt : InstitutionId → OfficeId → EventId → Instant → Prop
  clockAwareness : ∀ t, electionClock.awareAt t ↔ awareOfElectionRightAt college office vacancyNotice t
  clockAbility : ∀ t, electionClock.ableAt t ↔ ableToElectAt college office vacancyNotice t
  canonicalElectionFor : InstitutionId → OfficeId → EventId → Instant → Prop
  applicableContraryLaw : VersionId → CanonLaw.CanonRef → InstitutionId → OfficeId → EventId → Instant → Prop
  contraryLawSurveyComplete : CanonLaw.CanonRef → Prop
  legitimateContraryStatute : VersionId → InstitutionId → OfficeId → EventId → Instant → Prop
  contraryStatuteSurveyComplete : Prop
  rightOfElection : InstitutionId → OfficeId → Instant → Prop
  vacancyEstablished : OfficeId → Instant → Prop
  completedEffectiveElection : EventId → InstitutionId → OfficeId → EventId → Instant → Prop
  electionSurveyComplete : Prop
  electionTimelinessReviewComplete : Prop
  ecclesiasticalAuthority : SubjectId
  ecclesiasticalAuthorityAt : SubjectId → Instant → Prop
  confirmsElection : SubjectId → InstitutionId → OfficeId → Instant → Prop
  successiveProvisionRight : SubjectId → OfficeId → Instant → Prop
  provisionFor : ActId → SubjectId → OfficeId → PhysicalPersonId → Instant → Prop
  actEvent : ActId → Option EventId

def FollowingElectionPrescript (ref : CanonLaw.CanonRef) : Prop :=
  match ref.canon, ref.paragraph, ref.item with
  | 165, none, none | 168, none, none | 169, none, none | 170, none, none |
    175, none, none | 176, none, none | 178, none, none => True
  | 166, some p, none | 174, some p, none => 1 ≤ p ∧ p ≤ 3
  | 167, some p, none | 171, some p, none | 172, some p, none | 177, some p, none => 1 ≤ p ∧ p ≤ 2
  | 171, some 1, some i => 1 ≤ i ∧ i ≤ 4
  | 172, some 1, some i => 1 ≤ i ∧ i ≤ 2
  | 173, some p, none => 1 ≤ p ∧ p ≤ 4
  | 175, none, some i => 1 ≤ i ∧ i ≤ 3
  | 179, some p, none => 1 ≤ p ∧ p ≤ 5
  | _, _, _ => False

def ContraryRuleByCanon164 (c : ElectionDeadlineCase) (canon : CanonLaw.CanonRef) : Prop :=
  ∃ law, c.applicableContraryLaw law canon c.college c.office c.vacancyNotice c.assessmentAt

/-- The identified subsequent prescript governs this canonical election if
applicable contrary law has been ruled out for that particular prescript.
The obligation to observe does not establish actual observance. -/
def DefaultElectionRuleByCanon164 (c : ElectionDeadlineCase) (canon : CanonLaw.CanonRef) : Prop :=
  FollowingElectionPrescript canon ∧
  c.canonicalElectionFor c.college c.office c.vacancyNotice c.assessmentAt ∧
  c.contraryLawSurveyComplete canon ∧ ¬ ContraryRuleByCanon164 c canon

def DefaultElectionRulesByCanon164 (c : ElectionDeadlineCase) : Prop :=
  ∀ canon, FollowingElectionPrescript canon → DefaultElectionRuleByCanon164 c canon

theorem contrary_rule_blocks_only_its_own_default_canon
    (c : ElectionDeadlineCase) (canon : CanonLaw.CanonRef) (other : ContraryRuleByCanon164 c canon) :
    ¬ DefaultElectionRuleByCanon164 c canon := fun duty => duty.2.2.2 other

def ContraryStatuteByCanon165 (c : ElectionDeadlineCase) : Prop :=
  ∃ version, c.legitimateContraryStatute version c.college c.office c.vacancyNotice c.assessmentAt

def DefaultElectionDeadlineDutyByCanon165 (c : ElectionDeadlineCase) : Prop :=
  c.rightOfElection c.college c.office c.vacantNoticeAt ∧ c.vacancyEstablished c.office c.vacantNoticeAt ∧
  DefaultElectionRuleByCanon164 c ⟨165,none,none⟩ ∧
  c.contraryStatuteSurveyComplete ∧ ¬ ContraryStatuteByCanon165 c

def ActualCompletedElectionByCanon165 (c : ElectionDeadlineCase) (event : EventId) (time : Instant) : Prop :=
  c.facts.eventOccurred event time ∧ c.vacantNoticeAt.tick ≤ time.tick ∧
  time.tick ≤ c.assessmentAt.tick ∧ c.completedEffectiveElection event c.college c.office c.vacancyNotice time

def TimelyCompletedElectionByCanon165 (c : ElectionDeadlineCase) (event : EventId) (time : Instant) : Prop :=
  ActualCompletedElectionByCanon165 c event time ∧ c.electionClock.withinDays time 90

def ElectionOverdueByCanon165 (c : ElectionDeadlineCase) : Prop :=
  DefaultElectionDeadlineDutyByCanon165 c ∧ c.electionClock.elapsedDays c.assessmentAt 90 ∧
  c.electionSurveyComplete ∧ c.electionTimelinessReviewComplete ∧
  ∀ event time, ¬ TimelyCompletedElectionByCanon165 c event time

def FreeProvisionDutyByCanon165 (c : ElectionDeadlineCase) : Prop :=
  ElectionOverdueByCanon165 c ∧ c.vacancyEstablished c.office c.assessmentAt ∧
  c.ecclesiasticalAuthorityAt c.ecclesiasticalAuthority c.assessmentAt ∧
  (c.confirmsElection c.ecclesiasticalAuthority c.college c.office c.assessmentAt ∨
    c.successiveProvisionRight c.ecclesiasticalAuthority c.office c.assessmentAt)

def ActualFreeProvisionByCanon165 (c : ElectionDeadlineCase) : Prop :=
  FreeProvisionDutyByCanon165 c ∧ ∃ act event person time,
    c.actEvent act = some event ∧ c.facts.eventOccurred event time ∧
    c.facts.participant act c.ecclesiasticalAuthority .actor ∧
    c.assessmentAt.tick ≤ time.tick ∧ c.vacancyEstablished c.office time ∧
    c.ecclesiasticalAuthorityAt c.ecclesiasticalAuthority time ∧
    (c.confirmsElection c.ecclesiasticalAuthority c.college c.office time ∨
      c.successiveProvisionRight c.ecclesiasticalAuthority c.office time) ∧
    c.provisionFor act c.ecclesiasticalAuthority c.office person time

theorem timely_election_blocks_default_canon165_takeover
    (c : ElectionDeadlineCase) (event : EventId) (time : Instant)
    (timely : TimelyCompletedElectionByCanon165 c event time) : ¬ FreeProvisionDutyByCanon165 c :=
  fun duty => duty.1.2.2.2.2 event time timely

theorem contrary_statute_blocks_default_election_deadline
    (c : ElectionDeadlineCase) (other : ContraryStatuteByCanon165 c) :
    ¬ DefaultElectionDeadlineDutyByCanon165 c :=
  fun duty => duty.2.2.2.2 other

end CanonLaw.Stage4.PresentationAndElectionTime
