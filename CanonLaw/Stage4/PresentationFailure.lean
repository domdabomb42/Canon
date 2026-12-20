import CanonLaw.Stage4.PresentationAndElectionTime

/-! C.162. Each legal right and deadline is scoped to the same office vacancy.
Loss requires expiration of the relevant opportunity with complete reviewed
absence of timely exercise, or two distinct actual unsuitable presentations.
The alternative provider's authority and actual exercise remain distinct. -/
namespace CanonLaw.Stage4.PresentationFailure

open CanonLaw.Ontology
open CanonLaw.Stage4.PresentationAndElectionTime

inductive ReplacementWindow where
  | unsuitable (caseData : ReplacementCase)
  | termination (caseData : ReplacementCase) (trigger : EventId) (time : Instant)
      (notice : EventId) (noticedAt : Instant)

def ReplacementWindow.caseData : ReplacementWindow → ReplacementCase
  | .unsuitable r => r
  | .termination r _ _ _ _ => r

def ReplacementWindow.triggerEstablished : ReplacementWindow → Prop
  | .unsuitable r => ActualFirstUnsuitabilityFinding r
  | .termination r trigger time notice noticedAt =>
      ActualTerminationBeforeInstitution r trigger time ∧
      ActualFirstTerminationNotice r trigger notice noticedAt ∧
      time.tick ≤ noticedAt.tick ∧ r.terminationClock.start = noticedAt

structure PresentationHistory where
  facts : FactualModel
  holder : PresentationRightHolder
  office : OfficeId
  installer : SubjectId
  vacancyNotice : EventId
  noticedAt : Instant
  legalRight : PresentationRightHolder → OfficeId → EventId → Prop
  holderHadRight : legalRight holder office vacancyNotice
  noticeOfVacancy : EventId → OfficeId → PresentationRightHolder → Prop
  actualNotice : noticeOfVacancy vacancyNotice office holder
  noticeOccurred : facts.eventOccurred vacancyNotice noticedAt
  assessment : Instant
  assessedAfterNotice : noticedAt.tick ≤ assessment.tick
  initialClock : UsefulTimeClock
  initialClockStartsAtNotice : initialClock.start = noticedAt
  awareOfPresentationRightAt : PresentationRightHolder → OfficeId → EventId → Instant → Prop
  ableToPresentAt : PresentationRightHolder → OfficeId → EventId → Instant → Prop
  initialClockAwareness : ∀ t, initialClock.awareAt t ↔ awareOfPresentationRightAt holder office vacancyNotice t
  initialClockAbility : ∀ t, initialClock.ableAt t ↔ ableToPresentAt holder office vacancyNotice t
  applicableInitialDeadline : VersionId → PresentationRightHolder → OfficeId → EventId → Instant → Prop
  initialLawSurveyComplete : Prop
  presentations : List PresentationCase
  presentedFor : ActId → PresentationRightHolder → OfficeId → EventId → Instant → Prop
  completePresentations : ∀ act time, presentedFor act holder office vacancyNotice time →
    time.tick ≤ assessment.tick →
      ∃ p, p ∈ presentations ∧ p.presentation = act ∧ p.presentedAt = time
  scopedPresentations : ∀ p, p ∈ presentations →
    p.rightHolder = holder ∧ p.office = office ∧ p.vacancyNotice = vacancyNotice ∧
    p.installer = installer ∧ p.facts = facts ∧ p.noticedAt = noticedAt ∧
    p.presentedAt.tick ≤ assessment.tick ∧ ActualPresentationByCanon158p1 p
  initialEvidenceAligned : ∀ p, p ∈ presentations →
    p.firstCountedDay = initialClock.firstCountedDay ∧ p.ticksPerHour = initialClock.ticksPerHour ∧
    (∀ t, p.usefulTickStatus t = initialClock.status t) ∧
    (p.timeCalibrationVerified ↔ initialClock.timeCalibrationVerified) ∧
    (p.alternateSurveyComplete ↔ initialLawSurveyComplete) ∧
    (∀ law endpoint, p.legitimateAlternate law endpoint holder office vacancyNotice ↔
      applicableInitialDeadline law holder office vacancyNotice endpoint)
  reviewedInitialPresentation : PresentationCase → Prop
  initialReviewComplete : ∀ p, p ∈ presentations → reviewedInitialPresentation p
  replacements : List ReplacementCase
  completeReplacements : ∀ r, r.presentation ∈ presentations →
    r.replacementAt.tick ≤ assessment.tick → ActualReplacementOccurred r → r ∈ replacements
  scopedReplacements : ∀ r, r ∈ replacements →
    r.presentation ∈ presentations ∧ r.replacementAt.tick ≤ assessment.tick ∧ ActualReplacementOccurred r
  reviewedReplacement : ReplacementCase → Prop
  replacementReviewComplete : ∀ r, r ∈ replacements → reviewedReplacement r
  windows : List ReplacementWindow
  scopedWindows : ∀ w, w ∈ windows →
    w.caseData.presentation ∈ presentations ∧ w.triggerEstablished
  windowRemainsToBeExercised : ReplacementWindow → PresentationRightHolder → OfficeId → EventId → Prop
  findings : ActId → SubjectId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  findingEvent : ActId → Option EventId
  competentToFindSuitability : SubjectId → OfficeId → Instant → Prop

def InitialPresentationDeadlineElapsed (c : PresentationHistory) : Prop :=
  c.initialLawSurveyComplete ∧
  (((¬ ∃ law endpoint, c.applicableInitialDeadline law c.holder c.office c.vacancyNotice endpoint) ∧
      c.initialClock.elapsedDays c.assessment 90) ∨
    ((∃ law endpoint, c.applicableInitialDeadline law c.holder c.office c.vacancyNotice endpoint) ∧
      ∀ law endpoint, c.applicableInitialDeadline law c.holder c.office c.vacancyNotice endpoint →
        endpoint.tick < c.assessment.tick))

def ReplacementDeadlineElapsed (c : PresentationHistory) : ReplacementWindow → Prop
  | .unsuitable r =>
      r.replacementLawSurveyComplete ∧
      (((¬ ∃ law, r.applicableReplacementLaw law c.holder c.office c.vacancyNotice c.assessment) ∧
          r.findingClock.elapsedDays c.assessment 30) ∨
       ((∃ law endpoint, r.applicableReplacementLaw law c.holder c.office c.vacancyNotice c.assessment ∧
          r.replacementDeadlineForLaw law c.holder c.office c.vacancyNotice endpoint) ∧
        ∀ law, r.applicableReplacementLaw law c.holder c.office c.vacancyNotice c.assessment →
          (∃ endpoint, r.replacementDeadlineForLaw law c.holder c.office c.vacancyNotice endpoint) ∧
          ∀ endpoint, r.replacementDeadlineForLaw law c.holder c.office c.vacancyNotice endpoint →
            endpoint.tick < c.assessment.tick))
  | .termination r _ _ _ _ => r.terminationClock.elapsedDays c.assessment 30

def ReplacementSatisfiesWindow (r : ReplacementCase) : ReplacementWindow → Prop
  | .unsuitable original =>
      r.presentation.presentation = original.presentation.presentation ∧
      r.firstFindingAct = original.firstFindingAct ∧
      ActualReplacementOccurred r ∧ FirstReplacementByCanon161p1 r
  | .termination original trigger time notice noticedAt =>
      r.presentation.presentation = original.presentation.presentation ∧
      ActualReplacementOccurred r ∧ ActualTerminationBeforeInstitution r trigger time ∧
      ActualFirstTerminationNotice r trigger notice noticedAt ∧
      time.tick ≤ noticedAt.tick ∧ r.terminationClock.start = noticedAt ∧
      r.terminationClock.withinDays r.replacementAt 30

def NoTimelyPresentationByCanon162 (c : PresentationHistory) : Prop :=
  (InitialPresentationDeadlineElapsed c ∧
    ∀ p, p ∈ c.presentations → ¬ TimelyByCanon158p1 p) ∨
  ∃ window ∈ c.windows,
    c.windowRemainsToBeExercised window c.holder c.office c.vacancyNotice ∧
    ReplacementDeadlineElapsed c window ∧
    ∀ r, r ∈ c.replacements → ¬ ReplacementSatisfiesWindow r window

def ActualUnsuitabilityFinding (c : PresentationHistory) (p : PresentationCase) : Prop :=
  ∃ finding event time, c.findingEvent finding = some event ∧
    c.facts.eventOccurred event time ∧ c.facts.participant finding c.installer .actor ∧
    c.competentToFindSuitability c.installer c.office time ∧
    c.findings finding c.installer p.presentation p.candidate c.office time ∧
    p.presentedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessment.tick

def TwiceUnsuitableByCanon162 (c : PresentationHistory) : Prop :=
  ∃ first second, first ∈ c.presentations ∧ second ∈ c.presentations ∧
    first.presentation ≠ second.presentation ∧
    ActualUnsuitabilityFinding c first ∧ ActualUnsuitabilityFinding c second

inductive PresentationRightLostByCanon162 (c : PresentationHistory) : Prop where
  | noTimelyPresentation : NoTimelyPresentationByCanon162 c → PresentationRightLostByCanon162 c
  | twiceUnsuitable : TwiceUnsuitableByCanon162 c → PresentationRightLostByCanon162 c

structure FreeProvisionAfterPresentationLoss where
  history : PresentationHistory
  provider : SubjectId
  sameInstaller : provider = history.installer
  appointee : PhysicalPersonId
  properOrdinary : SubjectId
  provisionAct : ActId
  provisionTime : Instant
  lossAssessedBeforeProvision : history.assessment.tick ≤ provisionTime.tick
  competentToInstitute : SubjectId → OfficeId → Instant → Prop
  vacantByLaw : OfficeId → Instant → Prop
  ordinaryOf : SubjectId → PhysicalPersonId → Instant → Prop
  offersFreeProvision : ActId → SubjectId → OfficeId → PhysicalPersonId → Instant → Prop
  actualProvision : ActId → SubjectId → OfficeId → PhysicalPersonId → Instant → Prop
  actEvent : ActId → Option EventId
  assents : ActId → SubjectId → ActId → OfficeId → PhysicalPersonId → Instant → Prop

def ProperOrdinaryAssentByCanon162 (c : FreeProvisionAfterPresentationLoss) : Prop :=
  ∃ assent event time, c.actEvent assent = some event ∧
    c.history.facts.eventOccurred event time ∧
    c.history.facts.participant assent c.properOrdinary .actor ∧
    c.ordinaryOf c.properOrdinary c.appointee time ∧
    c.assents assent c.properOrdinary c.provisionAct c.history.office c.appointee time ∧
    time.tick ≤ c.provisionTime.tick

def FreeProvisionPermissionByCanon162 (c : FreeProvisionAfterPresentationLoss) : Prop :=
  PresentationRightLostByCanon162 c.history ∧
  c.competentToInstitute c.provider c.history.office c.provisionTime ∧
  c.vacantByLaw c.history.office c.provisionTime ∧
  c.offersFreeProvision c.provisionAct c.provider c.history.office c.appointee c.provisionTime ∧
  ProperOrdinaryAssentByCanon162 c

def FreeProvisionByCanon162 (c : FreeProvisionAfterPresentationLoss) : Prop :=
  FreeProvisionPermissionByCanon162 c ∧
  (∃ event, c.actEvent c.provisionAct = some event ∧
    c.history.facts.eventOccurred event c.provisionTime) ∧
  c.history.facts.participant c.provisionAct c.provider .actor ∧
  c.actualProvision c.provisionAct c.provider c.history.office c.appointee c.provisionTime

theorem two_distinct_unsuitable_presentations_lose_right
    (c : PresentationHistory) (twice : TwiceUnsuitableByCanon162 c) :
    PresentationRightLostByCanon162 c := .twiceUnsuitable twice

theorem missing_ordinary_assent_blocks_free_provision
    (c : FreeProvisionAfterPresentationLoss) (noAssent : ¬ ProperOrdinaryAssentByCanon162 c) :
    ¬ FreeProvisionPermissionByCanon162 c :=
  fun permission => noAssent permission.2.2.2.2

theorem unlisted_timely_presentation_refutes_completed_history
    (c : PresentationHistory) (act : ActId) (time : Instant)
    (presented : c.presentedFor act c.holder c.office c.vacancyNotice time)
    (before : time.tick ≤ c.assessment.tick)
    (unlisted : ∀ p, p ∈ c.presentations → p.presentation ≠ act) : False := by
  obtain ⟨p,member,same,_⟩ := c.completePresentations act time presented before
  exact unlisted p member same

end CanonLaw.Stage4.PresentationFailure
