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

structure PresentationCase where
  facts : FactualModel
  office : OfficeId
  vacancyNotice : EventId
  noticedAt : Instant
  noticeOccurred : facts.eventOccurred vacancyNotice noticedAt
  presenter : SubjectId
  noticedBy : EventId → SubjectId → Prop
  presenterNotified : noticedBy vacancyNotice presenter
  presentation : ActId
  candidate : PhysicalPersonId
  presentedAt : Instant
  installer : SubjectId
  rightOfPresentation : SubjectId → OfficeId → Prop
  presentationFor : ActId → OfficeId → PhysicalPersonId → Prop
  actualPresentation : presentationFor presentation office candidate
  presenterActor : facts.participant presentation presenter .actor
  presentedTo : ActId → SubjectId → Prop
  alternateDeadline : Option (VersionId × Instant)
  legitimateAlternate : VersionId → Prop
  deadlines : DeadlineModel
  groupPresenter : SubjectId → Prop
  /-- Legacy placeholder retained for compatibility. This relation alone
  does not establish compliance with cc.165–179. See
  `GroupPresentationElection.OrdinaryGroupCase` for linked election facts. -/
  designatedByElectionUnder165to179 : ActId → PhysicalPersonId → Prop

def TimelyByCanon158p1 (c : PresentationCase) : Prop :=
  c.rightOfPresentation c.presenter c.office ∧
  c.presentedTo c.presentation c.installer ∧
  c.noticedAt.tick ≤ c.presentedAt.tick ∧
  ((c.alternateDeadline = none ∧
      c.presentedAt.tick ≤ (c.deadlines.threeMonthsAfter c.noticedAt).tick) ∨
    ∃ law endpoint, c.alternateDeadline = some (law, endpoint) ∧
      c.legitimateAlternate law ∧ c.presentedAt.tick ≤ endpoint.tick)

def GroupDesignationByCanon158p2 (c : PresentationCase) : Prop :=
  c.groupPresenter c.presenter →
    c.designatedByElectionUnder165to179 c.presentation c.candidate

theorem wrong_installer_blocks_canon158_presentation
    (c : PresentationCase)
    (wrong : ¬ c.presentedTo c.presentation c.installer) :
    ¬ TimelyByCanon158p1 c := by
  intro h
  exact wrong h.2.1

theorem late_without_contrary_law_blocks_canon158_presentation
    (c : PresentationCase)
    (late : (c.deadlines.threeMonthsAfter c.noticedAt).tick < c.presentedAt.tick)
    (noOther : c.alternateDeadline = none) :
    ¬ TimelyByCanon158p1 c := by
  intro h
  rcases h.2.2.2 with ⟨_, within⟩ | ⟨law, endpoint, other, _, _⟩
  · exact (Nat.not_le_of_gt late) within
  · rw [noOther] at other
    cases other

structure CandidateIntentionCase where
  presentation : PresentationCase
  question : EventId
  questionedAt : Instant
  questionOccurred : presentation.facts.eventOccurred question questionedAt
  questionedCandidate : EventId → PhysicalPersonId → Prop
  identifiedQuestion : questionedCandidate question presentation.candidate
  declinedAt : Option Instant
  declinedByAct : ActId → PhysicalPersonId → Instant → Prop
  willingAtPresentation : PhysicalPersonId → Instant → Prop
  refusalAct : Option ActId
  refusalCoherent : ∀ act t,
    refusalAct = some act → declinedAt = some t →
      declinedByAct act presentation.candidate t

def DeclinedWithinEightUsefulDays (c : CandidateIntentionCase) : Prop :=
  ∃ t, c.declinedAt = some t ∧
    c.questionedAt.tick ≤ t.tick ∧
    c.presentation.deadlines.usefulDays c.presentation.candidate
      c.questionedAt t ≤ 8

def PresentableByCanon159 (c : CandidateIntentionCase) : Prop :=
  c.willingAtPresentation c.presentation.candidate
    c.presentation.presentedAt ∧
  ¬ DeclinedWithinEightUsefulDays c

theorem willing_candidate_with_no_declination_is_presentable
    (c : CandidateIntentionCase)
    (willing : c.willingAtPresentation c.presentation.candidate
      c.presentation.presentedAt)
    (none : c.declinedAt = none) :
    PresentableByCanon159 c := by
  refine ⟨willing, ?_⟩
  intro h
  rcases h with ⟨_, atTime, _, _⟩
  rw [none] at atTime
  cases atTime

theorem unwilling_candidate_cannot_be_presented
    (c : CandidateIntentionCase)
    (unwilling : ¬ c.willingAtPresentation c.presentation.candidate
      c.presentation.presentedAt) :
    ¬ PresentableByCanon159 c := by
  intro h
  exact unwilling h.1

theorem timely_refusal_blocks_canon159_presentation
    (c : CandidateIntentionCase) (t : Instant)
    (atTime : c.declinedAt = some t)
    (after : c.questionedAt.tick ≤ t.tick)
    (within : c.presentation.deadlines.usefulDays c.presentation.candidate
      c.questionedAt t ≤ 8) : ¬ PresentableByCanon159 c := by
  intro h
  exact h.2 ⟨t, atTime, after, within⟩

structure ReplacementCase where
  presentation : PresentationCase
  firstUnsuitable : Prop
  secondUnsuitable : Prop
  lawProvidesOtherwise : Prop
  replacementAt : Instant
  firstFindingAt : Instant
  renouncedAt : Option Instant
  diedAt : Option Instant
  noticeOfRenunciationOrDeathAt : Option Instant
  installationAt : Option Instant

def FirstReplacementByCanon161p1 (c : ReplacementCase) : Prop :=
  c.firstUnsuitable ∧ ¬ c.lawProvidesOtherwise ∧
  c.firstFindingAt.tick ≤ c.replacementAt.tick ∧
  c.replacementAt.tick ≤
    (c.presentation.deadlines.monthAfter c.firstFindingAt).tick

def RenunciationOrDeathReplacementByCanon161p2
    (c : ReplacementCase) : Prop :=
  ∃ notice, c.noticeOfRenunciationOrDeathAt = some notice ∧
    (∃ eventTime,
      (c.renouncedAt = some eventTime ∨ c.diedAt = some eventTime) ∧
      eventTime.tick ≤ notice.tick ∧
      ∀ installed, c.installationAt = some installed →
        eventTime.tick < installed.tick) ∧
    notice.tick ≤ c.replacementAt.tick ∧
    c.replacementAt.tick ≤
      (c.presentation.deadlines.monthAfter notice).tick

theorem renunciation_or_death_replacement_stays_within_notice_month
    (c : ReplacementCase)
    (replacement : RenunciationOrDeathReplacementByCanon161p2 c) :
    ∃ notice, c.noticeOfRenunciationOrDeathAt = some notice ∧
      notice.tick ≤ c.replacementAt.tick ∧
      c.replacementAt.tick ≤
        (c.presentation.deadlines.monthAfter notice).tick := by
  rcases replacement with ⟨notice, recorded, _, afterNotice, withinMonth⟩
  exact ⟨notice, recorded, afterNotice, withinMonth⟩

theorem replacement_after_known_notice_month_is_unavailable
    (c : ReplacementCase) (notice : Instant)
    (recorded : c.noticeOfRenunciationOrDeathAt = some notice)
    (late : (c.presentation.deadlines.monthAfter notice).tick < c.replacementAt.tick) :
    ¬ RenunciationOrDeathReplacementByCanon161p2 c := by
  intro replacement
  rcases replacement with ⟨other, otherRecorded, _, _, withinMonth⟩
  have same : other = notice := Option.some.inj (otherRecorded.symm.trans recorded)
  subst other
  exact (Nat.not_le_of_gt late) withinMonth

theorem second_unsuitability_exhausts_canon161p1_replacement
    (c : ReplacementCase) (_second : c.secondUnsuitable) :
    ¬ (FirstReplacementByCanon161p1 c ∧ ¬ c.secondUnsuitable) := by
  intro h
  exact h.2 _second

theorem late_replacement_after_unsuitability_is_unavailable
    (c : ReplacementCase)
    (late : (c.presentation.deadlines.monthAfter c.firstFindingAt).tick <
      c.replacementAt.tick) :
    ¬ FirstReplacementByCanon161p1 c := by
  intro h
  have within := h.2.2.2
  exact (Nat.not_le_of_gt late) within

def PresentationRightLostByCanon162 (c : ReplacementCase) : Prop :=
  (¬ TimelyByCanon158p1 c.presentation ∧
    ¬ FirstReplacementByCanon161p1 c ∧
    ¬ RenunciationOrDeathReplacementByCanon161p2 c) ∨
  (c.firstUnsuitable ∧ c.secondUnsuitable)

structure SubstituteProvisionCase where
  replacement : ReplacementCase
  providingAuthority : SubjectId
  properOrdinary : SubjectId
  appointee : PhysicalPersonId
  providesFreely : SubjectId → OfficeId → PhysicalPersonId → Prop
  ordinaryOf : SubjectId → PhysicalPersonId → Prop
  actualOrdinary : ordinaryOf properOrdinary appointee
  assents : SubjectId → SubjectId → OfficeId → PhysicalPersonId → Prop

def SubstituteProvisionByCanon162 (c : SubstituteProvisionCase) : Prop :=
  PresentationRightLostByCanon162 c.replacement ∧
  c.providingAuthority = c.replacement.presentation.installer ∧
  c.providesFreely c.providingAuthority c.replacement.presentation.office
    c.appointee ∧
  c.assents c.properOrdinary c.providingAuthority
    c.replacement.presentation.office c.appointee

theorem two_unsuitable_candidates_lose_presentation_right
    (c : ReplacementCase) (first : c.firstUnsuitable)
    (second : c.secondUnsuitable) :
    PresentationRightLostByCanon162 c := Or.inr ⟨first, second⟩

theorem missing_proper_ordinary_assent_blocks_substitute_provision
    (c : SubstituteProvisionCase)
    (noAssent : ¬ c.assents c.properOrdinary c.providingAuthority
      c.replacement.presentation.office c.appointee) :
    ¬ SubstituteProvisionByCanon162 c := by
  intro h
  exact noAssent h.2.2.2

structure InstallationCase where
  office : OfficeId
  installer : SubjectId
  candidates : List PhysicalPersonId
  candidatesDistinct : candidates.Nodup
  legitimatelyPresented : PhysicalPersonId → Prop
  suitableFinding : SubjectId → PhysicalPersonId → Prop
  accepted : PhysicalPersonId → Prop
  installed : PhysicalPersonId → Prop

def EligibleByCanon163 (c : InstallationCase)
    (p : PhysicalPersonId) : Prop :=
  p ∈ c.candidates ∧ c.legitimatelyPresented p ∧
    c.suitableFinding c.installer p ∧ c.accepted p

def InstallationDutyByCanon163 (c : InstallationCase) : Prop :=
  (∃ p, EligibleByCanon163 c p) →
    ∃ p, EligibleByCanon163 c p ∧ c.installed p

theorem no_eligible_candidate_does_not_trigger_canon163_duty
    (c : InstallationCase)
    (none : ∀ p, ¬ EligibleByCanon163 c p) :
    InstallationDutyByCanon163 c := by
  intro h
  rcases h with ⟨p, eligible⟩
  exact False.elim (none p eligible)

theorem installing_unpresented_candidate_does_not_fulfill_canon163
    (c : InstallationCase)
    (none : ∀ p, c.installed p → ¬ c.legitimatelyPresented p)
    (eligible : ∃ p, EligibleByCanon163 c p) :
    ¬ InstallationDutyByCanon163 c := by
  intro duty
  rcases duty eligible with ⟨p, valid, installed⟩
  exact none p installed valid.2.1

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
  electionAt : Option Instant
  assessmentAfterNotice : vacantNoticeAt.tick ≤ assessmentAt.tick
  electionObserved : ∀ t, electionAt = some t → t.tick ≤ assessmentAt.tick
  deadlines : DeadlineModel
  lawOrStatutesProvideOtherwise : Prop
  rightOfElection : InstitutionId → OfficeId → Prop
  confirmsOrProvides : SubjectId → OfficeId → Prop
  ecclesiasticalAuthority : SubjectId

def DefaultElectionRulesByCanon164 (c : ElectionDeadlineCase) : Prop :=
  ¬ c.lawOrStatutesProvideOtherwise

def ElectionOverdueByCanon165 (c : ElectionDeadlineCase) : Prop :=
  c.rightOfElection c.college c.office ∧
  DefaultElectionRulesByCanon164 c ∧
  (c.deadlines.threeUsefulMonthsAfter c.college c.vacantNoticeAt).tick <
    c.assessmentAt.tick ∧
  ∀ elected, c.electionAt = some elected →
    (c.deadlines.threeUsefulMonthsAfter c.college c.vacantNoticeAt).tick <
      elected.tick

def FreeProvisionDutyByCanon165 (c : ElectionDeadlineCase) : Prop :=
  ElectionOverdueByCanon165 c ∧
  c.confirmsOrProvides c.ecclesiasticalAuthority c.office

theorem timely_election_blocks_default_canon165_takeover
    (c : ElectionDeadlineCase) (elected : Instant)
    (atTime : c.electionAt = some elected)
    (timely : elected.tick ≤
      (c.deadlines.threeUsefulMonthsAfter c.college c.vacantNoticeAt).tick) :
    ¬ FreeProvisionDutyByCanon165 c := by
  intro duty
  have late := duty.1.2.2.2 elected atTime
  exact (Nat.not_lt_of_ge timely) late

theorem contrary_statute_blocks_default_election_deadline
    (c : ElectionDeadlineCase)
    (other : c.lawOrStatutesProvideOtherwise) :
    ¬ ElectionOverdueByCanon165 c := by
  intro overdue
  exact overdue.2.1 other

end CanonLaw.Stage4.PresentationAndElectionTime
