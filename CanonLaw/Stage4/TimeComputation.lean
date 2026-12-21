import CanonLaw.Core.Coherence
import CanonLaw.Stage4.RightsAdapters

/-! Local witness scope: CIC 1983 cc.200–203, as recorded in
`data/processed/reconciled-candidate-inventory.json`. Source alignment and
current legislative applicability remain unverified. -/
namespace CanonLaw.Stage4.TimeComputation

open CanonLaw.Ontology

inductive Unit where | day | week | month | year deriving DecidableEq, Repr
inductive Mode where | continuous | useful deriving DecidableEq, Repr
inductive RightAction where | exercise | pursue deriving DecidableEq, Repr

structure LegalPeriodId where key : String deriving DecidableEq, Repr

inductive ComputationSubject where
  | rightAction (holder : SubjectId) (right : CanonLaw.Stage4.Pilot98.RightId) (action : RightAction)
  | otherLegalPeriod (id : LegalPeriodId)
  deriving DecidableEq

inductive ComputationAspect where
  | runningTime | startOfDay | unitDuration (unit : Unit)
  | initialDay | finalDay | calendarEndpoint
  deriving DecidableEq, Repr

/-- C.200 selects computation for the identified subject, period and
aspect. A provided exception candidate is not a complete source survey. -/
structure ComputationSourceCase where
  selectedLaw : VersionId
  subject : ComputationSubject
  interval : Interval
  aspect : ComputationAspect
  contraryCandidate : Option VersionId
  applicableContraryLaw : VersionId → VersionId → ComputationSubject → Interval → ComputationAspect → Prop
  expresslyChangesReckoning : VersionId → VersionId → ComputationSubject → Interval → ComputationAspect → Prop
  witnessSurveyComplete : Prop
  selectedApplicableContraryRule : VersionId → ComputationSubject → Interval → ComputationAspect → Prop

def ExpressContraryProvisionByCanon200 (c : ComputationSourceCase) (provision : VersionId) : Prop :=
  c.applicableContraryLaw c.selectedLaw provision c.subject c.interval c.aspect ∧
  c.expresslyChangesReckoning c.selectedLaw provision c.subject c.interval c.aspect

def HasExpressContraryByCanon200 (c : ComputationSourceCase) : Prop :=
  ∃ provision, ExpressContraryProvisionByCanon200 c provision

inductive ComputationRuleByCanon200 (c : ComputationSourceCase) : Prop where
  | default : c.witnessSurveyComplete →
      ¬ HasExpressContraryByCanon200 c → ComputationRuleByCanon200 c
  | express (provision : VersionId) :
      ExpressContraryProvisionByCanon200 c provision → ComputationRuleByCanon200 c

def UsesDefaultComputation (c : ComputationSourceCase) : Prop :=
  c.witnessSurveyComplete ∧ ¬ HasExpressContraryByCanon200 c

theorem express_contrary_provision_displaces_default_computation
    (c : ComputationSourceCase) (provision : VersionId)
    (express : ExpressContraryProvisionByCanon200 c provision) :
    ComputationRuleByCanon200 c ∧ ¬ UsesDefaultComputation c :=
  ⟨.express provision express, fun deflt => deflt.2 ⟨provision, express⟩⟩

theorem complete_survey_without_express_exception_uses_default
    (c : ComputationSourceCase)
    (survey : c.witnessSurveyComplete)
    (noExpress : ¬ HasExpressContraryByCanon200 c) :
    UsesDefaultComputation c := ⟨survey, noExpress⟩

theorem unsurveyed_witness_does_not_establish_default
    (c : ComputationSourceCase)
    (noSurvey : ¬ c.witnessSurveyComplete) :
    ¬ UsesDefaultComputation c :=
  fun deflt => noSurvey deflt.1

/-- Selecting a particular express provision additionally requires legal
evidence identifying the operative rule; competing rules are not silently
resolved by a selected candidate. -/
inductive ComputationSelection (source : ComputationSourceCase) : Type where
  | default : source.witnessSurveyComplete →
      ¬ HasExpressContraryByCanon200 source → ComputationSelection source
  | express (provision : VersionId) :
      ExpressContraryProvisionByCanon200 source provision →
      source.selectedApplicableContraryRule provision source.subject source.interval source.aspect →
      ComputationSelection source

def ComputationSelection.contraryRule {source : ComputationSourceCase}
    (decision : ComputationSelection source) : Option String :=
  match decision with
  | .default _ _ => none
  | .express provision _ _ => some provision.key

/-- A right-specific computation context retains the scoped, evidenced
source decision, rather than an independently set optional exception. -/
structure Context where
  rightHolder : SubjectId
  right : CanonLaw.Stage4.Pilot98.RightId
  action : RightAction
  interval : Interval
  mode : Mode
  source : ComputationSourceCase
  decision : ComputationSelection source
  sourceSubject : source.subject = .rightAction rightHolder right action
  sourcePeriod : source.interval = interval

def Context.contraryRule (c : Context) : Option String := c.decision.contraryRule

def defaultRulesApply (c : Context) : Prop := c.contraryRule = none

def DefaultComputationAuthorizedFor (c : Context) (aspect : ComputationAspect) : Prop :=
  c.source.aspect = aspect ∧ defaultRulesApply c

def contextForCanon200 (base : Context) (source : ComputationSourceCase)
    (sameSubject : source.subject = .rightAction base.rightHolder base.right base.action)
    (samePeriod : source.interval = base.interval)
    (_sameAspect : source.aspect = base.source.aspect)
    (decision : ComputationSelection source) : Context :=
  { rightHolder := base.rightHolder
    right := base.right
    action := base.action
    interval := base.interval
    mode := base.mode
    source := source
    decision := decision
    sourceSubject := sameSubject
    sourcePeriod := samePeriod }

theorem surveyed_default_selects_canon201_to_203_rules
    (base : Context) (source : ComputationSourceCase)
    (sameSubject : source.subject = .rightAction base.rightHolder base.right base.action)
    (samePeriod : source.interval = base.interval) (sameAspect : source.aspect = base.source.aspect)
    (survey : source.witnessSurveyComplete)
    (noExpress : ¬ HasExpressContraryByCanon200 source) :
    defaultRulesApply (contextForCanon200 base source sameSubject samePeriod sameAspect
      (.default survey noExpress)) := by
  rfl

theorem express_exception_displaces_canon201_to_203_default
    (base : Context) (source : ComputationSourceCase)
    (sameSubject : source.subject = .rightAction base.rightHolder base.right base.action)
    (samePeriod : source.interval = base.interval) (sameAspect : source.aspect = base.source.aspect)
    (provision : VersionId)
    (express : ExpressContraryProvisionByCanon200 source provision)
    (selected : source.selectedApplicableContraryRule provision source.subject source.interval source.aspect) :
    ¬ defaultRulesApply (contextForCanon200 base source sameSubject samePeriod sameAspect
      (.express provision express selected)) := by
  simp [defaultRulesApply, Context.contraryRule, contextForCanon200, ComputationSelection.contraryRule]

theorem canon200_decision_preserves_computation_subject
    (base : Context) (source : ComputationSourceCase)
    (sameSubject : source.subject = .rightAction base.rightHolder base.right base.action)
    (samePeriod : source.interval = base.interval) (sameAspect : source.aspect = base.source.aspect)
    (decision : ComputationSelection source) :
    (contextForCanon200 base source sameSubject samePeriod sameAspect decision).rightHolder = base.rightHolder ∧
    (contextForCanon200 base source sameSubject samePeriod sameAspect decision).interval = base.interval ∧
    (contextForCanon200 base source sameSubject samePeriod sameAspect decision).source.aspect = base.source.aspect :=
  ⟨rfl, rfl, sameAspect⟩

/-- Awareness and ability are positive supplied facts at an instant. -/
structure ExerciseFacts where
  holdsRight : SubjectId → CanonLaw.Stage4.Pilot98.RightId → Instant → Prop
  usefulTimeBelongsTo : SubjectId → CanonLaw.Stage4.Pilot98.RightId → RightAction → Interval → Prop
  aware : SubjectId → CanonLaw.Stage4.Pilot98.RightId → RightAction → Instant → Prop
  able : SubjectId → CanonLaw.Stage4.Pilot98.RightId → RightAction → Instant → Prop

/-- C.201 section 2 concerns actual legal entitlement to exercise or
pursue one's own right, not whether a willing holder actually acts. For
juridic holders the required awareness/ability is contextually evidenced
through their legitimate representation. -/
def UsefulTimeRunsAt (c : Context) (f : ExerciseFacts) (t : Instant) : Prop :=
  f.usefulTimeBelongsTo c.rightHolder c.right c.action c.interval ∧
  f.holdsRight c.rightHolder c.right t ∧
  f.aware c.rightHolder c.right c.action t ∧
  f.able c.rightHolder c.right c.action t

def runsAt (c : Context) (f : ExerciseFacts) (t : Instant) : Prop :=
  match c.mode with
  | .continuous => True
  | .useful => UsefulTimeRunsAt c f t

def withinPeriod (c : Context) (t : Instant) : Prop :=
  c.interval.start.tick ≤ t.tick ∧ t.tick ≤ c.interval.finish.tick

def countsAt (c : Context) (f : ExerciseFacts) (t : Instant) : Prop :=
  DefaultComputationAuthorizedFor c .runningTime ∧ withinPeriod c t ∧ runsAt c f t

theorem useful_requires_awareness (c : Context) (f : ExerciseFacts) (t : Instant)
    (h : c.mode = .useful) (running : runsAt c f t) :
    f.aware c.rightHolder c.right c.action t := by
  have eligible : UsefulTimeRunsAt c f t := by simpa [runsAt, h] using running
  exact eligible.2.2.1

theorem useful_blocked_by_inability (c : Context) (f : ExerciseFacts) (t : Instant)
    (h : c.mode = .useful)
    (unable : ¬ f.able c.rightHolder c.right c.action t) :
    ¬ runsAt c f t := by
  simp only [runsAt, h]
  intro running
  exact unable running.2.2.2

theorem continuous_counts_every_interior_instant (c : Context)
    (f : ExerciseFacts) (t : Instant) (h : c.mode = .continuous)
    (authorized : DefaultComputationAuthorizedFor c .runningTime)
    (inside : withinPeriod c t) : countsAt c f t := by
  exact ⟨authorized, inside, by simp [runsAt, h]⟩

theorem useful_unaware_instant_not_counted (c : Context)
    (f : ExerciseFacts) (t : Instant) (h : c.mode = .useful)
    (unaware : ¬ f.aware c.rightHolder c.right c.action t) :
    ¬ countsAt c f t := by
  intro counted
  exact unaware (useful_requires_awareness c f t h counted.2.2)

theorem useful_able_and_aware_counts (c : Context)
    (f : ExerciseFacts) (t : Instant) (h : c.mode = .useful)
    (authorized : DefaultComputationAuthorizedFor c .runningTime)
    (inside : withinPeriod c t)
    (timeBelongs : f.usefulTimeBelongsTo c.rightHolder c.right c.action c.interval)
    (rightHeld : f.holdsRight c.rightHolder c.right t)
    (aware : f.aware c.rightHolder c.right c.action t)
    (able : f.able c.rightHolder c.right c.action t) :
    countsAt c f t := by
  refine ⟨authorized, inside, ?_⟩
  rw [runsAt, h]
  exact ⟨timeBelongs, rightHeld, aware, able⟩

theorem useful_count_is_within_continuous_count (c : Context)
    (f : ExerciseFacts) (t : Instant)
    (counted : countsAt c f t) :
    countsAt { c with mode := .continuous } f t := by
  exact ⟨counted.1, counted.2.1, by simp [runsAt]⟩

theorem outside_period_never_counted (c : Context) (f : ExerciseFacts)
    (t : Instant) (outside : ¬ withinPeriod c t) :
    ¬ countsAt c f t := by
  intro counted
  exact outside counted.2.1

theorem continuous_can_run_when_useful_stops (c : Context)
    (f : ExerciseFacts) (t : Instant) (useful : c.mode = .useful)
    (authorized : DefaultComputationAuthorizedFor c .runningTime)
    (inside : withinPeriod c t)
    (unaware : ¬ f.aware c.rightHolder c.right c.action t) :
    countsAt { c with mode := .continuous } f t ∧
      ¬ countsAt c f t := by
  exact ⟨⟨authorized, inside, by simp [runsAt]⟩,
    useful_unaware_instant_not_counted c f t useful unaware⟩

/-- A unit's legal reckoning is separate from its arithmetic conversion
to hours. Calendar designation is tied to a verified applicable rule
and the precise period, not a freely selected Boolean. -/
structure DurationReckoningCase where
  source : ComputationSourceCase
  unit : Unit
  sourceAspect : source.aspect = .unitDuration unit
  mode : Mode
  calendarRuleApplies : VersionId → ComputationSubject → Interval → Unit → Prop
  lawSpecifiesCalendar : VersionId → ComputationSubject → Interval → Unit → Prop
  calendarRuleSurveyComplete : Prop
  daySource : ComputationSourceCase
  daySourceSubject : daySource.subject = source.subject
  daySourcePeriod : daySource.interval = source.interval
  daySourceAspect : daySource.aspect = .unitDuration .day

def CalendarSpecifiedByCanon202 (c : DurationReckoningCase) : Prop :=
  ∃ law, c.calendarRuleApplies law c.source.subject c.source.interval c.unit ∧
    c.lawSpecifiesCalendar law c.source.subject c.source.interval c.unit

def NoncalendarReckoningByCanon202 (c : DurationReckoningCase) : Prop :=
  c.mode = .useful ∧ c.calendarRuleSurveyComplete ∧ ¬ CalendarSpecifiedByCanon202 c

/-- Continuous months and years always take the calendar convention
under the applicable default computation rule, even absent an express
calendar designation. The actual corresponding date remains separate. -/
def CalendarReckoningRequiredByCanon202p2 (c : DurationReckoningCase) : Prop :=
  UsesDefaultComputation c.source ∧ c.mode = .continuous ∧
  (c.unit = .month ∨ c.unit = .year)

def CalendarReckoningByCanon202 (c : DurationReckoningCase) : Prop :=
  CalendarReckoningRequiredByCanon202p2 c ∨
  (UsesDefaultComputation c.source ∧ c.mode = .useful ∧
    (c.unit = .month ∨ c.unit = .year) ∧ CalendarSpecifiedByCanon202 c)

inductive FixedUnitDaysByCanon202 (c : DurationReckoningCase) : Nat → Prop where
  | week : c.unit = .week → UsesDefaultComputation c.source → FixedUnitDaysByCanon202 c 7
  | month : c.unit = .month → UsesDefaultComputation c.source →
      NoncalendarReckoningByCanon202 c → FixedUnitDaysByCanon202 c 30
  | year : c.unit = .year → UsesDefaultComputation c.source →
      NoncalendarReckoningByCanon202 c → FixedUnitDaysByCanon202 c 365

/-- The conversion of days into hours additionally requires the legal
default 24-hour day in the same subject and period. -/
def fixedHours (c : DurationReckoningCase) (hours : Nat) : Prop :=
  (c.unit = .day ∧ UsesDefaultComputation c.source ∧ hours = 24) ∨
  (UsesDefaultComputation c.daySource ∧
    ∃ days, FixedUnitDaysByCanon202 c days ∧ hours = days * 24)

theorem continuous_month_needs_calendar (c : DurationReckoningCase)
    (_month : c.unit = .month) (continuous : c.mode = .continuous) :
    ¬ FixedUnitDaysByCanon202 c 30 := by
  intro fixed
  cases fixed with
  | month _ _ ordinary => cases continuous.symm.trans ordinary.1

theorem noncalendar_month_hours (c : DurationReckoningCase)
    (month : c.unit = .month)
    (defaultRule : UsesDefaultComputation c.source)
    (ordinary : NoncalendarReckoningByCanon202 c)
    (dayDefault : UsesDefaultComputation c.daySource) :
    fixedHours c (30 * 24) :=
  Or.inr ⟨dayDefault, 30, .month month defaultRule ordinary, rfl⟩

theorem continuous_year_needs_calendar (c : DurationReckoningCase)
    (_year : c.unit = .year) (continuous : c.mode = .continuous) :
    ¬ FixedUnitDaysByCanon202 c 365 := by
  intro fixed
  cases fixed with
  | year _ _ ordinary => cases continuous.symm.trans ordinary.1

/-- Day start and day duration are independently scoped. An express other
start can be selected without changing the 24-hour default duration. -/
structure DayStartCase where
  startSource : ComputationSourceCase
  startAspect : startSource.aspect = .startOfDay
  durationSource : ComputationSourceCase
  durationAspect : durationSource.aspect = .unitDuration .day
  sameSubject : startSource.subject = durationSource.subject
  samePeriod : startSource.interval = durationSource.interval
  midnight : Instant
  isMidnight : Instant → Prop
  midnightFact : isMidnight midnight
  expressDifferentStart : VersionId → ComputationSubject → Interval → Instant → Prop

inductive LegalDayStartByCanon202 (c : DayStartCase) : Instant → Prop where
  | default : UsesDefaultComputation c.startSource → LegalDayStartByCanon202 c c.midnight
  | express (provision : VersionId) (start : Instant) :
      ExpressContraryProvisionByCanon200 c.startSource provision →
      c.startSource.selectedApplicableContraryRule provision c.startSource.subject c.startSource.interval c.startSource.aspect →
      c.expressDifferentStart provision c.startSource.subject c.startSource.interval start →
      LegalDayStartByCanon202 c start

structure LegalDay where
  startsAt : Instant
  continuousHours : Nat

def canon202LegalDay (c : DayStartCase) (day : LegalDay) : Prop :=
  LegalDayStartByCanon202 c day.startsAt ∧
  UsesDefaultComputation c.durationSource ∧ day.continuousHours = 24

def canon202WeekHours : Nat := 7 * 24

theorem default_day_starts_at_supplied_midnight (c : DayStartCase)
    (startDefault : UsesDefaultComputation c.startSource)
    (durationDefault : UsesDefaultComputation c.durationSource) :
    canon202LegalDay c ⟨c.midnight, 24⟩ ∧ c.isMidnight c.midnight :=
  ⟨⟨.default startDefault, durationDefault, rfl⟩, c.midnightFact⟩

theorem express_day_start_overrides_midnight (c : DayStartCase)
    (provision : VersionId) (other : Instant)
    (express : ExpressContraryProvisionByCanon200 c.startSource provision)
    (selected : c.startSource.selectedApplicableContraryRule provision c.startSource.subject c.startSource.interval c.startSource.aspect)
    (override : c.expressDifferentStart provision c.startSource.subject c.startSource.interval other) :
    LegalDayStartByCanon202 c other :=
  .express provision other express selected override

theorem canon202_day_and_week_have_fixed_continuous_hours
    (c : DayStartCase) (day : LegalDay)
    (valid : canon202LegalDay c day) :
    day.continuousHours = 24 ∧ canon202WeekHours = 168 :=
  ⟨valid.2.2, by decide⟩

theorem calendar_specification_displaces_fixed_month_and_year
    (c : DurationReckoningCase) (calendar : CalendarSpecifiedByCanon202 c) :
    ¬ FixedUnitDaysByCanon202 c 30 ∧ ¬ FixedUnitDaysByCanon202 c 365 := by
  constructor
  · intro fixed
    cases fixed with
    | month _ _ ordinary => exact ordinary.2.2 calendar
  · intro fixed
    cases fixed with
    | year _ _ ordinary => exact ordinary.2.2 calendar

theorem useful_noncalendar_year_hours (c : DurationReckoningCase)
    (year : c.unit = .year)
    (defaultRule : UsesDefaultComputation c.source)
    (ordinary : NoncalendarReckoningByCanon202 c)
    (dayDefault : UsesDefaultComputation c.daySource) :
    fixedHours c (365 * 24) :=
  Or.inr ⟨dayDefault, 365, .year year defaultRule ordinary, rfl⟩

theorem continuous_time_overrides_noncalendar_month_setting
    (c : DurationReckoningCase) (continuous : c.mode = .continuous) :
    ¬ FixedUnitDaysByCanon202 c 30 ∧ ¬ FixedUnitDaysByCanon202 c 365 := by
  constructor
  · intro fixed
    cases fixed with
    | month _ _ ordinary => cases continuous.symm.trans ordinary.1
  · intro fixed
    cases fixed with
    | year _ _ ordinary => cases continuous.symm.trans ordinary.1

theorem continuous_calendar_reckoning_defeats_fixed_hours
    (c : DurationReckoningCase) (hours : Nat)
    (calendar : CalendarReckoningRequiredByCanon202p2 c) :
    ¬ fixedHours c hours := by
  intro fixed
  obtain ⟨_, continuous, unit⟩ := calendar
  rcases fixed with ⟨day, _, _⟩ | ⟨_, days, duration, _⟩
  · rcases unit with month | year
    · cases day.symm.trans month
    · cases day.symm.trans year
  · cases duration with
    | week week _ =>
      rcases unit with month | year
      · cases week.symm.trans month
      · cases week.symm.trans year
    | month _ _ ordinary => cases continuous.symm.trans ordinary.1
    | year _ _ ordinary => cases continuous.symm.trans ordinary.1

/-- The initial day decision refers to the actual start of the period
and the legally identified beginning of that same day. -/
structure InitialDayCase where
  source : ComputationSourceCase
  sourceAspect : source.aspect = .initialDay
  day : DayStartCase
  dayStart : Instant
  legalDayStart : LegalDayStartByCanon202 day dayStart
  daySubject : day.startSource.subject = source.subject
  dayPeriod : day.startSource.interval = source.interval
  instantIsOnDay : Instant → Instant → Prop
  periodStartOnDay : instantIsOnDay source.interval.start dayStart
  expressInitialInclusion : VersionId → ComputationSubject → Interval → Bool → Prop

inductive InitialDaySelection (c : InitialDayCase) : Type where
  | default : UsesDefaultComputation c.source → InitialDaySelection c
  | express (provision : VersionId) (includeDay : Bool) :
      ExpressContraryProvisionByCanon200 c.source provision →
      c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect →
      c.expressInitialInclusion provision c.source.subject c.source.interval includeDay →
      InitialDaySelection c

def countInitialDay (c : InitialDayCase) (decision : InitialDaySelection c) : Bool :=
  match decision with
  | .default _ => decide (c.source.interval.start = c.dayStart)
  | .express _ includeDay _ _ _ => includeDay

structure FinalDayCase where
  source : ComputationSourceCase
  sourceAspect : source.aspect = .finalDay
  finalDate : CalendarDate
  expressFinalInclusion : VersionId → ComputationSubject → Interval → CalendarDate → Bool → Prop

inductive FinalDaySelection (c : FinalDayCase) : Type where
  | default : UsesDefaultComputation c.source → FinalDaySelection c
  | express (provision : VersionId) (includeDay : Bool) :
      ExpressContraryProvisionByCanon200 c.source provision →
      c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect →
      c.expressFinalInclusion provision c.source.subject c.source.interval c.finalDate includeDay →
      FinalDaySelection c

def countFinalDay (c : FinalDayCase) (decision : FinalDaySelection c) : Bool :=
  match decision with
  | .default _ => true
  | .express _ includeDay _ _ _ => includeDay

theorem initial_day_excluded_by_default (c : InitialDayCase)
    (defaultRule : UsesDefaultComputation c.source)
    (notBeginning : c.source.interval.start ≠ c.dayStart) :
    countInitialDay c (.default defaultRule) = false := by
  simp [countInitialDay, notBeginning]

theorem final_day_included_by_default (c : FinalDayCase) (defaultRule : UsesDefaultComputation c.source) :
    countFinalDay c (.default defaultRule) = true := rfl

/-- Raw arithmetic on separately determined endpoint inclusions. It
counts the same date at most once; it does not decide legal priority
if initial/final inclusion conditions concern the same date. -/
def countedCalendarDays (interiorDays : Nat) (sameDate initialIncluded finalIncluded : Bool) : Nat :=
  if sameDate then
    if initialIncluded || finalIncluded then 1 else 0
  else
    interiorDays + (if initialIncluded then 1 else 0) + (if finalIncluded then 1 else 0)

theorem default_distinct_endpoint_count (interiorDays : Nat) :
    countedCalendarDays interiorDays false false true =
      interiorDays + 1 := by simp [countedCalendarDays]

theorem express_initial_inclusion_adds_one (interiorDays : Nat) :
    countedCalendarDays interiorDays false true true =
      interiorDays + 2 := by simp [countedCalendarDays]

theorem same_date_not_double_counted (initial final : Bool) :
    countedCalendarDays 0 true initial final ≤ 1 := by
  cases initial <;> cases final <;> decide

/-- A calendar model supplies target months, years, week endpoints and actual
month lengths. Canon 203 does not itself choose Gregorian or civil reckoning. -/
structure CalendarModel where
  monthsLater : CalendarDate → Nat → Nat × Nat
  yearsLater : CalendarDate → Nat → Nat × Nat
  weeksLater : CalendarDate → Nat → CalendarDate
  lastDay : Nat → Nat → Nat
  positiveLastDay : ∀ y m, 0 < lastDay y m

inductive CalendarPeriod where
  | weeks : Nat → CalendarPeriod
  | months : Nat → CalendarPeriod
  | years : Nat → CalendarPeriod
  deriving DecidableEq, Repr

structure FinalEndpoint where
  date : CalendarDate
  endsWithDay : Bool

def correspondingOrLast (originalDay lastDay : Nat) : Nat :=
  min originalDay lastDay

def defaultFinalEndpoint (model : CalendarModel) (startDate : CalendarDate) :
    CalendarPeriod → FinalEndpoint
  | .weeks n => ⟨model.weeksLater startDate n, true⟩
  | .months n =>
      let target := model.monthsLater startDate n
      ⟨⟨target.1, target.2, correspondingOrLast startDate.day
        (model.lastDay target.1 target.2)⟩, true⟩
  | .years n =>
      let target := model.yearsLater startDate n
      ⟨⟨target.1, target.2, correspondingOrLast startDate.day
        (model.lastDay target.1 target.2)⟩, true⟩

/-- A contrary legal endpoint rule is retained rather than overwritten. -/
def finalEndpoint? (model : CalendarModel) (startDate : CalendarDate)
    (period : CalendarPeriod) (contrary : Option FinalEndpoint) : FinalEndpoint :=
  contrary.getD (defaultFinalEndpoint model startDate period)

/-- A supplied calendar must explain what its advancement functions mean.
The contract does not select a civil or canonical calendar. -/
structure CalendarCorrespondence where
  model : CalendarModel
  validDate : CalendarDate → Prop
  validDateDayBounds : ∀ date, validDate date → 0 < date.day ∧ date.day ≤ model.lastDay date.year date.month
  ordinalDay : CalendarDate → Nat
  ordinalDayInjective : ∀ left right, validDate left → validDate right →
    ordinalDay left = ordinalDay right → left = right
  monthSerial : Nat → Nat → Nat
  weeksAdvanceSevenDays : ∀ date n,
    ordinalDay (model.weeksLater date n) = ordinalDay date + 7 * n
  monthsAdvanceSerial : ∀ date n,
    let target := model.monthsLater date n
    monthSerial target.1 target.2 = monthSerial date.year date.month + n
  yearsAdvanceNumber : ∀ date n,
    (model.yearsLater date n).1 = date.year + n
  yearsRetainMonth : ∀ date n,
    (model.yearsLater date n).2 = date.month

def CalendarPeriod.positive : CalendarPeriod → Prop
  | .weeks n | .months n | .years n => 0 < n

def CalendarPeriod.unit : CalendarPeriod → Unit
  | .weeks _ => .week
  | .months _ => .month
  | .years _ => .year

/-- The exact referent of the day bearing the same number is a qualified
interpretive choice when the triggering day is excluded. Neither reading
is selected by default in this model. -/
inductive CalendarAnchorReading where
  | triggeringDate
  | firstCountedDate
  deriving DecidableEq, Repr

structure CalendarEndpointCase where
  source : ComputationSourceCase
  sourceAspect : source.aspect = .calendarEndpoint
  initial : InitialDayCase
  initialDecision : InitialDaySelection initial
  initialSubjectMatches : initial.source.subject = source.subject
  initialPeriodMatches : initial.source.interval = source.interval
  calendar : CalendarCorrespondence
  triggerDate : CalendarDate
  firstCountedDate : CalendarDate
  dateOfInstant : Instant → CalendarDate → Prop
  actualTriggerDate : dateOfInstant source.interval.start triggerDate
  validTrigger : calendar.validDate triggerDate
  validFirstCounted : calendar.validDate firstCountedDate
  firstCountedDateRule : calendar.ordinalDay firstCountedDate =
    calendar.ordinalDay triggerDate + (if countInitialDay initial initialDecision then 0 else 1)
  reading : CalendarAnchorReading
  period : CalendarPeriod
  duration : DurationReckoningCase
  sameDurationSubject : duration.source.subject = source.subject
  sameDurationPeriod : duration.source.interval = source.interval
  sameDurationUnit : duration.unit = period.unit
  legalDuration : CalendarPeriod
  legalDurationLaw : VersionId
  applicableDurationRule : VersionId -> ComputationSubject -> Interval -> Prop
  lawPrescribesDuration : VersionId -> ComputationSubject -> Interval -> CalendarPeriod -> Prop
  usefulCalendarSpanUninterrupted : Prop
  expressEndpoint : VersionId → ComputationSubject → Interval → FinalEndpoint → Prop

def CalendarMonthOrYear (period : CalendarPeriod) : Prop :=
  match period with
  | .weeks _ => False
  | .months _ | .years _ => True

/-- The alternative readings concern month/year date correspondence.
The week's count always starts with the first counted day. -/
def CalendarAnchorDateByCanon203p2 (c : CalendarEndpointCase) : CalendarDate :=
  match c.period with
  | .weeks _ => c.firstCountedDate
  | .months _ | .years _ =>
    match c.reading with
    | .triggeringDate => c.triggerDate
    | .firstCountedDate => c.firstCountedDate

def SpecifiedCalendarDurationByCanon203p2 (c : CalendarEndpointCase) : Prop :=
  c.legalDuration = c.period ∧
  c.applicableDurationRule c.legalDurationLaw c.source.subject c.source.interval ∧
  c.lawPrescribesDuration c.legalDurationLaw c.source.subject c.source.interval c.legalDuration

def CalendarPeriodAuthorizedByCanon203p2 (c : CalendarEndpointCase) : Prop :=
  c.period.positive ∧
  (c.duration.mode = .continuous ∨ c.usefulCalendarSpanUninterrupted) ∧
  (match c.period with
   | .weeks _ => FixedUnitDaysByCanon202 c.duration 7
   | .months _ | .years _ => CalendarReckoningByCanon202 c.duration) ∧
  SpecifiedCalendarDurationByCanon203p2 c

/-- Inclusive first and final counted days must total exactly seven per week.
This arithmetic applies to a continuous or uninterrupted useful calendar span;
it does not choose either disputed month/year correspondence reading. -/
def WeeklyEndpointByCanon203p2 (c : CalendarEndpointCase) (n : Nat)
    (date : CalendarDate) : Prop :=
  c.calendar.ordinalDay date + 1 = c.calendar.ordinalDay c.firstCountedDate + 7 * n

/-- Direct advancement requires the exact legally prescribed period, an
applicable default endpoint rule, and a valid date in the supplied calendar. -/
inductive Canon203p2FinalDay (c : CalendarEndpointCase) : FinalEndpoint -> Prop where
  | byCalendar : UsesDefaultComputation c.source ->
      CalendarPeriodAuthorizedByCanon203p2 c ->
      CalendarMonthOrYear c.period ->
      c.calendar.validDate (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date ->
      Canon203p2FinalDay c (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period)
  | byWeek (n : Nat) (date : CalendarDate) :
      c.period = .weeks n ->
      UsesDefaultComputation c.source ->
      CalendarPeriodAuthorizedByCanon203p2 c ->
      c.calendar.validDate date ->
      WeeklyEndpointByCanon203p2 c n date ->
      Canon203p2FinalDay c ⟨date, true⟩

def ExpressFinalEndpointByCanon203p2 (c : CalendarEndpointCase)
    (provision : VersionId) (endpoint : FinalEndpoint) : Prop :=
  ExpressContraryProvisionByCanon200 c.source provision ∧
  c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect ∧
  c.expressEndpoint provision c.source.subject c.source.interval endpoint ∧
  c.calendar.validDate endpoint.date

theorem positive_week_period_ends_after_seven_times_n_days
    (c : CalendarEndpointCase) (n : Nat) (weeks : c.period = .weeks n)
    (date : CalendarDate) (defaultRule : UsesDefaultComputation c.source)
    (authorized : CalendarPeriodAuthorizedByCanon203p2 c)
    (valid : c.calendar.validDate date) (counted : WeeklyEndpointByCanon203p2 c n date) :
    Canon203p2FinalDay c ⟨date, true⟩ ∧
    c.calendar.ordinalDay date + 1 = c.calendar.ordinalDay c.firstCountedDate + 7 * n :=
  ⟨.byWeek n date weeks defaultRule authorized valid counted, counted⟩

theorem week_endpoint_counts_exactly_seven_days_per_week
    (c : CalendarEndpointCase) (n : Nat) (weeks : c.period = .weeks n)
    (endpoint : FinalEndpoint) (h : Canon203p2FinalDay c endpoint) :
    WeeklyEndpointByCanon203p2 c n endpoint.date := by
  cases h with
  | byCalendar _ _ calendar _ =>
      rw [weeks] at calendar
      exact False.elim calendar
  | byWeek actualN date actualWeeks _ _ _ counted =>
      have equalN := CalendarPeriod.weeks.inj (weeks.symm.trans actualWeeks)
      subst actualN
      exact counted

theorem mismatched_prescribed_duration_blocks_calendar_endpoint
    (c : CalendarEndpointCase) (endpoint : FinalEndpoint)
    (mismatch : Not (c.legalDuration = c.period)) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro h
  cases h with
  | byCalendar _ authorization _ _ => exact mismatch authorization.2.2.2.1
  | byWeek _ _ _ _ authorization _ _ => exact mismatch authorization.2.2.2.1

theorem positive_month_period_ends_in_corresponding_month
    (c : CalendarEndpointCase) (n : Nat) (months : c.period = .months n)
    (defaultRule : UsesDefaultComputation c.source)
    (authorized : CalendarPeriodAuthorizedByCanon203p2 c)
    (valid : c.calendar.validDate (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date) :
    Canon203p2FinalDay c (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period) ∧
    c.calendar.monthSerial (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date.year
      (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date.month =
      c.calendar.monthSerial (CalendarAnchorDateByCanon203p2 c).year (CalendarAnchorDateByCanon203p2 c).month + n := by
  refine ⟨.byCalendar defaultRule authorized (by simp [CalendarMonthOrYear, months]) valid, ?_⟩
  rw [months]
  exact c.calendar.monthsAdvanceSerial _ n

theorem positive_year_period_ends_in_corresponding_year_and_month
    (c : CalendarEndpointCase) (n : Nat) (years : c.period = .years n)
    (defaultRule : UsesDefaultComputation c.source)
    (authorized : CalendarPeriodAuthorizedByCanon203p2 c)
    (valid : c.calendar.validDate (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date) :
    Canon203p2FinalDay c (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period) ∧
    (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date.year =
      (CalendarAnchorDateByCanon203p2 c).year + n ∧
    (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date.month =
      (CalendarAnchorDateByCanon203p2 c).month := by
  refine ⟨.byCalendar defaultRule authorized (by simp [CalendarMonthOrYear, years]) valid, ?_, ?_⟩
  · rw [years]; exact c.calendar.yearsAdvanceNumber _ n
  · rw [years]; exact c.calendar.yearsRetainMonth _ n

theorem every_canon203p2_endpoint_finishes_with_its_final_day
    (c : CalendarEndpointCase) (endpoint : FinalEndpoint)
    (valid : Canon203p2FinalDay c endpoint) : endpoint.endsWithDay = true := by
  cases valid with
  | byCalendar _ _ _ _ => cases c.period <;> rfl
  | byWeek _ _ _ _ _ _ _ => rfl

theorem zero_length_calendar_period_is_not_canon203p2_period
    (c : CalendarEndpointCase) (endpoint : FinalEndpoint)
    (zero : c.period = .weeks 0) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro valid
  cases valid with
  | byCalendar _ authorized _ _ =>
      have positive := authorized.1
      rw [zero] at positive
      exact (Nat.not_lt_zero 0) positive
  | byWeek _ _ _ _ authorized _ _ =>
      have positive := authorized.1
      rw [zero] at positive
      exact (Nat.not_lt_zero 0) positive

theorem contrary_endpoint_has_no_default_canon203p2_route
    (c : CalendarEndpointCase) (other endpoint : FinalEndpoint) provision
    (express : ExpressFinalEndpointByCanon203p2 c provision other) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro valid
  cases valid with
  | byCalendar defaultRule _ _ _ => exact defaultRule.2 ⟨provision, express.1⟩
  | byWeek _ _ _ defaultRule _ _ _ => exact defaultRule.2 ⟨provision, express.1⟩

theorem missing_day_uses_month_end (original last : Nat) (h : last < original) :
    correspondingOrLast original last = last := by
  simp [correspondingOrLast, Nat.min_eq_right (Nat.le_of_lt h)]

theorem existing_day_preserved (original last : Nat) (h : original ≤ last) :
    correspondingOrLast original last = original := by
  simp [correspondingOrLast, Nat.min_eq_left h]

theorem month_endpoint_missing_day (model : CalendarModel)
    (startDate : CalendarDate) (n : Nat)
    (h : model.lastDay (model.monthsLater startDate n).1
      (model.monthsLater startDate n).2 < startDate.day) :
    (defaultFinalEndpoint model startDate (.months n)).date.day =
      model.lastDay (model.monthsLater startDate n).1
        (model.monthsLater startDate n).2 := by
  simp [defaultFinalEndpoint, missing_day_uses_month_end, h]

theorem contrary_endpoint_controls (model : CalendarModel)
    (startDate : CalendarDate) (period : CalendarPeriod) (other : FinalEndpoint) :
    finalEndpoint? model startDate period (some other) = other := rfl

/-- The endpoint must be a day of the target month whenever the starting
day is positive. This proof uses only the supplied target month's length. -/
theorem month_endpoint_day_in_range (model : CalendarModel)
    (startDate : CalendarDate) (n : Nat) (positive : 0 < startDate.day) :
    0 < (defaultFinalEndpoint model startDate (.months n)).date.day ∧
    (defaultFinalEndpoint model startDate (.months n)).date.day ≤
      model.lastDay (model.monthsLater startDate n).1
        (model.monthsLater startDate n).2 := by
  simp only [defaultFinalEndpoint, correspondingOrLast]
  constructor
  · exact Nat.lt_min.mpr ⟨positive, model.positiveLastDay _ _⟩
  · exact Nat.min_le_right _ _

theorem year_endpoint_missing_day (model : CalendarModel)
    (startDate : CalendarDate) (n : Nat)
    (h : model.lastDay (model.yearsLater startDate n).1
      (model.yearsLater startDate n).2 < startDate.day) :
    (defaultFinalEndpoint model startDate (.years n)).date.day =
      model.lastDay (model.yearsLater startDate n).1
        (model.yearsLater startDate n).2 := by
  simp [defaultFinalEndpoint, missing_day_uses_month_end, h]

theorem initial_day_exception (c : InitialDayCase)
    (defaultRule : UsesDefaultComputation c.source)
    (beginning : c.source.interval.start = c.dayStart) :
    countInitialDay c (.default defaultRule) = true := by
  simp [countInitialDay, beginning]

theorem express_initial_day_controls_inclusion (c : InitialDayCase)
    (provision : VersionId) (includeDay : Bool)
    (express : ExpressContraryProvisionByCanon200 c.source provision)
    (selected : c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect)
    (specified : c.expressInitialInclusion provision c.source.subject c.source.interval includeDay) :
    countInitialDay c (.express provision includeDay express selected specified) = includeDay := rfl

theorem final_day_contrary_rule (c : FinalDayCase) provision includeDay
    (express : ExpressContraryProvisionByCanon200 c.source provision)
    (selected : c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect)
    (specified : c.expressFinalInclusion provision c.source.subject c.source.interval c.finalDate includeDay) :
    countFinalDay c (.express provision includeDay express selected specified) = includeDay := rfl

end CanonLaw.Stage4.TimeComputation
