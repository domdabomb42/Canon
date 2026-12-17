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

/-- Express contrary law is a separate input to c.200, never inferred from
failure to find a contrary source. -/
structure Context where
  rightHolder : PhysicalPersonId
  right : CanonLaw.Stage4.Pilot98.RightId
  action : RightAction
  interval : Interval
  mode : Mode
  contraryRule : Option String
  calendarSpecified : Bool

def defaultRulesApply (c : Context) : Prop := c.contraryRule = none

/-- C.200 chooses the default computation rules only after a selected
source witness has been checked for an express contrary provision. The
candidate and expressness are distinct from law-in-force certification. -/
structure ComputationSourceCase where
  selectedLaw : VersionId
  contraryCandidate : Option VersionId
  expresslyChangesReckoning : VersionId → VersionId → Prop
  witnessSurveyComplete : Prop

def HasExpressContraryByCanon200 (c : ComputationSourceCase) : Prop :=
  ∃ provision, c.contraryCandidate = some provision ∧
    c.expresslyChangesReckoning c.selectedLaw provision

inductive ComputationRuleByCanon200 (c : ComputationSourceCase) : Prop where
  | default : c.witnessSurveyComplete →
      ¬ HasExpressContraryByCanon200 c → ComputationRuleByCanon200 c
  | express (provision : VersionId) :
      c.contraryCandidate = some provision →
      c.expresslyChangesReckoning c.selectedLaw provision →
      ComputationRuleByCanon200 c

def UsesDefaultComputation (c : ComputationSourceCase) : Prop :=
  c.witnessSurveyComplete ∧ ¬ HasExpressContraryByCanon200 c

theorem express_contrary_provision_displaces_default_computation
    (c : ComputationSourceCase) (provision : VersionId)
    (candidate : c.contraryCandidate = some provision)
    (express : c.expresslyChangesReckoning c.selectedLaw provision) :
    ComputationRuleByCanon200 c ∧ ¬ UsesDefaultComputation c := by
  have contrary : HasExpressContraryByCanon200 c :=
    ⟨provision, candidate, express⟩
  constructor
  · exact .express provision candidate express
  · intro default
    exact default.2 contrary

theorem complete_survey_without_express_exception_uses_default
    (c : ComputationSourceCase)
    (survey : c.witnessSurveyComplete)
    (noExpress : ¬ HasExpressContraryByCanon200 c) :
    UsesDefaultComputation c := ⟨survey, noExpress⟩

theorem unsurveyed_witness_does_not_establish_default
    (c : ComputationSourceCase)
    (noSurvey : ¬ c.witnessSurveyComplete) :
    ¬ UsesDefaultComputation c := by
  intro default
  exact noSurvey default.1

/-- The source decision selects the exception field used by the common
computation context. A candidate is installed only when its express effect
has been established; an incomplete survey cannot produce the default route. -/
inductive ComputationSelection (source : ComputationSourceCase) : Type where
  | default : source.witnessSurveyComplete →
      ¬ HasExpressContraryByCanon200 source → ComputationSelection source
  | express (provision : VersionId) :
      source.contraryCandidate = some provision →
      source.expresslyChangesReckoning source.selectedLaw provision →
      ComputationSelection source

def contextForCanon200 (base : Context) (source : ComputationSourceCase)
    (decision : ComputationSelection source) : Context :=
  match decision with
  | .default _ _ => { base with contraryRule := none }
  | .express provision _ _ => { base with contraryRule := some provision.key }

theorem surveyed_default_selects_canon201_to_203_rules
    (base : Context) (source : ComputationSourceCase)
    (survey : source.witnessSurveyComplete)
    (noExpress : ¬ HasExpressContraryByCanon200 source) :
    defaultRulesApply (contextForCanon200 base source
      (.default survey noExpress)) := by
  rfl

theorem express_exception_displaces_canon201_to_203_default
    (base : Context) (source : ComputationSourceCase)
    (provision : VersionId)
    (candidate : source.contraryCandidate = some provision)
    (express : source.expresslyChangesReckoning source.selectedLaw provision) :
    ¬ defaultRulesApply (contextForCanon200 base source
      (.express provision candidate express)) := by
  simp [defaultRulesApply, contextForCanon200]

theorem canon200_decision_preserves_computation_subject
    (base : Context) (source : ComputationSourceCase)
    (decision : ComputationSelection source) :
    (contextForCanon200 base source decision).rightHolder = base.rightHolder ∧
    (contextForCanon200 base source decision).interval = base.interval := by
  cases decision <;> simp [contextForCanon200]

/-- Awareness and ability are positive supplied facts at an instant. -/
structure ExerciseFacts where
  aware : PhysicalPersonId → CanonLaw.Stage4.Pilot98.RightId → RightAction → Instant → Prop
  able : PhysicalPersonId → CanonLaw.Stage4.Pilot98.RightId → RightAction → Instant → Prop

def runsAt (c : Context) (f : ExerciseFacts) (t : Instant) : Prop :=
  match c.mode with
  | .continuous => True
  | .useful =>
      f.aware c.rightHolder c.right c.action t ∧
        f.able c.rightHolder c.right c.action t

def withinPeriod (c : Context) (t : Instant) : Prop :=
  c.interval.start.tick ≤ t.tick ∧ t.tick ≤ c.interval.finish.tick

def countsAt (c : Context) (f : ExerciseFacts) (t : Instant) : Prop :=
  withinPeriod c t ∧ runsAt c f t

theorem useful_requires_awareness (c : Context) (f : ExerciseFacts) (t : Instant)
    (h : c.mode = .useful) (running : runsAt c f t) :
    f.aware c.rightHolder c.right c.action t := by
  have both : f.aware c.rightHolder c.right c.action t ∧
      f.able c.rightHolder c.right c.action t := by
    simpa [runsAt, h] using running
  exact both.1

theorem useful_blocked_by_inability (c : Context) (f : ExerciseFacts) (t : Instant)
    (h : c.mode = .useful)
    (unable : ¬ f.able c.rightHolder c.right c.action t) :
    ¬ runsAt c f t := by
  simp only [runsAt, h]
  intro running
  exact unable running.2

theorem continuous_counts_every_interior_instant (c : Context)
    (f : ExerciseFacts) (t : Instant) (h : c.mode = .continuous)
    (inside : withinPeriod c t) : countsAt c f t := by
  exact ⟨inside, by simp [runsAt, h]⟩

theorem useful_unaware_instant_not_counted (c : Context)
    (f : ExerciseFacts) (t : Instant) (h : c.mode = .useful)
    (unaware : ¬ f.aware c.rightHolder c.right c.action t) :
    ¬ countsAt c f t := by
  intro counted
  exact unaware (useful_requires_awareness c f t h counted.2)

theorem useful_able_and_aware_counts (c : Context)
    (f : ExerciseFacts) (t : Instant) (h : c.mode = .useful)
    (inside : withinPeriod c t)
    (aware : f.aware c.rightHolder c.right c.action t)
    (able : f.able c.rightHolder c.right c.action t) :
    countsAt c f t := by
  exact ⟨inside, by simpa [runsAt, h] using And.intro aware able⟩

theorem useful_count_is_within_continuous_count (c : Context)
    (f : ExerciseFacts) (t : Instant)
    (counted : countsAt c f t) :
    countsAt { c with mode := .continuous } f t := by
  exact ⟨counted.1, by simp [runsAt]⟩

theorem outside_period_never_counted (c : Context) (f : ExerciseFacts)
    (t : Instant) (outside : ¬ withinPeriod c t) :
    ¬ countsAt c f t := by
  intro counted
  exact outside counted.1

theorem continuous_can_run_when_useful_stops (c : Context)
    (f : ExerciseFacts) (t : Instant) (useful : c.mode = .useful)
    (inside : withinPeriod c t)
    (unaware : ¬ f.aware c.rightHolder c.right c.action t) :
    countsAt { c with mode := .continuous } f t ∧
      ¬ countsAt c f t := by
  exact ⟨⟨inside, by simp [runsAt]⟩,
    useful_unaware_instant_not_counted c f t useful unaware⟩

/-- c.202 fixes day/week size. Month/year sizes are fixed only when the
calendar rule is not selected; calendar reckoning has no default conversion. -/
def fixedHours (c : Context) : Unit → Option Nat
  | .day => some 24
  | .week => some (7 * 24)
  | .month => if c.mode = .continuous || c.calendarSpecified then none else some (30 * 24)
  | .year => if c.mode = .continuous || c.calendarSpecified then none else some (365 * 24)

theorem continuous_month_needs_calendar (c : Context) (h : c.mode = .continuous) :
    fixedHours c .month = none := by simp [fixedHours, h]

theorem noncalendar_month_hours (c : Context) (h : c.mode = .useful)
    (noCalendar : c.calendarSpecified = false) :
    fixedHours c .month = some (30 * 24) := by simp [fixedHours, h, noCalendar]

theorem continuous_year_needs_calendar (c : Context) (h : c.mode = .continuous) :
    fixedHours c .year = none := by simp [fixedHours, h]

/-- C.202 §1 gives the default day a midnight start and 24 continuous
hours. The midnight instant is supplied by the calendar model; no civil
timezone or date-to-instant conversion is chosen here. -/
structure DayStartCase where
  midnight : Instant
  isMidnight : Instant → Prop
  midnightFact : isMidnight midnight
  expressDifferentStart : Option Instant

structure LegalDay where
  startsAt : Instant
  continuousHours : Nat

def canon202LegalDay (c : DayStartCase) : LegalDay :=
  ⟨c.expressDifferentStart.getD c.midnight, 24⟩

def canon202WeekHours : Nat := 7 * 24

theorem default_day_starts_at_supplied_midnight (c : DayStartCase)
    (noOverride : c.expressDifferentStart = none) :
    (canon202LegalDay c).startsAt = c.midnight ∧
      c.isMidnight (canon202LegalDay c).startsAt := by
  simp [canon202LegalDay, noOverride, c.midnightFact]

theorem express_day_start_overrides_midnight (c : DayStartCase)
    (other : Instant) (override : c.expressDifferentStart = some other) :
    (canon202LegalDay c).startsAt = other := by
  simp [canon202LegalDay, override]

theorem canon202_day_and_week_have_fixed_continuous_hours
    (c : DayStartCase) :
    (canon202LegalDay c).continuousHours = 24 ∧
      canon202WeekHours = 168 := by
  constructor
  · rfl
  · decide

theorem calendar_specification_displaces_fixed_month_and_year
    (c : Context) (calendar : c.calendarSpecified = true) :
    fixedHours c .month = none ∧ fixedHours c .year = none := by
  cases mode : c.mode <;>
    simp [fixedHours, calendar, mode]

theorem useful_noncalendar_year_hours (c : Context)
    (useful : c.mode = .useful)
    (noCalendar : c.calendarSpecified = false) :
    fixedHours c .year = some (365 * 24) := by
  simp [fixedHours, useful, noCalendar]

theorem continuous_time_overrides_noncalendar_month_setting
    (c : Context) (continuous : c.mode = .continuous)
    (_notSpecified : c.calendarSpecified = false) :
    fixedHours c .month = none ∧ fixedHours c .year = none := by
  simp [fixedHours, continuous]

/-- c.203's first-day exception and final-day default are distinct. -/
def countInitialDay (beginsAtDayStart expressInclusion : Bool) : Bool :=
  beginsAtDayStart || expressInclusion

def countFinalDay (contraryEstablished : Bool) : Bool := !contraryEstablished

theorem initial_day_excluded_by_default : countInitialDay false false = false := rfl
theorem final_day_included_by_default : countFinalDay false = true := rfl
theorem initial_exception_does_not_change_final_day (b : Bool) :
    countInitialDay b true = true ∧ countFinalDay false = true := by cases b <;> decide

/-- `interiorDays` excludes both endpoint dates. The same-date case counts
that date once even when both endpoint rules include it. -/
def countedCalendarDays (interiorDays : Nat) (sameDate beginsAtDayStart
    expressInitialInclusion contraryFinalRule : Bool) : Nat :=
  let initial := countInitialDay beginsAtDayStart expressInitialInclusion
  let final := countFinalDay contraryFinalRule
  if sameDate then
    if initial || final then 1 else 0
  else
    interiorDays + (if initial then 1 else 0) + (if final then 1 else 0)

theorem default_distinct_endpoint_count (interiorDays : Nat) :
    countedCalendarDays interiorDays false false false false =
      interiorDays + 1 := by simp [countedCalendarDays, countInitialDay, countFinalDay]

theorem express_initial_inclusion_adds_one (interiorDays : Nat) :
    countedCalendarDays interiorDays false false true false =
      interiorDays + 2 := by simp [countedCalendarDays, countInitialDay, countFinalDay]

theorem same_date_not_double_counted (beginning express contrary : Bool) :
    countedCalendarDays 0 true beginning express contrary ≤ 1 := by
  cases beginning <;> cases express <;> cases contrary <;>
    decide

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
  ordinalDay : CalendarDate → Nat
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

/-- The legal c.203 §2 rule concerns at least one whole calendar unit.
`defaultFinalEndpoint` remains useful as raw arithmetic for zero units, but
that raw input is not promoted to a legal final day. -/
inductive Canon203p2FinalDay (calendar : CalendarCorrespondence)
    (startDate : CalendarDate) (period : CalendarPeriod)
    (contrary : Option FinalEndpoint) : FinalEndpoint → Prop where
  | byCalendar : contrary = none → period.positive →
      Canon203p2FinalDay calendar startDate period contrary
        (defaultFinalEndpoint calendar.model startDate period)

theorem positive_week_period_ends_after_seven_times_n_days
    (calendar : CalendarCorrespondence) (date : CalendarDate)
    (n : Nat) (positive : 0 < n) :
    Canon203p2FinalDay calendar date (.weeks n) none
      (defaultFinalEndpoint calendar.model date (.weeks n)) ∧
    calendar.ordinalDay
      (defaultFinalEndpoint calendar.model date (.weeks n)).date =
      calendar.ordinalDay date + 7 * n := by
  constructor
  · exact .byCalendar rfl positive
  · exact calendar.weeksAdvanceSevenDays date n

theorem positive_month_period_ends_in_corresponding_month
    (calendar : CalendarCorrespondence) (date : CalendarDate)
    (n : Nat) (positive : 0 < n) :
    Canon203p2FinalDay calendar date (.months n) none
      (defaultFinalEndpoint calendar.model date (.months n)) ∧
    calendar.monthSerial
      (defaultFinalEndpoint calendar.model date (.months n)).date.year
      (defaultFinalEndpoint calendar.model date (.months n)).date.month =
      calendar.monthSerial date.year date.month + n := by
  constructor
  · exact .byCalendar rfl positive
  · exact calendar.monthsAdvanceSerial date n

theorem positive_year_period_ends_in_corresponding_year_and_month
    (calendar : CalendarCorrespondence) (date : CalendarDate)
    (n : Nat) (positive : 0 < n) :
    Canon203p2FinalDay calendar date (.years n) none
      (defaultFinalEndpoint calendar.model date (.years n)) ∧
    (defaultFinalEndpoint calendar.model date (.years n)).date.year =
      date.year + n ∧
    (defaultFinalEndpoint calendar.model date (.years n)).date.month =
      date.month := by
  refine ⟨.byCalendar rfl positive, ?_, ?_⟩
  · exact calendar.yearsAdvanceNumber date n
  · exact calendar.yearsRetainMonth date n

theorem every_canon203p2_endpoint_finishes_with_its_final_day
    (calendar : CalendarCorrespondence) (date : CalendarDate)
    (period : CalendarPeriod) (contrary : Option FinalEndpoint)
    (endpoint : FinalEndpoint)
    (valid : Canon203p2FinalDay calendar date period contrary endpoint) :
    endpoint.endsWithDay = true := by
  cases valid with
  | byCalendar _ _ => cases period <;> rfl

theorem zero_length_calendar_period_is_not_canon203p2_period
    (calendar : CalendarCorrespondence) (date : CalendarDate)
    (endpoint : FinalEndpoint) :
    ¬ Canon203p2FinalDay calendar date (.weeks 0) none endpoint := by
  intro valid
  cases valid with
  | byCalendar _ positive => exact (Nat.not_lt_zero 0) positive

theorem contrary_endpoint_has_no_default_canon203p2_route
    (calendar : CalendarCorrespondence) (date : CalendarDate)
    (period : CalendarPeriod) (other endpoint : FinalEndpoint) :
    ¬ Canon203p2FinalDay calendar date period (some other) endpoint := by
  intro valid
  cases valid with
  | byCalendar noContrary _ => cases noContrary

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

theorem initial_day_exception (express : Bool) :
    countInitialDay true express = true := by cases express <;> decide

theorem final_day_contrary_rule : countFinalDay true = false := rfl

end CanonLaw.Stage4.TimeComputation
