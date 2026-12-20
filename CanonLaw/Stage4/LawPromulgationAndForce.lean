import CanonLaw.Stage4.TemporalLawNorms
import CanonLaw.Stage4.TimeComputation

/-! C.8 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Publication and force
are separate. A calendar model supplies month advancement and the date to
instant correspondence; no universal month-end convention is asserted. -/
namespace CanonLaw.Stage4.LawPromulgationAndForce

open CanonLaw.Ontology
open CanonLaw.Stage4.TemporalLawNorms

inductive LawReach where | universal | particular deriving DecidableEq
inductive PromulgationMode where
  | actaApostolicaeSedis
  | other (description : String)
  deriving DecidableEq

inductive ImmediateSpecialConflictResolution where
  | naturePriority
  | expressTermPriority
  deriving DecidableEq

structure Canon8Case where
  promulgation : PromulgationContext
  version : VersionId
  instrument : InstrumentId
  event : EventId
  promulgatedAt : Instant
  belongs : promulgation.instrumentOf version instrument
  publicEvent : promulgation.publiclyPromulgates instrument event
  occurred : promulgation.facts.facts.eventOccurred event promulgatedAt
  reach : LawReach
  mode : PromulgationMode
  prescribedAlternative : VersionId → String → Prop
  legislatorDetermined : VersionId → String → Prop
  issueDate : CalendarDate
  universalBaseDate : CalendarDate
  alternativeVacatioBase : VersionId → String → CalendarDate → Prop
  baseDateCoherent : match mode with
    | .actaApostolicaeSedis => universalBaseDate = issueDate
    | .other method => alternativeVacatioBase version method universalBaseDate
  promulgationDate : CalendarDate
  dateOf : Instant → CalendarDate
  calendar : TimeComputation.CalendarCorrespondence
  dateOrder : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateOf a) ≤ calendar.ordinalDay (dateOf b)
  eventDate : dateOf promulgatedAt = promulgationDate
  oneMonthAfter : CalendarDate → Instant
  threeMonthsAfter : CalendarDate → Instant
  oneMonthDate : calendar.ordinalDay (dateOf (oneMonthAfter promulgationDate)) =
    calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model promulgationDate (.months 1)).date + 1
  threeMonthsDate : calendar.ordinalDay (dateOf (threeMonthsAfter universalBaseDate)) =
    calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model universalBaseDate (.months 3)).date + 1
  oneMonthFirstInstant : ∀ t, t.tick < (oneMonthAfter promulgationDate).tick →
    calendar.ordinalDay (dateOf t) <
      calendar.ordinalDay (dateOf (oneMonthAfter promulgationDate))
  threeMonthsFirstInstant : ∀ t, t.tick < (threeMonthsAfter universalBaseDate).tick →
    calendar.ordinalDay (dateOf t) <
      calendar.ordinalDay (dateOf (threeMonthsAfter universalBaseDate))
  oneMonthLater : promulgatedAt.tick ≤
    (oneMonthAfter promulgationDate).tick
  threeMonthsLater : promulgatedAt.tick ≤
    (threeMonthsAfter universalBaseDate).tick
  natureImmediatelyBinds : VersionId → Prop
  specialTerm : Option Instant
  expresslySetsSpecialTerm : VersionId → Instant → Prop
  specialTermCoherent : ∀ t, specialTerm = some t ↔ expresslySetsSpecialTerm version t
  immediateSpecialConflictResolution : Option ImmediateSpecialConflictResolution
  specialTermSurveyComplete : Prop

inductive PromulgatedByCanon8 (c : Canon8Case) : Prop where
  | universalAAS : c.reach = .universal →
      c.mode = .actaApostolicaeSedis → PromulgatedByCanon8 c
  | universalAlternative (method : String) :
      c.reach = .universal → c.mode = .other method →
      c.prescribedAlternative c.version method → PromulgatedByCanon8 c
  | particularAAS : c.reach = .particular →
      c.mode = .actaApostolicaeSedis →
      c.legislatorDetermined c.version "Acta Apostolicae Sedis" → PromulgatedByCanon8 c
  | particular (method : String) :
      c.reach = .particular → c.mode = .other method →
      c.legislatorDetermined c.version method → PromulgatedByCanon8 c

inductive ForceBeginsByCanon8 (c : Canon8Case) : Instant → Prop where
  | universalImmediate : PromulgatedByCanon8 c →
      c.reach = .universal → c.natureImmediatelyBinds c.version →
      c.specialTermSurveyComplete →
      (c.specialTerm = none ∨ c.immediateSpecialConflictResolution = some .naturePriority) →
      ForceBeginsByCanon8 c c.promulgatedAt
  | universalSpecial (t : Instant) : PromulgatedByCanon8 c →
      c.reach = .universal → c.specialTerm = some t →
      c.expresslySetsSpecialTerm c.version t →
      c.promulgatedAt.tick ≤ t.tick →
      (¬ c.natureImmediatelyBinds c.version ∨
        c.immediateSpecialConflictResolution = some .expressTermPriority) →
      ForceBeginsByCanon8 c t
  | universalDefault : PromulgatedByCanon8 c →
      c.reach = .universal →
      ¬ c.natureImmediatelyBinds c.version →
      c.specialTermSurveyComplete → c.specialTerm = none →
      ForceBeginsByCanon8 c (c.threeMonthsAfter c.universalBaseDate)
  | particularSpecial (t : Instant) : PromulgatedByCanon8 c →
      c.reach = .particular → c.specialTerm = some t →
      c.expresslySetsSpecialTerm c.version t →
      c.promulgatedAt.tick ≤ t.tick →
      ForceBeginsByCanon8 c t
  | particularDefault : PromulgatedByCanon8 c →
      c.reach = .particular →
      c.specialTermSurveyComplete → c.specialTerm = none →
      ForceBeginsByCanon8 c (c.oneMonthAfter c.promulgationDate)

/-- This historically named predicate records commencement no later than
the query instant under c.8. Continued operative force requires a separate
applicability assessment of later changes or cessation. -/
def InForceByCanon8 (c : Canon8Case) (t : Instant) : Prop :=
  ∃ start, ForceBeginsByCanon8 c start ∧ start.tick ≤ t.tick

theorem default_universal_law_waits_three_calendar_months
    (c : Canon8Case)
    (promulgated : PromulgatedByCanon8 c)
    (universal : c.reach = .universal)
    (notImmediate : ¬ c.natureImmediatelyBinds c.version)
    (survey : c.specialTermSurveyComplete)
    (none : c.specialTerm = none) :
    ForceBeginsByCanon8 c (c.threeMonthsAfter c.universalBaseDate) :=
  .universalDefault promulgated universal notImmediate survey none

/-- A shorter universal vacatio may be zero but cannot establish force
    before the identified promulgation event. -/
theorem universal_force_cannot_precede_promulgation
    (c : Canon8Case) (t : Instant) (reach : c.reach = .universal)
    (force : ForceBeginsByCanon8 c t) :
    c.promulgatedAt.tick ≤ t.tick := by
  cases force with
  | universalImmediate _ _ _ _ _ => exact Nat.le_refl _
  | universalSpecial _ _ _ _ _ order _ => exact order
  | universalDefault _ _ _ _ _ => exact c.threeMonthsLater
  | particularSpecial _ _ particular _ _ _ => rw [reach] at particular; cases particular
  | particularDefault _ particular _ _ => rw [reach] at particular; cases particular

theorem default_particular_law_waits_one_calendar_month
    (c : Canon8Case)
    (promulgated : PromulgatedByCanon8 c)
    (particular : c.reach = .particular)
    (survey : c.specialTermSurveyComplete)
    (none : c.specialTerm = none) :
    ForceBeginsByCanon8 c (c.oneMonthAfter c.promulgationDate) :=
  .particularDefault promulgated particular survey none

theorem particular_force_cannot_precede_promulgation
    (c : Canon8Case) (t : Instant) (reach : c.reach = .particular)
    (force : ForceBeginsByCanon8 c t) :
    c.promulgatedAt.tick ≤ t.tick := by
  cases force with
  | universalImmediate _ universal _ _ _ => rw [reach] at universal; cases universal
  | universalSpecial _ _ universal _ _ _ _ => rw [reach] at universal; cases universal
  | universalDefault _ universal _ _ _ => rw [reach] at universal; cases universal
  | particularSpecial _ _ _ _ _ order => exact order
  | particularDefault _ _ _ _ => exact c.oneMonthLater

theorem unpublished_version_has_no_canon8_force_route
    (c : Canon8Case) (notPromulgated : ¬ PromulgatedByCanon8 c)
    (t : Instant) : ¬ InForceByCanon8 c t := by
  intro ⟨_, began, _⟩
  cases began with
  | universalImmediate p _ _ _ _ => exact notPromulgated p
  | universalSpecial _ p _ _ _ _ _ => exact notPromulgated p
  | universalDefault p _ _ _ _ => exact notPromulgated p
  | particularSpecial _ p _ _ _ _ => exact notPromulgated p
  | particularDefault p _ _ _ => exact notPromulgated p

theorem commencement_at_later_instant (c : Canon8Case)
    (earlier later : Instant) (active : InForceByCanon8 c earlier)
    (ordered : earlier.tick ≤ later.tick) : InForceByCanon8 c later := by
  rcases active with ⟨start, begins, byEarlier⟩
  exact ⟨start, begins, Nat.le_trans byEarlier ordered⟩

end CanonLaw.Stage4.LawPromulgationAndForce
