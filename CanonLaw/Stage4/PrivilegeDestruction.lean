import CanonLaw.Stage4.PrivilegeCessation
import CanonLaw.Stage4.TimeComputation

/-! C.78 §3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Destruction and
restoration are identified events; the calendar convention for fifty years
is supplied rather than selected here. -/
namespace CanonLaw.Stage4.PrivilegeDestruction

open CanonLaw.Ontology
open CanonLaw.Stage4

inductive RealTarget where
  | thing (identity : String)
  | place (identity : TerritoryId)
  deriving DecidableEq

structure DestructionCase where
  privilege : PrivilegeCessation.PrivilegeCase
  target : RealTarget
  attachesTo : ActId → RealTarget → Prop
  establishedAttachment : attachesTo privilege.act.identity target
  facts : CoherentFacts
  destructionEvent : EventId
  destructionTime : Instant
  grantBeforeDestruction : privilege.act.issuedAt.tick ≤ destructionTime.tick
  privilegeInForceBeforeDestruction : ActId → Instant → Prop
  eventOccurred : facts.facts.eventOccurred destructionEvent destructionTime
  completelyDestroyed : EventId → RealTarget → Prop

inductive CeasedByCompleteDestructionByCanon78p3
    (c : DestructionCase) : Prop where
  | complete :
      c.privilegeInForceBeforeDestruction c.privilege.act.identity c.destructionTime →
      c.completelyDestroyed c.destructionEvent c.target →
      CeasedByCompleteDestructionByCanon78p3 c

theorem complete_destruction_ends_identified_real_privilege
    (c : DestructionCase)
    (inForce : c.privilegeInForceBeforeDestruction c.privilege.act.identity c.destructionTime)
    (complete : c.completelyDestroyed c.destructionEvent c.target) :
    CeasedByCompleteDestructionByCanon78p3 c :=
  .complete inForce complete

theorem partial_destruction_does_not_meet_canon78p3_route
    (c : DestructionCase)
    (notComplete : ¬ c.completelyDestroyed c.destructionEvent c.target) :
    ¬ CeasedByCompleteDestructionByCanon78p3 c := by
  intro ceased
  cases ceased with
  | complete _ h => exact notComplete h

structure LocalRestorationCase where
  destruction : DestructionCase
  place : TerritoryId
  localTarget : destruction.target = .place place
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  fiftyYearsAdvance : ∀ date,
    calendar.ordinalDay date < calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model date (.years 50)).date
  restorationEvent : EventId
  distinctRestoration : restorationEvent ≠ destruction.destructionEvent
  restorationTime : Instant
  restorationOccurred : destruction.facts.facts.eventOccurred
    restorationEvent restorationTime
  restoresPlace : EventId → TerritoryId → Prop
  restorationFollowsDestruction :
    destruction.destructionTime.tick ≤ restorationTime.tick

def FiftyYearRestorationEndpoint (c : LocalRestorationCase) :
    CalendarDate :=
  (TimeComputation.defaultFinalEndpoint c.calendar.model
    (c.dateAt c.destruction.destructionTime) (.years 50)).date

inductive RevivesByCanon78p3 (c : LocalRestorationCase) : Prop where
  | timely :
      CeasedByCompleteDestructionByCanon78p3 c.destruction →
      c.restoresPlace c.restorationEvent c.place →
      c.calendar.ordinalDay (c.dateAt c.restorationTime) ≤
        c.calendar.ordinalDay (FiftyYearRestorationEndpoint c) →
      RevivesByCanon78p3 c

theorem local_privilege_revives_if_restored_within_fifty_years
    (c : LocalRestorationCase)
    (ceased : CeasedByCompleteDestructionByCanon78p3 c.destruction)
    (restored : c.restoresPlace c.restorationEvent c.place)
    (within : c.calendar.ordinalDay (c.dateAt c.restorationTime) ≤
      c.calendar.ordinalDay (FiftyYearRestorationEndpoint c)) :
    RevivesByCanon78p3 c :=
  .timely ceased restored within

theorem fifty_year_endpoint_follows_destruction_date
    (c : LocalRestorationCase) :
    c.calendar.ordinalDay (c.dateAt c.destruction.destructionTime) <
      c.calendar.ordinalDay (FiftyYearRestorationEndpoint c) :=
  c.fiftyYearsAdvance (c.dateAt c.destruction.destructionTime)

theorem restoration_after_fifty_year_endpoint_does_not_revive
    (c : LocalRestorationCase)
    (late : c.calendar.ordinalDay (FiftyYearRestorationEndpoint c) <
      c.calendar.ordinalDay (c.dateAt c.restorationTime)) :
    ¬ RevivesByCanon78p3 c := by
  intro revival
  cases revival with
  | timely _ _ within => exact (Nat.not_lt_of_ge within) late

theorem mere_rebuilding_without_restoration_relation_does_not_revive
    (c : LocalRestorationCase)
    (notRestored : ¬ c.restoresPlace c.restorationEvent c.place) :
    ¬ RevivesByCanon78p3 c := by
  intro revival
  cases revival with
  | timely _ restored _ => exact notRestored restored

end CanonLaw.Stage4.PrivilegeDestruction
