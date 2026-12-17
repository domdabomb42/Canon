import CanonLaw.Core.Identity

namespace CanonLaw.Ontology
/-- Calendar components are uninterpreted until a reckoning convention is supplied. -/
structure CalendarDate where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, DecidableEq
structure Instant where tick : Nat deriving Repr, DecidableEq
structure Duration where ticks : Nat deriving Repr, DecidableEq
structure Age where completedYears : Nat deriving Repr, DecidableEq
structure Interval where
  start : Instant
  finish : Instant
  ordered : start.tick ≤ finish.tick
structure Deadline where
  trigger : Instant
  due : Instant
  ordered : trigger.tick ≤ due.tick
structure BirthEvent where
  person : PhysicalPersonId
  date : CalendarDate
theorem interval_order (i : Interval) : i.start.tick ≤ i.finish.tick := i.ordered
theorem deadline_order (d : Deadline) : d.trigger.tick ≤ d.due.tick := d.ordered
end CanonLaw.Ontology
