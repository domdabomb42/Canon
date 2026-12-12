import Std

namespace CanonLaw.BookIV.Canon941

/- Canon 941: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no exposition during Mass in same area. -/
def expositionDuringMassProhibition (massCelebrated : Bool) (sameArea : Bool) : Bool :=
  (massCelebrated && sameArea)

/-- Sufficient local test: fixing sameArea = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expositionDuringMassProhibition_blocked (massCelebrated : Bool) :
    expositionDuringMassProhibition massCelebrated false = false := by
  cases massCelebrated <;> decide

/-- p1: Exposition permission route; simultaneous Mass restriction separate. -/
def expositionLocalGate (reservationPermitted : Bool) (liturgicalNormsObserved : Bool) : Bool :=
  (reservationPermitted && liturgicalNormsObserved)

/-- Sufficient local test: fixing liturgicalNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expositionLocalGate_blocked (reservationPermitted : Bool) :
    expositionLocalGate reservationPermitted false = false := by
  cases reservationPermitted <;> decide

end CanonLaw.BookIV.Canon941
