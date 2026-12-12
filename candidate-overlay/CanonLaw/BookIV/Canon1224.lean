import Std

namespace CanonLaw.BookIV.Canon1224

/- Canon 1224: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: prior visit and suitability. -/
def oratoryPermissionGate (placeInspected : Bool) (properlyPrepared : Bool) : Bool :=
  (placeInspected && properlyPrepared)

/-- Sufficient local test: fixing properlyPrepared = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oratoryPermissionGate_blocked (placeInspected : Bool) :
    oratoryPermissionGate placeInspected false = false := by
  cases placeInspected <;> decide

/-- p2: No profane conversion without authority. -/
def oratoryConversionBar (oratoryPermissionGranted : Bool) (authorityOfSameOrdinary : Bool) : Bool :=
  (oratoryPermissionGranted && (!authorityOfSameOrdinary))

/-- Sufficient local test: fixing authorityOfSameOrdinary = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oratoryConversionBar_blocked (oratoryPermissionGranted : Bool) :
    oratoryConversionBar oratoryPermissionGranted true = false := by
  cases oratoryPermissionGranted <;> decide

end CanonLaw.BookIV.Canon1224
