import Std

namespace CanonLaw.BookII.Canon375

/- Canon 375: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: communion requirement for exercise. -/
def exerciseFunctionsGate (episcopalConsecration : Bool) (hierarchicalCommunion : Bool) : Bool :=
  (episcopalConsecration && hierarchicalCommunion)

/-- Sufficient local test: fixing hierarchicalCommunion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exerciseFunctionsGate_blocked (episcopalConsecration : Bool) :
    exerciseFunctionsGate episcopalConsecration false = false := by
  cases episcopalConsecration <;> decide

/-- [p1] Receipt of sanctifying, teaching and governing functions; lawful exercise separate. -/
def episcopalFunctions (episcopalConsecration : Bool) : Bool :=
  episcopalConsecration

end CanonLaw.BookII.Canon375
