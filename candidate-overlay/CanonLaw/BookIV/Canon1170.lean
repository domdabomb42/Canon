import Std

namespace CanonLaw.BookIV.Canon1170

/- Canon 1170: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Blessings may be given subject to prohibition. -/
def nonCatholicBlessingGate (catechumenOrNonCatholic : Bool) (noChurchProhibition : Bool) : Bool :=
  (catechumenOrNonCatholic && noChurchProhibition)

/-- Sufficient local test: fixing noChurchProhibition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicBlessingGate_blocked (catechumenOrNonCatholic : Bool) :
    nonCatholicBlessingGate catechumenOrNonCatholic false = false := by
  cases catechumenOrNonCatholic <;> decide

end CanonLaw.BookIV.Canon1170
