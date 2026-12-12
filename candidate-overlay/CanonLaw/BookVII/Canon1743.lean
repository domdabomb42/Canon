import Std

namespace CanonLaw.BookVII.Canon1743

/- Canon 1743: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Conditional resignation permitted on these conditions. -/
def conditionalResignationGate (bishopCanLegitimatelyAccept : Bool) (bishopActuallyAccepts : Bool) : Bool :=
  (bishopCanLegitimatelyAccept && bishopActuallyAccepts)

/-- Sufficient local test: fixing bishopActuallyAccepts = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conditionalResignationGate_blocked (bishopCanLegitimatelyAccept : Bool) :
    conditionalResignationGate bishopCanLegitimatelyAccept false = false := by
  cases bishopCanLegitimatelyAccept <;> decide

end CanonLaw.BookVII.Canon1743
