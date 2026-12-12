import Std

namespace CanonLaw.BookII.Canon343

/- Canon 343: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception to consultative function. -/
def deliberativeDecisionGate (papalDeliberativeGrant : Bool) (papalRatification : Bool) : Bool :=
  (papalDeliberativeGrant && papalRatification)

/-- Sufficient local test: fixing papalRatification = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deliberativeDecisionGate_blocked (papalDeliberativeGrant : Bool) :
    deliberativeDecisionGate papalDeliberativeGrant false = false := by
  cases papalDeliberativeGrant <;> decide

end CanonLaw.BookII.Canon343
