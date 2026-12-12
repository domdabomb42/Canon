import Std

namespace CanonLaw.BookVII.Canon1491

/- Canon 1491: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Action and exception protect right. -/
def rightActionExceptionProtection (right : Bool) (noExpressException : Bool) : Bool :=
  (right && noExpressException)

/-- Sufficient local test: fixing noExpressException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rightActionExceptionProtection_blocked (right : Bool) :
    rightActionExceptionProtection right false = false := by
  cases right <;> decide

end CanonLaw.BookVII.Canon1491
