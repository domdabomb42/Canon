import Std

namespace CanonLaw.BookII.Canon300

/- Canon 300: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Association cannot take Catholic name without competent consent under c.312. -/
def catholicNameBar (claimsCatholicName : Bool) (competentConsent : Bool) : Bool :=
  (claimsCatholicName && (!competentConsent))

/-- Sufficient local test: fixing competentConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicNameBar_blocked (claimsCatholicName : Bool) :
    catholicNameBar claimsCatholicName true = false := by
  cases claimsCatholicName <;> decide

end CanonLaw.BookII.Canon300
