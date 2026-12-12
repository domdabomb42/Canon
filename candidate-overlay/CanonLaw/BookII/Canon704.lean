import Std

namespace CanonLaw.BookII.Canon704

/- Canon 704: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Report includes separated members. -/
def separationReportDuty (reportToApostolicSee : Bool) (memberSeparated : Bool) : Bool :=
  (reportToApostolicSee && memberSeparated)

/-- Sufficient local test: fixing memberSeparated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separationReportDuty_blocked (reportToApostolicSee : Bool) :
    separationReportDuty reportToApostolicSee false = false := by
  cases reportToApostolicSee <;> decide

end CanonLaw.BookII.Canon704
