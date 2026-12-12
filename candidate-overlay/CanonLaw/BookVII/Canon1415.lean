import Std

namespace CanonLaw.BookVII.Canon1415

/- Canon 1415: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Priority of first legitimate citation. -/
def preventionTitle (equallyCompetent : Bool) (tribunalsFirstLegitimateCitation : Bool) : Bool :=
  (equallyCompetent && tribunalsFirstLegitimateCitation)

/-- Sufficient local test: fixing tribunalsFirstLegitimateCitation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preventionTitle_blocked (equallyCompetent : Bool) :
    preventionTitle equallyCompetent false = false := by
  cases equallyCompetent <;> decide

end CanonLaw.BookVII.Canon1415
