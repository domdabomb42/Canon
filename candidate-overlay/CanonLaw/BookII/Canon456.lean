import Std

namespace CanonLaw.BookII.Canon456

/- Canon 456: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Acts and decrees sent to Apostolic See. -/
def reportDuty (plenaryEnded : Bool) (conferencePresident : Bool) : Bool :=
  (plenaryEnded && conferencePresident)

/-- Sufficient local test: fixing conferencePresident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reportDuty_blocked (plenaryEnded : Bool) :
    reportDuty plenaryEnded false = false := by
  cases plenaryEnded <;> decide

end CanonLaw.BookII.Canon456
