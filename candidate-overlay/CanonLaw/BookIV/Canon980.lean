import Std

namespace CanonLaw.BookIV.Canon980

/- Canon 980: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Absolution not refused or delayed. -/
def nonRefusalDuty (noDoubtDisposition : Bool) (asksAbsolution : Bool) : Bool :=
  (noDoubtDisposition && asksAbsolution)

/-- Sufficient local test: fixing asksAbsolution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonRefusalDuty_blocked (noDoubtDisposition : Bool) :
    nonRefusalDuty noDoubtDisposition false = false := by
  cases noDoubtDisposition <;> decide

end CanonLaw.BookIV.Canon980
