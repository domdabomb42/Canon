import Std

namespace CanonLaw.BookIV.Canon1128

/- Canon 1128: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Spiritual aid and unity support. -/
def mixedPastoralCareDuty (mixedMarriage : Bool) (pastorOrOrdinary : Bool) : Bool :=
  (mixedMarriage && pastorOrOrdinary)

/-- Sufficient local test: fixing pastorOrOrdinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mixedPastoralCareDuty_blocked (mixedMarriage : Bool) :
    mixedPastoralCareDuty mixedMarriage false = false := by
  cases mixedMarriage <;> decide

end CanonLaw.BookIV.Canon1128
