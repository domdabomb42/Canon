import Std

namespace CanonLaw.BookVII.Canon1506

/- Canon 1506: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Deemed acceptance after sequential periods. -/
def deemedAcceptanceGate (judgeSilentMonth : Bool) (partyInsisted : Bool) (silenceFurtherTenDays : Bool) : Bool :=
  (judgeSilentMonth && partyInsisted && silenceFurtherTenDays)

/-- Sufficient local test: fixing silenceFurtherTenDays = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deemedAcceptanceGate_blocked (judgeSilentMonth : Bool) (partyInsisted : Bool) :
    deemedAcceptanceGate judgeSilentMonth partyInsisted false = false := by
  cases judgeSilentMonth <;> cases partyInsisted <;> decide

end CanonLaw.BookVII.Canon1506
