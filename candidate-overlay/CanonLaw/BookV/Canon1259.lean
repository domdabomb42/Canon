import Std

namespace CanonLaw.BookV.Canon1259

/- Canon 1259: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Church may acquire by just lawful modes. -/
def acquisitionModeGate (justMode : Bool) (naturalOrPositiveLawPermits : Bool) : Bool :=
  (justMode && naturalOrPositiveLawPermits)

/-- Sufficient local test: fixing naturalOrPositiveLawPermits = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem acquisitionModeGate_blocked (justMode : Bool) :
    acquisitionModeGate justMode false = false := by
  cases justMode <;> decide

end CanonLaw.BookV.Canon1259
