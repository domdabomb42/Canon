import Std

namespace CanonLaw.BookIV.Canon1210

/- Canon 1210: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Other uses permitted under conditions. -/
def exceptionalUseGate (ordinaryPermission : Bool) (individualCase : Bool) (compatibleHoliness : Bool) : Bool :=
  (ordinaryPermission && individualCase && compatibleHoliness)

/-- Sufficient local test: fixing compatibleHoliness = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exceptionalUseGate_blocked (ordinaryPermission : Bool) (individualCase : Bool) :
    exceptionalUseGate ordinaryPermission individualCase false = false := by
  cases ordinaryPermission <;> cases individualCase <;> decide

end CanonLaw.BookIV.Canon1210
