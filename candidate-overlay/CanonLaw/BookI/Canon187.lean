import Std

namespace CanonLaw.BookI.Canon187

/- Canon 187: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission to resign, not completed valid resignation. -/
def resignationPermission (responsibleForSelf : Bool) (justCause : Bool) : Bool :=
  (responsibleForSelf && justCause)

/-- Sufficient local test: fixing justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resignationPermission_blocked (responsibleForSelf : Bool) :
    resignationPermission responsibleForSelf false = false := by
  cases responsibleForSelf <;> decide

end CanonLaw.BookI.Canon187
