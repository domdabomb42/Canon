import Std

namespace CanonLaw.BookIV.Canon1130

/- Canon 1130: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission for secret celebration. -/
def secretMarriagePermissionGate (localOrdinary : Bool) (graveCause : Bool) (urgentCause : Bool) : Bool :=
  (localOrdinary && graveCause && urgentCause)

/-- Sufficient local test: fixing urgentCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secretMarriagePermissionGate_blocked (localOrdinary : Bool) (graveCause : Bool) :
    secretMarriagePermissionGate localOrdinary graveCause false = false := by
  cases localOrdinary <;> cases graveCause <;> decide

end CanonLaw.BookIV.Canon1130
