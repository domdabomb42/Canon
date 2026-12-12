import Std

namespace CanonLaw.BookII.Canon549

/- Canon 549: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Fallback to c.541 §1. -/
def absentPastorSubstitutionGate (pastorAbsent : Bool) (bishopOtherwise : Bool) (administratorAppointed : Bool) : Bool :=
  (pastorAbsent && (!bishopOtherwise) && (!administratorAppointed))

/-- Sufficient local test: fixing administratorAppointed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentPastorSubstitutionGate_blocked (pastorAbsent : Bool) (bishopOtherwise : Bool) :
    absentPastorSubstitutionGate pastorAbsent bishopOtherwise true = false := by
  cases pastorAbsent <;> cases bishopOtherwise <;> decide

end CanonLaw.BookII.Canon549
