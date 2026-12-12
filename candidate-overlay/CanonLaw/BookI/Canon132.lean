import Std

namespace CanonLaw.BookI.Canon132

/- Canon 132: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: default successor transfer upon loss of ordinary authority. -/
def habitualFacultyTransfer (grantedToOrdinary : Bool) (grantOtherwise : Bool) (personalQualifications : Bool) : Bool :=
  (grantedToOrdinary && (!grantOtherwise) && (!personalQualifications))

/-- Sufficient local test: fixing personalQualifications = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem habitualFacultyTransfer_blocked (grantedToOrdinary : Bool) (grantOtherwise : Bool) :
    habitualFacultyTransfer grantedToOrdinary grantOtherwise true = false := by
  cases grantedToOrdinary <;> cases grantOtherwise <;> decide

/-- §1: habitual faculties governed by delegated-power provisions, §2 special transfer. -/
def habitualFacultyDelegationRegime (habitualFaculty : Bool) : Bool :=
  habitualFaculty

end CanonLaw.BookI.Canon132
