import Std

namespace CanonLaw.BookIII.Canon765

/- Canon 765: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Additional permission condition. -/
def religiousPreachingPermissionGate (preachingToReligious : Bool) (inTheirChurchOrOratory : Bool) (competentSuperiorPermission : Bool) : Bool :=
  (preachingToReligious && inTheirChurchOrOratory && competentSuperiorPermission)

/-- Sufficient local test: fixing competentSuperiorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousPreachingPermissionGate_blocked (preachingToReligious : Bool) (inTheirChurchOrOratory : Bool) :
    religiousPreachingPermissionGate preachingToReligious inTheirChurchOrOratory false = false := by
  cases preachingToReligious <;> cases inTheirChurchOrOratory <;> decide

end CanonLaw.BookIII.Canon765
