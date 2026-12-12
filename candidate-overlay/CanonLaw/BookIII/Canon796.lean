import Std

namespace CanonLaw.BookIII.Canon796

/- Canon 796: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: collaboration. -/
def parentTeacherCooperationDuty (parentOrTeacher : Bool) (educationalRelationship : Bool) : Bool :=
  (parentOrTeacher && educationalRelationship)

/-- Sufficient local test: fixing educationalRelationship = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parentTeacherCooperationDuty_blocked (parentOrTeacher : Bool) :
    parentTeacherCooperationDuty parentOrTeacher false = false := by
  cases parentOrTeacher <;> decide

/-- [p1] Value school as assistance to parents' educational task. -/
def schoolEsteemDuty (faithful : Bool) : Bool :=
  faithful

/-- [p2] Listen to parents and value associations or meetings. -/
def parentAssociationSupportDuty (schoolTeacher : Bool) (parentsOfPupils : Bool) : Bool :=
  (schoolTeacher && parentsOfPupils)

/-- Sufficient local test: fixing parentsOfPupils = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parentAssociationSupportDuty_blocked (schoolTeacher : Bool) :
    parentAssociationSupportDuty schoolTeacher false = false := by
  cases schoolTeacher <;> decide

end CanonLaw.BookIII.Canon796
