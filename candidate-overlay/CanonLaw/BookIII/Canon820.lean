import Std

namespace CanonLaw.BookIII.Canon820

/- Canon 820: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Cooperation according to discipline. -/
def academicCooperationDuty (ecclesiasticalFacultyModeratorOrProfessor : Bool) (cooperationPossible : Bool) : Bool :=
  (ecclesiasticalFacultyModeratorOrProfessor && cooperationPossible)

/-- Sufficient local test: fixing cooperationPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem academicCooperationDuty_blocked (ecclesiasticalFacultyModeratorOrProfessor : Bool) :
    academicCooperationDuty ecclesiasticalFacultyModeratorOrProfessor false = false := by
  cases ecclesiasticalFacultyModeratorOrProfessor <;> decide

end CanonLaw.BookIII.Canon820
