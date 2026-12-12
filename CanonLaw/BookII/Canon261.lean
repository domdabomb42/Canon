import Std

namespace CanonLaw.BookII.Canon261

/- Canon 261: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: responsibility for student observance of formation program and rule. -/
def studentNormOversightDuty (rectorOrSubordinateModeratorTeacher : Bool) : Bool :=
  rectorOrSubordinateModeratorTeacher

/-- [p2] Monitor performance under formation program and seminary rule. -/
def teacherOversightDuty (rectorOrStudyDirector : Bool) : Bool :=
  rectorOrStudyDirector

end CanonLaw.BookII.Canon261
