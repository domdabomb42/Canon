import Std

namespace CanonLaw.BookIII.Canon818

/- Canon 818: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- cc.810,812,813. -/
def catholicUniversityRulesApply (ecclesiasticalUniversityOrFaculty : Bool) : Bool :=
  ecclesiasticalUniversityOrFaculty

/-- [main] Only the three specified canons extended by this provision; other applicability not denied. -/
def specifiedUniversityNormsExtend (ecclesiasticalUniversityOrFaculty : Bool) (canonNumber : Nat) : Bool :=
  (ecclesiasticalUniversityOrFaculty && ((decide (canonNumber = 810)) || (decide (canonNumber = 812)) || (decide (canonNumber = 813))))

end CanonLaw.BookIII.Canon818
