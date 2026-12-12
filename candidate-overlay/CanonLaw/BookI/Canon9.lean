import Std

namespace CanonLaw.BookI.Canon9

/- Canon 9: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Temporal gate only; not universal applicability. -/
def temporalApplication (past : Bool) (expresslyPast : Bool) : Bool :=
  ((!past) || expresslyPast)

/-- Sufficient local test: fixing expresslyPast = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporalApplication_sufficient (past : Bool) :
    temporalApplication past true = true := by
  cases past <;> decide

end CanonLaw.BookI.Canon9
