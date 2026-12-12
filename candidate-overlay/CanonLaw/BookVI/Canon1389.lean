import Std

namespace CanonLaw.BookVI.Canon1389

/- Canon 1389: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Residual just penalty ground. -/
def residualSacredMinistryOffence (unlawfulExerciseSacredMinistry : Bool) (outside1379To1388 : Bool) : Bool :=
  (unlawfulExerciseSacredMinistry && outside1379To1388)

/-- Sufficient local test: fixing outside1379To1388 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residualSacredMinistryOffence_blocked (unlawfulExerciseSacredMinistry : Bool) :
    residualSacredMinistryOffence unlawfulExerciseSacredMinistry false = false := by
  cases unlawfulExerciseSacredMinistry <;> decide

end CanonLaw.BookVI.Canon1389
