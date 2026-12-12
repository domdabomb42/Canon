import Std

namespace CanonLaw.BookII.Canon670

/- Canon 670: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary support according to constitutions. -/
def instituteProvisionDuty (institute : Bool) (memberVocationalNeed : Bool) : Bool :=
  (institute && memberVocationalNeed)

/-- Sufficient local test: fixing memberVocationalNeed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteProvisionDuty_blocked (institute : Bool) :
    instituteProvisionDuty institute false = false := by
  cases institute <;> decide

end CanonLaw.BookII.Canon670
