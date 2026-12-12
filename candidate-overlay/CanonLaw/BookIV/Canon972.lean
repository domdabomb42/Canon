import Std

namespace CanonLaw.BookIV.Canon972

/- Canon 972: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Confession faculty may be granted fixed or indefinite period. -/
def facultyDurationAllowed (fixedPeriod : Bool) (indefinitePeriod : Bool) : Bool :=
  (fixedPeriod || indefinitePeriod)

/-- Sufficient local test: fixing indefinitePeriod = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem facultyDurationAllowed_sufficient (fixedPeriod : Bool) :
    facultyDurationAllowed fixedPeriod true = true := by
  cases fixedPeriod <;> decide

end CanonLaw.BookIV.Canon972
