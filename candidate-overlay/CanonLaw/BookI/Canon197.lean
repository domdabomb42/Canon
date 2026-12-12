import Std

namespace CanonLaw.BookI.Canon197

/- Canon 197: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann197-199_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reception of applicable civil prescription rule subject to canonical exception. -/
def civilPrescriptionRoute (civilLawRecognizes : Bool) (canonicalException : Bool) : Bool :=
  (civilLawRecognizes && (!canonicalException))

/-- Sufficient local test: fixing canonicalException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilPrescriptionRoute_blocked (civilLawRecognizes : Bool) :
    civilPrescriptionRoute civilLawRecognizes true = false := by
  cases civilLawRecognizes <;> decide

end CanonLaw.BookI.Canon197
