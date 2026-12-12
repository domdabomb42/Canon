import Std

namespace CanonLaw.BookI.Canon130

/- Canon 130: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Internal-only exercise normally lacks recognized external effects. -/
def externalRecognitionGate (internalForumOnly : Bool) (recognitionByLaw : Bool) : Bool :=
  ((!internalForumOnly) || recognitionByLaw)

/-- Sufficient local test: fixing recognitionByLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalRecognitionGate_sufficient (internalForumOnly : Bool) :
    externalRecognitionGate internalForumOnly true = true := by
  cases internalForumOnly <;> decide

end CanonLaw.BookI.Canon130
