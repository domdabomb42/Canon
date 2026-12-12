import Std

namespace CanonLaw.BookIV.Canon903

/- Canon 903: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Admission grounds for unknown priest. -/
def visitingPriestAdmissionGate (recommendationWithinYear : Bool) (prudentJudgmentNoImpediment : Bool) : Bool :=
  (recommendationWithinYear || prudentJudgmentNoImpediment)

/-- Sufficient local test: fixing prudentJudgmentNoImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem visitingPriestAdmissionGate_sufficient (recommendationWithinYear : Bool) :
    visitingPriestAdmissionGate recommendationWithinYear true = true := by
  cases recommendationWithinYear <;> decide

end CanonLaw.BookIV.Canon903
