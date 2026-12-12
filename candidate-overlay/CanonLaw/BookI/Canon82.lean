import Std

namespace CanonLaw.BookI.Canon82

/- Canon 82: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Nonuse/contrary use alone cannot extinguish nonburdensome privilege. -/
def nonuseNoCessation (notBurdensome : Bool) (nonuseOrContraryUse : Bool) : Bool :=
  (notBurdensome && nonuseOrContraryUse)

/-- Sufficient local test: fixing nonuseOrContraryUse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonuseNoCessation_blocked (notBurdensome : Bool) :
    nonuseNoCessation notBurdensome false = false := by
  cases notBurdensome <;> decide

/-- Burdensome privilege lost by legitimate prescription; duration not invented. -/
def prescriptionCessation (burdensOthers : Bool) (legitimatePrescription : Bool) : Bool :=
  (burdensOthers && legitimatePrescription)

/-- Sufficient local test: fixing legitimatePrescription = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prescriptionCessation_blocked (burdensOthers : Bool) :
    prescriptionCessation burdensOthers false = false := by
  cases burdensOthers <;> decide

end CanonLaw.BookI.Canon82
