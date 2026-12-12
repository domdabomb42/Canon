import Std

namespace CanonLaw.BookIV.Canon960

/- Canon 960: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception to individual integral confession and absolution as ordinary means. -/
def ordinaryReconciliationException (physicalImpossibility : Bool) (moralImpossibility : Bool) : Bool :=
  (physicalImpossibility || moralImpossibility)

/-- Sufficient local test: fixing moralImpossibility = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryReconciliationException_sufficient (physicalImpossibility : Bool) :
    ordinaryReconciliationException physicalImpossibility true = true := by
  cases physicalImpossibility <;> decide

end CanonLaw.BookIV.Canon960
