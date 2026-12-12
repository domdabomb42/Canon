import Std

namespace CanonLaw.BookIV.Canon1197

/- Canon 1197: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Maker may commute to equal or better good. -/
def makerCommutationGate (privateVow : Bool) (equalOrBetterGood : Bool) : Bool :=
  (privateVow && equalOrBetterGood)

/-- Sufficient local test: fixing equalOrBetterGood = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem makerCommutationGate_blocked (privateVow : Bool) :
    makerCommutationGate privateVow false = false := by
  cases privateVow <;> decide

end CanonLaw.BookIV.Canon1197
