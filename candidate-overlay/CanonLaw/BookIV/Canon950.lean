import Std

namespace CanonLaw.BookIV.Canon950

/- Canon 950: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Determine number by offering established at donor's residence. -/
def donorPlaceRateGate (sumWithoutNumber : Bool) (noOtherIntentEvidence : Bool) : Bool :=
  (sumWithoutNumber && noOtherIntentEvidence)

/-- Sufficient local test: fixing noOtherIntentEvidence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem donorPlaceRateGate_blocked (sumWithoutNumber : Bool) :
    donorPlaceRateGate sumWithoutNumber false = false := by
  cases sumWithoutNumber <;> decide

end CanonLaw.BookIV.Canon950
