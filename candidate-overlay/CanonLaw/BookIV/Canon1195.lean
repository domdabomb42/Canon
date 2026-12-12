import Std

namespace CanonLaw.BookIV.Canon1195

/- Canon 1195: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Suspension while disadvantage continues. -/
def suspensionGate (powerOverMatter : Bool) (fulfillmentDisadvantage : Bool) : Bool :=
  (powerOverMatter && fulfillmentDisadvantage)

/-- Sufficient local test: fixing fulfillmentDisadvantage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suspensionGate_blocked (powerOverMatter : Bool) :
    suspensionGate powerOverMatter false = false := by
  cases powerOverMatter <;> decide

end CanonLaw.BookIV.Canon1195
