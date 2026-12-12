import Std

namespace CanonLaw.BookIV.Canon947

/- Canon 947: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Avoid even appearance of trafficking in Mass offerings. -/
def commerceProhibition (massOffering : Bool) (appearanceOfTraffic : Bool) : Bool :=
  (massOffering && appearanceOfTraffic)

/-- Sufficient local test: fixing appearanceOfTraffic = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commerceProhibition_blocked (massOffering : Bool) :
    commerceProhibition massOffering false = false := by
  cases massOffering <;> decide

end CanonLaw.BookIV.Canon947
