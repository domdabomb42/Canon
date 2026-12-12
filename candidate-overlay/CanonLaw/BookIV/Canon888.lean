import Std

namespace CanonLaw.BookIV.Canon888

/- Canon 888: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May exercise faculty in exempt places within territory. -/
def exemptPlaceFaculty (ministerWithinAuthorizedTerritory : Bool) (exemptPlace : Bool) : Bool :=
  (ministerWithinAuthorizedTerritory && exemptPlace)

/-- Sufficient local test: fixing exemptPlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exemptPlaceFaculty_blocked (ministerWithinAuthorizedTerritory : Bool) :
    exemptPlaceFaculty ministerWithinAuthorizedTerritory false = false := by
  cases ministerWithinAuthorizedTerritory <;> decide

end CanonLaw.BookIV.Canon888
