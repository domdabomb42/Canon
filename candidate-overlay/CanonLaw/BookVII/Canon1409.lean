import Std

namespace CanonLaw.BookVII.Canon1409

/- Canon 1409: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: fallback to petitioner forum. -/
def petitionerFallbackForum (respondentLocationsUnknown : Bool) (noOtherLegitimateForum : Bool) : Bool :=
  (respondentLocationsUnknown && noOtherLegitimateForum)

/-- Sufficient local test: fixing noOtherLegitimateForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem petitionerFallbackForum_blocked (respondentLocationsUnknown : Bool) :
    petitionerFallbackForum respondentLocationsUnknown false = false := by
  cases respondentLocationsUnknown <;> decide

/-- §1: transient forum title. -/
def transientResidenceForum (transient : Bool) (actualResidenceInTerritory : Bool) : Bool :=
  (transient && actualResidenceInTerritory)

/-- Sufficient local test: fixing actualResidenceInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transientResidenceForum_blocked (transient : Bool) :
    transientResidenceForum transient false = false := by
  cases transient <;> decide

end CanonLaw.BookVII.Canon1409
