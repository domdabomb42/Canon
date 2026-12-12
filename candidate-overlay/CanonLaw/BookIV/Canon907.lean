import Std

namespace CanonLaw.BookIV.Canon907

/- Canon 907: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prohibition at Eucharistic celebration. -/
def priestlyPrayerRestriction (deaconOrLay : Bool) (priestReservedPrayerOrAction : Bool) : Bool :=
  (deaconOrLay && priestReservedPrayerOrAction)

/-- Sufficient local test: fixing priestReservedPrayerOrAction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priestlyPrayerRestriction_blocked (deaconOrLay : Bool) :
    priestlyPrayerRestriction deaconOrLay false = false := by
  cases deaconOrLay <;> decide

end CanonLaw.BookIV.Canon907
