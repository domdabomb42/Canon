import Std

namespace CanonLaw.BookIV.Canon859

/- Canon 859: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Baptism can and must occur at nearer church or suitable place. -/
def nearerPlaceException (graveInconvenienceOfTravel : Bool) : Bool :=
  graveInconvenienceOfTravel

/-- Duty and permission in qualifying case, not arbitrary location. -/
def alternativeBaptismLocationDuty (graveInconvenience : Bool) (nearerChurchOrOratory : Bool) (suitableOtherPlace : Bool) : Bool :=
  (graveInconvenience && (nearerChurchOrOratory || suitableOtherPlace))

/-- Sufficient local test: fixing graveInconvenience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeBaptismLocationDuty_blocked (nearerChurchOrOratory : Bool) (suitableOtherPlace : Bool) :
    alternativeBaptismLocationDuty false nearerChurchOrOratory suitableOtherPlace = false := by
  cases nearerChurchOrOratory <;> cases suitableOtherPlace <;> decide

/-- Sufficient local test: fixing graveInconvenience = true, suitableOtherPlace = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeBaptismLocationDuty_sufficient (nearerChurchOrOratory : Bool) :
    alternativeBaptismLocationDuty true nearerChurchOrOratory true = true := by
  cases nearerChurchOrOratory <;> decide

end CanonLaw.BookIV.Canon859
