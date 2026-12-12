import Std

namespace CanonLaw.BookII.Canon298

/- Canon 298: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: association purpose classification; distinguishes institutes and societies separately. -/
def associationPurposeGate (faithful : Bool) (commonEnd : Bool) (qualifyingApostolicPurpose : Bool) : Bool :=
  (faithful && commonEnd && qualifyingApostolicPurpose)

/-- Sufficient local test: fixing qualifyingApostolicPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationPurposeGate_blocked (faithful : Bool) (commonEnd : Bool) :
    associationPurposeGate faithful commonEnd false = false := by
  cases faithful <;> cases commonEnd <;> decide

/-- [p2] Special encouragement, not exclusive membership requirement. -/
def associationCommendationDuty (faithful : Bool) (associationErectedPraisedOrCommended : Bool) : Bool :=
  (faithful && associationErectedPraisedOrCommended)

/-- Sufficient local test: fixing associationErectedPraisedOrCommended = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationCommendationDuty_blocked (faithful : Bool) :
    associationCommendationDuty faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon298
