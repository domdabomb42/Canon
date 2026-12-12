import Std

namespace CanonLaw.BookII.Canon693

/- Canon 693: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Incardination by law after experimental period. -/
def experimentalIncardination (experimentalReception : Bool) (years : Nat) (bishopRefused : Bool) : Bool :=
  (experimentalReception && (decide (years ≥ 5)) && (!bishopRefused))

/-- Departure indult cannot be granted before bishop willing to receive or admit experimentally is found. -/
def clericDepartureIndultBar (religiousCleric : Bool) (noReceivingOrAtLeastExperimentalBishop : Bool) : Bool :=
  (religiousCleric && noReceivingOrAtLeastExperimentalBishop)

/-- Sufficient local test: fixing noReceivingOrAtLeastExperimentalBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericDepartureIndultBar_blocked (religiousCleric : Bool) :
    clericDepartureIndultBar religiousCleric false = false := by
  cases religiousCleric <;> decide

end CanonLaw.BookII.Canon693
