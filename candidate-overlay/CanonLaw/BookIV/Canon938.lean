import Std

namespace CanonLaw.BookIV.Canon938

/- Canon 938: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: habitual reservation in only one tabernacle of church or oratory. -/
def ordinaryTabernacleNumber (count : Nat) : Bool :=
  (decide (count = 1))

/-- p2: Placement norm. -/
def tabernacleLocationNorm (prominent : Bool) (dignified : Bool) (adorned : Bool) (suitablePrayer : Bool) : Bool :=
  (prominent && dignified && adorned && suitablePrayer)

/-- Sufficient local test: fixing suitablePrayer = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem tabernacleLocationNorm_blocked (prominent : Bool) (dignified : Bool) (adorned : Bool) :
    tabernacleLocationNorm prominent dignified adorned false = false := by
  cases prominent <;> cases dignified <;> cases adorned <;> decide

/-- p3: Construction and security requirement. -/
def tabernacleSecurityNorm (immovable : Bool) (solid : Bool) (nonTransparent : Bool) (securelyLocked : Bool) : Bool :=
  (immovable && solid && nonTransparent && securelyLocked)

/-- Sufficient local test: fixing securelyLocked = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem tabernacleSecurityNorm_blocked (immovable : Bool) (solid : Bool) (nonTransparent : Bool) :
    tabernacleSecurityNorm immovable solid nonTransparent false = false := by
  cases immovable <;> cases solid <;> cases nonTransparent <;> decide

/-- p4: Exception for safer reservation. -/
def graveCauseAlternateReservation (graveCause : Bool) (suitablePlace : Bool) (moreSecure : Bool) : Bool :=
  (graveCause && suitablePlace && moreSecure)

/-- Sufficient local test: fixing moreSecure = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveCauseAlternateReservation_blocked (graveCause : Bool) (suitablePlace : Bool) :
    graveCauseAlternateReservation graveCause suitablePlace false = false := by
  cases graveCause <;> cases suitablePlace <;> decide

/-- p5: Safeguard key. -/
def tabernacleKeyCustodyDuty (churchOrOratoryResponsible : Bool) (eucharistReserved : Bool) : Bool :=
  (churchOrOratoryResponsible && eucharistReserved)

/-- Sufficient local test: fixing eucharistReserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem tabernacleKeyCustodyDuty_blocked (churchOrOratoryResponsible : Bool) :
    tabernacleKeyCustodyDuty churchOrOratoryResponsible false = false := by
  cases churchOrOratoryResponsible <;> decide

end CanonLaw.BookIV.Canon938
