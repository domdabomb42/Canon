import Std

namespace CanonLaw.BookVII.Canon1496

/- Canon 1496: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: subject to canon 1498. -/
def sequestrationEntitlementGate (probableRightToThing : Bool) (heldByOther : Bool) (threatOfDamageUnlessSecured : Bool) : Bool :=
  (probableRightToThing && heldByOther && threatOfDamageUnlessSecured)

/-- Sufficient local test: fixing threatOfDamageUnlessSecured = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sequestrationEntitlementGate_blocked (probableRightToThing : Bool) (heldByOther : Bool) :
    sequestrationEntitlementGate probableRightToThing heldByOther false = false := by
  cases probableRightToThing <;> cases heldByOther <;> decide

/-- p2: Entitlement to seek restraint in circumstances analogous to §1, subject to 1498. -/
def restraintEntitlement (probableRight : Bool) (threatOfHarm : Bool) (restraintNeeded : Bool) : Bool :=
  (probableRight && threatOfHarm && restraintNeeded)

/-- Sufficient local test: fixing restraintNeeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem restraintEntitlement_blocked (probableRight : Bool) (threatOfHarm : Bool) :
    restraintEntitlement probableRight threatOfHarm false = false := by
  cases probableRight <;> cases threatOfHarm <;> decide

/-- Entitlement with express 1498 limitation. -/
def sequestrationWith1498Exception (probableRight : Bool) (heldByOther : Bool) (threatOfDamage : Bool) (alternativeRepair : Bool) (suitableSecurity : Bool) : Bool :=
  (probableRight && heldByOther && threatOfDamage && (!(alternativeRepair && suitableSecurity)))

/-- Sufficient local test: fixing threatOfDamage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sequestrationWith1498Exception_blocked (probableRight : Bool) (heldByOther : Bool) (alternativeRepair : Bool) (suitableSecurity : Bool) :
    sequestrationWith1498Exception probableRight heldByOther false alternativeRepair suitableSecurity = false := by
  cases probableRight <;> cases heldByOther <;> cases alternativeRepair <;> cases suitableSecurity <;> decide

end CanonLaw.BookVII.Canon1496
