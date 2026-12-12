import Std

namespace CanonLaw.BookIV.Canon1125

/- Canon 1125: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission conditions; local ordinary discretion. -/
def mixedPermissionGate (justReasonableCause : Bool) (catholicPromises : Bool) (otherInformed : Bool) (bothInstructed : Bool) : Bool :=
  (justReasonableCause && catholicPromises && otherInformed && bothInstructed)

/-- Sufficient local test: fixing bothInstructed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mixedPermissionGate_blocked (justReasonableCause : Bool) (catholicPromises : Bool) (otherInformed : Bool) :
    mixedPermissionGate justReasonableCause catholicPromises otherInformed false = false := by
  cases justReasonableCause <;> cases catholicPromises <;> cases otherInformed <;> decide

/-- maini1: Catholic declaration and promise. -/
def catholicPartyPromisesGate (readyToRemoveFaithDefectionDanger : Bool) (sincereBestEffortsPromiseChildren : Bool) : Bool :=
  (readyToRemoveFaithDefectionDanger && sincereBestEffortsPromiseChildren)

/-- Sufficient local test: fixing sincereBestEffortsPromiseChildren = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicPartyPromisesGate_blocked (readyToRemoveFaithDefectionDanger : Bool) :
    catholicPartyPromisesGate readyToRemoveFaithDefectionDanger false = false := by
  cases readyToRemoveFaithDefectionDanger <;> decide

/-- maini2: Awareness not reciprocal promise. -/
def nonCatholicPromiseAwarenessGate (informedAppropriately : Bool) (trulyAware : Bool) : Bool :=
  (informedAppropriately && trulyAware)

/-- Sufficient local test: fixing trulyAware = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicPromiseAwarenessGate_blocked (informedAppropriately : Bool) :
    nonCatholicPromiseAwarenessGate informedAppropriately false = false := by
  cases informedAppropriately <;> decide

/-- maini3: Joint instruction and nonexclusion condition. -/
def bothPartiesMarriageInstructionGate (bothInstructed : Bool) (essentialPurposesPropertiesNotExcluded : Bool) : Bool :=
  (bothInstructed && essentialPurposesPropertiesNotExcluded)

/-- Sufficient local test: fixing essentialPurposesPropertiesNotExcluded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bothPartiesMarriageInstructionGate_blocked (bothInstructed : Bool) :
    bothPartiesMarriageInstructionGate bothInstructed false = false := by
  cases bothInstructed <;> decide

end CanonLaw.BookIV.Canon1125
