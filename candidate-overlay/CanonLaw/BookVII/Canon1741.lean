import Std

namespace CanonLaw.BookVII.Canon1741

/- Canon 1741: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 4°: one enumerated ground, not exhaustive. -/
def persistentNeglectRemovalGround (graveNeglectOrViolation : Bool) (warningGiven : Bool) (persists : Bool) : Bool :=
  (graveNeglectOrViolation && warningGiven && persists)

/-- Sufficient local test: fixing persists = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem persistentNeglectRemovalGround_blocked (graveNeglectOrViolation : Bool) (warningGiven : Bool) :
    persistentNeglectRemovalGround graveNeglectOrViolation warningGiven false = false := by
  cases graveNeglectOrViolation <;> cases warningGiven <;> decide

/-- 5°: financial harm ground. -/
def financialMismanagementRemovalGround (poorAdministration : Bool) (graveChurchHarm : Bool) (noOtherRemedy : Bool) : Bool :=
  (poorAdministration && graveChurchHarm && noOtherRemedy)

/-- Sufficient local test: fixing noOtherRemedy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem financialMismanagementRemovalGround_blocked (poorAdministration : Bool) (graveChurchHarm : Bool) :
    financialMismanagementRemovalGround poorAdministration graveChurchHarm false = false := by
  cases poorAdministration <;> cases graveChurchHarm <;> decide

/-- n.1: specific ground, nonexhaustive enumeration. -/
def communionHarmRemovalGround (conduct : Bool) (graveHarmOrDisturbanceToCommunion : Bool) : Bool :=
  (conduct && graveHarmOrDisturbanceToCommunion)

/-- Sufficient local test: fixing graveHarmOrDisturbanceToCommunion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem communionHarmRemovalGround_blocked (conduct : Bool) :
    communionHarmRemovalGround conduct false = false := by
  cases conduct <;> decide

/-- n.2: incapacity and effect on useful ministry. -/
def incapacityRemovalGround (ineptitudeOrPermanentInfirmity : Bool) (preventsUsefulMinistry : Bool) : Bool :=
  (ineptitudeOrPermanentInfirmity && preventsUsefulMinistry)

/-- Sufficient local test: fixing preventsUsefulMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incapacityRemovalGround_blocked (ineptitudeOrPermanentInfirmity : Bool) :
    incapacityRemovalGround ineptitudeOrPermanentInfirmity false = false := by
  cases ineptitudeOrPermanentInfirmity <;> decide

/-- n.3: alternative reputation loss or aversion not expected to cease soon. -/
def reputationOrAversionRemovalGround (lostReputationAmongUprightSeriousParishioners : Bool) (persistentAversionForeseen : Bool) : Bool :=
  (lostReputationAmongUprightSeriousParishioners || persistentAversionForeseen)

/-- Sufficient local test: fixing persistentAversionForeseen = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reputationOrAversionRemovalGround_sufficient (lostReputationAmongUprightSeriousParishioners : Bool) :
    reputationOrAversionRemovalGround lostReputationAmongUprightSeriousParishioners true = true := by
  cases lostReputationAmongUprightSeriousParishioners <;> decide

end CanonLaw.BookVII.Canon1741
