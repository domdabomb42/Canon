import Std

namespace CanonLaw.BookIV.Canon1090

/- Canon 1090: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1–2: crime impediment, legal classifications supplied. -/
def crimeImpediment (spouseKilledForMarriage : Bool) (mutualCooperationInSpouseKilling : Bool) (noDispensation : Bool) : Bool :=
  (noDispensation && (spouseKilledForMarriage || mutualCooperationInSpouseKilling))

/-- Sufficient local test: fixing noDispensation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem crimeImpediment_blocked (spouseKilledForMarriage : Bool) (mutualCooperationInSpouseKilling : Bool) :
    crimeImpediment spouseKilledForMarriage mutualCooperationInSpouseKilling false = false := by
  cases spouseKilledForMarriage <;> cases mutualCooperationInSpouseKilling <;> decide

/-- Sufficient local test: fixing mutualCooperationInSpouseKilling = true, noDispensation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem crimeImpediment_sufficient (spouseKilledForMarriage : Bool) :
    crimeImpediment spouseKilledForMarriage true true = true := by
  cases spouseKilledForMarriage <;> decide

/-- p2: Diriment impediment for cooperating parties, subject to reserved dispensation. -/
def mutualSpouseKillingImpediment (mutualPhysicalOrMoralCooperation : Bool) (causedSpouseDeath : Bool) (noValidDispensation : Bool) : Bool :=
  (mutualPhysicalOrMoralCooperation && causedSpouseDeath && noValidDispensation)

/-- Sufficient local test: fixing noValidDispensation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mutualSpouseKillingImpediment_blocked (mutualPhysicalOrMoralCooperation : Bool) (causedSpouseDeath : Bool) :
    mutualSpouseKillingImpediment mutualPhysicalOrMoralCooperation causedSpouseDeath false = false := by
  cases mutualPhysicalOrMoralCooperation <;> cases causedSpouseDeath <;> decide

/-- §1 independent crime ground, distinct from §2 cooperation. -/
def marriagePurposeSpouseDeathImpediment (causedOwnOrIntendedPersonsSpouseDeath : Bool) (intentToMarryIntendedPerson : Bool) (noValidDispensation : Bool) : Bool :=
  (causedOwnOrIntendedPersonsSpouseDeath && intentToMarryIntendedPerson && noValidDispensation)

/-- Sufficient local test: fixing noValidDispensation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriagePurposeSpouseDeathImpediment_blocked (causedOwnOrIntendedPersonsSpouseDeath : Bool) (intentToMarryIntendedPerson : Bool) :
    marriagePurposeSpouseDeathImpediment causedOwnOrIntendedPersonsSpouseDeath intentToMarryIntendedPerson false = false := by
  cases causedOwnOrIntendedPersonsSpouseDeath <;> cases intentToMarryIntendedPerson <;> decide

end CanonLaw.BookIV.Canon1090
