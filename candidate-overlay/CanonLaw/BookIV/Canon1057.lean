import Std

namespace CanonLaw.BookIV.Canon1057

/- Canon 1057: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: consent cannot be supplied by human power. -/
def consentFormationGate (qualifiedParties : Bool) (actualMutualConsent : Bool) (legitimatelyManifested : Bool) : Bool :=
  (qualifiedParties && actualMutualConsent && legitimatelyManifested)

/-- Sufficient local test: fixing legitimatelyManifested = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consentFormationGate_blocked (qualifiedParties : Bool) (actualMutualConsent : Bool) :
    consentFormationGate qualifiedParties actualMutualConsent false = false := by
  cases qualifiedParties <;> cases actualMutualConsent <;> decide

/-- p2: Consent is a mutual act of will; not a test for hidden simulation. -/
def matrimonialConsentClassification (actOfWill : Bool) (mutualGivingAcceptance : Bool) (irrevocableCovenant : Bool) (purposeEstablishMarriage : Bool) : Bool :=
  (actOfWill && mutualGivingAcceptance && irrevocableCovenant && purposeEstablishMarriage)

/-- Sufficient local test: fixing purposeEstablishMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem matrimonialConsentClassification_blocked (actOfWill : Bool) (mutualGivingAcceptance : Bool) (irrevocableCovenant : Bool) :
    matrimonialConsentClassification actOfWill mutualGivingAcceptance irrevocableCovenant false = false := by
  cases actOfWill <;> cases mutualGivingAcceptance <;> cases irrevocableCovenant <;> decide

/-- No human power supplies matrimonial consent. -/
def humanConsentSubstitutionBar (humanPowerAttemptsToSupplyConsent : Bool) : Bool :=
  humanPowerAttemptsToSupplyConsent

end CanonLaw.BookIV.Canon1057
