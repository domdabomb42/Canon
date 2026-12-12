import Std

namespace CanonLaw.BookII.Canon230

/- Canon 230: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 amended 2021: stable lector/acolyte admission gate, no sex restriction or remuneration entitlement from ministry alone. -/
def stableMinistryEligibility (layFaithful : Bool) (ageAndQualifications : Bool) (prescribedRite : Bool) : Bool :=
  (layFaithful && ageAndQualifications && prescribedRite)

/-- Sufficient local test: fixing prescribedRite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem stableMinistryEligibility_blocked (layFaithful : Bool) (ageAndQualifications : Bool) :
    stableMinistryEligibility layFaithful ageAndQualifications false = false := by
  cases layFaithful <;> cases ageAndQualifications <;> decide

/-- §3: supply of specified duties even without stable ministry. -/
def supplyMinistryGate (layFaithful : Bool) (churchNeed : Bool) (ministersLacking : Bool) (accordingToLaw : Bool) : Bool :=
  (layFaithful && churchNeed && ministersLacking && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem supplyMinistryGate_blocked (layFaithful : Bool) (churchNeed : Bool) (ministersLacking : Bool) :
    supplyMinistryGate layFaithful churchNeed ministersLacking false = false := by
  cases layFaithful <;> cases churchNeed <;> cases ministersLacking <;> decide

/-- [p1] Institution alone does not generate entitlement to remuneration or maintenance; c.231 independent route. -/
def institutionAloneNoPayTitle (institutedLectorOrAcolyte : Bool) (claimedPaySolelyFromInstitution : Bool) : Bool :=
  (institutedLectorOrAcolyte && claimedPaySolelyFromInstitution)

/-- Sufficient local test: fixing claimedPaySolelyFromInstitution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem institutionAloneNoPayTitle_blocked (institutedLectorOrAcolyte : Bool) :
    institutionAloneNoPayTitle institutedLectorOrAcolyte false = false := by
  cases institutedLectorOrAcolyte <;> decide

/-- [p2] Temporary designation independent of stable institution. -/
def temporaryLectorGate (layPerson : Bool) (temporaryDesignation : Bool) : Bool :=
  (layPerson && temporaryDesignation)

/-- Sufficient local test: fixing temporaryDesignation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryLectorGate_blocked (layPerson : Bool) :
    temporaryLectorGate layPerson false = false := by
  cases layPerson <;> decide

/-- [p2] Distinct from supply under necessity in §3. -/
def otherLiturgicalFunctionGate (layPerson : Bool) (legallyPermittedFunction : Bool) : Bool :=
  (layPerson && legallyPermittedFunction)

/-- Sufficient local test: fixing legallyPermittedFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherLiturgicalFunctionGate_blocked (layPerson : Bool) :
    otherLiturgicalFunctionGate layPerson false = false := by
  cases layPerson <;> decide

end CanonLaw.BookII.Canon230
