import Std

namespace CanonLaw.BookIV.Canon868

/- Canon 868: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: infant may be baptized in danger of death even against parental wishes. -/
def deathException (infant : Bool) (dangerOfDeath : Bool) : Bool :=
  (infant && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathException_blocked (infant : Bool) :
    deathException infant false = false := by
  cases infant <;> decide

/-- p1i1: Consent condition, not entire liceity judgment. -/
def infantConsentGate (parentConsent : Bool) (legitimateSubstituteConsent : Bool) : Bool :=
  (parentConsent || legitimateSubstituteConsent)

/-- Sufficient local test: fixing legitimateSubstituteConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem infantConsentGate_sufficient (parentConsent : Bool) :
    infantConsentGate parentConsent true = true := by
  cases parentConsent <;> decide

/-- p1i2: Defer under particular law and explain to parents, subject to amended paragraph 3; danger of death separately applies. -/
def infantHopeDeferralDuty (infant : Bool) (whollyLackingFoundedHope : Bool) (nonCatholicChristianException : Bool) : Bool :=
  (infant && whollyLackingFoundedHope && (!nonCatholicChristianException))

/-- Sufficient local test: fixing nonCatholicChristianException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem infantHopeDeferralDuty_blocked (infant : Bool) (whollyLackingFoundedHope : Bool) :
    infantHopeDeferralDuty infant whollyLackingFoundedHope true = false := by
  cases infant <;> cases whollyLackingFoundedHope <;> decide

/-- p3: 2016 provision; special route, no inference that parental opposition outside death danger is immaterial. -/
def nonCatholicInfantExceptionalRoute (nonCatholicChristianParents : Bool) (parentOrSubstituteRequests : Bool) (physicalOrMoralInaccessibilityOwnMinister : Bool) : Bool :=
  (nonCatholicChristianParents && parentOrSubstituteRequests && physicalOrMoralInaccessibilityOwnMinister)

/-- Sufficient local test: fixing physicalOrMoralInaccessibilityOwnMinister = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicInfantExceptionalRoute_blocked (nonCatholicChristianParents : Bool) (parentOrSubstituteRequests : Bool) :
    nonCatholicInfantExceptionalRoute nonCatholicChristianParents parentOrSubstituteRequests false = false := by
  cases nonCatholicChristianParents <;> cases parentOrSubstituteRequests <;> decide

/-- p1: Ordinary route only, with special provisions separately. -/
def ordinaryInfantBaptismLiceityConditions (parentOrSubstituteConsent : Bool) (foundedHope : Bool) : Bool :=
  (parentOrSubstituteConsent && foundedHope)

/-- Sufficient local test: fixing foundedHope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryInfantBaptismLiceityConditions_blocked (parentOrSubstituteConsent : Bool) :
    ordinaryInfantBaptismLiceityConditions parentOrSubstituteConsent false = false := by
  cases parentOrSubstituteConsent <;> decide

/-- p1i2: Deferral rule does not override exceptional routes. -/
def infantDeferralSubjectToExceptions (infant : Bool) (whollyLackingFoundedHope : Bool) (deathDanger : Bool) (nonCatholicChristianException : Bool) : Bool :=
  (infant && whollyLackingFoundedHope && (!deathDanger) && (!nonCatholicChristianException))

/-- Sufficient local test: fixing nonCatholicChristianException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem infantDeferralSubjectToExceptions_blocked (infant : Bool) (whollyLackingFoundedHope : Bool) (deathDanger : Bool) :
    infantDeferralSubjectToExceptions infant whollyLackingFoundedHope deathDanger true = false := by
  cases infant <;> cases whollyLackingFoundedHope <;> cases deathDanger <;> decide

end CanonLaw.BookIV.Canon868
