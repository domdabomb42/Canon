import Std

namespace CanonLaw.BookIV.Canon1105

/- Canon 1105: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: ignorance of proxy irrelevant. -/
def proxyRevocationInvalidity (mandateRevokedBeforeMarriage : Bool) (mandatorDevelopedAmentiaBeforeMarriage : Bool) : Bool :=
  (mandateRevokedBeforeMarriage || mandatorDevelopedAmentiaBeforeMarriage)

/-- Sufficient local test: fixing mandatorDevelopedAmentiaBeforeMarriage = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyRevocationInvalidity_sufficient (mandateRevokedBeforeMarriage : Bool) :
    proxyRevocationInvalidity mandateRevokedBeforeMarriage true = true := by
  cases mandateRevokedBeforeMarriage <;> decide

/-- p1i1: Validity condition for proxy marriage. -/
def proxySpecificMandateGate (specialMandate : Bool) (specifiedOtherParty : Bool) : Bool :=
  (specialMandate && specifiedOtherParty)

/-- Sufficient local test: fixing specifiedOtherParty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxySpecificMandateGate_blocked (specialMandate : Bool) :
    proxySpecificMandateGate specialMandate false = false := by
  cases specialMandate <;> decide

/-- p1i2: Separate validity condition. -/
def proxyDesignationPersonalExerciseGate (mandatorDesignated : Bool) (proxyPersonallyExercises : Bool) : Bool :=
  (mandatorDesignated && proxyPersonallyExercises)

/-- Sufficient local test: fixing proxyPersonallyExercises = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyDesignationPersonalExerciseGate_blocked (mandatorDesignated : Bool) :
    proxyDesignationPersonalExerciseGate mandatorDesignated false = false := by
  cases mandatorDesignated <;> decide

/-- p2: Authentication routes; inability to write rule separately. -/
def proxyMandateAuthenticationGate (mandatorSigns : Bool) (authorizedClericSigns : Bool) (twoWitnessesSign : Bool) (authenticCivilDocument : Bool) : Bool :=
  ((mandatorSigns && (authorizedClericSigns || twoWitnessesSign)) || authenticCivilDocument)

/-- Sufficient local test: fixing mandatorSigns = false, authenticCivilDocument = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyMandateAuthenticationGate_blocked (authorizedClericSigns : Bool) (twoWitnessesSign : Bool) :
    proxyMandateAuthenticationGate false authorizedClericSigns twoWitnessesSign false = false := by
  cases authorizedClericSigns <;> cases twoWitnessesSign <;> decide

/-- Sufficient local test: fixing authenticCivilDocument = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyMandateAuthenticationGate_sufficient (mandatorSigns : Bool) (authorizedClericSigns : Bool) (twoWitnessesSign : Bool) :
    proxyMandateAuthenticationGate mandatorSigns authorizedClericSigns twoWitnessesSign true = true := by
  cases mandatorSigns <;> cases authorizedClericSigns <;> cases twoWitnessesSign <;> decide

/-- p3: Special invalidity condition. -/
def unableToWriteMandateInvalidity (mandatorCannotWrite : Bool) (incapacityNoted : Bool) (additionalWitnessSigns : Bool) : Bool :=
  (mandatorCannotWrite && (!(incapacityNoted && additionalWitnessSigns)))

/-- Sufficient local test: fixing mandatorCannotWrite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unableToWriteMandateInvalidity_blocked (incapacityNoted : Bool) (additionalWitnessSigns : Bool) :
    unableToWriteMandateInvalidity false incapacityNoted additionalWitnessSigns = false := by
  cases incapacityNoted <;> cases additionalWitnessSigns <;> decide

/-- Sufficient local test: fixing mandatorCannotWrite = true, additionalWitnessSigns = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unableToWriteMandateInvalidity_sufficient (incapacityNoted : Bool) :
    unableToWriteMandateInvalidity true incapacityNoted false = true := by
  cases incapacityNoted <;> decide

end CanonLaw.BookIV.Canon1105
