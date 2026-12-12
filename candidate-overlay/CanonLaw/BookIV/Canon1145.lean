import Std

namespace CanonLaw.BookIV.Canon1145

/- Canon 1145: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §2: private interrogation valid and licit if regular form unavailable. -/
def privateInterrogationGate (ordinaryFormCannotBeObserved : Bool) : Bool :=
  ordinaryFormCannotBeObserved

/-- p1: Regular interrogation under converted party's local ordinary. -/
def ordinaryInterrogationAuthorityNorm (paulineInterrogation : Bool) (regularFormAvailable : Bool) : Bool :=
  (paulineInterrogation && regularFormAvailable)

/-- Sufficient local test: fixing regularFormAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryInterrogationAuthorityNorm_blocked (paulineInterrogation : Bool) :
    ordinaryInterrogationAuthorityNorm paulineInterrogation false = false := by
  cases paulineInterrogation <;> decide

/-- p1: Ordinary must allow requested response time and warn of silence consequence. -/
def responsePeriodGrantDuty (otherSpouseRequestsTime : Bool) : Bool :=
  otherSpouseRequestsTime

/-- p1: Silence treated as negative only after warned time expires. -/
def silenceNegativeResponse (responsePeriodExpired : Bool) (warningGiven : Bool) (noResponse : Bool) : Bool :=
  (responsePeriodExpired && warningGiven && noResponse)

/-- Sufficient local test: fixing noResponse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem silenceNegativeResponse_blocked (responsePeriodExpired : Bool) (warningGiven : Bool) :
    silenceNegativeResponse responsePeriodExpired warningGiven false = false := by
  cases responsePeriodExpired <;> cases warningGiven <;> decide

/-- p3: Legitimate external-forum proof of performance and outcome, public or private. -/
def interrogationExternalForumProofDuty (interrogationPerformed : Bool) : Bool :=
  interrogationPerformed

/-- Private form valid as such even when ordinary form possible; liceity requires impossibility under §2. -/
def privateInterrogationValidityGate (privateInterrogationByConvert : Bool) : Bool :=
  privateInterrogationByConvert

/-- Separate licitness from validity of private form. -/
def privateInterrogationLiceityGate (privateInterrogationByConvert : Bool) (ordinaryFormCannotBeObserved : Bool) : Bool :=
  (privateInterrogationByConvert && ordinaryFormCannotBeObserved)

/-- Sufficient local test: fixing ordinaryFormCannotBeObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateInterrogationLiceityGate_blocked (privateInterrogationByConvert : Bool) :
    privateInterrogationLiceityGate privateInterrogationByConvert false = false := by
  cases privateInterrogationByConvert <;> decide

end CanonLaw.BookIV.Canon1145
