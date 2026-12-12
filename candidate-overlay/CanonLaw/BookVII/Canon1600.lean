import Std

namespace CanonLaw.BookVII.Canon1600

/- Canon 1600: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: discretionary late document route. -/
def lateDocumentAdmissionGate (documentPreviouslyUnavailable : Bool) (noNegligence : Bool) : Bool :=
  (documentPreviouslyUnavailable && noNegligence)

/-- Sufficient local test: fixing noNegligence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lateDocumentAdmissionGate_blocked (documentPreviouslyUnavailable : Bool) :
    lateDocumentAdmissionGate documentPreviouslyUnavailable false = false := by
  cases documentPreviouslyUnavailable <;> decide

/-- p1i1: First late-proof route. -/
def privateCaseLateProofGate (afterConclusion : Bool) (privateGoodOnly : Bool) (allPartiesConsent : Bool) : Bool :=
  (afterConclusion && privateGoodOnly && allPartiesConsent)

/-- Sufficient local test: fixing allPartiesConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateCaseLateProofGate_blocked (afterConclusion : Bool) (privateGoodOnly : Bool) :
    privateCaseLateProofGate afterConclusion privateGoodOnly false = false := by
  cases afterConclusion <;> cases privateGoodOnly <;> decide

/-- p1i2: Second late-proof route. -/
def publicCaseLateProofGate (afterConclusion : Bool) (otherCase : Bool) (partiesHeard : Bool) (graveReason : Bool) (noFraudOrSubornationDanger : Bool) : Bool :=
  (afterConclusion && otherCase && partiesHeard && graveReason && noFraudOrSubornationDanger)

/-- Sufficient local test: fixing noFraudOrSubornationDanger = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicCaseLateProofGate_blocked (afterConclusion : Bool) (otherCase : Bool) (partiesHeard : Bool) (graveReason : Bool) :
    publicCaseLateProofGate afterConclusion otherCase partiesHeard graveReason false = false := by
  cases afterConclusion <;> cases otherCase <;> cases partiesHeard <;> cases graveReason <;> decide

/-- p1i3: Any case, specified statutory grounds only. -/
def likelyUnjustSentenceLateProofGate (afterConclusion : Bool) (likelyUnjustOnSpecified1645Grounds : Bool) : Bool :=
  (afterConclusion && likelyUnjustOnSpecified1645Grounds)

/-- Sufficient local test: fixing likelyUnjustOnSpecified1645Grounds = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem likelyUnjustSentenceLateProofGate_blocked (afterConclusion : Bool) :
    likelyUnjustSentenceLateProofGate afterConclusion false = false := by
  cases afterConclusion <;> decide

/-- p3: Publication under 1598 §1 with its defense safeguards. -/
def newProofPublicationDuty (newProofCollected : Bool) : Bool :=
  newProofCollected

end CanonLaw.BookVII.Canon1600
