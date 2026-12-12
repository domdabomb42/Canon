import Std

namespace CanonLaw.BookVII.Canon1644

/- Canon 1644: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: renewed examination recourse gate. -/
def newPresentationEvidenceGate (secondConcordantStatusSentence : Bool) (newGraveProofsOrArguments : Bool) (timelyThirtyDays : Bool) : Bool :=
  (secondConcordantStatusSentence && newGraveProofsOrArguments && timelyThirtyDays)

/-- Sufficient local test: fixing timelyThirtyDays = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newPresentationEvidenceGate_blocked (secondConcordantStatusSentence : Bool) (newGraveProofsOrArguments : Bool) :
    newPresentationEvidenceGate secondConcordantStatusSentence newGraveProofsOrArguments false = false := by
  cases secondConcordantStatusSentence <;> cases newGraveProofsOrArguments <;> decide

/-- p2: Reopening request does not by itself suspend execution. -/
def newPresentationNoAutomaticSuspension (newPresentationRecourse : Bool) (lawSuspends : Bool) (tribunalSuspends : Bool) : Bool :=
  (newPresentationRecourse && (!(lawSuspends || tribunalSuspends)))

/-- Sufficient local test: fixing tribunalSuspends = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newPresentationNoAutomaticSuspension_blocked (newPresentationRecourse : Bool) (lawSuspends : Bool) :
    newPresentationNoAutomaticSuspension newPresentationRecourse lawSuspends true = false := by
  cases newPresentationRecourse <;> cases lawSuspends <;> decide

/-- Appellate tribunal decides admission by decree within month. -/
def newPresentationDecisionDeadline (newGraveProofsSubmitted : Bool) (months : Nat) : Bool :=
  (newGraveProofsSubmitted && (decide (months ≤ 1)))

end CanonLaw.BookVII.Canon1644
