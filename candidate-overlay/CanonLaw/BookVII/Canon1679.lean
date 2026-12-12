import Std

namespace CanonLaw.BookVII.Canon1679

/- Canon 1679: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2015: no automatic second conforming judgment requirement; applicable appeal status supplied. -/
def firstNullitySentenceExecutiveGate (firstAffirmativeSentence : Bool) (appealAndProsecutionTermsElapsed : Bool) (noPendingEffectiveChallenge : Bool) : Bool :=
  (firstAffirmativeSentence && appealAndProsecutionTermsElapsed && noPendingEffectiveChallenge)

/-- Sufficient local test: fixing noPendingEffectiveChallenge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstNullitySentenceExecutiveGate_blocked (firstAffirmativeSentence : Bool) (appealAndProsecutionTermsElapsed : Bool) :
    firstNullitySentenceExecutiveGate firstAffirmativeSentence appealAndProsecutionTermsElapsed false = false := by
  cases firstAffirmativeSentence <;> cases appealAndProsecutionTermsElapsed <;> decide

end CanonLaw.BookVII.Canon1679
