import Std

namespace CanonLaw.BookIV.Canon1068

/- Canon 1068: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Sufficiency of affirmations in exceptional investigation. -/
def deathProofException (dangerOfDeath : Bool) (otherProofUnavailable : Bool) (partyAffirmation : Bool) (noContraryIndications : Bool) : Bool :=
  (dangerOfDeath && otherProofUnavailable && partyAffirmation && noContraryIndications)

/-- Sufficient local test: fixing noContraryIndications = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathProofException_blocked (dangerOfDeath : Bool) (otherProofUnavailable : Bool) (partyAffirmation : Bool) :
    deathProofException dangerOfDeath otherProofUnavailable partyAffirmation false = false := by
  cases dangerOfDeath <;> cases otherProofUnavailable <;> cases partyAffirmation <;> decide

end CanonLaw.BookIV.Canon1068
