import Std

namespace CanonLaw.BookIV.Canon1104

/- Canon 1104: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: simultaneous presence condition. -/
def presenceValidityGate (bothPresentPersonallyOrByProxy : Bool) : Bool :=
  bothPresentPersonallyOrByProxy

/-- p2: Mode of expression; internal consent separately necessary. -/
def marriageConsentExpressionGate (spokenConsent : Bool) (cannotSpeak : Bool) (equivalentSigns : Bool) : Bool :=
  (spokenConsent || (cannotSpeak && equivalentSigns))

/-- Sufficient local test: fixing spokenConsent = false, equivalentSigns = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageConsentExpressionGate_blocked (cannotSpeak : Bool) :
    marriageConsentExpressionGate false cannotSpeak false = false := by
  cases cannotSpeak <;> decide

/-- Sufficient local test: fixing spokenConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageConsentExpressionGate_sufficient (cannotSpeak : Bool) (equivalentSigns : Bool) :
    marriageConsentExpressionGate true cannotSpeak equivalentSigns = true := by
  cases cannotSpeak <;> cases equivalentSigns <;> decide

end CanonLaw.BookIV.Canon1104
