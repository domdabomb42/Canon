import Std

namespace CanonLaw.BookIV.Canon1098

/- Canon 1098: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Fraud-based nullity conditions. -/
def fraudInvalidity (fraudToObtainConsent : Bool) (qualityOfOther : Bool) (capableGraveDisruption : Bool) : Bool :=
  (fraudToObtainConsent && qualityOfOther && capableGraveDisruption)

/-- Sufficient local test: fixing capableGraveDisruption = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fraudInvalidity_blocked (fraudToObtainConsent : Bool) (qualityOfOther : Bool) :
    fraudInvalidity fraudToObtainConsent qualityOfOther false = false := by
  cases fraudToObtainConsent <;> cases qualityOfOther <;> decide

end CanonLaw.BookIV.Canon1098
