import Std

namespace CanonLaw.BookIV.Canon848

/- Canon 848: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No sacramental deprivation through poverty. -/
def povertyNonDenial (poorApplicant : Bool) (otherwiseEligible : Bool) : Bool :=
  (poorApplicant && otherwiseEligible)

/-- Sufficient local test: fixing otherwiseEligible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem povertyNonDenial_blocked (poorApplicant : Bool) :
    povertyNonDenial poorApplicant false = false := by
  cases poorApplicant <;> decide

end CanonLaw.BookIV.Canon848
