import Std

namespace CanonLaw.BookII.Canon446

/- Canon 446: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Review required before promulgation. -/
def promulgationGate (particularCouncilDecree : Bool) (apostolicReview : Bool) : Bool :=
  (particularCouncilDecree && apostolicReview)

/-- Sufficient local test: fixing apostolicReview = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promulgationGate_blocked (particularCouncilDecree : Bool) :
    promulgationGate particularCouncilDecree false = false := by
  cases particularCouncilDecree <;> decide

end CanonLaw.BookII.Canon446
