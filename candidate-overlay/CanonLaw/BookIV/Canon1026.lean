import Std

namespace CanonLaw.BookIV.Canon1026

/- Canon 1026: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Freedom from coercion or deterrence. -/
def coercionProhibition (forcesReception : Bool) (detersCanonicallySuitable : Bool) : Bool :=
  (forcesReception || detersCanonicallySuitable)

/-- Sufficient local test: fixing detersCanonicallySuitable = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coercionProhibition_sufficient (forcesReception : Bool) :
    coercionProhibition forcesReception true = true := by
  cases forcesReception <;> decide

/-- Candidate must have due freedom; distinct from prohibition of coercion. -/
def ordinationFreedomRequirement (candidateForOrders : Bool) (dueFreedom : Bool) : Bool :=
  (candidateForOrders && dueFreedom)

/-- Sufficient local test: fixing dueFreedom = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationFreedomRequirement_blocked (candidateForOrders : Bool) :
    ordinationFreedomRequirement candidateForOrders false = false := by
  cases candidateForOrders <;> decide

end CanonLaw.BookIV.Canon1026
