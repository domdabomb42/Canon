import Std

namespace CanonLaw.BookII.Canon558

/- Canon 558: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Subject to c.262. -/
def parochialFunctionGate (rector : Bool) (coveredFunction : Bool) (pastorConsentOrDelegation : Bool) : Bool :=
  (rector && coveredFunction && pastorConsentOrDelegation)

/-- Sufficient local test: fixing pastorConsentOrDelegation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parochialFunctionGate_blocked (rector : Bool) (coveredFunction : Bool) :
    parochialFunctionGate rector coveredFunction false = false := by
  cases rector <;> cases coveredFunction <;> decide

end CanonLaw.BookII.Canon558
