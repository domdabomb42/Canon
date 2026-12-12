import Std

namespace CanonLaw.BookI.Canon79

/- Canon 79: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Privilege revocation under c.47; c.81 distinct cessation rule. -/
def revocationCessation (competent : Bool) (revocationByAct : Bool) (legitimatelyNotified : Bool) : Bool :=
  (competent && revocationByAct && legitimatelyNotified)

/-- Sufficient local test: fixing legitimatelyNotified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revocationCessation_blocked (competent : Bool) (revocationByAct : Bool) :
    revocationCessation competent revocationByAct false = false := by
  cases competent <;> cases revocationByAct <;> decide

end CanonLaw.BookI.Canon79
