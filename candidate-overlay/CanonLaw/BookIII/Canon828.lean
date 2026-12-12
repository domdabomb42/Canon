import Std

namespace CanonLaw.BookIII.Canon828

/- Canon 828: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reprint permission and terms. -/
def officialActsReprintGate (issuingAuthorityPriorPermission : Bool) (prescribedConditionsObserved : Bool) : Bool :=
  (issuingAuthorityPriorPermission && prescribedConditionsObserved)

/-- Sufficient local test: fixing prescribedConditionsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officialActsReprintGate_blocked (issuingAuthorityPriorPermission : Bool) :
    officialActsReprintGate issuingAuthorityPriorPermission false = false := by
  cases issuingAuthorityPriorPermission <;> decide

end CanonLaw.BookIII.Canon828
