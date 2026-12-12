import Std

namespace CanonLaw.BookIV.Canon896

/- Canon 896: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Minister inform pastor promptly. -/
def absentPastorNotice (confirmationConferred : Bool) (pastorAbsent : Bool) : Bool :=
  (confirmationConferred && pastorAbsent)

/-- Sufficient local test: fixing pastorAbsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentPastorNotice_blocked (confirmationConferred : Bool) :
    absentPastorNotice confirmationConferred false = false := by
  cases confirmationConferred <;> decide

end CanonLaw.BookIV.Canon896
