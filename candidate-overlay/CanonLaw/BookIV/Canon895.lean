import Std

namespace CanonLaw.BookIV.Canon895

/- Canon 895: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Notice for annotation in baptism register. -/
def confirmationNoticeDuty (confirmationRecorded : Bool) (baptismParishIdentified : Bool) : Bool :=
  (confirmationRecorded && baptismParishIdentified)

/-- Sufficient local test: fixing baptismParishIdentified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confirmationNoticeDuty_blocked (confirmationRecorded : Bool) :
    confirmationNoticeDuty confirmationRecorded false = false := by
  cases confirmationRecorded <;> decide

end CanonLaw.BookIV.Canon895
