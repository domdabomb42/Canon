import Std

namespace CanonLaw.BookI.Canon165

/- Canon 165: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default or alternative applicable deadline supplied; fallback to competent authority. -/
def fallbackProvisionDuty (groupElectionRight : Bool) (deadlineElapsed : Bool) (noAction : Bool) : Bool :=
  (groupElectionRight && deadlineElapsed && noAction)

/-- Sufficient local test: fixing noAction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fallbackProvisionDuty_blocked (groupElectionRight : Bool) (deadlineElapsed : Bool) :
    fallbackProvisionDuty groupElectionRight deadlineElapsed false = false := by
  cases groupElectionRight <;> cases deadlineElapsed <;> decide

end CanonLaw.BookI.Canon165
