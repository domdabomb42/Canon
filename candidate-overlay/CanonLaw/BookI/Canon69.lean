import Std

namespace CanonLaw.BookI.Canon69

/- Canon 69: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Presentation timing permission only. -/
def presentationAnyTime (noDeadline : Bool) (fraud : Bool) (malice : Bool) : Bool :=
  (noDeadline && (!fraud) && (!malice))

/-- Sufficient local test: fixing malice = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presentationAnyTime_blocked (noDeadline : Bool) (fraud : Bool) :
    presentationAnyTime noDeadline fraud true = false := by
  cases noDeadline <;> cases fraud <;> decide

end CanonLaw.BookI.Canon69
