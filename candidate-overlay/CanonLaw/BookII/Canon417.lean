import Std

namespace CanonLaw.BookII.Canon417

/- Canon 417: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Limited protection from effects of specified change; not cure of independent defect. -/
def priorActsForceProtection (coveredOfficial : Bool) (coveredEvent : Bool) (certainNoticeReceived : Bool) : Bool :=
  (coveredOfficial && coveredEvent && (!certainNoticeReceived))

/-- Sufficient local test: fixing certainNoticeReceived = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorActsForceProtection_blocked (coveredOfficial : Bool) (coveredEvent : Bool) :
    priorActsForceProtection coveredOfficial coveredEvent true = false := by
  cases coveredOfficial <;> cases coveredEvent <;> decide

end CanonLaw.BookII.Canon417
