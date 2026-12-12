import Std

namespace CanonLaw.BookI.Canon163

/- Canon 163: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to install a qualifying candidate; choice if multiple qualifying candidates. -/
def installationDuty (legitimatelyPresented : Bool) (suitable : Bool) (accepted : Bool) : Bool :=
  (legitimatelyPresented && suitable && accepted)

/-- Sufficient local test: fixing accepted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem installationDuty_blocked (legitimatelyPresented : Bool) (suitable : Bool) :
    installationDuty legitimatelyPresented suitable false = false := by
  cases legitimatelyPresented <;> cases suitable <;> decide

end CanonLaw.BookI.Canon163
