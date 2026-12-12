import Std

namespace CanonLaw.BookI.Canon136

/- Canon 136: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Executive reach beyond territory for subjects; traveler route limited. -/
def executiveReach (exception : Bool) (subject : Bool) (travelerPresent : Bool) (favorOrBindingLaw : Bool) : Bool :=
  ((!exception) && (subject || (travelerPresent && favorOrBindingLaw)))

/-- Sufficient local test: fixing exception = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveReach_blocked (subject : Bool) (travelerPresent : Bool) (favorOrBindingLaw : Bool) :
    executiveReach true subject travelerPresent favorOrBindingLaw = false := by
  cases subject <;> cases travelerPresent <;> cases favorOrBindingLaw <;> decide

/-- Sufficient local test: fixing exception = false, subject = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveReach_sufficient (travelerPresent : Bool) (favorOrBindingLaw : Bool) :
    executiveReach false true travelerPresent favorOrBindingLaw = true := by
  cases travelerPresent <;> cases favorOrBindingLaw <;> decide

end CanonLaw.BookI.Canon136
