import Std

namespace CanonLaw.BookI.Canon178

/- Canon 178: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Immediate full office without required confirmation; otherwise only right to office. -/
def fullOffice (accepted : Bool) (confirmationRequired : Bool) : Bool :=
  (accepted && (!confirmationRequired))

/-- Sufficient local test: fixing confirmationRequired = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fullOffice_blocked (accepted : Bool) :
    fullOffice accepted true = false := by
  cases accepted <;> decide

/-- Acceptance with required confirmation yields right to office, not full possession. -/
def rightToOfficeOnly (accepted : Bool) (requiresConfirmation : Bool) (notConfirmed : Bool) : Bool :=
  (accepted && requiresConfirmation && notConfirmed)

/-- Sufficient local test: fixing notConfirmed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rightToOfficeOnly_blocked (accepted : Bool) (requiresConfirmation : Bool) :
    rightToOfficeOnly accepted requiresConfirmation false = false := by
  cases accepted <;> cases requiresConfirmation <;> decide

end CanonLaw.BookI.Canon178
