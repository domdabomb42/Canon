import Std

namespace CanonLaw.BookIV.Canon1010

/- Canon 1010: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Other days permitted for pastoral reasons. -/
def weekdayOrdinationException (pastoralReason : Bool) : Bool :=
  pastoralReason

/-- Normal timing and other-day pastoral exception. -/
def ordinationTimePrescription (withinMass : Bool) (sundayOrHolyDay : Bool) (pastoralReason : Bool) : Bool :=
  (withinMass && (sundayOrHolyDay || pastoralReason))

/-- Sufficient local test: fixing withinMass = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationTimePrescription_blocked (sundayOrHolyDay : Bool) (pastoralReason : Bool) :
    ordinationTimePrescription false sundayOrHolyDay pastoralReason = false := by
  cases sundayOrHolyDay <;> cases pastoralReason <;> decide

/-- Sufficient local test: fixing withinMass = true, pastoralReason = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationTimePrescription_sufficient (sundayOrHolyDay : Bool) :
    ordinationTimePrescription true sundayOrHolyDay true = true := by
  cases sundayOrHolyDay <;> decide

end CanonLaw.BookIV.Canon1010
