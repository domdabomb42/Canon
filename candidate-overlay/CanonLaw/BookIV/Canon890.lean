import Std

namespace CanonLaw.BookIV.Canon890

/- Canon 890: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to ensure instruction and timely reception. -/
def pastoralPreparationDuty (parentsOrPastors : Bool) (confirmationCandidate : Bool) : Bool :=
  (parentsOrPastors && confirmationCandidate)

/-- Sufficient local test: fixing confirmationCandidate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralPreparationDuty_blocked (parentsOrPastors : Bool) :
    pastoralPreparationDuty parentsOrPastors false = false := by
  cases parentsOrPastors <;> decide

end CanonLaw.BookIV.Canon890
