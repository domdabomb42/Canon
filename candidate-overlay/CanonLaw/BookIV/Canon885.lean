import Std

namespace CanonLaw.BookIV.Canon885

/- Canon 885: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: must use faculty for intended beneficiaries. -/
def facultyExerciseDuty (priestWithFaculty : Bool) (beneficiariesOfFaculty : Bool) : Bool :=
  (priestWithFaculty && beneficiariesOfFaculty)

/-- Sufficient local test: fixing beneficiariesOfFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem facultyExerciseDuty_blocked (priestWithFaculty : Bool) :
    facultyExerciseDuty priestWithFaculty false = false := by
  cases priestWithFaculty <;> decide

/-- p1: Bishop's obligation to ensure confirmation. -/
def bishopConfirmationCareDuty (diocesanBishop : Bool) (subject : Bool) (properReasonableRequest : Bool) : Bool :=
  (diocesanBishop && subject && properReasonableRequest)

/-- Sufficient local test: fixing properReasonableRequest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopConfirmationCareDuty_blocked (diocesanBishop : Bool) (subject : Bool) :
    bishopConfirmationCareDuty diocesanBishop subject false = false := by
  cases diocesanBishop <;> cases subject <;> decide

end CanonLaw.BookIV.Canon885
