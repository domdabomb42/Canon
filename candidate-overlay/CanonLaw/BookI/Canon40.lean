import Std

namespace CanonLaw.BookI.Canon40

/- Canon 40: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Executor documentation barrier; prior notice from issuer is express exception. -/
def executionInvalidOnNoticeGround (received : Bool) (authenticChecked : Bool) (integrityChecked : Bool) (authorizedPriorNotice : Bool) : Bool :=
  (!((received && authenticChecked && integrityChecked) || authorizedPriorNotice))

/-- Sufficient local test: fixing authorizedPriorNotice = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executionInvalidOnNoticeGround_blocked (received : Bool) (authenticChecked : Bool) (integrityChecked : Bool) :
    executionInvalidOnNoticeGround received authenticChecked integrityChecked true = false := by
  cases received <;> cases authenticChecked <;> cases integrityChecked <;> decide

/-- Sufficient local test: fixing integrityChecked = false, authorizedPriorNotice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executionInvalidOnNoticeGround_sufficient (received : Bool) (authenticChecked : Bool) :
    executionInvalidOnNoticeGround received authenticChecked false false = true := by
  cases received <;> cases authenticChecked <;> decide

end CanonLaw.BookI.Canon40
