import Std

namespace CanonLaw.BookI.Canon140

/- Canon 140: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: first actor excludes others while able and willing. -/
def firstDelegateExcludes (inSolidum : Bool) (began : Bool) (impeded : Bool) (unwillingToContinue : Bool) : Bool :=
  (inSolidum && began && (!impeded) && (!unwillingToContinue))

/-- Sufficient local test: fixing unwillingToContinue = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstDelegateExcludes_blocked (inSolidum : Bool) (began : Bool) (impeded : Bool) :
    firstDelegateExcludes inSolidum began impeded true = false := by
  cases inSolidum <;> cases began <;> cases impeded <;> decide

/-- §2: all proceed under c.119 unless mandate otherwise. -/
def collegialProcedureRequired (multipleDelegates : Bool) (collegial : Bool) (mandateOtherwise : Bool) : Bool :=
  (multipleDelegates && collegial && (!mandateOtherwise))

/-- Sufficient local test: fixing mandateOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegialProcedureRequired_blocked (multipleDelegates : Bool) (collegial : Bool) :
    collegialProcedureRequired multipleDelegates collegial true = false := by
  cases multipleDelegates <;> cases collegial <;> decide

/-- §3: presumption of in-solidum delegation; not actual evidence of mandate terms. -/
def inSolidumPresumed (executivePower : Bool) (multipleDelegates : Bool) : Bool :=
  (executivePower && multipleDelegates)

/-- Sufficient local test: fixing multipleDelegates = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem inSolidumPresumed_blocked (executivePower : Bool) :
    inSolidumPresumed executivePower false = false := by
  cases executivePower <;> decide

end CanonLaw.BookI.Canon140
