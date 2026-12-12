import Std

namespace CanonLaw.BookI.Canon43

/- Canon 43: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Executor substitution subject to specified barriers. -/
def maySubstitute (prudent : Bool) (prohibited : Bool) (personalSelection : Bool) (designatedSubstitute : Bool) : Bool :=
  (prudent && (!(prohibited || personalSelection || designatedSubstitute)))

/-- Sufficient local test: fixing designatedSubstitute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem maySubstitute_blocked (prudent : Bool) (prohibited : Bool) (personalSelection : Bool) :
    maySubstitute prudent prohibited personalSelection true = false := by
  cases prudent <;> cases prohibited <;> cases personalSelection <;> decide

/-- Preparatory acts may still be entrusted in barred-substitution cases. -/
def mayDelegatePreparatory (prohibited : Bool) (personalSelection : Bool) (designatedSubstitute : Bool) : Bool :=
  (prohibited || personalSelection || designatedSubstitute)

/-- Sufficient local test: fixing designatedSubstitute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mayDelegatePreparatory_sufficient (prohibited : Bool) (personalSelection : Bool) :
    mayDelegatePreparatory prohibited personalSelection true = true := by
  cases prohibited <;> cases personalSelection <;> decide

end CanonLaw.BookI.Canon43
