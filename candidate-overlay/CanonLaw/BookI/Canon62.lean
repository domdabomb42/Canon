import Std

namespace CanonLaw.BookI.Canon62

/- Canon 62: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Different effective events depending on executor. -/
def effectTrigger (executorGiven : Bool) (letterGiven : Bool) (executed : Bool) : Bool :=
  ((executorGiven && executed) || ((!executorGiven) && letterGiven))

/-- Sufficient local test: fixing letterGiven = false, executed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem effectTrigger_blocked (executorGiven : Bool) :
    effectTrigger executorGiven false false = false := by
  cases executorGiven <;> decide

/-- Sufficient local test: fixing letterGiven = true, executed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem effectTrigger_sufficient (executorGiven : Bool) :
    effectTrigger executorGiven true true = true := by
  cases executorGiven <;> decide

end CanonLaw.BookI.Canon62
