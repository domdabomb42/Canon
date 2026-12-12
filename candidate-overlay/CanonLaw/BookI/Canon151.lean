import Std

namespace CanonLaw.BookI.Canon151

/- Canon 151: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No deferral without grave cause. -/
def delayProhibited (careOfSouls : Bool) (graveCause : Bool) : Bool :=
  (careOfSouls && (!graveCause))

/-- Sufficient local test: fixing graveCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem delayProhibited_blocked (careOfSouls : Bool) :
    delayProhibited careOfSouls true = false := by
  cases careOfSouls <;> decide

end CanonLaw.BookI.Canon151
