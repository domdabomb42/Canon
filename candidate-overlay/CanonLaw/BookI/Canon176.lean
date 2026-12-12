import Std

namespace CanonLaw.BookI.Canon176

/- Canon 176: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default election result and announcement duty; required votes determined by c.119. -/
def electedDefault (requiredVotes : Bool) (lawOrStatutesOtherwise : Bool) : Bool :=
  (requiredVotes && (!lawOrStatutesOtherwise))

/-- Sufficient local test: fixing lawOrStatutesOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electedDefault_blocked (requiredVotes : Bool) :
    electedDefault requiredVotes true = false := by
  cases requiredVotes <;> decide

end CanonLaw.BookI.Canon176
