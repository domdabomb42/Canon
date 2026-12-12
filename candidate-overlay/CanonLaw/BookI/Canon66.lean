import Std

namespace CanonLaw.BookI.Canon66

/- Canon 66: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Limited harmless-error rule; no proof of overall validity. -/
def errorDoesNotInvalidate (listedIdentityOrMatterError : Bool) (ordinaryNoDoubt : Bool) : Bool :=
  (listedIdentityOrMatterError && ordinaryNoDoubt)

/-- Sufficient local test: fixing ordinaryNoDoubt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem errorDoesNotInvalidate_blocked (listedIdentityOrMatterError : Bool) :
    errorDoesNotInvalidate listedIdentityOrMatterError false = false := by
  cases listedIdentityOrMatterError <;> decide

end CanonLaw.BookI.Canon66
