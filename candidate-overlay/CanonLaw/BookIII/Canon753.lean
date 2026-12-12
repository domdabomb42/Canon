import Std

namespace CanonLaw.BookIII.Canon753

/- Canon 753: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local authentic teaching, not infallibility by itself. -/
def bishopTeachingSubmission (bishopInCommunion : Bool) (authenticTeaching : Bool) (entrustedFaithful : Bool) : Bool :=
  (bishopInCommunion && authenticTeaching && entrustedFaithful)

/-- Sufficient local test: fixing entrustedFaithful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopTeachingSubmission_blocked (bishopInCommunion : Bool) (authenticTeaching : Bool) :
    bishopTeachingSubmission bishopInCommunion authenticTeaching false = false := by
  cases bishopInCommunion <;> cases authenticTeaching <;> decide

end CanonLaw.BookIII.Canon753
