import Std

namespace CanonLaw.BookI.Canon160

/- Canon 160: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: individual self-presentation barred; group may present member. -/
def selfPresentationBar (individual : Bool) (presentsSelf : Bool) : Bool :=
  (individual && presentsSelf)

/-- Sufficient local test: fixing presentsSelf = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem selfPresentationBar_blocked (individual : Bool) :
    selfPresentationBar individual false = false := by
  cases individual <;> decide

/-- §1: one or several persons, jointly or successively. -/
def multiplePresentationsAllowed (presentationRight : Bool) : Bool :=
  presentationRight

end CanonLaw.BookI.Canon160
