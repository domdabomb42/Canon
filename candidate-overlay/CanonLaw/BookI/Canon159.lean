import Std

namespace CanonLaw.BookI.Canon159

/- Canon 159: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Presentation may proceed absent timely refusal after consultation. -/
def presentationGate (consulted : Bool) (declinedWithinEightUsefulDays : Bool) : Bool :=
  (consulted && (!declinedWithinEightUsefulDays))

/-- Sufficient local test: fixing declinedWithinEightUsefulDays = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presentationGate_blocked (consulted : Bool) :
    presentationGate consulted true = false := by
  cases consulted <;> decide

end CanonLaw.BookI.Canon159
