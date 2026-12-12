import Std

namespace CanonLaw.BookI.Canon162

/- Canon 162: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Loss for that occasion, not permanent loss. -/
def lossPresentationRight (missedUsefulDeadline : Bool) (twiceUnsuitable : Bool) : Bool :=
  (missedUsefulDeadline || twiceUnsuitable)

/-- Sufficient local test: fixing twiceUnsuitable = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lossPresentationRight_sufficient (missedUsefulDeadline : Bool) :
    lossPresentationRight missedUsefulDeadline true = true := by
  cases missedUsefulDeadline <;> decide

/-- Free provision for that occasion, assent of appointee's proper ordinary. -/
def fallbackFreeProvisionGate (presentationRightLost : Bool) (competentInstaller : Bool) (properOrdinaryAssent : Bool) : Bool :=
  (presentationRightLost && competentInstaller && properOrdinaryAssent)

/-- Sufficient local test: fixing properOrdinaryAssent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fallbackFreeProvisionGate_blocked (presentationRightLost : Bool) (competentInstaller : Bool) :
    fallbackFreeProvisionGate presentationRightLost competentInstaller false = false := by
  cases presentationRightLost <;> cases competentInstaller <;> decide

end CanonLaw.BookI.Canon162
