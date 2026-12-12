import Std

namespace CanonLaw.BookIV.Canon902

/- Canon 902: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Individual celebration restriction in same church/oratory during concelebration. -/
def individualCelebrationGate (concurrentConcelebrationSameChurch : Bool) : Bool :=
  (!concurrentConcelebrationSameChurch)

/-- General liberty subject to faithful welfare. -/
def concelebrationPermission (priest : Bool) (welfareRequiresOtherwise : Bool) (welfareSuggestsOtherwise : Bool) : Bool :=
  (priest && (!(welfareRequiresOtherwise || welfareSuggestsOtherwise)))

/-- Sufficient local test: fixing welfareSuggestsOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concelebrationPermission_blocked (priest : Bool) (welfareRequiresOtherwise : Bool) :
    concelebrationPermission priest welfareRequiresOtherwise true = false := by
  cases priest <;> cases welfareRequiresOtherwise <;> decide

end CanonLaw.BookIV.Canon902
