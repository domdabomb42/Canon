import Std

namespace CanonLaw.BookII.Canon578

/- Canon 578: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to preserve sanctioned patrimony. -/
def patrimonyObservanceDuty (founderDesign : Bool) (ecclesiasticallySanctioned : Bool) : Bool :=
  (founderDesign && ecclesiasticallySanctioned)

/-- Sufficient local test: fixing ecclesiasticallySanctioned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem patrimonyObservanceDuty_blocked (founderDesign : Bool) :
    patrimonyObservanceDuty founderDesign false = false := by
  cases founderDesign <;> decide

end CanonLaw.BookII.Canon578
