import Std

namespace CanonLaw.BookIV.Canon1180

/- Canon 1180: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: right of cemetery choice. -/
def cemeteryChoiceGate (notLegallyProhibited : Bool) : Bool :=
  notLegallyProhibited

/-- p1: Default cemetery for faithful. -/
def parishCemeteryDefault (parishOwnsCemetery : Bool) (legitimateOtherChoice : Bool) : Bool :=
  (parishOwnsCemetery && (!legitimateOtherChoice))

/-- Sufficient local test: fixing legitimateOtherChoice = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishCemeteryDefault_blocked (parishOwnsCemetery : Bool) :
    parishCemeteryDefault parishOwnsCemetery true = false := by
  cases parishOwnsCemetery <;> decide

/-- p2: Choice absent legal prohibition. -/
def burialChoicePermission (prohibitedByLaw : Bool) : Bool :=
  (!prohibitedByLaw)

end CanonLaw.BookIV.Canon1180
