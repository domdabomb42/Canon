import Std

namespace CanonLaw.BookII.Canon219

/- Canon 219: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Freedom from coercion in choice of state of life. -/
def choiceCoercionProhibited (faithful : Bool) (coercionInLifeStateChoice : Bool) : Bool :=
  (faithful && coercionInLifeStateChoice)

/-- Sufficient local test: fixing coercionInLifeStateChoice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem choiceCoercionProhibited_blocked (faithful : Bool) :
    choiceCoercionProhibited faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon219
