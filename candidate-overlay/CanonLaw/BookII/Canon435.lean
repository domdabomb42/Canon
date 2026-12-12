import Std

namespace CanonLaw.BookII.Canon435

/- Canon 435: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Office attached to approved see. -/
def metropolitanOfficeGate (archbishop : Bool) (seeDeterminedOrApproved : Bool) : Bool :=
  (archbishop && seeDeterminedOrApproved)

/-- Sufficient local test: fixing seeDeterminedOrApproved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanOfficeGate_blocked (archbishop : Bool) :
    metropolitanOfficeGate archbishop false = false := by
  cases archbishop <;> decide

end CanonLaw.BookII.Canon435
