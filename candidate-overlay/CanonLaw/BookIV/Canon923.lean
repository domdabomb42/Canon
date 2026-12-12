import Std

namespace CanonLaw.BookIV.Canon923

/- Canon 923: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Any Catholic rite subject to canon 844. -/
def riteReceptionGate (catholicRite : Bool) (noCanon844Restriction : Bool) : Bool :=
  (catholicRite && noCanon844Restriction)

/-- Sufficient local test: fixing noCanon844Restriction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem riteReceptionGate_blocked (catholicRite : Bool) :
    riteReceptionGate catholicRite false = false := by
  cases catholicRite <;> decide

end CanonLaw.BookIV.Canon923
