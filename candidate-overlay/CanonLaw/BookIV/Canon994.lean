import Std

namespace CanonLaw.BookIV.Canon994

/- Canon 994: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Indulgences gained for self or dead by suffrage. -/
def applicationClass (forSelf : Bool) (forDeadBySuffrage : Bool) : Bool :=
  (forSelf || forDeadBySuffrage)

/-- Sufficient local test: fixing forDeadBySuffrage = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem applicationClass_sufficient (forSelf : Bool) :
    applicationClass forSelf true = true := by
  cases forSelf <;> decide

end CanonLaw.BookIV.Canon994
