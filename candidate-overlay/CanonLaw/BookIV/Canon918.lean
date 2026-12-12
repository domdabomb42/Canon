import Std

namespace CanonLaw.BookIV.Canon918

/- Canon 918: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Communion outside Mass on just cause with rites. -/
def outsideMassReceptionGate (justCause : Bool) (liturgicalRitesObserved : Bool) : Bool :=
  (justCause && liturgicalRitesObserved)

/-- Sufficient local test: fixing liturgicalRitesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideMassReceptionGate_blocked (justCause : Bool) :
    outsideMassReceptionGate justCause false = false := by
  cases justCause <;> decide

end CanonLaw.BookIV.Canon918
