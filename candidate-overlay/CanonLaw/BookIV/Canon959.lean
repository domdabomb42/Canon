import Std

namespace CanonLaw.BookIV.Canon959

/- Canon 959: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local description of sacramental reconciliation, not exhaustive validity conditions. -/
def penanceReconciliationGate (confession : Bool) (sorrow : Bool) (intentionReform : Bool) (legitimateMinisterAbsolution : Bool) : Bool :=
  (confession && sorrow && intentionReform && legitimateMinisterAbsolution)

/-- Sufficient local test: fixing legitimateMinisterAbsolution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penanceReconciliationGate_blocked (confession : Bool) (sorrow : Bool) (intentionReform : Bool) :
    penanceReconciliationGate confession sorrow intentionReform false = false := by
  cases confession <;> cases sorrow <;> cases intentionReform <;> decide

end CanonLaw.BookIV.Canon959
