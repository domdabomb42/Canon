import Std

namespace CanonLaw.BookV.Canon1286

/- Canon 1286: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: just and decent wage duty. -/
def justWageDuty (administrator : Bool) (employsWorkers : Bool) : Bool :=
  (administrator && employsWorkers)

/-- Sufficient local test: fixing employsWorkers = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem justWageDuty_blocked (administrator : Bool) :
    justWageDuty administrator false = false := by
  cases administrator <;> decide

/-- n.1: labor/social legislation in accordance with Church principles. -/
def civilLaborLawDuty (administrator : Bool) (employsWorkers : Bool) : Bool :=
  (administrator && employsWorkers)

/-- Sufficient local test: fixing employsWorkers = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilLaborLawDuty_blocked (administrator : Bool) :
    civilLaborLawDuty administrator false = false := by
  cases administrator <;> decide

end CanonLaw.BookV.Canon1286
