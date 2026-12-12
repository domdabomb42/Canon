import Std

namespace CanonLaw.BookVII.Canon1670

/- Canon 1670: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Limited procedural derogation. -/
def oralProceduralDerogationGate (reasonedDecree : Bool) (expediteWithoutInjustice : Bool) (normNotEstablishedForValidity : Bool) : Bool :=
  (reasonedDecree && expediteWithoutInjustice && normNotEstablishedForValidity)

/-- Sufficient local test: fixing normNotEstablishedForValidity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralProceduralDerogationGate_blocked (reasonedDecree : Bool) (expediteWithoutInjustice : Bool) :
    oralProceduralDerogationGate reasonedDecree expediteWithoutInjustice false = false := by
  cases reasonedDecree <;> cases expediteWithoutInjustice <;> decide

end CanonLaw.BookVII.Canon1670
