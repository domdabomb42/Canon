import Std

namespace CanonLaw.BookVII.Canon1556

/- Canon 1556: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Citation conditions. -/
def witnessCitationGate (judgeDecree : Bool) (legitimatelyCommunicated : Bool) : Bool :=
  (judgeDecree && legitimatelyCommunicated)

/-- Sufficient local test: fixing legitimatelyCommunicated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem witnessCitationGate_blocked (judgeDecree : Bool) :
    witnessCitationGate judgeDecree false = false := by
  cases judgeDecree <;> decide

end CanonLaw.BookVII.Canon1556
