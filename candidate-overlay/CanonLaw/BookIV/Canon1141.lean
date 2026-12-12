import Std

namespace CanonLaw.BookIV.Canon1141

/- Canon 1141: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No human power dissolves ratified consummated marriage before death. -/
def humanDissolutionBar (ratified : Bool) (consummated : Bool) (bothAlive : Bool) : Bool :=
  (ratified && consummated && bothAlive)

/-- Sufficient local test: fixing bothAlive = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem humanDissolutionBar_blocked (ratified : Bool) (consummated : Bool) :
    humanDissolutionBar ratified consummated false = false := by
  cases ratified <;> cases consummated <;> decide

end CanonLaw.BookIV.Canon1141
