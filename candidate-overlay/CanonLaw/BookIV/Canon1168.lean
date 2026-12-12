import Std

namespace CanonLaw.BookIV.Canon1168

/- Canon 1168: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Lay administration of some sacramentals. -/
def layMinisterGate (appropriateQualities : Bool) (liturgicalBooksPermit : Bool) (ordinaryJudgment : Bool) : Bool :=
  (appropriateQualities && liturgicalBooksPermit && ordinaryJudgment)

/-- Sufficient local test: fixing ordinaryJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layMinisterGate_blocked (appropriateQualities : Bool) (liturgicalBooksPermit : Bool) :
    layMinisterGate appropriateQualities liturgicalBooksPermit false = false := by
  cases appropriateQualities <;> cases liturgicalBooksPermit <;> decide

end CanonLaw.BookIV.Canon1168
