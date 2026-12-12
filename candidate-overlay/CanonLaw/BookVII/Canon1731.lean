import Std

namespace CanonLaw.BookVII.Canon1731

/- Canon 1731: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No establishment of damages right by judgment alone absent intervention. -/
def penalJudgmentAloneDoesNotEstablishDamagesRight (penalFinalJudgment : Bool) (injuredPartyIntervened : Bool) : Bool :=
  (penalFinalJudgment && (!injuredPartyIntervened))

/-- Sufficient local test: fixing injuredPartyIntervened = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalJudgmentAloneDoesNotEstablishDamagesRight_blocked (penalFinalJudgment : Bool) :
    penalJudgmentAloneDoesNotEstablishDamagesRight penalFinalJudgment true = false := by
  cases penalFinalJudgment <;> decide

end CanonLaw.BookVII.Canon1731
