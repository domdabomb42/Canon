import Std

namespace CanonLaw.BookVII.Canon1751

/- Canon 1751: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: declaration after elapsed period. -/
def vacancyDeclarationDuty (transferDecreeIssued : Bool) (setTimeElapsed : Bool) (noAction : Bool) : Bool :=
  (transferDecreeIssued && setTimeElapsed && noAction)

/-- Sufficient local test: fixing noAction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacancyDeclarationDuty_blocked (transferDecreeIssued : Bool) (setTimeElapsed : Bool) :
    vacancyDeclarationDuty transferDecreeIssued setTimeElapsed false = false := by
  cases transferDecreeIssued <;> cases setTimeElapsed <;> decide

/-- §1: issue decree setting vacancy term; not yet declaration of vacancy. -/
def transferDecreeDuty (precedingProceduresCompleted : Bool) (pastorStillRefuses : Bool) (bishopStillJudgesTransferNeeded : Bool) : Bool :=
  (precedingProceduresCompleted && pastorStillRefuses && bishopStillJudgesTransferNeeded)

/-- Sufficient local test: fixing bishopStillJudgesTransferNeeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferDecreeDuty_blocked (precedingProceduresCompleted : Bool) (pastorStillRefuses : Bool) :
    transferDecreeDuty precedingProceduresCompleted pastorStillRefuses false = false := by
  cases precedingProceduresCompleted <;> cases pastorStillRefuses <;> decide

end CanonLaw.BookVII.Canon1751
