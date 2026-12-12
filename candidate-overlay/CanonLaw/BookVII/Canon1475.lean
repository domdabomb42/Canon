import Std

namespace CanonLaw.BookVII.Canon1475

/- Canon 1475: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: return originals retain copies. -/
def privateDocumentReturnDuty (trialCompleted : Bool) (privatePartyDocument : Bool) : Bool :=
  (trialCompleted && privatePartyDocument)

/-- Sufficient local test: fixing privatePartyDocument = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateDocumentReturnDuty_blocked (trialCompleted : Bool) :
    privateDocumentReturnDuty trialCompleted false = false := by
  cases trialCompleted <;> decide

/-- p2: Prohibition on providing copies without authority. -/
def unauthorizedActCopyBar (notaryOrChancellor : Bool) (copiesJudicialActs : Bool) (judgeMandate : Bool) : Bool :=
  (notaryOrChancellor && copiesJudicialActs && (!judgeMandate))

/-- Sufficient local test: fixing judgeMandate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unauthorizedActCopyBar_blocked (notaryOrChancellor : Bool) (copiesJudicialActs : Bool) :
    unauthorizedActCopyBar notaryOrChancellor copiesJudicialActs true = false := by
  cases notaryOrChancellor <;> cases copiesJudicialActs <;> decide

/-- Retain copy while returning original. -/
def retainPrivateDocumentCopyDuty (completedTrial : Bool) (privateDocument : Bool) : Bool :=
  (completedTrial && privateDocument)

/-- Sufficient local test: fixing privateDocument = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retainPrivateDocumentCopyDuty_blocked (completedTrial : Bool) :
    retainPrivateDocumentCopyDuty completedTrial false = false := by
  cases completedTrial <;> decide

end CanonLaw.BookVII.Canon1475
