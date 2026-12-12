import Std

namespace CanonLaw.BookVII.Canon1610

/- Canon 1610: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: relator writes and submits for approval. -/
def collegiateSentenceWritingDuty (collegiateTribunal : Bool) (relator : Bool) : Bool :=
  (collegiateTribunal && relator)

/-- Sufficient local test: fixing relator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegiateSentenceWritingDuty_blocked (collegiateTribunal : Bool) :
    collegiateSentenceWritingDuty collegiateTribunal false = false := by
  cases collegiateTribunal <;> decide

/-- p1: Single judge writes sentence. -/
def singleJudgeWritingDuty (singleJudge : Bool) : Bool :=
  singleJudge

/-- p2: Relator writes and submits to judges; majority may determine reasons. -/
def collegiateReasonsApprovalDuty (collegiateTribunal : Bool) : Bool :=
  collegiateTribunal

/-- p3: Calendar month not thirty days. -/
def sentenceIssuanceDeadlineGate (withinOneMonth : Bool) (collegiateLongerTimeForGraveReason : Bool) : Bool :=
  (withinOneMonth || collegiateLongerTimeForGraveReason)

/-- Sufficient local test: fixing collegiateLongerTimeForGraveReason = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sentenceIssuanceDeadlineGate_sufficient (withinOneMonth : Bool) :
    sentenceIssuanceDeadlineGate withinOneMonth true = true := by
  cases withinOneMonth <;> decide

end CanonLaw.BookVII.Canon1610
