import Std

namespace CanonLaw.BookVII.Canon1565

/- Canon 1565: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: limited advance notice. -/
def advanceQuestionException (remoteMemoryNeed : Bool) (judgeJudgesNoDanger : Bool) : Bool :=
  (remoteMemoryNeed && judgeJudgesNoDanger)

/-- Sufficient local test: fixing judgeJudgesNoDanger = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem advanceQuestionException_blocked (remoteMemoryNeed : Bool) :
    advanceQuestionException remoteMemoryNeed false = false := by
  cases remoteMemoryNeed <;> decide

/-- p1: Default prohibition subject to §2 memory exception. -/
def advanceQuestionDisclosureBar (questionsBeforeExamination : Bool) (applicable1565Exception : Bool) : Bool :=
  (questionsBeforeExamination && (!applicable1565Exception))

/-- Sufficient local test: fixing applicable1565Exception = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem advanceQuestionDisclosureBar_blocked (questionsBeforeExamination : Bool) :
    advanceQuestionDisclosureBar questionsBeforeExamination true = false := by
  cases questionsBeforeExamination <;> decide

end CanonLaw.BookVII.Canon1565
