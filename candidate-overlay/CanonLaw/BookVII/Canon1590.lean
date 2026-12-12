import Std

namespace CanonLaw.BookVII.Canon1590

/- Canon 1590: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: oral contentious norms default. -/
def incidentalSentenceOrdinaryProcess (resolvedBySentence : Bool) (noGraveMatterException : Bool) : Bool :=
  (resolvedBySentence && noGraveMatterException)

/-- Sufficient local test: fixing noGraveMatterException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalSentenceOrdinaryProcess_blocked (resolvedBySentence : Bool) :
    incidentalSentenceOrdinaryProcess resolvedBySentence false = false := by
  cases resolvedBySentence <;> decide

/-- p2: Tribunal may entrust to auditor or president. -/
def incidentalDecreeDelegationGate (incidentalQuestionResolvedByDecree : Bool) : Bool :=
  incidentalQuestionResolvedByDecree

/-- Oral, not ordinary contentious process default. -/
def incidentalOralProcessDefault (incidentalQuestionBySentence : Bool) (judgeChoosesOtherwiseForGravity : Bool) : Bool :=
  (incidentalQuestionBySentence && (!judgeChoosesOtherwiseForGravity))

/-- Sufficient local test: fixing judgeChoosesOtherwiseForGravity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalOralProcessDefault_blocked (incidentalQuestionBySentence : Bool) :
    incidentalOralProcessDefault incidentalQuestionBySentence true = false := by
  cases incidentalQuestionBySentence <;> decide

end CanonLaw.BookVII.Canon1590
