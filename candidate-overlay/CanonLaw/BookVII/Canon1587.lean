import Std

namespace CanonLaw.BookVII.Canon1587

/- Canon 1587: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Question linked to principal case. -/
def incidentalCaseClass (trialBegunByCitation : Bool) (laterRelatedQuestion : Bool) : Bool :=
  (trialBegunByCitation && laterRelatedQuestion)

/-- Sufficient local test: fixing laterRelatedQuestion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalCaseClass_blocked (trialBegunByCitation : Bool) :
    incidentalCaseClass trialBegunByCitation false = false := by
  cases trialBegunByCitation <;> decide

/-- Even if not expressly in initiating libellus; relates to principal disposition. -/
def incidentalQuestionScope (trialBegunByCitation : Bool) (relatedQuestion : Bool) (materialToPrincipalIssue : Bool) : Bool :=
  (trialBegunByCitation && relatedQuestion && materialToPrincipalIssue)

/-- Sufficient local test: fixing materialToPrincipalIssue = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalQuestionScope_blocked (trialBegunByCitation : Bool) (relatedQuestion : Bool) :
    incidentalQuestionScope trialBegunByCitation relatedQuestion false = false := by
  cases trialBegunByCitation <;> cases relatedQuestion <;> decide

end CanonLaw.BookVII.Canon1587
