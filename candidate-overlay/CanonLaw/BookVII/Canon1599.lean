import Std

namespace CanonLaw.BookVII.Canon1599

/- Canon 1599: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: conclusion grounds; decree required. -/
def conclusionTrigger (partiesNothingFurther : Bool) (proofTimeElapsed : Bool) (judgeSufficientInstruction : Bool) : Bool :=
  (partiesNothingFurther || proofTimeElapsed || judgeSufficientInstruction)

/-- Sufficient local test: fixing judgeSufficientInstruction = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conclusionTrigger_sufficient (partiesNothingFurther : Bool) (proofTimeElapsed : Bool) :
    conclusionTrigger partiesNothingFurther proofTimeElapsed true = true := by
  cases partiesNothingFurther <;> cases proofTimeElapsed <;> decide

/-- p1: Conclusion stage. -/
def proofCompletionClosesCase (allProofProductionCompleted : Bool) : Bool :=
  allProofProductionCompleted

/-- p3: Decree required regardless of trigger. -/
def conclusionDecreeDuty (caseConcluded : Bool) : Bool :=
  caseConcluded

end CanonLaw.BookVII.Canon1599
