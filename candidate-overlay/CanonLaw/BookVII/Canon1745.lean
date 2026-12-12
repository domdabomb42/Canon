import Std

namespace CanonLaw.BookVII.Canon1745

/- Canon 1745: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Required procedural steps when objections judged insufficient. -/
def contestedRemovalValidityGate (accessToActs : Bool) (writtenObjectionsAndProofOpportunity : Bool) (necessaryInstructionComplete : Bool) (properPastorsConsulted : Bool) (decisionAndDecree : Bool) : Bool :=
  (accessToActs && writtenObjectionsAndProofOpportunity && necessaryInstructionComplete && properPastorsConsulted && decisionAndDecree)

/-- Sufficient local test: fixing decisionAndDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contestedRemovalValidityGate_blocked (accessToActs : Bool) (writtenObjectionsAndProofOpportunity : Bool) (necessaryInstructionComplete : Bool) (properPastorsConsulted : Bool) :
    contestedRemovalValidityGate accessToActs writtenObjectionsAndProofOpportunity necessaryInstructionComplete properPastorsConsulted false = false := by
  cases accessToActs <;> cases writtenObjectionsAndProofOpportunity <;> cases necessaryInstructionComplete <;> cases properPastorsConsulted <;> decide

/-- maini1: Offer access to acts, written objections and contrary proof. -/
def contestedRemovalObjectionsDuty (pastorContests : Bool) (bishopFindsReasonsInsufficient : Bool) : Bool :=
  (pastorContests && bishopFindsReasonsInsufficient)

/-- Sufficient local test: fixing bishopFindsReasonsInsufficient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contestedRemovalObjectionsDuty_blocked (pastorContests : Bool) :
    contestedRemovalObjectionsDuty pastorContests false = false := by
  cases pastorContests <;> decide

/-- maini2: Consider with same pastors unless unavailable. -/
def contestedRemovalConsultationDuty (pastorContests : Bool) (bishopFindsReasonsInsufficient : Bool) (necessaryInstructionComplete : Bool) : Bool :=
  (pastorContests && bishopFindsReasonsInsufficient && necessaryInstructionComplete)

/-- Sufficient local test: fixing necessaryInstructionComplete = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contestedRemovalConsultationDuty_blocked (pastorContests : Bool) (bishopFindsReasonsInsufficient : Bool) :
    contestedRemovalConsultationDuty pastorContests bishopFindsReasonsInsufficient false = false := by
  cases pastorContests <;> cases bishopFindsReasonsInsufficient <;> decide

/-- maini3: Determine removal or not and issue decree promptly. -/
def contestedRemovalDecisionDuty (pastorContests : Bool) (bishopFindsReasonsInsufficient : Bool) : Bool :=
  (pastorContests && bishopFindsReasonsInsufficient)

/-- Sufficient local test: fixing bishopFindsReasonsInsufficient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contestedRemovalDecisionDuty_blocked (pastorContests : Bool) :
    contestedRemovalDecisionDuty pastorContests false = false := by
  cases pastorContests <;> decide

end CanonLaw.BookVII.Canon1745
