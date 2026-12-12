import Std

namespace CanonLaw.BookVII.Canon1460

/- Canon 1460: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: appeal within fifteen useful days. -/
def incompetenceAppealTimeGate (judgeFoundIncompetent : Bool) (usefulDays : Nat) : Bool :=
  (judgeFoundIncompetent && (decide (usefulDays ≤ 15)))

/-- p1: Judge decides competence challenge. -/
def challengedJudgeDecidesCompetence (competenceExceptionProposed : Bool) : Bool :=
  competenceExceptionProposed

/-- p2: No appeal; nullity and restitution not excluded by this bar. -/
def relativeCompetenceDecisionAppealBar (relativeIncompetenceException : Bool) (judgeFindsCompetence : Bool) : Bool :=
  (relativeIncompetenceException && judgeFindsCompetence)

/-- Sufficient local test: fixing judgeFindsCompetence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relativeCompetenceDecisionAppealBar_blocked (relativeIncompetenceException : Bool) :
    relativeCompetenceDecisionAppealBar relativeIncompetenceException false = false := by
  cases relativeIncompetenceException <;> decide

/-- Forum and standing plus deadline. -/
def injuredPartyIncompetenceAppeal (judgeFoundIncompetent : Bool) (injuredParty : Bool) (appellateTribunal : Bool) (usefulDays : Nat) : Bool :=
  (judgeFoundIncompetent && injuredParty && appellateTribunal && (decide (usefulDays ≤ 15)))

end CanonLaw.BookVII.Canon1460
