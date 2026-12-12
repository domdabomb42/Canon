import Std

namespace CanonLaw.BookVII.Canon1449

/- Canon 1449: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: objection available. -/
def partyObjectionGate (canon1448Conflict : Bool) (judgeNotWithdrawn : Bool) : Bool :=
  (canon1448Conflict && judgeNotWithdrawn)

/-- Sufficient local test: fixing judgeNotWithdrawn = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyObjectionGate_blocked (canon1448Conflict : Bool) :
    partyObjectionGate canon1448Conflict false = false := by
  cases canon1448Conflict <;> decide

/-- p2: Judicial vicar decides ordinary judicial objection. -/
def judicialVicarObjectionDecision (judgeObjectedTo : Bool) (judicialVicarObjectedTo : Bool) : Bool :=
  (judgeObjectedTo && (!judicialVicarObjectedTo))

/-- Sufficient local test: fixing judicialVicarObjectedTo = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialVicarObjectionDecision_blocked (judgeObjectedTo : Bool) :
    judicialVicarObjectionDecision judgeObjectedTo true = false := by
  cases judgeObjectedTo <;> decide

/-- p2: Presiding bishop decides. -/
def bishopVicarObjectionDecision (judicialVicarObjectedTo : Bool) : Bool :=
  judicialVicarObjectedTo

/-- p3: Bishop abstains. -/
def bishopJudgeAbstention (bishopIsJudge : Bool) (objectionAgainstBishop : Bool) : Bool :=
  (bishopIsJudge && objectionAgainstBishop)

/-- Sufficient local test: fixing objectionAgainstBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopJudgeAbstention_blocked (bishopIsJudge : Bool) :
    bishopJudgeAbstention bishopIsJudge false = false := by
  cases bishopIsJudge <;> decide

/-- p4: Decision competence. -/
def otherOfficialObjectionDecision (objectionToOtherOfficial : Bool) (presidingOrSingleJudge : Bool) : Bool :=
  (objectionToOtherOfficial && presidingOrSingleJudge)

/-- Sufficient local test: fixing presidingOrSingleJudge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherOfficialObjectionDecision_blocked (objectionToOtherOfficial : Bool) :
    otherOfficialObjectionDecision objectionToOtherOfficial false = false := by
  cases objectionToOtherOfficial <;> decide

end CanonLaw.BookVII.Canon1449
