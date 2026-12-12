import Std

namespace CanonLaw.BookVII.Canon1603

/- Canon 1603: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: both parties receive second reply right. -/
def secondReplyGate (graveCause : Bool) (judgeGrantsSecondReply : Bool) : Bool :=
  (graveCause && judgeGrantsSecondReply)

/-- Sufficient local test: fixing judgeGrantsSecondReply = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secondReplyGate_blocked (graveCause : Bool) :
    secondReplyGate graveCause false = false := by
  cases graveCause <;> decide

/-- p1: Either party may respond within assigned brief period. -/
def firstReplyPermission (briefsCommunicated : Bool) (withinJudgeBriefPeriod : Bool) : Bool :=
  (briefsCommunicated && withinJudgeBriefPeriod)

/-- Sufficient local test: fixing withinJudgeBriefPeriod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstReplyPermission_blocked (briefsCommunicated : Bool) :
    firstReplyPermission briefsCommunicated false = false := by
  cases briefsCommunicated <;> decide

/-- p3: Special right of second reply to parties' responses. -/
def publicOfficialsSecondReplyRight (promoterOfJustice : Bool) (defenderOfBond : Bool) (responseFromParties : Bool) : Bool :=
  ((promoterOfJustice || defenderOfBond) && responseFromParties)

/-- Sufficient local test: fixing responseFromParties = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicOfficialsSecondReplyRight_blocked (promoterOfJustice : Bool) (defenderOfBond : Bool) :
    publicOfficialsSecondReplyRight promoterOfJustice defenderOfBond false = false := by
  cases promoterOfJustice <;> cases defenderOfBond <;> decide

/-- Sufficient local test: fixing defenderOfBond = true, responseFromParties = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicOfficialsSecondReplyRight_sufficient (promoterOfJustice : Bool) :
    publicOfficialsSecondReplyRight promoterOfJustice true true = true := by
  cases promoterOfJustice <;> decide

/-- Automatically equivalent grant to both parties. -/
def equalSecondReplyBenefit (secondReplyGrantedToOtherParty : Bool) : Bool :=
  secondReplyGrantedToOtherParty

end CanonLaw.BookVII.Canon1603
