import Std

namespace CanonLaw.BookVII.Canon1448

/- Canon 1448: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: conflict-of-interest recusal duty. -/
def judgeRecusalDuty (specifiedKinshipOrOtherConflict : Bool) : Bool :=
  specifiedKinshipOrOtherConflict

/-- p2: Recusal obligation extends to other officials. -/
def otherTribunalOfficialAbstention (promoterDefenderAssessorOrAuditor : Bool) (conflict1448p1 : Bool) : Bool :=
  (promoterDefenderAssessorOrAuditor && conflict1448p1)

/-- Sufficient local test: fixing conflict1448p1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherTribunalOfficialAbstention_blocked (promoterDefenderAssessorOrAuditor : Bool) :
    otherTribunalOfficialAbstention promoterDefenderAssessorOrAuditor false = false := by
  cases promoterDefenderAssessorOrAuditor <;> decide

/-- Any direct degree or collateral through fourth degree. -/
def kinshipRecusalDuty (consanguinityOrAffinity : Bool) (directLine : Bool) (collateralLine : Bool) (degree : Nat) : Bool :=
  (consanguinityOrAffinity && (directLine || (collateralLine && (decide (degree ≤ 4)))))

/-- Nonkinship statutory conflicts. -/
def otherInterestRecusalDuty (trusteeship : Bool) (guardianship : Bool) (closeAcquaintance : Bool) (greatAnimosity : Bool) (profit : Bool) (lossAvoidance : Bool) : Bool :=
  (trusteeship || guardianship || closeAcquaintance || greatAnimosity || profit || lossAvoidance)

/-- Sufficient local test: fixing lossAvoidance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherInterestRecusalDuty_sufficient (trusteeship : Bool) (guardianship : Bool) (closeAcquaintance : Bool) (greatAnimosity : Bool) (profit : Bool) :
    otherInterestRecusalDuty trusteeship guardianship closeAcquaintance greatAnimosity profit true = true := by
  cases trusteeship <;> cases guardianship <;> cases closeAcquaintance <;> cases greatAnimosity <;> cases profit <;> decide

end CanonLaw.BookVII.Canon1448
