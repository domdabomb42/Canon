import Std

namespace CanonLaw.BookV.Canon1305

/- Canon 1305: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary hears concerned and finance council before prudent investment. -/
def investmentConsultationDuty (foundationEndowmentInvestment : Bool) : Bool :=
  foundationEndowmentInvestment

/-- Immediate safe deposit at place approved by Ordinary. -/
def endowmentDepositDuty (assignedMoneyOrMovables : Bool) : Bool :=
  assignedMoneyOrMovables

/-- Safeguards for prudent useful investment; actual asset transfer separate. -/
def endowmentInvestmentGate (prudentOrdinaryJudgment : Bool) (concernedPersonsHeard : Bool) (financeCouncilHeard : Bool) (foundationBenefit : Bool) (obligationIdentified : Bool) : Bool :=
  (prudentOrdinaryJudgment && concernedPersonsHeard && financeCouncilHeard && foundationBenefit && obligationIdentified)

/-- Sufficient local test: fixing obligationIdentified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem endowmentInvestmentGate_blocked (prudentOrdinaryJudgment : Bool) (concernedPersonsHeard : Bool) (financeCouncilHeard : Bool) (foundationBenefit : Bool) :
    endowmentInvestmentGate prudentOrdinaryJudgment concernedPersonsHeard financeCouncilHeard foundationBenefit false = false := by
  cases prudentOrdinaryJudgment <;> cases concernedPersonsHeard <;> cases financeCouncilHeard <;> cases foundationBenefit <;> decide

end CanonLaw.BookV.Canon1305
