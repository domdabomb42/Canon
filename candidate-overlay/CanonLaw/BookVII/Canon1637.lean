import Std

namespace CanonLaw.BookVII.Canon1637

/- Canon 1637: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: incidental appeal on other grounds. -/
def incidentalAppealTimeGate (daysFromNoticeOriginalAppeal : Nat) : Bool :=
  (decide (daysFromNoticeOriginalAppeal ≤ 15))

/-- p4: Default scope of appeal. -/
def appealAllGroundsPresumption (appeal : Bool) (otherwiseEvident : Bool) : Bool :=
  (appeal && (!otherwiseEvident))

/-- Sufficient local test: fixing otherwiseEvident = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appealAllGroundsPresumption_blocked (appeal : Bool) :
    appealAllGroundsPresumption appeal true = false := by
  cases appeal <;> decide

/-- p1: Appeal by either benefits the other, not automatic merits success. -/
def appealBenefitBothParties (petitionerAppeals : Bool) (respondentAppeals : Bool) : Bool :=
  (petitionerAppeals || respondentAppeals)

/-- Sufficient local test: fixing respondentAppeals = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appealBenefitBothParties_sufficient (petitionerAppeals : Bool) :
    appealBenefitBothParties petitionerAppeals true = true := by
  cases petitionerAppeals <;> decide

/-- p2: Extension to and against all in indivisible or solidary matter. -/
def jointAppealExtension (multipleParties : Bool) (oneChallenge : Bool) (indivisibleMatter : Bool) (jointObligation : Bool) : Bool :=
  (multipleParties && oneChallenge && (indivisibleMatter || jointObligation))

/-- Sufficient local test: fixing oneChallenge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointAppealExtension_blocked (multipleParties : Bool) (indivisibleMatter : Bool) (jointObligation : Bool) :
    jointAppealExtension multipleParties false indivisibleMatter jointObligation = false := by
  cases multipleParties <;> cases indivisibleMatter <;> cases jointObligation <;> decide

/-- Sufficient local test: fixing multipleParties = true, oneChallenge = true, jointObligation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointAppealExtension_sufficient (indivisibleMatter : Bool) :
    jointAppealExtension true true indivisibleMatter true = true := by
  cases indivisibleMatter <;> decide

/-- Incidental appeal allowed despite ordinary time elapsed. -/
def incidentalAppealExceptionToOrdinaryDeadline (otherGrounds : Bool) (noticeDays : Nat) : Bool :=
  (otherGrounds && (decide (noticeDays ≤ 15)))

end CanonLaw.BookVII.Canon1637
