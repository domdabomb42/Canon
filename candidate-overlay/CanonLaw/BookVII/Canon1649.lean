import Std

namespace CanonLaw.BookVII.Canon1649

/- Canon 1649: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: recourse to same judge, no separate appeal. -/
def expenseRecourseTimeGate (days : Nat) : Bool :=
  (decide (days ≤ 15))

/-- p1: Duty to establish norms on listed subjects. -/
def tribunalExpensesNormsDuty (bishopDirectingTribunal : Bool) : Bool :=
  bishopDirectingTribunal

/-- p1i1: Mandatory regulatory subject. -/
def expensesNormSubject (judicialExpensePaymentOrCompensation : Bool) : Bool :=
  judicialExpensePaymentOrCompensation

/-- p1i2: Mandatory regulatory subject. -/
def feesNormSubject (feesOrWitnessIndemnity : Bool) : Bool :=
  feesOrWitnessIndemnity

/-- p1i3: Mandatory regulatory subject. -/
def legalAidNormSubject (freeLegalAidOrReducedExpenses : Bool) : Bool :=
  freeLegalAidOrReducedExpenses

/-- p1i4: Mandatory regulatory subject. -/
def rashLitigationDamageNormSubject (rashUnsuccessfulLitigationDamages : Bool) : Bool :=
  rashUnsuccessfulLitigationDamages

/-- p1i5: Mandatory regulatory subject. -/
def securityNormSubject (securityForExpensesOrDamages : Bool) : Bool :=
  securityForExpensesOrDamages

/-- No separate appeal; adjustment by same judge. -/
def sameJudgeExpenseRecourseGate (sameJudge : Bool) (days : Nat) : Bool :=
  (sameJudge && (decide (days ≤ 15)))

end CanonLaw.BookVII.Canon1649
