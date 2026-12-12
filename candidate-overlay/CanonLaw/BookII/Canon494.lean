import Std

namespace CanonLaw.BookII.Canon494

/- Canon 494: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: removal gate. -/
def midtermRemovalGate (financeOfficerInTerm : Bool) (graveCause : Bool) (consultorsHeard : Bool) (financeCouncilHeard : Bool) : Bool :=
  (financeOfficerInTerm && graveCause && consultorsHeard && financeCouncilHeard)

/-- Sufficient local test: fixing financeCouncilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem midtermRemovalGate_blocked (financeOfficerInTerm : Bool) (graveCause : Bool) (consultorsHeard : Bool) :
    midtermRemovalGate financeOfficerInTerm graveCause consultorsHeard false = false := by
  cases financeOfficerInTerm <;> cases graveCause <;> cases consultorsHeard <;> decide

/-- [p1] Consultation and suitability; not council election. -/
def financeOfficerAppointmentGate (bishop : Bool) (consultorsHeard : Bool) (financeCouncilHeard : Bool) (financialExpert : Bool) (honest : Bool) : Bool :=
  (bishop && consultorsHeard && financeCouncilHeard && financialExpert && honest)

/-- Sufficient local test: fixing honest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem financeOfficerAppointmentGate_blocked (bishop : Bool) (consultorsHeard : Bool) (financeCouncilHeard : Bool) (financialExpert : Bool) :
    financeOfficerAppointmentGate bishop consultorsHeard financeCouncilHeard financialExpert false = false := by
  cases bishop <;> cases consultorsHeard <;> cases financeCouncilHeard <;> cases financialExpert <;> decide

/-- [p3] Authority to pay authorized diocesan expenses. -/
def financeOfficerExpenseGate (financeOfficer : Bool) (bishopAuthority : Bool) (withinBudget : Bool) (legitimateExpenseAuthorization : Bool) : Bool :=
  (financeOfficer && bishopAuthority && withinBudget && legitimateExpenseAuthorization)

/-- Sufficient local test: fixing legitimateExpenseAuthorization = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem financeOfficerExpenseGate_blocked (financeOfficer : Bool) (bishopAuthority : Bool) (withinBudget : Bool) :
    financeOfficerExpenseGate financeOfficer bishopAuthority withinBudget false = false := by
  cases financeOfficer <;> cases bishopAuthority <;> cases withinBudget <;> decide

/-- [p4] Report receipts and expenses to finance council. -/
def financeOfficerAnnualAccountDuty (financeOfficer : Bool) (yearEnd : Bool) : Bool :=
  (financeOfficer && yearEnd)

/-- Sufficient local test: fixing yearEnd = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem financeOfficerAnnualAccountDuty_blocked (financeOfficer : Bool) :
    financeOfficerAnnualAccountDuty financeOfficer false = false := by
  cases financeOfficer <;> decide

end CanonLaw.BookII.Canon494
