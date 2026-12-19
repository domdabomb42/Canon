import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon494
import CanonLaw.BookV.Canon1278

/-! Stage 7 Book II/V bridge for one diocesan finance officer. Appointment,
delegation of specified functions, expense authority, and annual accounting
remain separate gates tied to the same officer and fiscal period. -/
namespace CanonLaw.Stage7.FinanceOfficerIntegration

open CanonLaw.Ontology

structure FinanceOfficerCase where
  bishop : PhysicalPersonId
  officer : PhysicalPersonId
  diocese : JurisdictionId
  fiscalPeriod : EventId
  bishopIsDiocesan : Bool
  consultorsHeard : Bool
  financeCouncilHeard : Bool
  officerFinancialExpert : Bool
  officerHonest : Bool
  specifiedDelegatedFunction : Bool
  yearEnd : Bool
  authorizedExpense : Bool
  withinBudget : Bool

def AppointmentGateByCanon494 (c : FinanceOfficerCase) : Bool :=
  CanonLaw.BookII.Canon494.financeOfficerAppointmentGate
    c.bishopIsDiocesan c.consultorsHeard c.financeCouncilHeard
    c.officerFinancialExpert c.officerHonest

def DelegatedFunctionByCanon1278 (c : FinanceOfficerCase) : Bool :=
  CanonLaw.BookV.Canon1278.financeOfficerDelegation
    c.bishopIsDiocesan true c.specifiedDelegatedFunction

def AnnualAccountDutyByCanon494 (c : FinanceOfficerCase) : Bool :=
  CanonLaw.BookII.Canon494.financeOfficerAnnualAccountDuty true c.yearEnd

def ExpenseAuthorityByCanon494 (c : FinanceOfficerCase) : Bool :=
  CanonLaw.BookII.Canon494.financeOfficerExpenseGate true c.bishopIsDiocesan
    c.withinBudget c.authorizedExpense

/-- Appointment, specified delegation, and year-end reporting can all hold
for the same identified finance officer under their separate predicates. -/
theorem appointed_officer_delegation_and_accounting_route
    (c : FinanceOfficerCase)
    (bishop : c.bishopIsDiocesan = true)
    (consultors : c.consultorsHeard = true)
    (council : c.financeCouncilHeard = true)
    (expert : c.officerFinancialExpert = true)
    (honest : c.officerHonest = true)
    (specified : c.specifiedDelegatedFunction = true)
    (yearEnd : c.yearEnd = true) :
    AppointmentGateByCanon494 c = true ∧
      DelegatedFunctionByCanon1278 c = true ∧
      AnnualAccountDutyByCanon494 c = true := by
  simp [AppointmentGateByCanon494,
    CanonLaw.BookII.Canon494.financeOfficerAppointmentGate,
    DelegatedFunctionByCanon1278,
    CanonLaw.BookV.Canon1278.financeOfficerDelegation,
    AnnualAccountDutyByCanon494,
    CanonLaw.BookII.Canon494.financeOfficerAnnualAccountDuty, bishop,
    consultors, council, expert, honest, specified, yearEnd]

/-- A specified delegated function does not itself grant expense authority;
the c.494 budget and legitimate-expense conditions remain. -/
theorem delegated_function_without_expense_authorization_is_blocked
    (c : FinanceOfficerCase)
    (bishop : c.bishopIsDiocesan = true)
    (specified : c.specifiedDelegatedFunction = true)
    (withinBudget : c.withinBudget = true)
    (notAuthorized : c.authorizedExpense = false) :
    DelegatedFunctionByCanon1278 c = true ∧
      ExpenseAuthorityByCanon494 c = false := by
  simp [DelegatedFunctionByCanon1278,
    CanonLaw.BookV.Canon1278.financeOfficerDelegation,
    ExpenseAuthorityByCanon494,
    CanonLaw.BookII.Canon494.financeOfficerExpenseGate, bishop, specified,
    withinBudget, notAuthorized]

/-- Concrete positive appointment, delegation, and accounting case. -/
theorem finance_officer_positive_case :
    let c : FinanceOfficerCase := {
      bishop := ⟨"diocesan-bishop-1"⟩
      officer := ⟨"finance-officer-1"⟩
      diocese := ⟨"diocese-2"⟩
      fiscalPeriod := ⟨"fiscal-year-1"⟩
      bishopIsDiocesan := true
      consultorsHeard := true
      financeCouncilHeard := true
      officerFinancialExpert := true
      officerHonest := true
      specifiedDelegatedFunction := true
      yearEnd := true
      authorizedExpense := true
      withinBudget := true
    }
    AppointmentGateByCanon494 c = true ∧
      DelegatedFunctionByCanon1278 c = true ∧
      AnnualAccountDutyByCanon494 c = true := by
  decide

end CanonLaw.Stage7.FinanceOfficerIntegration
