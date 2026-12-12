import Std

namespace CanonLaw.BookVII.Canon1497

/- Canon 1497: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: subject to 1498. -/
def loanSecuritySequestrationGate (loanSecurity : Bool) (creditorRightSufficientlyEvident : Bool) : Bool :=
  (loanSecurity && creditorRightSufficientlyEvident)

/-- Sufficient local test: fixing creditorRightSufficientlyEvident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem loanSecuritySequestrationGate_blocked (loanSecurity : Bool) :
    loanSecuritySequestrationGate loanSecurity false = false := by
  cases loanSecurity <;> decide

/-- p2: Eligible asset categories for extension, not unconditional authority to seize. -/
def extendedSequestrationScope (debtorGoodsHeldByOthers : Bool) (debtorLoans : Bool) : Bool :=
  (debtorGoodsHeldByOthers || debtorLoans)

/-- Sufficient local test: fixing debtorLoans = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extendedSequestrationScope_sufficient (debtorGoodsHeldByOthers : Bool) :
    extendedSequestrationScope debtorGoodsHeldByOthers true = true := by
  cases debtorGoodsHeldByOthers <;> decide

/-- Permission with 1498 limitation. -/
def loanSecurityWith1498Exception (loanSecurity : Bool) (clearCreditorRight : Bool) (alternativeRepair : Bool) (suitableSecurity : Bool) : Bool :=
  (loanSecurity && clearCreditorRight && (!(alternativeRepair && suitableSecurity)))

/-- Sufficient local test: fixing clearCreditorRight = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem loanSecurityWith1498Exception_blocked (loanSecurity : Bool) (alternativeRepair : Bool) (suitableSecurity : Bool) :
    loanSecurityWith1498Exception loanSecurity false alternativeRepair suitableSecurity = false := by
  cases loanSecurity <;> cases alternativeRepair <;> cases suitableSecurity <;> decide

/-- Sufficient local test: fixing loanSecurity = true, clearCreditorRight = true, suitableSecurity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem loanSecurityWith1498Exception_sufficient (alternativeRepair : Bool) :
    loanSecurityWith1498Exception true true alternativeRepair false = true := by
  cases alternativeRepair <;> decide

end CanonLaw.BookVII.Canon1497
