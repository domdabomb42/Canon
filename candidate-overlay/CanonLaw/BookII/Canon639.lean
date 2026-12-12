import Std

namespace CanonLaw.BookII.Canon639

/- Canon 639: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: liability route; other remedies separate. -/
def instituteLiabilityRoute (memberContracts : Bool) (instituteBusiness : Bool) (superiorMandate : Bool) : Bool :=
  (memberContracts && instituteBusiness && superiorMandate)

/-- Sufficient local test: fixing superiorMandate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteLiabilityRoute_blocked (memberContracts : Bool) (instituteBusiness : Bool) :
    instituteLiabilityRoute memberContracts instituteBusiness false = false := by
  cases memberContracts <;> cases instituteBusiness <;> decide

/-- [p1] Permission does not shift liability away from debtor juridic person. -/
def juridicPersonDebtLiability (juridicPerson : Bool) (contractedDebt : Bool) : Bool :=
  (juridicPerson && contractedDebt)

/-- Sufficient local test: fixing contractedDebt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicPersonDebtLiability_blocked (juridicPerson : Bool) :
    juridicPersonDebtLiability juridicPerson false = false := by
  cases juridicPerson <;> decide

/-- [p2] Member liable for own goods even with superior permission. -/
def religiousOwnGoodsLiability (member : Bool) (ownGoodsContract : Bool) (superiorPermission : Bool) : Bool :=
  (member && ownGoodsContract && superiorPermission)

/-- Sufficient local test: fixing superiorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousOwnGoodsLiability_blocked (member : Bool) (ownGoodsContract : Bool) :
    religiousOwnGoodsLiability member ownGoodsContract false = false := by
  cases member <;> cases ownGoodsContract <;> decide

/-- [p3] Member liable, not juridic person under this ground; profit action separate. -/
def unpermittedContractMemberLiability (religious : Bool) (contractedWithoutPermission : Bool) : Bool :=
  (religious && contractedWithoutPermission)

/-- Sufficient local test: fixing contractedWithoutPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unpermittedContractMemberLiability_blocked (religious : Bool) :
    unpermittedContractMemberLiability religious false = false := by
  cases religious <;> decide

/-- [p4] Action against beneficiary remains available independently of original debtor. -/
def beneficiaryActionRoute (person : Bool) (profitedFromContract : Bool) : Bool :=
  (person && profitedFromContract)

/-- Sufficient local test: fixing profitedFromContract = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem beneficiaryActionRoute_blocked (person : Bool) :
    beneficiaryActionRoute person false = false := by
  cases person <;> decide

/-- [p5] Both servicing and amortization needed before permission. -/
def debtPermissionGate (ordinaryIncomeCoversInterest : Bool) (amortizationFeasibleReasonableTerm : Bool) : Bool :=
  (ordinaryIncomeCoversInterest && amortizationFeasibleReasonableTerm)

/-- Sufficient local test: fixing amortizationFeasibleReasonableTerm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem debtPermissionGate_blocked (ordinaryIncomeCoversInterest : Bool) :
    debtPermissionGate ordinaryIncomeCoversInterest false = false := by
  cases ordinaryIncomeCoversInterest <;> decide

end CanonLaw.BookII.Canon639
