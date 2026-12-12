import Std

namespace CanonLaw.BookVII.Canon1488

/- Canon 1488: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: prohibited agreement null. -/
def feeAgreementNullity (briberySettlement : Bool) (excessiveProfitAgreement : Bool) (shareInDisputedObject : Bool) : Bool :=
  (briberySettlement || excessiveProfitAgreement || shareInDisputedObject)

/-- Sufficient local test: fixing shareInDisputedObject = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem feeAgreementNullity_sufficient (briberySettlement : Bool) (excessiveProfitAgreement : Bool) :
    feeAgreementNullity briberySettlement excessiveProfitAgreement true = true := by
  cases briberySettlement <;> cases excessiveProfitAgreement <;> decide

/-- p2: Corresponding disciplinary sanction. -/
def forumManipulationSanctionGate (advocateOrProcurator : Bool) (fraudulentWithdrawal : Bool) (moreFavorableForumAim : Bool) : Bool :=
  (advocateOrProcurator && fraudulentWithdrawal && moreFavorableForumAim)

/-- Sufficient local test: fixing moreFavorableForumAim = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forumManipulationSanctionGate_blocked (advocateOrProcurator : Bool) (fraudulentWithdrawal : Bool) :
    forumManipulationSanctionGate advocateOrProcurator fraudulentWithdrawal false = false := by
  cases advocateOrProcurator <;> cases fraudulentWithdrawal <;> decide

/-- Judge may fine; bishop may suspend advocate. -/
def feeMisconductFinePermission (briberySettlement : Bool) (excessiveProfitAgreement : Bool) (shareInDisputedObject : Bool) : Bool :=
  (briberySettlement || excessiveProfitAgreement || shareInDisputedObject)

/-- Sufficient local test: fixing shareInDisputedObject = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem feeMisconductFinePermission_sufficient (briberySettlement : Bool) (excessiveProfitAgreement : Bool) :
    feeMisconductFinePermission briberySettlement excessiveProfitAgreement true = true := by
  cases briberySettlement <;> cases excessiveProfitAgreement <;> decide

/-- Removal from list possible on recurrence. -/
def repeatedFeeMisconductRemovalPermission (advocate : Bool) (repeatedMisconduct : Bool) (presidingBishop : Bool) : Bool :=
  (advocate && repeatedMisconduct && presidingBishop)

/-- Sufficient local test: fixing presidingBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repeatedFeeMisconductRemovalPermission_blocked (advocate : Bool) (repeatedMisconduct : Bool) :
    repeatedFeeMisconductRemovalPermission advocate repeatedMisconduct false = false := by
  cases advocate <;> cases repeatedMisconduct <;> decide

end CanonLaw.BookVII.Canon1488
