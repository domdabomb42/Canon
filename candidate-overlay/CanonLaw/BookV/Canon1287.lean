import Std

namespace CanonLaw.BookV.Canon1287

/- Canon 1287: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: annual report to local ordinary. -/
def annualAccountingDuty (administrator : Bool) (notLegitimatelyExempt : Bool) : Bool :=
  (administrator && notLegitimatelyExempt)

/-- Sufficient local test: fixing notLegitimatelyExempt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualAccountingDuty_blocked (administrator : Bool) :
    annualAccountingDuty administrator false = false := by
  cases administrator <;> decide

/-- §1: submit received report to finance council examination. -/
def financeCouncilExaminationDuty (ordinaryReceivedAnnualAccount : Bool) : Bool :=
  ordinaryReceivedAnnualAccount

/-- §2: accounting to faithful under particular law. -/
def faithfulDonationAccountDuty (administrator : Bool) (faithfulOfferedGoods : Bool) (particularNormApplies : Bool) : Bool :=
  (administrator && faithfulOfferedGoods && particularNormApplies)

/-- Sufficient local test: fixing particularNormApplies = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem faithfulDonationAccountDuty_blocked (administrator : Bool) (faithfulOfferedGoods : Bool) :
    faithfulDonationAccountDuty administrator faithfulOfferedGoods false = false := by
  cases administrator <;> cases faithfulOfferedGoods <;> decide

end CanonLaw.BookV.Canon1287
