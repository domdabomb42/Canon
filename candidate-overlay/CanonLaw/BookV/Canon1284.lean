import Std

namespace CanonLaw.BookV.Canon1284

/- Canon 1284: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 item 8: annual administration report. -/
def annualReportDuty (administrator : Bool) : Bool :=
  administrator

/-- §1: due diligence standard not reduced to numerical threshold. -/
def diligentAdministrationDuty (administrator : Bool) : Bool :=
  administrator

/-- §2 n.1: prevent loss/damage. -/
def preservePropertyDuty (administrator : Bool) (entrustedProperty : Bool) : Bool :=
  (administrator && entrustedProperty)

/-- Sufficient local test: fixing entrustedProperty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preservePropertyDuty_blocked (administrator : Bool) :
    preservePropertyDuty administrator false = false := by
  cases administrator <;> decide

/-- §2 n.1: insurance conditional on necessity. -/
def insuranceDuty (administrator : Bool) (entrustedProperty : Bool) (insuranceNecessary : Bool) : Bool :=
  (administrator && entrustedProperty && insuranceNecessary)

/-- Sufficient local test: fixing insuranceNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem insuranceDuty_blocked (administrator : Bool) (entrustedProperty : Bool) :
    insuranceDuty administrator entrustedProperty false = false := by
  cases administrator <;> cases entrustedProperty <;> decide

/-- §2 n.2: protect title by civilly valid means. -/
def civilTitleProtectionDuty (administrator : Bool) (ecclesiasticalProperty : Bool) : Bool :=
  (administrator && ecclesiasticalProperty)

/-- Sufficient local test: fixing ecclesiasticalProperty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilTitleProtectionDuty_blocked (administrator : Bool) :
    civilTitleProtectionDuty administrator false = false := by
  cases administrator <;> decide

/-- §2 n.3: obey relevant canonical/civil/legitimate terms; prevent loss from civil noncompliance. -/
def applicableNormObservanceDuty (administrator : Bool) (applicableCanonCivilOrLegitimateInstrumentNorm : Bool) : Bool :=
  (administrator && applicableCanonCivilOrLegitimateInstrumentNorm)

/-- Sufficient local test: fixing applicableCanonCivilOrLegitimateInstrumentNorm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem applicableNormObservanceDuty_blocked (administrator : Bool) :
    applicableNormObservanceDuty administrator false = false := by
  cases administrator <;> decide

/-- §2 n.4: timely collection, safe custody, legitimate use. -/
def incomeCollectionAndUseDuty (administrator : Bool) (incomeDueOrCollected : Bool) : Bool :=
  (administrator && incomeDueOrCollected)

/-- Sufficient local test: fixing incomeDueOrCollected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incomeCollectionAndUseDuty_blocked (administrator : Bool) :
    incomeCollectionAndUseDuty administrator false = false := by
  cases administrator <;> decide

/-- §2 n.5: timely interest and capital repayment. -/
def debtServiceDuty (administrator : Bool) (loanOrMortgageDebt : Bool) : Bool :=
  (administrator && loanOrMortgageDebt)

/-- Sufficient local test: fixing loanOrMortgageDebt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem debtServiceDuty_blocked (administrator : Bool) :
    debtServiceDuty administrator false = false := by
  cases administrator <;> decide

/-- §2 n.6: consent and purpose, not free investment power. -/
def surplusInvestmentGate (surplusAfterExpenses : Bool) (usefulInvestment : Bool) (ordinaryConsent : Bool) (juridicPersonPurpose : Bool) : Bool :=
  (surplusAfterExpenses && usefulInvestment && ordinaryConsent && juridicPersonPurpose)

/-- Sufficient local test: fixing juridicPersonPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem surplusInvestmentGate_blocked (surplusAfterExpenses : Bool) (usefulInvestment : Bool) (ordinaryConsent : Bool) :
    surplusInvestmentGate surplusAfterExpenses usefulInvestment ordinaryConsent false = false := by
  cases surplusAfterExpenses <;> cases usefulInvestment <;> cases ordinaryConsent <;> decide

/-- §2 n.7: organized receipts and expenditure books. -/
def accountingBooksDuty (administrator : Bool) : Bool :=
  administrator

/-- §2 n.9: orderly, secure document custody. -/
def titleRecordCustodyDuty (administrator : Bool) (titleDocuments : Bool) : Bool :=
  (administrator && titleDocuments)

/-- Sufficient local test: fixing titleDocuments = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem titleRecordCustodyDuty_blocked (administrator : Bool) :
    titleRecordCustodyDuty administrator false = false := by
  cases administrator <;> decide

/-- §2 n.9: authentic copies in curia where practicable. -/
def curiaAuthenticCopiesDuty (administrator : Bool) (titleDocuments : Bool) (convenient : Bool) : Bool :=
  (administrator && titleDocuments && convenient)

/-- Sufficient local test: fixing convenient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem curiaAuthenticCopiesDuty_blocked (administrator : Bool) (titleDocuments : Bool) :
    curiaAuthenticCopiesDuty administrator titleDocuments false = false := by
  cases administrator <;> cases titleDocuments <;> decide

/-- §3: recommendation; no universal strict annual budget obligation from this paragraph alone. -/
def annualBudgetRecommendation (administrator : Bool) : Bool :=
  administrator

/-- §3: particular law may mandate budget and presentation methods. -/
def particularBudgetMandateGate (validParticularLaw : Bool) (requiresBudget : Bool) (applicableAdministrator : Bool) : Bool :=
  (validParticularLaw && requiresBudget && applicableAdministrator)

/-- Sufficient local test: fixing applicableAdministrator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularBudgetMandateGate_blocked (validParticularLaw : Bool) (requiresBudget : Bool) :
    particularBudgetMandateGate validParticularLaw requiresBudget false = false := by
  cases validParticularLaw <;> cases requiresBudget <;> decide

end CanonLaw.BookV.Canon1284
