import Std

namespace CanonLaw.BookVI.Canon1397

/- Canon 1397: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: offence-specific ground only; general liability and exceptions separate. -/
def abortionAutomaticExcommunicationGround (adjudicatedProcurementOfCompletedAbortion : Bool) : Bool :=
  adjudicatedProcurementOfCompletedAbortion

/-- Listed penalty ground; special victim category separate. -/
def homicideOrViolentDeprivationGround (homicide : Bool) (forcibleOrFraudulentAbductionImprisonmentMutilationGraveInjury : Bool) : Bool :=
  (homicide || forcibleOrFraudulentAbductionImprisonmentMutilationGraveInjury)

/-- Sufficient local test: fixing forcibleOrFraudulentAbductionImprisonmentMutilationGraveInjury = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homicideOrViolentDeprivationGround_sufficient (homicide : Bool) :
    homicideOrViolentDeprivationGround homicide true = true := by
  cases homicide <;> decide

/-- Sanctions under c.1370 plus §3. -/
def protectedOfficeHomicideSpecialRule (homicide : Bool) (victimUnder1370 : Bool) : Bool :=
  (homicide && victimUnder1370)

/-- Sufficient local test: fixing victimUnder1370 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protectedOfficeHomicideSpecialRule_blocked (homicide : Bool) :
    protectedOfficeHomicideSpecialRule homicide false = false := by
  cases homicide <;> decide

/-- Dismissal required in more serious cases; actual liability and procedure separate. -/
def seriousClericDismissalDuty (cleric : Bool) (offence1397 : Bool) (moreSeriousCase : Bool) : Bool :=
  (cleric && offence1397 && moreSeriousCase)

/-- Sufficient local test: fixing moreSeriousCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seriousClericDismissalDuty_blocked (cleric : Bool) (offence1397 : Bool) :
    seriousClericDismissalDuty cleric offence1397 false = false := by
  cases cleric <;> cases offence1397 <;> decide

end CanonLaw.BookVI.Canon1397
