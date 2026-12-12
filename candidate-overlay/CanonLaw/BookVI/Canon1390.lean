import Std

namespace CanonLaw.BookVI.Canon1390

/- Canon 1390: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: interdict ground, cleric suspension also. -/
def falseDenunciationInterdictGround (falseDenunciationOfConfessorUnder1385 : Bool) (toEcclesiasticalSuperior : Bool) : Bool :=
  (falseDenunciationOfConfessorUnder1385 && toEcclesiasticalSuperior)

/-- Sufficient local test: fixing toEcclesiasticalSuperior = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem falseDenunciationInterdictGround_blocked (falseDenunciationOfConfessorUnder1385 : Bool) :
    falseDenunciationInterdictGround falseDenunciationOfConfessorUnder1385 false = false := by
  cases falseDenunciationOfConfessorUnder1385 <;> decide

/-- Listed expiatory penalties and possible censure. -/
def calumnyOrReputationInjuryGround (calumniousDenunciationToSuperior : Bool) (otherwiseUnlawfulReputationInjury : Bool) : Bool :=
  (calumniousDenunciationToSuperior || otherwiseUnlawfulReputationInjury)

/-- Sufficient local test: fixing otherwiseUnlawfulReputationInjury = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem calumnyOrReputationInjuryGround_sufficient (calumniousDenunciationToSuperior : Bool) :
    calumnyOrReputationInjuryGround calumniousDenunciationToSuperior true = true := by
  cases calumniousDenunciationToSuperior <;> decide

/-- Appropriate amends separately required. -/
def calumniatorAmendsDuty (calumniator : Bool) : Bool :=
  calumniator

end CanonLaw.BookVI.Canon1390
