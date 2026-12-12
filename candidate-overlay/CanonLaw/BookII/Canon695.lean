import Std

namespace CanonLaw.BookII.Canon695

/- Canon 695: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2022 amended §1; delict and exception classifications supplied. -/
def dismissalDutyGate (specifiedDelict : Bool) (exceptionEligible : Bool) (superiorJudgesNotNecessary : Bool) (adequateAlternativeCorrectionJusticeScandal : Bool) : Bool :=
  (specifiedDelict && (!(exceptionEligible && superiorJudgesNotNecessary && adequateAlternativeCorrectionJusticeScandal)))

/-- Sufficient local test: fixing specifiedDelict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalDutyGate_blocked (exceptionEligible : Bool) (superiorJudgesNotNecessary : Bool) (adequateAlternativeCorrectionJusticeScandal : Bool) :
    dismissalDutyGate false exceptionEligible superiorJudgesNotNecessary adequateAlternativeCorrectionJusticeScandal = false := by
  cases exceptionEligible <;> cases superiorJudgesNotNecessary <;> cases adequateAlternativeCorrectionJusticeScandal <;> decide

/-- Sufficient local test: fixing specifiedDelict = true, adequateAlternativeCorrectionJusticeScandal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalDutyGate_sufficient (exceptionEligible : Bool) (superiorJudgesNotNecessary : Bool) :
    dismissalDutyGate true exceptionEligible superiorJudgesNotNecessary false = true := by
  cases exceptionEligible <;> cases superiorJudgesNotNecessary <;> decide

/-- [p2] Procedural safeguards even on mandatory ground. -/
def mandatoryDismissalDefenseProcessGate (factsAndImputabilityProofs : Bool) (accusationAndProofsCommunicated : Bool) (defenseOpportunity : Bool) (signedActsAndResponses : Bool) (transmittedToSupremeModerator : Bool) : Bool :=
  (factsAndImputabilityProofs && accusationAndProofsCommunicated && defenseOpportunity && signedActsAndResponses && transmittedToSupremeModerator)

/-- Sufficient local test: fixing transmittedToSupremeModerator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mandatoryDismissalDefenseProcessGate_blocked (factsAndImputabilityProofs : Bool) (accusationAndProofsCommunicated : Bool) (defenseOpportunity : Bool) (signedActsAndResponses : Bool) :
    mandatoryDismissalDefenseProcessGate factsAndImputabilityProofs accusationAndProofsCommunicated defenseOpportunity signedActsAndResponses false = false := by
  cases factsAndImputabilityProofs <;> cases accusationAndProofsCommunicated <;> cases defenseOpportunity <;> cases signedActsAndResponses <;> decide

/-- 2022 Recognitum Librum VI: exception category only 1395 §§2–3 and 1398 §1; judgment includes reform, justice, scandal. -/
def revisedMandatoryDismissalGround (offence1395 : Bool) (offence1397 : Bool) (offence1398 : Bool) (exceptionCategory : Bool) (majorSuperiorJudgesAlternativeSufficient : Bool) : Bool :=
  ((offence1395 || offence1397 || offence1398) && (!(exceptionCategory && majorSuperiorJudgesAlternativeSufficient)))

/-- Sufficient local test: fixing exceptionCategory = true, majorSuperiorJudgesAlternativeSufficient = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revisedMandatoryDismissalGround_blocked (offence1395 : Bool) (offence1397 : Bool) (offence1398 : Bool) :
    revisedMandatoryDismissalGround offence1395 offence1397 offence1398 true true = false := by
  cases offence1395 <;> cases offence1397 <;> cases offence1398 <;> decide

/-- Sufficient local test: fixing offence1398 = true, majorSuperiorJudgesAlternativeSufficient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revisedMandatoryDismissalGround_sufficient (offence1395 : Bool) (offence1397 : Bool) (exceptionCategory : Bool) :
    revisedMandatoryDismissalGround offence1395 offence1397 true exceptionCategory false = true := by
  cases offence1395 <;> cases offence1397 <;> cases exceptionCategory <;> decide

/-- Only these categories allow the major superior's alternative-means judgment; no general exception for 1397. -/
def revisedDismissalExceptionCategory (offence1395p2Or3 : Bool) (offence1398p1 : Bool) : Bool :=
  (offence1395p2Or3 || offence1398p1)

/-- Sufficient local test: fixing offence1398p1 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revisedDismissalExceptionCategory_sufficient (offence1395p2Or3 : Bool) :
    revisedDismissalExceptionCategory offence1395p2Or3 true = true := by
  cases offence1395p2Or3 <;> decide

end CanonLaw.BookII.Canon695
