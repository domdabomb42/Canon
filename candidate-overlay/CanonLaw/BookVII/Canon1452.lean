import Std

namespace CanonLaw.BookVII.Canon1452

/- Canon 1452: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: proceed ex officio. -/
def exOfficioProceedingDuty (caseLegitimatelyIntroduced : Bool) (penalOrPublicGoodOrSalvation : Bool) : Bool :=
  (caseLegitimatelyIntroduced && penalOrPublicGoodOrSalvation)

/-- Sufficient local test: fixing penalOrPublicGoodOrSalvation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exOfficioProceedingDuty_blocked (caseLegitimatelyIntroduced : Bool) :
    exOfficioProceedingDuty caseLegitimatelyIntroduced false = false := by
  cases caseLegitimatelyIntroduced <;> decide

/-- p2: Power to supply evidence or exceptions subject to late-proof law. -/
def judgeSupplementEvidenceGate (neededAvoidGravelyUnjustJudgment : Bool) (subjectTo1600 : Bool) : Bool :=
  (neededAvoidGravelyUnjustJudgment && subjectTo1600)

/-- Sufficient local test: fixing subjectTo1600 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judgeSupplementEvidenceGate_blocked (neededAvoidGravelyUnjustJudgment : Bool) :
    judgeSupplementEvidenceGate neededAvoidGravelyUnjustJudgment false = false := by
  cases neededAvoidGravelyUnjustJudgment <;> decide

/-- Private-only case may proceed only at party request. -/
def privateProceedingRequestRequired (privatePersonsAlone : Bool) : Bool :=
  privatePersonsAlone

end CanonLaw.BookVII.Canon1452
