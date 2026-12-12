import Std

namespace CanonLaw.BookVII.Canon1616

/- Canon 1616: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: correct/complete by appended decree. -/
def materialCorrectionDuty (specifiedMaterialErrorOrOmission : Bool) (partiesHeard : Bool) : Bool :=
  (specifiedMaterialErrorOrOmission && partiesHeard)

/-- Sufficient local test: fixing partiesHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem materialCorrectionDuty_blocked (specifiedMaterialErrorOrOmission : Bool) :
    materialCorrectionDuty specifiedMaterialErrorOrOmission false = false := by
  cases specifiedMaterialErrorOrOmission <;> decide

/-- p2: Incidental decree required. -/
def sentenceCorrectionObjectionDecision (partyObjectsToCorrection : Bool) : Bool :=
  partyObjectsToCorrection

/-- Append decree to sentence; party request or ex officio. -/
def correctionDecreeAppendDuty (correctionOrCompletionOrdered : Bool) (partiesHeard : Bool) : Bool :=
  (correctionOrCompletionOrdered && partiesHeard)

/-- Sufficient local test: fixing partiesHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem correctionDecreeAppendDuty_blocked (correctionOrCompletionOrdered : Bool) :
    correctionDecreeAppendDuty correctionOrCompletionOrdered false = false := by
  cases correctionOrCompletionOrdered <;> decide

end CanonLaw.BookVII.Canon1616
