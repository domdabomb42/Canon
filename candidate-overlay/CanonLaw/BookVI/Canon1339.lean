import Std

namespace CanonLaw.BookVI.Canon1339

/- Canon 1339: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary may warn. -/
def warningGate (proximateOccasion : Bool) (seriousSuspicionAfterInvestigation : Bool) : Bool :=
  (proximateOccasion || seriousSuspicionAfterInvestigation)

/-- Sufficient local test: fixing seriousSuspicionAfterInvestigation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem warningGate_sufficient (proximateOccasion : Bool) :
    warningGate proximateOccasion true = true := by
  cases proximateOccasion <;> decide

/-- Correction adapted to person and circumstances. -/
def correctionRoute (ordinary : Bool) (scandalOrSeriousPublicDisorder : Bool) : Bool :=
  (ordinary && scandalOrSeriousPublicDisorder)

/-- Sufficient local test: fixing scandalOrSeriousPublicDisorder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem correctionRoute_blocked (ordinary : Bool) :
    correctionRoute ordinary false = false := by
  cases ordinary <;> decide

/-- Document in secret curial archive. -/
def warningCorrectionRecordDuty (warningOrCorrectionOccurred : Bool) : Bool :=
  warningOrCorrectionOccurred

/-- Precisely prescribe conduct or omission. -/
def penalPreceptDuty (ordinary : Bool) (previousMeasuresIneffective : Bool) (noEffectReasonablyExpected : Bool) : Bool :=
  (ordinary && (previousMeasuresIneffective || noEffectReasonablyExpected))

/-- Sufficient local test: fixing ordinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalPreceptDuty_blocked (previousMeasuresIneffective : Bool) (noEffectReasonablyExpected : Bool) :
    penalPreceptDuty false previousMeasuresIneffective noEffectReasonablyExpected = false := by
  cases previousMeasuresIneffective <;> cases noEffectReasonablyExpected <;> decide

/-- Sufficient local test: fixing ordinary = true, noEffectReasonablyExpected = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalPreceptDuty_sufficient (previousMeasuresIneffective : Bool) :
    penalPreceptDuty true previousMeasuresIneffective true = true := by
  cases previousMeasuresIneffective <;> decide

/-- Singular decree specifies vigilance, even in addition to penalties. -/
def vigilanceDecreeDuty (ordinary : Bool) (gravityRequiresVigilance : Bool) : Bool :=
  (ordinary && gravityRequiresVigilance)

/-- Sufficient local test: fixing gravityRequiresVigilance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vigilanceDecreeDuty_blocked (ordinary : Bool) :
    vigilanceDecreeDuty ordinary false = false := by
  cases ordinary <;> decide

end CanonLaw.BookVI.Canon1339
