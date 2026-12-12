import Std

namespace CanonLaw.BookVI.Canon1362

/- Canon 1362: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary period only, effective elapsed time excludes suspension; special and reserved regimes separate. -/
def ordinaryActionPrescriptionGate (ordinaryThreeYearClass : Bool) (elapsedEffectiveYears : Nat) : Bool :=
  (ordinaryThreeYearClass && (decide (elapsedEffectiveYears ≥ 3)))

/-- Special prescription norms control; do not assume ordinary period. -/
def reservedPrescriptionSpecialNorm (offenceReservedToDoctrineDicastery : Bool) : Bool :=
  offenceReservedToDoctrineDicastery

/-- Listed offences only; special norms prevail. -/
def sevenYearActionPrescription (listedSevenYearOffence : Bool) (notReserved : Bool) (elapsedEffectiveYears : Nat) : Bool :=
  (listedSevenYearOffence && notReserved && (decide (elapsedEffectiveYears ≥ 7)))

/-- Twenty-year class subject to reserved norms. -/
def twentyYearActionPrescription (offence1398p1 : Bool) (notReserved : Bool) (elapsedEffectiveYears : Nat) : Bool :=
  (offence1398p1 && notReserved && (decide (elapsedEffectiveYears ≥ 20)))

/-- Particular-law period applies in specified class. -/
def particularPrescriptionRoute (notUniversalLawOffence : Bool) (particularLawDifferentPeriod : Bool) : Bool :=
  (notUniversalLawOffence && particularLawDifferentPeriod)

/-- Sufficient local test: fixing particularLawDifferentPeriod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularPrescriptionRoute_blocked (notUniversalLawOffence : Bool) :
    particularPrescriptionRoute notUniversalLawOffence false = false := by
  cases notUniversalLawOffence <;> decide

/-- Clock begins at cessation instead of commission. -/
def cessationClockStart (enduringOrHabitualOffence : Bool) (noContraryLaw : Bool) : Bool :=
  (enduringOrHabitualOffence && noContraryLaw)

/-- Sufficient local test: fixing noContraryLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cessationClockStart_blocked (enduringOrHabitualOffence : Bool) :
    cessationClockStart enduringOrHabitualOffence false = false := by
  cases enduringOrHabitualOffence <;> decide

/-- Ordinary start at commission. -/
def commissionClockStart (enduringOrHabitualOffence : Bool) (noContraryLaw : Bool) : Bool :=
  ((!enduringOrHabitualOffence) && noContraryLaw)

/-- Sufficient local test: fixing noContraryLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commissionClockStart_blocked (enduringOrHabitualOffence : Bool) :
    commissionClockStart enduringOrHabitualOffence false = false := by
  cases enduringOrHabitualOffence <;> decide

/-- Three-year suspension upon qualifying procedure; effective elapsed time separately computed. -/
def prescriptionSuspensionTrigger (summons1723 : Bool) (notice1507p3 : Bool) (accusation1721p1 : Bool) (extraJudicial1720n1 : Bool) : Bool :=
  (summons1723 || (notice1507p3 && accusation1721p1) || extraJudicial1720n1)

/-- Sufficient local test: fixing summons1723 = false, accusation1721p1 = false, extraJudicial1720n1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prescriptionSuspensionTrigger_blocked (notice1507p3 : Bool) :
    prescriptionSuspensionTrigger false notice1507p3 false false = false := by
  cases notice1507p3 <;> decide

/-- Sufficient local test: fixing extraJudicial1720n1 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prescriptionSuspensionTrigger_sufficient (summons1723 : Bool) (notice1507p3 : Bool) (accusation1721p1 : Bool) :
    prescriptionSuspensionTrigger summons1723 notice1507p3 accusation1721p1 true = true := by
  cases summons1723 <;> cases notice1507p3 <;> cases accusation1721p1 <;> decide

/-- Resume and add previously elapsed time, not reset. -/
def prescriptionResumeGate (suspensionTriggered : Bool) (threeYearsElapsed : Bool) (processCeased : Bool) : Bool :=
  (suspensionTriggered && (threeYearsElapsed || processCeased))

/-- Sufficient local test: fixing suspensionTriggered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prescriptionResumeGate_blocked (threeYearsElapsed : Bool) (processCeased : Bool) :
    prescriptionResumeGate false threeYearsElapsed processCeased = false := by
  cases threeYearsElapsed <;> cases processCeased <;> decide

/-- Sufficient local test: fixing suspensionTriggered = true, processCeased = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prescriptionResumeGate_sufficient (threeYearsElapsed : Bool) :
    prescriptionResumeGate true threeYearsElapsed true = true := by
  cases threeYearsElapsed <;> decide

end CanonLaw.BookVI.Canon1362
