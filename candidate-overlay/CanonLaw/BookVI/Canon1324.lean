import Std

namespace CanonLaw.BookVI.Canon1324

/- Canon 1324: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 4: minor at least sixteen mitigation; majority per canon 97. -/
def minorMitigation (completedYears : Nat) : Bool :=
  ((decide (completedYears ≥ 16)) && (decide (completedYears < 18)))

/-- §3: no automatic penalty in mitigation cases. -/
def automaticPenaltyExcluded (circumstanceUnderParagraph1 : Bool) : Bool :=
  circumstanceUnderParagraph1

/-- §1 n.1: distinct mandatory mitigation ground. -/
def imperfectReasonMitigation (imperfectReason : Bool) : Bool :=
  imperfectReason

/-- §1 n.2: exception under 1326 §1 n.4. -/
def culpableDisturbanceMitigation (lackedReason : Bool) (culpableIntoxicationOrDisturbance : Bool) (deliberatelyInducedForOffenceOrExcuse : Bool) : Bool :=
  (lackedReason && culpableIntoxicationOrDisturbance && (!deliberatelyInducedForOffenceOrExcuse))

/-- Sufficient local test: fixing deliberatelyInducedForOffenceOrExcuse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem culpableDisturbanceMitigation_blocked (lackedReason : Bool) (culpableIntoxicationOrDisturbance : Bool) :
    culpableDisturbanceMitigation lackedReason culpableIntoxicationOrDisturbance true = false := by
  cases lackedReason <;> cases culpableIntoxicationOrDisturbance <;> decide

/-- §1 n.3: excludes deliberately fostered passion. -/
def passionMitigation (gravePassion : Bool) (deliberationAndConsentNotWhollyBlocked : Bool) (deliberatelyStimulatedOrNourished : Bool) : Bool :=
  (gravePassion && deliberationAndConsentNotWhollyBlocked && (!deliberatelyStimulatedOrNourished))

/-- Sufficient local test: fixing deliberatelyStimulatedOrNourished = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem passionMitigation_blocked (gravePassion : Bool) (deliberationAndConsentNotWhollyBlocked : Bool) :
    passionMitigation gravePassion deliberationAndConsentNotWhollyBlocked true = false := by
  cases gravePassion <;> cases deliberationAndConsentNotWhollyBlocked <;> decide

/-- §1 n.5: complementary to c.1323 n.4. -/
def fearNecessityMitigation (graveFearOrNecessityOrGraveInconvenience : Bool) (intrinsicallyEvil : Bool) (harmfulToSouls : Bool) : Bool :=
  (graveFearOrNecessityOrGraveInconvenience && (intrinsicallyEvil || harmfulToSouls))

/-- Sufficient local test: fixing graveFearOrNecessityOrGraveInconvenience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fearNecessityMitigation_blocked (intrinsicallyEvil : Bool) (harmfulToSouls : Bool) :
    fearNecessityMitigation false intrinsicallyEvil harmfulToSouls = false := by
  cases intrinsicallyEvil <;> cases harmfulToSouls <;> decide

/-- Sufficient local test: fixing graveFearOrNecessityOrGraveInconvenience = true, harmfulToSouls = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fearNecessityMitigation_sufficient (intrinsicallyEvil : Bool) :
    fearNecessityMitigation true intrinsicallyEvil true = true := by
  cases intrinsicallyEvil <;> decide

/-- §1 n.6: excessive response in otherwise qualifying defense. -/
def excessiveDefenseMitigation (lawfulDefense : Bool) (unjustAggressor : Bool) (dueModeration : Bool) : Bool :=
  (lawfulDefense && unjustAggressor && (!dueModeration))

/-- Sufficient local test: fixing dueModeration = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem excessiveDefenseMitigation_blocked (lawfulDefense : Bool) (unjustAggressor : Bool) :
    excessiveDefenseMitigation lawfulDefense unjustAggressor true = false := by
  cases lawfulDefense <;> cases unjustAggressor <;> decide

/-- §1 n.7: separate provocation ground. -/
def provocationMitigation (graveAndUnjustProvocation : Bool) : Bool :=
  graveAndUnjustProvocation

/-- §1 n.8: culpable error subject to 1325. -/
def culpablePutativeMitigation (erroneouslyBelievedCircumstance4Or5 : Bool) (culpable : Bool) (disqualifiedIgnorance : Bool) : Bool :=
  (erroneouslyBelievedCircumstance4Or5 && culpable && (!disqualifiedIgnorance))

/-- Sufficient local test: fixing disqualifiedIgnorance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem culpablePutativeMitigation_blocked (erroneouslyBelievedCircumstance4Or5 : Bool) (culpable : Bool) :
    culpablePutativeMitigation erroneouslyBelievedCircumstance4Or5 culpable true = false := by
  cases erroneouslyBelievedCircumstance4Or5 <;> cases culpable <;> decide

/-- §1 n.9: distinguishes ignorance of penalty from ignorance of violation. -/
def penaltyIgnoranceMitigation (unawareOfAttachedPenalty : Bool) (faultless : Bool) (disqualifiedIgnorance : Bool) : Bool :=
  (unawareOfAttachedPenalty && faultless && (!disqualifiedIgnorance))

/-- Sufficient local test: fixing disqualifiedIgnorance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penaltyIgnoranceMitigation_blocked (unawareOfAttachedPenalty : Bool) (faultless : Bool) :
    penaltyIgnoranceMitigation unawareOfAttachedPenalty faultless true = false := by
  cases unawareOfAttachedPenalty <;> cases faultless <;> decide

/-- §1 n.10: reduced but still grave imputability. -/
def reducedImputabilityMitigation (notFullImputability : Bool) (graveImputabilityRemains : Bool) : Bool :=
  (notFullImputability && graveImputabilityRemains)

/-- Sufficient local test: fixing graveImputabilityRemains = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reducedImputabilityMitigation_blocked (notFullImputability : Bool) :
    reducedImputabilityMitigation notFullImputability false = false := by
  cases notFullImputability <;> decide

/-- §2: discretionary mitigation distinct from mandatory §1. -/
def otherMitigationDiscretion (otherGravityReducingCircumstance : Bool) : Bool :=
  otherGravityReducingCircumstance

/-- §3: discretionary lesser response despite automatic penalty exclusion. -/
def lesserPenaltyOrPenanceRoute (circumstanceUnderParagraph1 : Bool) (repentanceOrScandalRepair : Bool) : Bool :=
  (circumstanceUnderParagraph1 && repentanceOrScandalRepair)

/-- Sufficient local test: fixing repentanceOrScandalRepair = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lesserPenaltyOrPenanceRoute_blocked (circumstanceUnderParagraph1 : Bool) :
    lesserPenaltyOrPenanceRoute circumstanceUnderParagraph1 false = false := by
  cases circumstanceUnderParagraph1 <;> decide

end CanonLaw.BookVI.Canon1324
