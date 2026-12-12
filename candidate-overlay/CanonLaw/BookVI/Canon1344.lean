import Std

namespace CanonLaw.BookVI.Canon1344

/- Canon 1344: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: judge may defer. -/
def deferPenaltyGate (greaterEvilsFromHastyPunishment : Bool) (noUrgentScandalRepair : Bool) : Bool :=
  (greaterEvilsFromHastyPunishment && noUrgentScandalRepair)

/-- Sufficient local test: fixing noUrgentScandalRepair = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deferPenaltyGate_blocked (greaterEvilsFromHastyPunishment : Bool) :
    deferPenaltyGate greaterEvilsFromHastyPunishment false = false := by
  cases greaterEvilsFromHastyPunishment <;> decide

/-- Discretion to abstain or substitute even where penalty obligatory. -/
def abstentionOrSubstitutionGate (repentance : Bool) (scandalAndHarmRepaired : Bool) (sufficientlyCivillyPunishedOrExpected : Bool) : Bool :=
  ((repentance && scandalAndHarmRepaired) || sufficientlyCivillyPunishedOrExpected)

/-- Sufficient local test: fixing scandalAndHarmRepaired = false, sufficientlyCivillyPunishedOrExpected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abstentionOrSubstitutionGate_blocked (repentance : Bool) :
    abstentionOrSubstitutionGate repentance false false = false := by
  cases repentance <;> decide

/-- Sufficient local test: fixing sufficientlyCivillyPunishedOrExpected = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abstentionOrSubstitutionGate_sufficient (repentance : Bool) (scandalAndHarmRepaired : Bool) :
    abstentionOrSubstitutionGate repentance scandalAndHarmRepaired true = true := by
  cases repentance <;> cases scandalAndHarmRepaired <;> decide

/-- Suspension of obligation, not acquittal. -/
def expiatorySuspensionGate (expiatoryPenalty : Bool) (firstOffence : Bool) (previouslyBlameless : Bool) (noUrgentScandalRepair : Bool) : Bool :=
  (expiatoryPenalty && firstOffence && previouslyBlameless && noUrgentScandalRepair)

/-- Sufficient local test: fixing noUrgentScandalRepair = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expiatorySuspensionGate_blocked (expiatoryPenalty : Bool) (firstOffence : Bool) (previouslyBlameless : Bool) :
    expiatorySuspensionGate expiatoryPenalty firstOffence previouslyBlameless false = false := by
  cases expiatoryPenalty <;> cases firstOffence <;> cases previouslyBlameless <;> decide

/-- Both penalties due if new offence within fixed period, subject to prescription exception. -/
def bothPenaltiesDuty (suspensionGranted : Bool) (newOffenceWithinJudicialPeriod : Bool) (formerActionPrescribed : Bool) : Bool :=
  (suspensionGranted && newOffenceWithinJudicialPeriod && (!formerActionPrescribed))

/-- Sufficient local test: fixing formerActionPrescribed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bothPenaltiesDuty_blocked (suspensionGranted : Bool) (newOffenceWithinJudicialPeriod : Bool) :
    bothPenaltiesDuty suspensionGranted newOffenceWithinJudicialPeriod true = false := by
  cases suspensionGranted <;> cases newOffenceWithinJudicialPeriod <;> decide

end CanonLaw.BookVI.Canon1344
