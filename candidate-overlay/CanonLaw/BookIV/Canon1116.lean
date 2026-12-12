import Std

namespace CanonLaw.BookIV.Canon1116

/- Canon 1116: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: extraordinary form; §2 call available priest/deacon. -/
def witnessOnlyException (competentAssistantInaccessibleWithoutGraveInconvenience : Bool) (trueMarriageIntent : Bool) (dangerDeath : Bool) (prudentMonthForecast : Bool) (witnesses : Nat) : Bool :=
  (competentAssistantInaccessibleWithoutGraveInconvenience && trueMarriageIntent && (dangerDeath || prudentMonthForecast) && (decide (witnesses ≥ 2)))

/-- p1i1: Extraordinary form route, other validity conditions external. -/
def deathWitnessOnlyRoute (competentAssistantInaccessibleWithoutGraveInconvenience : Bool) (trueMarriageIntention : Bool) (deathDanger : Bool) (witnesses : Nat) : Bool :=
  (competentAssistantInaccessibleWithoutGraveInconvenience && trueMarriageIntention && deathDanger && (decide (witnesses ≥ 2)))

/-- p1i2: Nonemergency extraordinary form. -/
def monthWitnessOnlyRoute (competentAssistantInaccessibleWithoutGraveInconvenience : Bool) (trueMarriageIntention : Bool) (foreseeMonth : Bool) (witnesses : Nat) : Bool :=
  (competentAssistantInaccessibleWithoutGraveInconvenience && trueMarriageIntention && foreseeMonth && (decide (witnesses ≥ 2)))

/-- p2: Cleric presence duty without defeating witness-only validity. -/
def availableClericCallDuty (extraordinaryForm : Bool) (otherPriestOrDeaconAvailable : Bool) : Bool :=
  (extraordinaryForm && otherPriestOrDeaconAvailable)

/-- Sufficient local test: fixing otherPriestOrDeaconAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem availableClericCallDuty_blocked (extraordinaryForm : Bool) :
    availableClericCallDuty extraordinaryForm false = false := by
  cases extraordinaryForm <;> decide

/-- p3: 2016 special faculty, not automatic grant. -/
def easternNonCatholicMarriageBlessingFaculty (localOrdinary : Bool) (catholicPriest : Bool) (extraordinaryCircumstances : Bool) (easternNonFullCommunion : Bool) (spousesRequestFreely : Bool) (noValidityOrLiceityObstacle : Bool) : Bool :=
  (localOrdinary && catholicPriest && extraordinaryCircumstances && easternNonFullCommunion && spousesRequestFreely && noValidityOrLiceityObstacle)

/-- Sufficient local test: fixing noValidityOrLiceityObstacle = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternNonCatholicMarriageBlessingFaculty_blocked (localOrdinary : Bool) (catholicPriest : Bool) (extraordinaryCircumstances : Bool) (easternNonFullCommunion : Bool) (spousesRequestFreely : Bool) :
    easternNonCatholicMarriageBlessingFaculty localOrdinary catholicPriest extraordinaryCircumstances easternNonFullCommunion spousesRequestFreely false = false := by
  cases localOrdinary <;> cases catholicPriest <;> cases extraordinaryCircumstances <;> cases easternNonFullCommunion <;> cases spousesRequestFreely <;> decide

/-- p3: Notify competent non-Catholic authority where prudent. -/
def easternChurchNotificationDuty (priest : Bool) (blessedEasternNonCatholicMarriage : Bool) (prudentNotificationPossible : Bool) : Bool :=
  (priest && blessedEasternNonCatholicMarriage && prudentNotificationPossible)

/-- Sufficient local test: fixing prudentNotificationPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternChurchNotificationDuty_blocked (priest : Bool) (blessedEasternNonCatholicMarriage : Bool) :
    easternChurchNotificationDuty priest blessedEasternNonCatholicMarriage false = false := by
  cases priest <;> cases blessedEasternNonCatholicMarriage <;> decide

end CanonLaw.BookIV.Canon1116
