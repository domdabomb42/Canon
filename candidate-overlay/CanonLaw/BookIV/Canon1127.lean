import Std

namespace CanonLaw.BookIV.Canon1127

/- Canon 1127: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 as amended in 2016: priest required for exceptional form; other law remains applicable. -/
def easternMixedValidityFormGate (easternNonCatholicParty : Bool) (priestPresent : Bool) : Bool :=
  (easternNonCatholicParty && priestPresent)

/-- Sufficient local test: fixing priestPresent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternMixedValidityFormGate_blocked (easternNonCatholicParty : Bool) :
    easternMixedValidityFormGate easternNonCatholicParty false = false := by
  cases easternNonCatholicParty <;> decide

/-- p1: 2016 amended requirement: priest, not merely sacred minister. -/
def easternMixedMarriagePriestRequirement (catholicAndEasternNonCatholic : Bool) (priestIntervenes : Bool) (otherLegalRequirements : Bool) : Bool :=
  (catholicAndEasternNonCatholic && priestIntervenes && otherLegalRequirements)

/-- Sufficient local test: fixing otherLegalRequirements = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternMixedMarriagePriestRequirement_blocked (catholicAndEasternNonCatholic : Bool) (priestIntervenes : Bool) :
    easternMixedMarriagePriestRequirement catholicAndEasternNonCatholic priestIntervenes false = false := by
  cases catholicAndEasternNonCatholic <;> cases priestIntervenes <;> decide

/-- p2: Competence route; public celebration required for validity. -/
def mixedMarriageFormDispensationGate (localOrdinaryCatholicParty : Bool) (graveDifficulties : Bool) (individualCase : Bool) (consultedCelebrationOrdinary : Bool) : Bool :=
  (localOrdinaryCatholicParty && graveDifficulties && individualCase && consultedCelebrationOrdinary)

/-- Sufficient local test: fixing consultedCelebrationOrdinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mixedMarriageFormDispensationGate_blocked (localOrdinaryCatholicParty : Bool) (graveDifficulties : Bool) (individualCase : Bool) :
    mixedMarriageFormDispensationGate localOrdinaryCatholicParty graveDifficulties individualCase false = false := by
  cases localOrdinaryCatholicParty <;> cases graveDifficulties <;> cases individualCase <;> decide

/-- p2: Local public-form condition. -/
def dispensedMarriagePublicFormValidityGate (formDispensation : Bool) (publicCelebrationForm : Bool) : Bool :=
  (formDispensation && publicCelebrationForm)

/-- Sufficient local test: fixing publicCelebrationForm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispensedMarriagePublicFormValidityGate_blocked (formDispensation : Bool) :
    dispensedMarriagePublicFormValidityGate formDispensation false = false := by
  cases formDispensation <;> decide

/-- p3: No second religious exchange of consent for same marriage. -/
def doubleReligiousMarriageCelebrationBar (secondReligiousConsentCelebration : Bool) : Bool :=
  secondReligiousConsentCelebration

end CanonLaw.BookIV.Canon1127
