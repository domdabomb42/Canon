import Std

namespace CanonLaw.BookII.Canon367

/- Canon 367: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Vacancy by itself does not end appointment. -/
def legateCeases (mandateFulfilled : Bool) (recallNotified : Bool) (resignationAccepted : Bool) (seeVacant : Bool) (letterProvidesCessation : Bool) : Bool :=
  (mandateFulfilled || recallNotified || resignationAccepted || (seeVacant && letterProvidesCessation))

/-- Sufficient local test: fixing resignationAccepted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateCeases_sufficient (mandateFulfilled : Bool) (recallNotified : Bool) (seeVacant : Bool) (letterProvidesCessation : Bool) :
    legateCeases mandateFulfilled recallNotified true seeVacant letterProvidesCessation = true := by
  cases mandateFulfilled <;> cases recallNotified <;> cases seeVacant <;> cases letterProvidesCessation <;> decide

/-- [main] Vacancy alone insufficient for cessation, independent termination grounds preserved. -/
def legateVacancyContinuation (apostolicSeeVacant : Bool) (papalLetterOtherwise : Bool) (mandateFulfilled : Bool) (recallNotified : Bool) (resignationAccepted : Bool) : Bool :=
  (apostolicSeeVacant && (!papalLetterOtherwise) && (!mandateFulfilled) && (!recallNotified) && (!resignationAccepted))

/-- Sufficient local test: fixing resignationAccepted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateVacancyContinuation_blocked (apostolicSeeVacant : Bool) (papalLetterOtherwise : Bool) (mandateFulfilled : Bool) (recallNotified : Bool) :
    legateVacancyContinuation apostolicSeeVacant papalLetterOtherwise mandateFulfilled recallNotified true = false := by
  cases apostolicSeeVacant <;> cases papalLetterOtherwise <;> cases mandateFulfilled <;> cases recallNotified <;> decide

end CanonLaw.BookII.Canon367
