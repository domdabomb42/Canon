import Std

namespace CanonLaw.BookIV.Canon1065

/- Canon 1065: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: confirmation before marriage under stated condition. -/
def confirmationBeforeMarriageDuty (catholic : Bool) (unconfirmed : Bool) (noGraveInconvenience : Bool) : Bool :=
  (catholic && unconfirmed && noGraveInconvenience)

/-- Sufficient local test: fixing noGraveInconvenience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confirmationBeforeMarriageDuty_blocked (catholic : Bool) (unconfirmed : Bool) :
    confirmationBeforeMarriageDuty catholic unconfirmed false = false := by
  cases catholic <;> cases unconfirmed <;> decide

/-- p2: Encouragement to approach penance and Eucharist, not a validity condition. -/
def fruitfulMarriageSacramentRecommendation (spousesPreparingForMarriage : Bool) : Bool :=
  spousesPreparingForMarriage

end CanonLaw.BookIV.Canon1065
