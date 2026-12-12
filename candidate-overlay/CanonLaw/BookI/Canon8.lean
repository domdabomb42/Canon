import Std

namespace CanonLaw.BookI.Canon8

/- Canon 8: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: recognized mode of promulgation; prescribed alternative supplied. -/
def universalPromulgation (publishedAAS : Bool) (prescribedAlternative : Bool) (alternativeFollowed : Bool) : Bool :=
  (((!prescribedAlternative) && publishedAAS) || (prescribedAlternative && alternativeFollowed))

/-- Sufficient local test: fixing prescribedAlternative = true, alternativeFollowed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalPromulgation_blocked (publishedAAS : Bool) :
    universalPromulgation publishedAAS true false = false := by
  cases publishedAAS <;> decide

/-- Sufficient local test: fixing prescribedAlternative = true, alternativeFollowed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalPromulgation_sufficient (publishedAAS : Bool) :
    universalPromulgation publishedAAS true true = true := by
  cases publishedAAS <;> decide

/-- §1: default completed canonical months; alternative period elapsed is adjudicated without assuming it is in whole months. -/
def universalForce (promulgated : Bool) (immediate : Bool) (expressPeriod : Bool) (elapsed : Nat) (specialPeriodElapsed : Bool) : Bool :=
  (promulgated && (immediate || (expressPeriod && specialPeriodElapsed) || ((!expressPeriod) && (decide (elapsed ≥ 3)))))

/-- §2: lawfully promulgated particular law; default completed canonical months, special term adjudicated. -/
def particularForce (promulgated : Bool) (specialTerm : Bool) (elapsed : Nat) (specialTermElapsed : Bool) : Bool :=
  (promulgated && ((specialTerm && specialTermElapsed) || ((!specialTerm) && (decide (elapsed ≥ 1)))))

/-- §2: promulgation in the legislator-determined manner, not a generic publication fact. -/
def particularPromulgation (modeDeterminedByLegislator : Bool) (modeFollowed : Bool) : Bool :=
  (modeDeterminedByLegislator && modeFollowed)

/-- Sufficient local test: fixing modeFollowed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularPromulgation_blocked (modeDeterminedByLegislator : Bool) :
    particularPromulgation modeDeterminedByLegislator false = false := by
  cases modeDeterminedByLegislator <;> decide

end CanonLaw.BookI.Canon8
