import Std

namespace CanonLaw.BookII.Canon425

/- Canon 425: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: explicit validity requirements; other election rules separate. -/
def eligibilityGate (priest : Bool) (age : Nat) (alreadySelectedForSee : Bool) : Bool :=
  (priest && (decide (age ≥ 35)) && (!alreadySelectedForSee))

/-- [p2] Selection of priest outstanding in doctrine and prudence; distinguish validity criteria. -/
def administratorQualityDuty (administratorSelection : Bool) : Bool :=
  administratorSelection

/-- [p3] Acts of person elected contrary to §1 invalid by law; other invalidity grounds not automatically inferred. -/
def invalidAdministratorActs (administratorInvalidlyElectedUnder425p1 : Bool) (actsPerformed : Bool) : Bool :=
  (administratorInvalidlyElectedUnder425p1 && actsPerformed)

/-- Sufficient local test: fixing actsPerformed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidAdministratorActs_blocked (administratorInvalidlyElectedUnder425p1 : Bool) :
    invalidAdministratorActs administratorInvalidlyElectedUnder425p1 false = false := by
  cases administratorInvalidlyElectedUnder425p1 <;> decide

end CanonLaw.BookII.Canon425
