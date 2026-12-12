import Std

namespace CanonLaw.BookII.Canon690

/- Canon 690: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: discretionary readmission. -/
def readmissionWithoutNovitiateGate (legitimatelyLeftAfterNovitiateOrProfession : Bool) (competentModerator : Bool) (councilConsent : Bool) : Bool :=
  (legitimatelyLeftAfterNovitiateOrProfession && competentModerator && councilConsent)

/-- Sufficient local test: fixing councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem readmissionWithoutNovitiateGate_blocked (legitimatelyLeftAfterNovitiateOrProfession : Bool) (competentModerator : Bool) :
    readmissionWithoutNovitiateGate legitimatelyLeftAfterNovitiateOrProfession competentModerator false = false := by
  cases legitimatelyLeftAfterNovitiateOrProfession <;> cases competentModerator <;> decide

/-- [p1] Set probation and temporary profession period according to cc.655 and 657. -/
def readmissionProbationDeterminationDuty (supremeModerator : Bool) (lawfulReadmission : Bool) : Bool :=
  (supremeModerator && lawfulReadmission)

/-- Sufficient local test: fixing lawfulReadmission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem readmissionProbationDeterminationDuty_blocked (supremeModerator : Bool) :
    readmissionProbationDeterminationDuty supremeModerator false = false := by
  cases supremeModerator <;> decide

/-- [p2] Same readmission power for autonomous monastery superior with council consent. -/
def autonomousMonasteryReadmissionRoute (autonomousMonasterySuperior : Bool) (councilConsent : Bool) (lawfulPriorDeparture : Bool) : Bool :=
  (autonomousMonasterySuperior && councilConsent && lawfulPriorDeparture)

/-- Sufficient local test: fixing lawfulPriorDeparture = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousMonasteryReadmissionRoute_blocked (autonomousMonasterySuperior : Bool) (councilConsent : Bool) :
    autonomousMonasteryReadmissionRoute autonomousMonasterySuperior councilConsent false = false := by
  cases autonomousMonasterySuperior <;> cases councilConsent <;> decide

end CanonLaw.BookII.Canon690
