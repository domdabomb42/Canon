import Std

namespace CanonLaw.BookII.Canon659

/- Canon 659: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: after profession. -/
def ongoingFormationDuty (religious : Bool) (firstProfessionMade : Bool) : Bool :=
  (religious && firstProfessionMade)

/-- Sufficient local test: fixing firstProfessionMade = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ongoingFormationDuty_blocked (religious : Bool) :
    ongoingFormationDuty religious false = false := by
  cases religious <;> decide

/-- [p2] Proper law defines program and duration after first profession. -/
def instituteFormationProgramDuty (institute : Bool) : Bool :=
  institute

/-- [p3] Universal and institute study law both apply. -/
def holyOrdersFormationLawDuty (religiousMember : Bool) (preparesForOrders : Bool) : Bool :=
  (religiousMember && preparesForOrders)

/-- Sufficient local test: fixing preparesForOrders = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holyOrdersFormationLawDuty_blocked (religiousMember : Bool) :
    holyOrdersFormationLawDuty religiousMember false = false := by
  cases religiousMember <;> decide

end CanonLaw.BookII.Canon659
