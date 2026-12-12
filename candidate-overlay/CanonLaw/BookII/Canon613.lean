import Std

namespace CanonLaw.BookII.Canon613

/- Canon 613: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: autonomy default. -/
def autonomousHouse (canonsOrMonks : Bool) (ownModerator : Bool) (constitutionOtherwise : Bool) : Bool :=
  (canonsOrMonks && ownModerator && (!constitutionOtherwise))

/-- Sufficient local test: fixing constitutionOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousHouse_blocked (canonsOrMonks : Bool) (ownModerator : Bool) :
    autonomousHouse canonsOrMonks ownModerator true = false := by
  cases canonsOrMonks <;> cases ownModerator <;> decide

/-- [p2] Major superior by law. -/
def autonomousHouseModeratorMajorSuperior (autonomousHouseModerator : Bool) : Bool :=
  autonomousHouseModerator

end CanonLaw.BookII.Canon613
