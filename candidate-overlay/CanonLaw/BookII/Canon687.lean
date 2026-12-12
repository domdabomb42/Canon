import Std

namespace CanonLaw.BookII.Canon687

/- Canon 687: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Active and passive voice unavailable. -/
def voiceLost (exclaustratedMember : Bool) : Bool :=
  exclaustratedMember

/-- [main] Release only incompatible obligations. -/
def exclaustrationIncompatibleDutyRelease (exclaustrated : Bool) (dutyIncompatibleWithNewLife : Bool) : Bool :=
  (exclaustrated && dutyIncompatibleWithNewLife)

/-- Sufficient local test: fixing dutyIncompatibleWithNewLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exclaustrationIncompatibleDutyRelease_blocked (exclaustrated : Bool) :
    exclaustrationIncompatibleDutyRelease exclaustrated false = false := by
  cases exclaustrated <;> decide

/-- [main] Habit allowed unless indult otherwise. -/
def exclaustratedHabitPermission (exclaustrated : Bool) (indultOtherwise : Bool) : Bool :=
  (exclaustrated && (!indultOtherwise))

/-- Sufficient local test: fixing indultOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exclaustratedHabitPermission_blocked (exclaustrated : Bool) :
    exclaustratedHabitPermission exclaustrated true = false := by
  cases exclaustrated <;> decide

end CanonLaw.BookII.Canon687
