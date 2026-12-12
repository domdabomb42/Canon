import Std

namespace CanonLaw.BookII.Canon669

/- Canon 669: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: c.284 route. -/
def clericalDressDuty (clericalReligious : Bool) (noProperHabit : Bool) : Bool :=
  (clericalReligious && noProperHabit)

/-- Sufficient local test: fixing noProperHabit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericalDressDuty_blocked (clericalReligious : Bool) :
    clericalDressDuty clericalReligious false = false := by
  cases clericalReligious <;> decide

/-- [p1] Proper-law habit. -/
def religiousHabitDuty (religiousMember : Bool) (instituteHabit : Bool) : Bool :=
  (religiousMember && instituteHabit)

/-- Sufficient local test: fixing instituteHabit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHabitDuty_blocked (religiousMember : Bool) :
    religiousHabitDuty religiousMember false = false := by
  cases religiousMember <;> decide

end CanonLaw.BookII.Canon669
