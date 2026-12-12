import Std

namespace CanonLaw.BookIV.Canon905

/- Canon 905: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: twice-daily exception; separate triple celebration on Sundays/holy days for pastoral necessity. -/
def twiceDailyException (priestShortage : Bool) (justCause : Bool) (ordinaryPermission : Bool) : Bool :=
  (priestShortage && justCause && ordinaryPermission)

/-- Sufficient local test: fixing ordinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem twiceDailyException_blocked (priestShortage : Bool) (justCause : Bool) :
    twiceDailyException priestShortage justCause false = false := by
  cases priestShortage <;> cases justCause <;> decide

/-- §2: local triple celebration exception. -/
def threeMassException (priestShortage : Bool) (pastoralNecessity : Bool) (sundayOrHolyDay : Bool) (ordinaryPermission : Bool) : Bool :=
  (priestShortage && pastoralNecessity && sundayOrHolyDay && ordinaryPermission)

/-- Sufficient local test: fixing ordinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem threeMassException_blocked (priestShortage : Bool) (pastoralNecessity : Bool) (sundayOrHolyDay : Bool) :
    threeMassException priestShortage pastoralNecessity sundayOrHolyDay false = false := by
  cases priestShortage <;> cases pastoralNecessity <;> cases sundayOrHolyDay <;> decide

/-- p1: Ordinary repetition restriction. -/
def dailyRepetitionBar (alreadyCelebratedToday : Bool) (lawPermitsRepetition : Bool) : Bool :=
  (alreadyCelebratedToday && (!lawPermitsRepetition))

/-- Sufficient local test: fixing lawPermitsRepetition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dailyRepetitionBar_blocked (alreadyCelebratedToday : Bool) :
    dailyRepetitionBar alreadyCelebratedToday true = false := by
  cases alreadyCelebratedToday <;> decide

end CanonLaw.BookIV.Canon905
