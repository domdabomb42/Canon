import Std

namespace CanonLaw.BookII.Canon283

/- Canon 283: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: absence of notable duration as defined by particular law, without ordinary's permission. -/
def absenceProhibited (cleric : Bool) (notableAbsence : Bool) (permissionAtLeastPresumed : Bool) : Bool :=
  (cleric && notableAbsence && (!permissionAtLeastPresumed))

/-- Sufficient local test: fixing permissionAtLeastPresumed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absenceProhibited_blocked (cleric : Bool) (notableAbsence : Bool) :
    absenceProhibited cleric notableAbsence true = false := by
  cases cleric <;> cases notableAbsence <;> decide

/-- [p2] Duration set by law; separate from absence permission. -/
def annualVacationRight (cleric : Bool) : Bool :=
  cleric

end CanonLaw.BookII.Canon283
