import Std

namespace CanonLaw.BookIV.Canon971

/- Canon 971: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- As far as possible hear own ordinary before habitual grant. -/
def consultationDuty (priestOtherOrdinary : Bool) (possibleConsultation : Bool) : Bool :=
  (priestOtherOrdinary && possibleConsultation)

/-- Sufficient local test: fixing possibleConsultation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultationDuty_blocked (priestOtherOrdinary : Bool) :
    consultationDuty priestOtherOrdinary false = false := by
  cases priestOtherOrdinary <;> decide

/-- Hear priest's own ordinary even if locally domiciled. -/
def habitualGrantConsultationDuty (localOrdinaryGrantingHabitualFaculty : Bool) (consultationPossible : Bool) : Bool :=
  (localOrdinaryGrantingHabitualFaculty && consultationPossible)

/-- Sufficient local test: fixing consultationPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem habitualGrantConsultationDuty_blocked (localOrdinaryGrantingHabitualFaculty : Bool) :
    habitualGrantConsultationDuty localOrdinaryGrantingHabitualFaculty false = false := by
  cases localOrdinaryGrantingHabitualFaculty <;> decide

end CanonLaw.BookIV.Canon971
