import Std

namespace CanonLaw.BookIII.Canon805

/- Canon 805: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Right of removal/demand. -/
def religionTeacherRemovalGate (localOrdinary : Bool) (ownDiocese : Bool) (religionOrMoralsCause : Bool) : Bool :=
  (localOrdinary && ownDiocese && religionOrMoralsCause)

/-- Sufficient local test: fixing religionOrMoralsCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religionTeacherRemovalGate_blocked (localOrdinary : Bool) (ownDiocese : Bool) :
    religionTeacherRemovalGate localOrdinary ownDiocese false = false := by
  cases localOrdinary <;> cases ownDiocese <;> decide

/-- [main] Right to appoint or approve religion teachers distinct from removal cause. -/
def religionTeacherAppointmentCompetence (localOrdinary : Bool) (ownDiocese : Bool) : Bool :=
  (localOrdinary && ownDiocese)

/-- Sufficient local test: fixing ownDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religionTeacherAppointmentCompetence_blocked (localOrdinary : Bool) :
    religionTeacherAppointmentCompetence localOrdinary false = false := by
  cases localOrdinary <;> decide

end CanonLaw.BookIII.Canon805
