import Std

namespace CanonLaw.BookII.Canon253

/- Canon 253: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: qualification gate for specified seminary teachers. -/
def teacherQualificationGate (virtue : Bool) (doctorateOrLicentiate : Bool) (recognizedInstitution : Bool) : Bool :=
  (virtue && doctorateOrLicentiate && recognizedInstitution)

/-- Sufficient local test: fixing recognizedInstitution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem teacherQualificationGate_blocked (virtue : Bool) (doctorateOrLicentiate : Bool) :
    teacherQualificationGate virtue doctorateOrLicentiate false = false := by
  cases virtue <;> cases doctorateOrLicentiate <;> decide

/-- §3: competent authority to remove gravely deficient teacher. -/
def teacherRemovalDuty (gravelyDeficientInFunction : Bool) : Bool :=
  gravelyDeficientInFunction

/-- [p2] Separate instructors appropriate to disciplinary methodology. -/
def specialistTeachersDuty (seminary : Bool) : Bool :=
  seminary

end CanonLaw.BookII.Canon253
