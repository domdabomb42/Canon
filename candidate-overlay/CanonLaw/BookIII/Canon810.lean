import Std

namespace CanonLaw.BookIII.Canon810

/- Canon 810: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: procedure governed by statutes. -/
def teacherRemovalDuty (catholicUniversityTeacher : Bool) (lacksRequiredQualities : Bool) (competentStatutoryAuthority : Bool) : Bool :=
  (catholicUniversityTeacher && lacksRequiredQualities && competentStatutoryAuthority)

/-- Sufficient local test: fixing competentStatutoryAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem teacherRemovalDuty_blocked (catholicUniversityTeacher : Bool) (lacksRequiredQualities : Bool) :
    teacherRemovalDuty catholicUniversityTeacher lacksRequiredQualities false = false := by
  cases catholicUniversityTeacher <;> cases lacksRequiredQualities <;> decide

/-- [p1] Qualifications for appointment; actual appointment separately governed by statutes. -/
def catholicUniversityTeacherQualifications (scientificCompetence : Bool) (pedagogicalCompetence : Bool) (soundDoctrine : Bool) (uprightLife : Bool) : Bool :=
  (scientificCompetence && pedagogicalCompetence && soundDoctrine && uprightLife)

/-- Sufficient local test: fixing uprightLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicUniversityTeacherQualifications_blocked (scientificCompetence : Bool) (pedagogicalCompetence : Bool) (soundDoctrine : Bool) :
    catholicUniversityTeacherQualifications scientificCompetence pedagogicalCompetence soundDoctrine false = false := by
  cases scientificCompetence <;> cases pedagogicalCompetence <;> cases soundDoctrine <;> decide

/-- [p1] Observe statutory removal procedure; not automatic loss of appointment. -/
def teacherRemovalProcedureDuty (statutoryAuthority : Bool) (catholicUniversityTeacher : Bool) (lacksQualities : Bool) : Bool :=
  (statutoryAuthority && catholicUniversityTeacher && lacksQualities)

/-- Sufficient local test: fixing lacksQualities = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem teacherRemovalProcedureDuty_blocked (statutoryAuthority : Bool) (catholicUniversityTeacher : Bool) :
    teacherRemovalProcedureDuty statutoryAuthority catholicUniversityTeacher false = false := by
  cases statutoryAuthority <;> cases catholicUniversityTeacher <;> decide

/-- [p2] Right and duty of vigilance for Catholic doctrine. -/
def universityDoctrineOversight (conferenceOrBishop : Bool) (concernedUniversity : Bool) : Bool :=
  (conferenceOrBishop && concernedUniversity)

/-- Sufficient local test: fixing concernedUniversity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universityDoctrineOversight_blocked (conferenceOrBishop : Bool) :
    universityDoctrineOversight conferenceOrBishop false = false := by
  cases conferenceOrBishop <;> decide

end CanonLaw.BookIII.Canon810
