import Std

namespace CanonLaw.BookIII.Canon803

/- Canon 803: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: alternative recognition routes. -/
def catholicSchoolRecognition (competentAuthorityDirected : Bool) (publicEcclesialJuridicPersonDirected : Bool) (writtenRecognition : Bool) : Bool :=
  (competentAuthorityDirected || publicEcclesialJuridicPersonDirected || writtenRecognition)

/-- Sufficient local test: fixing writtenRecognition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicSchoolRecognition_sufficient (competentAuthorityDirected : Bool) (publicEcclesialJuridicPersonDirected : Bool) :
    catholicSchoolRecognition competentAuthorityDirected publicEcclesialJuridicPersonDirected true = true := by
  cases competentAuthorityDirected <;> cases publicEcclesialJuridicPersonDirected <;> decide

/-- §3: title distinct from factual character. -/
def catholicNameGate (competentAuthorityConsent : Bool) : Bool :=
  competentAuthorityConsent

/-- [p2] Local compliance condition distinct from recognition and title consent. -/
def catholicSchoolTeachingStandard (catholicSchool : Bool) (doctrineConforms : Bool) (teachersSoundDoctrine : Bool) (teachersUprightLife : Bool) : Bool :=
  (catholicSchool && doctrineConforms && teachersSoundDoctrine && teachersUprightLife)

/-- Sufficient local test: fixing teachersUprightLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicSchoolTeachingStandard_blocked (catholicSchool : Bool) (doctrineConforms : Bool) (teachersSoundDoctrine : Bool) :
    catholicSchoolTeachingStandard catholicSchool doctrineConforms teachersSoundDoctrine false = false := by
  cases catholicSchool <;> cases doctrineConforms <;> cases teachersSoundDoctrine <;> decide

end CanonLaw.BookIII.Canon803
