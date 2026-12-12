import Std

namespace CanonLaw.BookII.Canon397

/- Canon 397: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: limited visitation. -/
def pontificalInstituteVisitGate (pontificalReligiousInstitute : Bool) (caseExpressedInLaw : Bool) : Bool :=
  (pontificalReligiousInstitute && caseExpressedInLaw)

/-- Sufficient local test: fixing caseExpressedInLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pontificalInstituteVisitGate_blocked (pontificalReligiousInstitute : Bool) :
    pontificalInstituteVisitGate pontificalReligiousInstitute false = false := by
  cases pontificalReligiousInstitute <;> decide

/-- [p1] Subject to §2 special pontifical-institute rule. -/
def ordinaryVisitationSubject (withinDiocese : Bool) (personOrCatholicInstitutionOrSacredObject : Bool) : Bool :=
  (withinDiocese && personOrCatholicInstitutionOrSacredObject)

/-- Sufficient local test: fixing personOrCatholicInstitutionOrSacredObject = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryVisitationSubject_blocked (withinDiocese : Bool) :
    ordinaryVisitationSubject withinDiocese false = false := by
  cases withinDiocese <;> decide

end CanonLaw.BookII.Canon397
