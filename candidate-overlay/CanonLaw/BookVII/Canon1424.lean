import Std

namespace CanonLaw.BookVII.Canon1424

/- Canon 1424: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May employ two assessors. -/
def assessorAppointmentGate (singleJudge : Bool) (assessorsOfUprightLife : Bool) : Bool :=
  (singleJudge && assessorsOfUprightLife)

/-- Sufficient local test: fixing assessorsOfUprightLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assessorAppointmentGate_blocked (singleJudge : Bool) :
    assessorAppointmentGate singleJudge false = false := by
  cases singleJudge <;> decide

/-- Clerics or laypersons can serve as assessors, not additional judges. -/
def twoAssessorPermission (singleJudge : Bool) (twoAssessors : Bool) (uprightLife : Bool) : Bool :=
  (singleJudge && twoAssessors && uprightLife)

/-- Sufficient local test: fixing uprightLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem twoAssessorPermission_blocked (singleJudge : Bool) (twoAssessors : Bool) :
    twoAssessorPermission singleJudge twoAssessors false = false := by
  cases singleJudge <;> cases twoAssessors <;> decide

end CanonLaw.BookVII.Canon1424
