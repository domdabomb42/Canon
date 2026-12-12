import Std

namespace CanonLaw.BookVII.Canon1447

/- Canon 1447: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prior participant barred from later judge/assessor role. -/
def priorRoleDecisionInvalidity (priorSpecifiedRole : Bool) (sameCase : Bool) (otherInstance : Bool) (judgeOrAssessor : Bool) : Bool :=
  (priorSpecifiedRole && sameCase && otherInstance && judgeOrAssessor)

/-- Sufficient local test: fixing judgeOrAssessor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorRoleDecisionInvalidity_blocked (priorSpecifiedRole : Bool) (sameCase : Bool) (otherInstance : Bool) :
    priorRoleDecisionInvalidity priorSpecifiedRole sameCase otherInstance false = false := by
  cases priorSpecifiedRole <;> cases sameCase <;> cases otherInstance <;> decide

/-- Enumerated prior roles, same case and later instance. -/
def priorParticipantLaterRoleInvalid (judge : Bool) (promoter : Bool) (defender : Bool) (procurator : Bool) (advocate : Bool) (witness : Bool) (expert : Bool) (sameCase : Bool) (otherInstance : Bool) (decidingJudgeOrAssessor : Bool) : Bool :=
  ((judge || promoter || defender || procurator || advocate || witness || expert) && sameCase && otherInstance && decidingJudgeOrAssessor)

/-- Sufficient local test: fixing decidingJudgeOrAssessor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorParticipantLaterRoleInvalid_blocked (judge : Bool) (promoter : Bool) (defender : Bool) (procurator : Bool) (advocate : Bool) (witness : Bool) (expert : Bool) (sameCase : Bool) (otherInstance : Bool) :
    priorParticipantLaterRoleInvalid judge promoter defender procurator advocate witness expert sameCase otherInstance false = false := by
  cases judge <;> cases promoter <;> cases defender <;> cases procurator <;> cases advocate <;> cases witness <;> cases expert <;> cases sameCase <;> cases otherInstance <;> decide

end CanonLaw.BookVII.Canon1447
