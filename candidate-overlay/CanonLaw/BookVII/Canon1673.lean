import Std

namespace CanonLaw.BookVII.Canon1673

/- Canon 1673: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: single judge route, other procedural duties remain. -/
def firstInstanceSingleJudgeGate (collegeUnavailable : Bool) (clericalJudge : Bool) : Bool :=
  (collegeUnavailable && clericalJudge)

/-- Sufficient local test: fixing clericalJudge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstInstanceSingleJudgeGate_blocked (collegeUnavailable : Bool) :
    firstInstanceSingleJudgeGate collegeUnavailable false = false := by
  cases collegeUnavailable <;> decide

/-- §§3,5: collegial tribunal requirement at second instance. -/
def secondInstanceCollegeValidityGate (threeJudges : Bool) (clericalPresident : Bool) : Bool :=
  (threeJudges && clericalPresident)

/-- Sufficient local test: fixing clericalPresident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secondInstanceCollegeValidityGate_blocked (threeJudges : Bool) :
    secondInstanceCollegeValidityGate threeJudges false = false := by
  cases threeJudges <;> decide

/-- §3 as amended 2015: other judges may be lay; general competence separate. -/
def marriageCollegeCompositionGate (threeJudges : Bool) (clericalPresident : Bool) : Bool :=
  (threeJudges && clericalPresident)

/-- Sufficient local test: fixing clericalPresident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageCollegeCompositionGate_blocked (threeJudges : Bool) :
    marriageCollegeCompositionGate threeJudges false = false := by
  cases threeJudges <;> decide

/-- §4: use two suitably qualified approved assessors where possible. -/
def marriageSingleJudgeAssessorDuty (singleJudgeRoute : Bool) (assessorsPossible : Bool) : Bool :=
  (singleJudgeRoute && assessorsPossible)

/-- Sufficient local test: fixing assessorsPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageSingleJudgeAssessorDuty_blocked (singleJudgeRoute : Bool) :
    marriageSingleJudgeAssessorDuty singleJudgeRoute false = false := by
  cases singleJudgeRoute <;> decide

/-- p1: Bishop may exercise personally or through others. -/
def diocesanBishopMarriageJudge (diocesanBishop : Bool) (firstInstance : Bool) (expressException : Bool) : Bool :=
  (diocesanBishop && firstInstance && (!expressException))

/-- Sufficient local test: fixing expressException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanBishopMarriageJudge_blocked (diocesanBishop : Bool) (firstInstance : Bool) :
    diocesanBishopMarriageJudge diocesanBishop firstInstance true = false := by
  cases diocesanBishop <;> cases firstInstance <;> decide

/-- p2: Alternative nearby tribunal arrangement. -/
def diocesanMarriageTribunalProvision (diocesanBishop : Bool) (ownTribunal : Bool) (nearbyTribunalChosen : Bool) : Bool :=
  (diocesanBishop && (ownTribunal || nearbyTribunalChosen))

/-- Sufficient local test: fixing diocesanBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanMarriageTribunalProvision_blocked (ownTribunal : Bool) (nearbyTribunalChosen : Bool) :
    diocesanMarriageTribunalProvision false ownTribunal nearbyTribunalChosen = false := by
  cases ownTribunal <;> cases nearbyTribunalChosen <;> decide

/-- Sufficient local test: fixing diocesanBishop = true, nearbyTribunalChosen = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanMarriageTribunalProvision_sufficient (ownTribunal : Bool) :
    diocesanMarriageTribunalProvision true ownTribunal true = true := by
  cases ownTribunal <;> decide

/-- p6: Default route subject to canons 1438–1439 and 1444. -/
def ordinaryMarriageAppealMetropolitan (firstInstance : Bool) (metropolitanForum : Bool) (specialAppealNormApplies : Bool) : Bool :=
  (firstInstance && metropolitanForum && (!specialAppealNormApplies))

/-- Sufficient local test: fixing specialAppealNormApplies = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMarriageAppealMetropolitan_blocked (firstInstance : Bool) (metropolitanForum : Bool) :
    ordinaryMarriageAppealMetropolitan firstInstance metropolitanForum true = false := by
  cases firstInstance <;> cases metropolitanForum <;> decide

end CanonLaw.BookVII.Canon1673
