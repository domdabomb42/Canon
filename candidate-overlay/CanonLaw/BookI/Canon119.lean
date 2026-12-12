import Std

namespace CanonLaw.BookI.Canon119

/- Canon 119: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default voting rule for ordinary decision or initial election rounds; special rounds not modeled here. -/
def ordinaryMajorityGate (quorum : Bool) (absoluteMajorityPresent : Bool) (contraryLawOrStatute : Bool) : Bool :=
  (quorum && absoluteMajorityPresent && (!contraryLawOrStatute))

/-- Sufficient local test: fixing contraryLawOrStatute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMajorityGate_blocked (quorum : Bool) (absoluteMajorityPresent : Bool) :
    ordinaryMajorityGate quorum absoluteMajorityPresent true = false := by
  cases quorum <;> cases absoluteMajorityPresent <;> decide

/-- n.3: unanimous approval for individually affecting matters, within default scope. -/
def allIndividualsApproval (affectsAllIndividually : Bool) (allApprove : Bool) (contraryLawOrStatute : Bool) : Bool :=
  (affectsAllIndividually && allApprove && (!contraryLawOrStatute))

/-- Sufficient local test: fixing contraryLawOrStatute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem allIndividualsApproval_blocked (affectsAllIndividually : Bool) (allApprove : Bool) :
    allIndividualsApproval affectsAllIndividually allApprove true = false := by
  cases affectsAllIndividually <;> cases allApprove <;> decide

/-- n.1: restricted third vote after two failed ballots. -/
def electionRunoffRequired (defaultRule : Bool) (twoIndecisiveBallots : Bool) : Bool :=
  (defaultRule && twoIndecisiveBallots)

/-- Sufficient local test: fixing twoIndecisiveBallots = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electionRunoffRequired_blocked (defaultRule : Bool) :
    electionRunoffRequired defaultRule false = false := by
  cases defaultRule <;> decide

/-- n.1: two highest vote-getters, age tie-break for tied eligible positions; exact tied cohort adjudicated. -/
def runoffCandidateGate (defaultRule : Bool) (twoIndecisiveBallots : Bool) (amongTopTwo : Bool) (topTieAtCutoff : Bool) (amongOldestAtTie : Bool) : Bool :=
  (defaultRule && twoIndecisiveBallots && (((!topTieAtCutoff) && amongTopTwo) || (topTieAtCutoff && amongOldestAtTie)))

/-- Sufficient local test: fixing twoIndecisiveBallots = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem runoffCandidateGate_blocked (defaultRule : Bool) (amongTopTwo : Bool) (topTieAtCutoff : Bool) (amongOldestAtTie : Bool) :
    runoffCandidateGate defaultRule false amongTopTwo topTieAtCutoff amongOldestAtTie = false := by
  cases defaultRule <;> cases amongTopTwo <;> cases topTieAtCutoff <;> cases amongOldestAtTie <;> decide

/-- n.1: senior in age elected on remaining tie. -/
def thirdBallotAgeTie (defaultRule : Bool) (thirdBallot : Bool) (tied : Bool) (olderOfTied : Bool) : Bool :=
  (defaultRule && thirdBallot && tied && olderOfTied)

/-- Sufficient local test: fixing olderOfTied = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem thirdBallotAgeTie_blocked (defaultRule : Bool) (thirdBallot : Bool) (tied : Bool) :
    thirdBallotAgeTie defaultRule thirdBallot tied false = false := by
  cases defaultRule <;> cases thirdBallot <;> cases tied <;> decide

/-- n.2: chair may break tie after two equal votes, not mandatory. -/
def chairTieBreakPermission (defaultRule : Bool) (otherBusiness : Bool) (twoEqualBallots : Bool) (chair : Bool) : Bool :=
  (defaultRule && otherBusiness && twoEqualBallots && chair)

/-- Sufficient local test: fixing chair = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chairTieBreakPermission_blocked (defaultRule : Bool) (otherBusiness : Bool) (twoEqualBallots : Bool) :
    chairTieBreakPermission defaultRule otherBusiness twoEqualBallots false = false := by
  cases defaultRule <;> cases otherBusiness <;> cases twoEqualBallots <;> decide

end CanonLaw.BookI.Canon119
