import Std

namespace CanonLaw.BookVII.Canon1505

/- Canon 1505: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exclusive rejection grounds. -/
def libellusRejectionGround (incompetent : Bool) (tribunalStandingClearlyAbsent : Bool) (firstThreeContentRequirementsMissing : Bool) (certainlyBaselessNoPossibleProof : Bool) : Bool :=
  (incompetent || tribunalStandingClearlyAbsent || firstThreeContentRequirementsMissing || certainlyBaselessNoPossibleProof)

/-- Sufficient local test: fixing certainlyBaselessNoPossibleProof = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusRejectionGround_sufficient (incompetent : Bool) (tribunalStandingClearlyAbsent : Bool) (firstThreeContentRequirementsMissing : Bool) :
    libellusRejectionGround incompetent tribunalStandingClearlyAbsent firstThreeContentRequirementsMissing true = true := by
  cases incompetent <;> cases tribunalStandingClearlyAbsent <;> cases firstThreeContentRequirementsMissing <;> decide

/-- p1: Prompt acceptance or rejection by decree. -/
def libellusPromptDecisionDuty (competenceEstablished : Bool) (petitionerStandingNotLacking : Bool) : Bool :=
  (competenceEstablished && petitionerStandingNotLacking)

/-- Sufficient local test: fixing petitionerStandingNotLacking = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusPromptDecisionDuty_blocked (competenceEstablished : Bool) :
    libellusPromptDecisionDuty competenceEstablished false = false := by
  cases competenceEstablished <;> decide

/-- p2i1: One enumerated rejection ground. -/
def incompetenceRejectionGround (judgeOrTribunalIncompetent : Bool) : Bool :=
  judgeOrTribunalIncompetent

/-- p2i2: One enumerated rejection ground. -/
def manifestNoStandingRejectionGround (standingCertainlyAbsent : Bool) : Bool :=
  standingCertainlyAbsent

/-- p2i3: Does not automatically include item four. -/
def libellusFirstThreeItemsDefectGround (firstThreeItemsNotObserved : Bool) : Bool :=
  firstThreeItemsNotObserved

/-- p2i4: Both conditions necessary. -/
def baselessIrremediablePetitionGround (certainlyNoBasis : Bool) (noPossibilityBasisEmerges : Bool) : Bool :=
  (certainlyNoBasis && noPossibilityBasisEmerges)

/-- Sufficient local test: fixing noPossibilityBasisEmerges = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baselessIrremediablePetitionGround_blocked (certainlyNoBasis : Bool) :
    baselessIrremediablePetitionGround certainlyNoBasis false = false := by
  cases certainlyNoBasis <;> decide

/-- p3: Resubmission to same judge. -/
def correctedLibellusResubmission (rejected : Bool) (curableDefect : Bool) (correctedLibellus : Bool) : Bool :=
  (rejected && curableDefect && correctedLibellus)

/-- Sufficient local test: fixing correctedLibellus = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem correctedLibellusResubmission_blocked (rejected : Bool) (curableDefect : Bool) :
    correctedLibellusResubmission rejected curableDefect false = false := by
  cases rejected <;> cases curableDefect <;> decide

/-- p4: Ten useful days; forum depends on rejecting authority. -/
def rejectionRecourseTime (rejected : Bool) (reasonedRecourse : Bool) (usefulDays : Nat) : Bool :=
  (rejected && reasonedRecourse && (decide (usefulDays ≤ 10)))

end CanonLaw.BookVII.Canon1505
