import Std

namespace CanonLaw.BookVII.Canon1730

/- Canon 1730: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: adjudicate damages even if penal appeal or qualifying acquittal. -/
def damagesJudgmentDuty (penalSentenceRendered : Bool) (damagesIssueDeferred : Bool) : Bool :=
  (penalSentenceRendered && damagesIssueDeferred)

/-- Sufficient local test: fixing damagesIssueDeferred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem damagesJudgmentDuty_blocked (penalSentenceRendered : Bool) :
    damagesJudgmentDuty penalSentenceRendered false = false := by
  cases penalSentenceRendered <;> decide

/-- p1: Judge may defer damages judgment until definitive penal sentence. -/
def damagesJudgmentDeferralPermission (avoidExcessivePenalDelay : Bool) (damagesIssuePending : Bool) : Bool :=
  (avoidExcessivePenalDelay && damagesIssuePending)

/-- Sufficient local test: fixing damagesIssuePending = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem damagesJudgmentDeferralPermission_blocked (avoidExcessivePenalDelay : Bool) :
    damagesJudgmentDeferralPermission avoidExcessivePenalDelay false = false := by
  cases avoidExcessivePenalDelay <;> decide

/-- Proceed despite challenge or acquittal not eliminating damages duty. -/
def deferredDamagesAdjudicationDuty (deferredDamages : Bool) (penalSentenceRendered : Bool) (acquittal : Bool) (removesReparationDuty : Bool) : Bool :=
  (deferredDamages && penalSentenceRendered && (!(acquittal && removesReparationDuty)))

/-- Sufficient local test: fixing penalSentenceRendered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deferredDamagesAdjudicationDuty_blocked (deferredDamages : Bool) (acquittal : Bool) (removesReparationDuty : Bool) :
    deferredDamagesAdjudicationDuty deferredDamages false acquittal removesReparationDuty = false := by
  cases deferredDamages <;> cases acquittal <;> cases removesReparationDuty <;> decide

/-- Sufficient local test: fixing deferredDamages = true, penalSentenceRendered = true, removesReparationDuty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deferredDamagesAdjudicationDuty_sufficient (acquittal : Bool) :
    deferredDamagesAdjudicationDuty true true acquittal false = true := by
  cases acquittal <;> decide

end CanonLaw.BookVII.Canon1730
