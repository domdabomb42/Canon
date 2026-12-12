import Std

namespace CanonLaw.BookVII.Canon1608

/- Canon 1608: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1–2: moral certainty from record; favor of law separate. -/
def affirmativeJudgmentCertaintyGate (moralCertainty : Bool) (derivedFromActsAndProofs : Bool) : Bool :=
  (moralCertainty && derivedFromActsAndProofs)

/-- Sufficient local test: fixing derivedFromActsAndProofs = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem affirmativeJudgmentCertaintyGate_blocked (moralCertainty : Bool) :
    affirmativeJudgmentCertaintyGate moralCertainty false = false := by
  cases moralCertainty <;> decide

/-- p2: Required basis for moral certainty is acts and proofs, not extraneous information. -/
def recordBasisDuty (judgePronouncingSentence : Bool) : Bool :=
  judgePronouncingSentence

/-- p3: Appraise conscientiously while respecting statutory probative efficacy. -/
def conscientiousAppraisalDuty (judgeAppraisingProof : Bool) : Bool :=
  judgeAppraisingProof

/-- p4: Declare claimant right unestablished and dismiss respondent; favor-of-law case excepted. -/
def unprovenClaimDismissalDuty (moralCertainty : Bool) (caseHasFavorOfLaw : Bool) : Bool :=
  ((!moralCertainty) && (!caseHasFavorOfLaw))

/-- Sufficient local test: fixing caseHasFavorOfLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unprovenClaimDismissalDuty_blocked (moralCertainty : Bool) :
    unprovenClaimDismissalDuty moralCertainty true = false := by
  cases moralCertainty <;> decide

/-- p4: Rule for uncertainty in favor-of-law cases, not positive proof of underlying facts. -/
def favorOfLawJudgmentDuty (moralCertainty : Bool) (caseHasFavorOfLaw : Bool) : Bool :=
  ((!moralCertainty) && caseHasFavorOfLaw)

/-- Sufficient local test: fixing caseHasFavorOfLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem favorOfLawJudgmentDuty_blocked (moralCertainty : Bool) :
    favorOfLawJudgmentDuty moralCertainty false = false := by
  cases moralCertainty <;> decide

/-- Moral certainty needed; §4 lack-of-proof disposition distinct from affirmative merits finding. -/
def moralCertaintyRequirement (sentenceToBePronounced : Bool) : Bool :=
  sentenceToBePronounced

end CanonLaw.BookVII.Canon1608
