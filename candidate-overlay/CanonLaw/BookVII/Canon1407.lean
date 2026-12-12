import Std

namespace CanonLaw.BookVII.Canon1407

/- Canon 1407: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: relative incompetence classification. -/
def relativeIncompetence (noForumTitleUnder1408To1414 : Bool) : Bool :=
  noForumTitleUnder1408To1414

/-- §1: ordinary rule subject to reservations/special law. -/
def firstInstanceForumBar (firstInstance : Bool) (ecclesiasticalJudge : Bool) (hasForumTitle : Bool) : Bool :=
  (firstInstance && (!(ecclesiasticalJudge && hasForumTitle)))

/-- Sufficient local test: fixing firstInstance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstInstanceForumBar_blocked (ecclesiasticalJudge : Bool) (hasForumTitle : Bool) :
    firstInstanceForumBar false ecclesiasticalJudge hasForumTitle = false := by
  cases ecclesiasticalJudge <;> cases hasForumTitle <;> decide

/-- Sufficient local test: fixing firstInstance = true, hasForumTitle = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstInstanceForumBar_sufficient (ecclesiasticalJudge : Bool) :
    firstInstanceForumBar true ecclesiasticalJudge false = true := by
  cases ecclesiasticalJudge <;> decide

/-- §3: choice among eligible respondent fora, not unrestricted choice. -/
def claimantForumChoiceRight (respondentMultipleCompetentFora : Bool) : Bool :=
  respondentMultipleCompetentFora

end CanonLaw.BookVII.Canon1407
