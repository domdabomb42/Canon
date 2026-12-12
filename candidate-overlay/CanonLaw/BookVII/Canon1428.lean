import Std

namespace CanonLaw.BookVII.Canon1428

/- Canon 1428: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: collect and hand proofs to judge. -/
def auditorProofCollectionCompetence (auditor : Bool) (judgeMandate : Bool) : Bool :=
  (auditor && judgeMandate)

/-- Sufficient local test: fixing judgeMandate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auditorProofCollectionCompetence_blocked (auditor : Bool) :
    auditorProofCollectionCompetence auditor false = false := by
  cases auditor <;> decide

/-- p1: Designation authority and eligible class. -/
def auditorDesignationGate (judgeOrCollegePresident : Bool) (tribunalJudgeOrBishopApproved : Bool) : Bool :=
  (judgeOrCollegePresident && tribunalJudgeOrBishopApproved)

/-- Sufficient local test: fixing tribunalJudgeOrBishopApproved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auditorDesignationGate_blocked (judgeOrCollegePresident : Bool) :
    auditorDesignationGate judgeOrCollegePresident false = false := by
  cases judgeOrCollegePresident <;> decide

/-- p2: Qualifications for approval. -/
def auditorApprovalGate (bishop : Bool) (candidateClericOrLay : Bool) (goodCharacter : Bool) (prudence : Bool) (doctrine : Bool) : Bool :=
  (bishop && candidateClericOrLay && goodCharacter && prudence && doctrine)

/-- Sufficient local test: fixing doctrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auditorApprovalGate_blocked (bishop : Bool) (candidateClericOrLay : Bool) (goodCharacter : Bool) (prudence : Bool) :
    auditorApprovalGate bishop candidateClericOrLay goodCharacter prudence false = false := by
  cases bishop <;> cases candidateClericOrLay <;> cases goodCharacter <;> cases prudence <;> decide

/-- p3: Incidental evidence selection within mandate, not judgment of merits. -/
def auditorProofChoiceGate (auditor : Bool) (proofCollectionQuestion : Bool) (mandatePrevents : Bool) : Bool :=
  (auditor && proofCollectionQuestion && (!mandatePrevents))

/-- Sufficient local test: fixing mandatePrevents = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auditorProofChoiceGate_blocked (auditor : Bool) (proofCollectionQuestion : Bool) :
    auditorProofChoiceGate auditor proofCollectionQuestion true = false := by
  cases auditor <;> cases proofCollectionQuestion <;> decide

end CanonLaw.BookVII.Canon1428
