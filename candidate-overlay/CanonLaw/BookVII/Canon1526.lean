import Std

namespace CanonLaw.BookVII.Canon1526

/- Canon 1526: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exceptions to alleging party proof burden. -/
def proofExemption (legalPresumption : Bool) (admittedByOther : Bool) (noLawOrJudgeRequiresProof : Bool) : Bool :=
  (legalPresumption || (admittedByOther && noLawOrJudgeRequiresProof))

/-- Sufficient local test: fixing legalPresumption = false, noLawOrJudgeRequiresProof = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proofExemption_blocked (admittedByOther : Bool) :
    proofExemption false admittedByOther false = false := by
  cases admittedByOther <;> decide

/-- Sufficient local test: fixing legalPresumption = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proofExemption_sufficient (admittedByOther : Bool) (noLawOrJudgeRequiresProof : Bool) :
    proofExemption true admittedByOther noLawOrJudgeRequiresProof = true := by
  cases admittedByOther <;> cases noLawOrJudgeRequiresProof <;> decide

/-- p1: General allocation of proof burden. -/
def allegingPartyBurden (partyMakesAllegation : Bool) : Bool :=
  partyMakesAllegation

/-- p2i1: No proof needed under this route. -/
def legalPresumptionProofExemption (factPresumedByLaw : Bool) : Bool :=
  factPresumedByLaw

/-- p2i2: Admission route with exceptions. -/
def admittedFactProofExemption (allegedByParty : Bool) (admittedByOpponent : Bool) (lawOrJudgeRequiresProof : Bool) : Bool :=
  (allegedByParty && admittedByOpponent && (!lawOrJudgeRequiresProof))

/-- Sufficient local test: fixing lawOrJudgeRequiresProof = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admittedFactProofExemption_blocked (allegedByParty : Bool) (admittedByOpponent : Bool) :
    admittedFactProofExemption allegedByParty admittedByOpponent true = false := by
  cases allegedByParty <;> cases admittedByOpponent <;> decide

end CanonLaw.BookVII.Canon1526
