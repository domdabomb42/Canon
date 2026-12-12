import Std

namespace CanonLaw.BookIV.Canon1138

/- Canon 1138: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Timing branch of legitimacy presumption; distinct post-dissolution branch. -/
def afterWeddingPresumption (daysAfterWedding : Nat) : Bool :=
  (decide (daysAfterWedding ≥ 180))

/-- p1: Rebuttable presumption of paternity, not biological fact. -/
def paternityPresumption (lawfulMarriageIndicatesFather : Bool) (clearContraryProof : Bool) : Bool :=
  (lawfulMarriageIndicatesFather && (!clearContraryProof))

/-- Sufficient local test: fixing clearContraryProof = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paternityPresumption_blocked (lawfulMarriageIndicatesFather : Bool) :
    paternityPresumption lawfulMarriageIndicatesFather true = false := by
  cases lawfulMarriageIndicatesFather <;> decide

/-- p2: Timing branch after dissolution of conjugal life; days supplied under canonical time computation. -/
def postDissolutionLegitimacyPresumption (bornAfterDissolution : Bool) (days : Nat) : Bool :=
  (bornAfterDissolution && (decide (days ≤ 300)))

end CanonLaw.BookIV.Canon1138
