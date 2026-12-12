import Std

namespace CanonLaw.BookIV.Canon944

/- Canon 944: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1: procession where bishop judges possible. -/
def processionRecommendation (bishopJudgesPossible : Bool) (publicWitness : Bool) : Bool :=
  (bishopJudgesPossible && publicWitness)

/-- Sufficient local test: fixing publicWitness = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem processionRecommendation_blocked (bishopJudgesPossible : Bool) :
    processionRecommendation bishopJudgesPossible false = false := by
  cases bishopJudgesPossible <;> decide

/-- p2: Competence to regulate participation and dignity. -/
def processionRegulationCompetence (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- Public procession required if bishop judges feasible; public witness is purpose. -/
def publicProcessionDuty (bishopJudgesPossible : Bool) : Bool :=
  bishopJudgesPossible

end CanonLaw.BookIV.Canon944
