import Std

namespace CanonLaw.BookIV.Canon961

/- Canon 961: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1 item 1: general absolution exception. -/
def deathGeneralAbsolutionGate (imminentDangerOfDeath : Bool) (insufficientTime : Bool) : Bool :=
  (imminentDangerOfDeath && insufficientTime)

/-- Sufficient local test: fixing insufficientTime = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathGeneralAbsolutionGate_blocked (imminentDangerOfDeath : Bool) :
    deathGeneralAbsolutionGate imminentDangerOfDeath false = false := by
  cases imminentDangerOfDeath <;> decide

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1 item 2 and §2: grave necessity, not mere large gathering. -/
def graveNecessityGate (insufficientConfessors : Bool) (prolongedDeprivationWithoutFault : Bool) (bishopJudgment : Bool) : Bool :=
  (insufficientConfessors && prolongedDeprivationWithoutFault && bishopJudgment)

/-- Sufficient local test: fixing bishopJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveNecessityGate_blocked (insufficientConfessors : Bool) (prolongedDeprivationWithoutFault : Bool) :
    graveNecessityGate insufficientConfessors prolongedDeprivationWithoutFault false = false := by
  cases insufficientConfessors <;> cases prolongedDeprivationWithoutFault <;> decide

/-- Two routes only; large gatherings alone do not suffice. Bishop judgment relates to grave necessity. -/
def generalAbsolutionExceptionGate (imminentDeath : Bool) (insufficientTime : Bool) (insufficientConfessors : Bool) (prolongedDeprivationWithoutFault : Bool) (mereLargeGathering : Bool) (bishopJudgment : Bool) : Bool :=
  ((imminentDeath && insufficientTime) || (insufficientConfessors && prolongedDeprivationWithoutFault && (!mereLargeGathering) && bishopJudgment))

/-- Sufficient local test: fixing insufficientTime = false, bishopJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalAbsolutionExceptionGate_blocked (imminentDeath : Bool) (insufficientConfessors : Bool) (prolongedDeprivationWithoutFault : Bool) (mereLargeGathering : Bool) :
    generalAbsolutionExceptionGate imminentDeath false insufficientConfessors prolongedDeprivationWithoutFault mereLargeGathering false = false := by
  cases imminentDeath <;> cases insufficientConfessors <;> cases prolongedDeprivationWithoutFault <;> cases mereLargeGathering <;> decide

/-- Sufficient local test: fixing imminentDeath = true, insufficientTime = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalAbsolutionExceptionGate_sufficient (insufficientConfessors : Bool) (prolongedDeprivationWithoutFault : Bool) (mereLargeGathering : Bool) (bishopJudgment : Bool) :
    generalAbsolutionExceptionGate true true insufficientConfessors prolongedDeprivationWithoutFault mereLargeGathering bishopJudgment = true := by
  cases insufficientConfessors <;> cases prolongedDeprivationWithoutFault <;> cases mereLargeGathering <;> cases bishopJudgment <;> decide

/-- Bishop judges §1 n2 and determines cases attentive to conference criteria. -/
def graveNecessityDeterminationCompetence (diocesanBishop : Bool) : Bool :=
  diocesanBishop

end CanonLaw.BookIV.Canon961
