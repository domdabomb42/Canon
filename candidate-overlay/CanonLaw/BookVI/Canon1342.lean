import Std

namespace CanonLaw.BookVI.Canon1342

/- Canon 1342: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: extrajudicial decree unavailable for such penalties. -/
def decreePenaltyBar (perpetualPenalty : Bool) (applicationByDecreeForbidden : Bool) : Bool :=
  (perpetualPenalty || applicationByDecreeForbidden)

/-- Sufficient local test: fixing applicationByDecreeForbidden = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem decreePenaltyBar_sufficient (perpetualPenalty : Bool) :
    decreePenaltyBar perpetualPenalty true = true := by
  cases perpetualPenalty <;> decide

/-- Necessary procedural gate, §2 bars still apply. -/
def extraJudicialPenaltyNecessaryGate (justReasonsAgainstTrial : Bool) (defenseObserved : Bool) (moralCertainty : Bool) (procedure1720Observed : Bool) : Bool :=
  (justReasonsAgainstTrial && defenseObserved && moralCertainty && procedure1720Observed)

/-- Sufficient local test: fixing procedure1720Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraJudicialPenaltyNecessaryGate_blocked (justReasonsAgainstTrial : Bool) (defenseObserved : Bool) (moralCertainty : Bool) :
    extraJudicialPenaltyNecessaryGate justReasonsAgainstTrial defenseObserved moralCertainty false = false := by
  cases justReasonsAgainstTrial <;> cases defenseObserved <;> cases moralCertainty <;> decide

/-- Decree available for remedies and penances, not unlimited penalty power. -/
def remedyPenanceDecreeRoute (penalRemedyOrPenance : Bool) : Bool :=
  penalRemedyOrPenance

/-- Extend substantive judicial norms unless context excludes. -/
def judicialSubstantiveNormExtends (superiorPenalDecree : Bool) (judgeNorm : Bool) (noContraryIndication : Bool) (purelyProcedural : Bool) : Bool :=
  (superiorPenalDecree && judgeNorm && noContraryIndication && (!purelyProcedural))

/-- Sufficient local test: fixing purelyProcedural = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialSubstantiveNormExtends_blocked (superiorPenalDecree : Bool) (judgeNorm : Bool) (noContraryIndication : Bool) :
    judicialSubstantiveNormExtends superiorPenalDecree judgeNorm noContraryIndication true = false := by
  cases superiorPenalDecree <;> cases judgeNorm <;> cases noContraryIndication <;> decide

end CanonLaw.BookVI.Canon1342
