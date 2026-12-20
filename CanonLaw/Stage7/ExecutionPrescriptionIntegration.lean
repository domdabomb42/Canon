import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.Stage4.PenalLaw
import CanonLaw.BookVI.Canon1363
import CanonLaw.BookVII.Canon1651
import CanonLaw.BookVII.Parallel.Agent2

/-! Stage 7 Book VI/VII bridge for execution of one identified decree. The
c.1651 executory-decree prerequisite and c.1363 execution-prescription bar are
separate stages: an issued decree does not defeat an expired execution action. -/
namespace CanonLaw.Stage7.ExecutionPrescriptionIntegration

open CanonLaw.Ontology

structure DecreeExecutionCase where
  canon1651Decree : EventId
  canon1363ExecutionDecree : EventId
  canon1651Judgment : EventId
  canon1363ResJudicataJudgment : EventId
  issued : Bool
  sentenceOrDecreeIsFinal : Bool
  penaltyImposedOrDeclaredExtraJudicially : Bool
  executionDecreeNotified : Bool
  applicablePeriodExpiredSinceResJudicata : Bool

def stage4ExecutionCase (c : DecreeExecutionCase) :
    CanonLaw.Stage4.PenalLaw.PenaltyExecutionLimitationByCanon1363 := {
  sentenceOrDecreeIsFinal := c.sentenceOrDecreeIsFinal
  penaltyImposedOrDeclaredExtraJudicially := c.penaltyImposedOrDeclaredExtraJudicially
  executionDecreeNotified := c.executionDecreeNotified
  canon1362LimitationTermElapsedFromFinalDecision := c.applicablePeriodExpiredSinceResJudicata
}

def ExecutoryDecreeGateByCanon1651 (c : DecreeExecutionCase) : Bool :=
  CanonLaw.BookVII.Canon1651.executionDecreeGate c.issued

def ExecutionPrescriptionByCanon1363 (c : DecreeExecutionCase) : Bool :=
  (c.sentenceOrDecreeIsFinal || c.penaltyImposedOrDeclaredExtraJudicially) &&
    CanonLaw.BookVI.Canon1363.executionPrescriptionGate
      (!c.executionDecreeNotified)
      c.applicablePeriodExpiredSinceResJudicata

theorem execution_prescription_gate_matches_stage4_source_predicate
    (c : DecreeExecutionCase) :
    (ExecutionPrescriptionByCanon1363 c = true) ↔
      CanonLaw.Stage4.PenalLaw.ExecutionActionExtinguishedByCanon1363 (stage4ExecutionCase c) := by
  cases c.sentenceOrDecreeIsFinal <;>
    cases c.penaltyImposedOrDeclaredExtraJudicially <;>
    cases c.executionDecreeNotified <;>
    cases c.applicablePeriodExpiredSinceResJudicata <;>
    simp [ExecutionPrescriptionByCanon1363, stage4ExecutionCase,
      CanonLaw.BookVI.Canon1363.executionPrescriptionGate,
      CanonLaw.Stage4.PenalLaw.ExecutionActionExtinguishedByCanon1363]

def ExecutionRouteByCanons1363And1651 (c : DecreeExecutionCase) : Bool :=
  ExecutoryDecreeGateByCanon1651 c &&
    (!ExecutionPrescriptionByCanon1363 c)

/-- An issued executory decree can still be barred by the modeled c.1363
prescription conditions; the two procedural predicates remain separate. -/
theorem issued_decree_does_not_defeat_execution_prescription
    (c : DecreeExecutionCase)
    (sameDecree : c.canon1651Decree = c.canon1363ExecutionDecree)
    (sameJudgment : c.canon1651Judgment = c.canon1363ResJudicataJudgment)
    (issued : c.issued = true)
    (finalOrExtraJudicial : c.sentenceOrDecreeIsFinal = true ∨
      c.penaltyImposedOrDeclaredExtraJudicially = true)
    (notNotified : c.executionDecreeNotified = false)
    (periodExpired : c.applicablePeriodExpiredSinceResJudicata = true) :
    c.canon1651Decree = c.canon1363ExecutionDecree ∧
      c.canon1651Judgment = c.canon1363ResJudicataJudgment ∧
      ExecutoryDecreeGateByCanon1651 c = true ∧
      ExecutionPrescriptionByCanon1363 c = true ∧
      ExecutionRouteByCanons1363And1651 c = false := by
  have sourceExtinguished :
      CanonLaw.Stage4.PenalLaw.ExecutionActionExtinguishedByCanon1363
        (stage4ExecutionCase c) :=
    match finalOrExtraJudicial with
    | Or.inl final =>
        CanonLaw.Stage4.PenalLaw.canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement
          (stage4ExecutionCase c) (by simpa [stage4ExecutionCase] using final)
          (by simpa [stage4ExecutionCase] using notNotified)
          (by simpa [stage4ExecutionCase] using periodExpired)
    | Or.inr extraJudicial =>
        CanonLaw.Stage4.PenalLaw.canon1363_extra_judicial_penalty_uses_same_execution_limitation
          (stage4ExecutionCase c) (by simpa [stage4ExecutionCase] using extraJudicial)
          (by simpa [stage4ExecutionCase] using notNotified)
          (by simpa [stage4ExecutionCase] using periodExpired)
  have prescription :=
    (execution_prescription_gate_matches_stage4_source_predicate c).2 sourceExtinguished
  have executoryGate : ExecutoryDecreeGateByCanon1651 c = true := by
    simp [ExecutoryDecreeGateByCanon1651,
      CanonLaw.BookVII.Canon1651.executionDecreeGate, issued]
  have issuedBySource :=
    CanonLaw.BookVII.Parallel.Agent2.canon1651_no_execution_without_executory_decree
      c.issued (by simpa [ExecutoryDecreeGateByCanon1651,
        CanonLaw.BookVII.Canon1651.executionDecreeGate,
        CanonLaw.BookVII.Parallel.Agent2.executionNeedsExecutoryDecree] using executoryGate)
  exact ⟨sameDecree, sameJudgment, by simp [ExecutoryDecreeGateByCanon1651,
    CanonLaw.BookVII.Canon1651.executionDecreeGate,
    issuedBySource], prescription,
    by simp [ExecutionRouteByCanons1363And1651, executoryGate, prescription]⟩

/-- Final-sentence route, with c.1363's finality, notice, and elapsed-period
conditions visible at the Stage 7 endpoint. -/
theorem final_sentence_execution_expiry_blocks_modeled_route
    (c : DecreeExecutionCase)
    (sameDecree : c.canon1651Decree = c.canon1363ExecutionDecree)
    (sameJudgment : c.canon1651Judgment = c.canon1363ResJudicataJudgment)
    (issued : c.issued = true)
    (final : c.sentenceOrDecreeIsFinal = true)
    (notNotified : c.executionDecreeNotified = false)
    (periodExpired : c.applicablePeriodExpiredSinceResJudicata = true) :
    c.canon1651Decree = c.canon1363ExecutionDecree ∧
      c.canon1651Judgment = c.canon1363ResJudicataJudgment ∧
      ExecutoryDecreeGateByCanon1651 c = true ∧
      ExecutionPrescriptionByCanon1363 c = true ∧
      ExecutionRouteByCanons1363And1651 c = false :=
  issued_decree_does_not_defeat_execution_prescription c sameDecree sameJudgment
    issued (Or.inl final) notNotified periodExpired

/-- Extra-judicial route, with the distinct c.1363 extension as the required
source condition. -/
theorem extra_judicial_execution_expiry_blocks_modeled_route
    (c : DecreeExecutionCase)
    (sameDecree : c.canon1651Decree = c.canon1363ExecutionDecree)
    (sameJudgment : c.canon1651Judgment = c.canon1363ResJudicataJudgment)
    (issued : c.issued = true)
    (extraJudicial : c.penaltyImposedOrDeclaredExtraJudicially = true)
    (notNotified : c.executionDecreeNotified = false)
    (periodExpired : c.applicablePeriodExpiredSinceResJudicata = true) :
    c.canon1651Decree = c.canon1363ExecutionDecree ∧
      c.canon1651Judgment = c.canon1363ResJudicataJudgment ∧
      ExecutoryDecreeGateByCanon1651 c = true ∧
      ExecutionPrescriptionByCanon1363 c = true ∧
      ExecutionRouteByCanons1363And1651 c = false :=
  issued_decree_does_not_defeat_execution_prescription c sameDecree sameJudgment
    issued (Or.inr extraJudicial) notNotified periodExpired

/-- If the decree is executory and the applicable period has not expired,
the combined local route is not blocked by c.1363. -/
theorem current_period_preserves_modeled_execution_route
    (c : DecreeExecutionCase)
    (sameDecree : c.canon1651Decree = c.canon1363ExecutionDecree)
    (sameJudgment : c.canon1651Judgment = c.canon1363ResJudicataJudgment)
    (issued : c.issued = true)
    (periodCurrent : c.applicablePeriodExpiredSinceResJudicata = false) :
    c.canon1651Decree = c.canon1363ExecutionDecree ∧
      c.canon1651Judgment = c.canon1363ResJudicataJudgment ∧
      ExecutionPrescriptionByCanon1363 c = false ∧
      ExecutionRouteByCanons1363And1651 c = true := by
  exact ⟨sameDecree, sameJudgment, by simp [ExecutoryDecreeGateByCanon1651,
    CanonLaw.BookVII.Canon1651.executionDecreeGate,
    ExecutionPrescriptionByCanon1363,
    CanonLaw.BookVI.Canon1363.executionPrescriptionGate,
    ExecutionRouteByCanons1363And1651, issued, periodCurrent]⟩

/-- Concrete prescription counterexample despite an issued decree. -/
theorem expired_execution_counterexample :
    let c : DecreeExecutionCase := {
      canon1651Decree := ⟨"executory-decree-1"⟩
      canon1363ExecutionDecree := ⟨"executory-decree-1"⟩
      canon1651Judgment := ⟨"final-judgment-1"⟩
      canon1363ResJudicataJudgment := ⟨"final-judgment-1"⟩
      issued := true
      sentenceOrDecreeIsFinal := true
      penaltyImposedOrDeclaredExtraJudicially := false
      executionDecreeNotified := false
      applicablePeriodExpiredSinceResJudicata := true
    }
    c.canon1651Decree = c.canon1363ExecutionDecree ∧
      c.canon1651Judgment = c.canon1363ResJudicataJudgment ∧
      ExecutoryDecreeGateByCanon1651 c = true ∧
      ExecutionPrescriptionByCanon1363 c = true ∧
      ExecutionRouteByCanons1363And1651 c = false := by
  decide

end CanonLaw.Stage7.ExecutionPrescriptionIntegration
