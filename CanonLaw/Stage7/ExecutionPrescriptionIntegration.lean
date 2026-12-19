import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookVI.Canon1363
import CanonLaw.BookVII.Canon1651

/-! Stage 7 Book VI/VII bridge for execution of one identified decree. The
c.1651 executory-decree prerequisite and c.1363 execution-prescription bar are
separate stages: an issued decree does not defeat an expired execution action. -/
namespace CanonLaw.Stage7.ExecutionPrescriptionIntegration

open CanonLaw.Ontology

structure DecreeExecutionCase where
  decree : EventId
  judgment : EventId
  issued : Bool
  executionDecreeNotNotified : Bool
  applicablePeriodExpiredSinceResJudicata : Bool

def ExecutoryDecreeGateByCanon1651 (c : DecreeExecutionCase) : Bool :=
  CanonLaw.BookVII.Canon1651.executionDecreeGate c.issued

def ExecutionPrescriptionByCanon1363 (c : DecreeExecutionCase) : Bool :=
  CanonLaw.BookVI.Canon1363.executionPrescriptionGate
    c.executionDecreeNotNotified
    c.applicablePeriodExpiredSinceResJudicata

def ExecutionRouteByCanons1363And1651 (c : DecreeExecutionCase) : Bool :=
  ExecutoryDecreeGateByCanon1651 c &&
    (!ExecutionPrescriptionByCanon1363 c)

/-- An issued executory decree can still be barred by the modeled c.1363
prescription conditions; the two procedural predicates remain separate. -/
theorem issued_decree_does_not_defeat_execution_prescription
    (c : DecreeExecutionCase)
    (issued : c.issued = true)
    (notNotified : c.executionDecreeNotNotified = true)
    (periodExpired : c.applicablePeriodExpiredSinceResJudicata = true) :
    ExecutoryDecreeGateByCanon1651 c = true ∧
      ExecutionPrescriptionByCanon1363 c = true ∧
      ExecutionRouteByCanons1363And1651 c = false := by
  simp [ExecutoryDecreeGateByCanon1651,
    CanonLaw.BookVII.Canon1651.executionDecreeGate,
    ExecutionPrescriptionByCanon1363,
    CanonLaw.BookVI.Canon1363.executionPrescriptionGate,
    ExecutionRouteByCanons1363And1651, issued, notNotified, periodExpired]

/-- If the decree is executory and the applicable period has not expired,
the combined local route is not blocked by c.1363. -/
theorem current_period_preserves_modeled_execution_route
    (c : DecreeExecutionCase)
    (issued : c.issued = true)
    (periodCurrent : c.applicablePeriodExpiredSinceResJudicata = false) :
    ExecutionPrescriptionByCanon1363 c = false ∧
      ExecutionRouteByCanons1363And1651 c = true := by
  simp [ExecutoryDecreeGateByCanon1651,
    CanonLaw.BookVII.Canon1651.executionDecreeGate,
    ExecutionPrescriptionByCanon1363,
    CanonLaw.BookVI.Canon1363.executionPrescriptionGate,
    ExecutionRouteByCanons1363And1651, issued, periodCurrent]

/-- Concrete prescription counterexample despite an issued decree. -/
theorem expired_execution_counterexample :
    let c : DecreeExecutionCase := {
      decree := ⟨"executory-decree-1"⟩
      judgment := ⟨"final-judgment-1"⟩
      issued := true
      executionDecreeNotNotified := true
      applicablePeriodExpiredSinceResJudicata := true
    }
    ExecutoryDecreeGateByCanon1651 c = true ∧
      ExecutionPrescriptionByCanon1363 c = true ∧
      ExecutionRouteByCanons1363And1651 c = false := by
  decide

end CanonLaw.Stage7.ExecutionPrescriptionIntegration
