import CanonLaw.Stage4.PenalLaw

/-! The c.1651 judicial execution instrument and c.1363 execution limitation
refer to the same identified decision and execution action. The c.1363 §2
administrative analogue requires an independently qualified instrument. A
reviewed absence of this particular prescription bar is not a general grant
of executable status. -/
namespace CanonLaw.Stage7.ExecutionPrescriptionIntegration

open CanonLaw.Ontology CanonLaw.Stage4.PenalLaw

structure DecreeExecutionCase where
  prescription : PenaltyExecutionLimitationByCanon1363
  proposedDecision : ActId
  proposedInstrument : ActId
  proposedExecutionAction : EventId
  reviewedCurrentlyExecutableAsFarAsPrescription : ActId → EventId → ActId → Prop

def SameExecutionCase (c : DecreeExecutionCase) : Prop :=
  c.proposedDecision = c.prescription.base.decision ∧
  c.proposedExecutionAction = c.prescription.base.executionAction

def ExecutoryDecreeGateByCanon1651 (c : DecreeExecutionCase) : Prop :=
  SameExecutionCase c ∧
  ∃ judge, c.prescription.judicialReview.actualJudgeExecutoryDecreeUnderCanon1651 judge
    c.prescription.base.decision c.proposedInstrument c.prescription.base.offender c.prescription.base.penalty

def AdaptedExecutionInstrumentGateByCanon1363p2 (c : DecreeExecutionCase) : Prop :=
  SameExecutionCase c ∧
  c.prescription.extrajudicialReview.legallyQualifyingAdaptedExecutionInstrument
    c.prescription.base.decision c.proposedInstrument c.prescription.base.offender c.prescription.base.penalty

def ExecutionPrescriptionByCanon1363 (c : DecreeExecutionCase) : Prop :=
  ExecutionActionExtinguishedByCanon1363 c.prescription

theorem execution_prescription_gate_matches_stage4_source_predicate
    (c : DecreeExecutionCase) :
    ExecutionPrescriptionByCanon1363 c ↔
      ExecutionActionExtinguishedByCanon1363 c.prescription := by
  rfl

def ExecutionRouteByCanons1363And1651 (c : DecreeExecutionCase) : Prop :=
  (ExecutoryDecreeGateByCanon1651 c ∨ AdaptedExecutionInstrumentGateByCanon1363p2 c) ∧
  c.reviewedCurrentlyExecutableAsFarAsPrescription
    c.proposedDecision c.proposedExecutionAction c.proposedInstrument ∧
  ¬ ExecutionPrescriptionByCanon1363 c

theorem issued_decree_does_not_defeat_execution_prescription
    (c : DecreeExecutionCase)
    (issued : ExecutoryDecreeGateByCanon1651 c)
    (expired : JudicialExecutionActionExtinguishedByCanon1363p1 c.prescription) :
    ExecutoryDecreeGateByCanon1651 c ∧
      ¬ ExecutionRouteByCanons1363And1651 c :=
  ⟨issued, fun route => route.2.2 (Or.inl expired)⟩

theorem final_sentence_execution_expiry_blocks_modeled_route
    (c : DecreeExecutionCase)
    (issued : ExecutoryDecreeGateByCanon1651 c)
    (expired : JudicialExecutionActionExtinguishedByCanon1363p1 c.prescription) :
    ExecutoryDecreeGateByCanon1651 c ∧
      ¬ ExecutionRouteByCanons1363And1651 c :=
  issued_decree_does_not_defeat_execution_prescription c issued expired

theorem extra_judicial_execution_expiry_blocks_modeled_route
    (c : DecreeExecutionCase)
    (issued : AdaptedExecutionInstrumentGateByCanon1363p2 c)
    (expired : ExtrajudicialExecutionActionExtinguishedByCanon1363p2 c.prescription) :
    AdaptedExecutionInstrumentGateByCanon1363p2 c ∧
      ¬ ExecutionRouteByCanons1363And1651 c :=
  ⟨issued, fun route => route.2.2 (Or.inr expired)⟩

theorem current_period_preserves_modeled_execution_route
    (c : DecreeExecutionCase)
    (issued : ExecutoryDecreeGateByCanon1651 c ∨
      AdaptedExecutionInstrumentGateByCanon1363p2 c)
    (reviewed : c.reviewedCurrentlyExecutableAsFarAsPrescription
      c.proposedDecision c.proposedExecutionAction c.proposedInstrument)
    (notExtinguished : ¬ ExecutionPrescriptionByCanon1363 c) :
    ExecutionRouteByCanons1363And1651 c :=
  ⟨issued, reviewed, notExtinguished⟩

theorem wrong_decision_blocks_modeled_route (c : DecreeExecutionCase)
    (mismatch : c.proposedDecision ≠ c.prescription.base.decision) :
    ¬ ExecutionRouteByCanons1363And1651 c := by
  intro route
  exact route.1.elim (fun j => mismatch j.1.1) (fun a => mismatch a.1.1)

theorem wrong_execution_action_blocks_modeled_route (c : DecreeExecutionCase)
    (mismatch : c.proposedExecutionAction ≠ c.prescription.base.executionAction) :
    ¬ ExecutionRouteByCanons1363And1651 c := by
  intro route
  exact route.1.elim (fun j => mismatch j.1.2) (fun a => mismatch a.1.2)

theorem unreviewed_case_blocks_modeled_route (c : DecreeExecutionCase)
    (notReviewed : ¬ c.reviewedCurrentlyExecutableAsFarAsPrescription
      c.proposedDecision c.proposedExecutionAction c.proposedInstrument) :
    ¬ ExecutionRouteByCanons1363And1651 c :=
  fun route => notReviewed route.2.1

/-- A source bound conditional counterexample: issuance alone does not remove
an expired c.1363 §1 execution action. -/
theorem expired_execution_counterexample
    (c : DecreeExecutionCase)
    (issued : ExecutoryDecreeGateByCanon1651 c)
    (expired : JudicialExecutionActionExtinguishedByCanon1363p1 c.prescription) :
    ExecutoryDecreeGateByCanon1651 c ∧
      ¬ ExecutionRouteByCanons1363And1651 c :=
  issued_decree_does_not_defeat_execution_prescription c issued expired

end CanonLaw.Stage7.ExecutionPrescriptionIntegration
