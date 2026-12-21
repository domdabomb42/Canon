import CanonLaw.Stage4.PenalLaw

/-! Coordinator proposal only, for Stage7.ExecutionPrescriptionIntegration.
Source identities:
  CIC:1363:p1@CIC:1363:whole:pascite_gregem_dei_2021
  CIC:1363:p2@CIC:1363:whole:pascite_gregem_dei_2021
  CIC:1651:main@archive-7eb4bdf06c28
The 1983 c.1363 witnesses use their separately modeled original term.
The judicial prerequisite is c.1651; the adapted administrative analogue
is conditional on qualified review under c.1363 §2. -/
namespace ComprehensiveSemantic.Worker3.Stage7Proposal
open CanonLaw.Ontology CanonLaw.Stage4.PenalLaw

structure ProposedExecutionBridgeCase where
  prescription : PenaltyExecutionLimitationByCanon1363
  proposedDecision : ActId
  proposedInstrument : ActId
  proposedExecutionAction : EventId
  reviewedCurrentlyExecutableAsFarAsPrescription : ActId → EventId → ActId → Prop

def SameExecutionCase (c : ProposedExecutionBridgeCase) : Prop :=
  c.proposedDecision = c.prescription.base.decision ∧
  c.proposedExecutionAction = c.prescription.base.executionAction

def JudicialInstrumentPrerequisite (c : ProposedExecutionBridgeCase) : Prop :=
  SameExecutionCase c ∧
  ∃ judge, c.prescription.judicialReview.actualJudgeExecutoryDecreeUnderCanon1651 judge
    c.prescription.base.decision c.proposedInstrument c.prescription.base.offender c.prescription.base.penalty

def AdaptedInstrumentPrerequisite (c : ProposedExecutionBridgeCase) : Prop :=
  SameExecutionCase c ∧
  c.prescription.extrajudicialReview.legallyQualifyingAdaptedExecutionInstrument
    c.prescription.base.decision c.proposedInstrument c.prescription.base.offender c.prescription.base.penalty

def LocalExecutionRoute (c : ProposedExecutionBridgeCase) : Prop :=
  (JudicialInstrumentPrerequisite c ∨ AdaptedInstrumentPrerequisite c) ∧
  c.reviewedCurrentlyExecutableAsFarAsPrescription c.proposedDecision c.proposedExecutionAction c.proposedInstrument ∧
  ¬ ExecutionActionExtinguishedByCanon1363 c.prescription

theorem judicial_issuance_and_expiry_are_separate (c : ProposedExecutionBridgeCase)
    (issued : JudicialInstrumentPrerequisite c)
    (expired : JudicialExecutionActionExtinguishedByCanon1363p1 c.prescription) :
    JudicialInstrumentPrerequisite c ∧ ¬ LocalExecutionRoute c :=
  ⟨issued, fun route => route.2.2 (Or.inl expired)⟩

theorem adapted_issuance_and_expiry_are_separate (c : ProposedExecutionBridgeCase)
    (issued : AdaptedInstrumentPrerequisite c)
    (expired : ExtrajudicialExecutionActionExtinguishedByCanon1363p2 c.prescription) :
    AdaptedInstrumentPrerequisite c ∧ ¬ LocalExecutionRoute c :=
  ⟨issued, fun route => route.2.2 (Or.inr expired)⟩

example (c : ProposedExecutionBridgeCase)
    (mismatch : c.proposedDecision ≠ c.prescription.base.decision) :
    ¬ LocalExecutionRoute c := by
  intro route
  exact route.1.elim (fun j => mismatch j.1.1) (fun a => mismatch a.1.1)

example (c : ProposedExecutionBridgeCase)
    (mismatch : c.proposedExecutionAction ≠ c.prescription.base.executionAction) :
    ¬ LocalExecutionRoute c := by
  intro route
  exact route.1.elim (fun j => mismatch j.1.2) (fun a => mismatch a.1.2)

example (c : ProposedExecutionBridgeCase)
    (issued : JudicialInstrumentPrerequisite c)
    (reviewed : c.reviewedCurrentlyExecutableAsFarAsPrescription c.proposedDecision c.proposedExecutionAction c.proposedInstrument)
    (notExtinguished : ¬ ExecutionActionExtinguishedByCanon1363 c.prescription) :
    LocalExecutionRoute c := ⟨Or.inl issued, reviewed, notExtinguished⟩

example (c : ProposedExecutionBridgeCase)
    (notReviewed : ¬ c.reviewedCurrentlyExecutableAsFarAsPrescription c.proposedDecision c.proposedExecutionAction c.proposedInstrument) :
    ¬ LocalExecutionRoute c := fun route => notReviewed route.2.1
end ComprehensiveSemantic.Worker3.Stage7Proposal
