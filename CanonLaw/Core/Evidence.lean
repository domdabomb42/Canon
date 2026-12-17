import CanonLaw.Core.Coherence

namespace CanonLaw.Ontology
structure PropositionKey where key : String deriving Repr, DecidableEq
structure EvidenceItem where
  key : String
  source : String
  deriving Repr
structure Finding where
  proposition : PropositionKey
  finder : SubjectId
  foundAt : Instant
/-- Claims concern a key, not an objective proof of its proposition. -/
structure EvidenceModel where
  supports : EvidenceItem → PropositionKey → Prop
  refutes : EvidenceItem → PropositionKey → Prop
  acceptedFinding : Finding → Prop

def conflictingExample : EvidenceModel where
  supports := fun _ _ => True
  refutes := fun _ _ => True
  acceptedFinding := fun _ => False
theorem conflicting_claims_coexist (a b : EvidenceItem) (p : PropositionKey) :
    conflictingExample.supports a p ∧ conflictingExample.refutes b p := by trivial
theorem conflicting_claims_do_not_establish_false :
    conflictingExample.supports ⟨"positive", "document"⟩ ⟨"claim"⟩ ∧
    conflictingExample.refutes ⟨"negative", "document"⟩ ⟨"claim"⟩ ∧
    ¬ (False : Prop) := by trivial
theorem conflicting_claims_are_not_universal_truth :
    ¬ (∀ P : Prop, conflictingExample.supports ⟨"positive", "document"⟩ ⟨"claim"⟩ →
        conflictingExample.refutes ⟨"negative", "document"⟩ ⟨"claim"⟩ → P) := by
  intro h
  exact h False (by trivial) (by trivial)

/-- Typed factual content. The interpretation uses a supplied factual model. -/
inductive FactualClaim where
  | officeHeld : PhysicalPersonId → OfficeId → Instant → FactualClaim
  | eventOccurred : EventId → Instant → FactualClaim
  | participant : ActId → SubjectId → ParticipantRole → FactualClaim
  deriving Repr

def FactualClaim.holds (m : FactualModel) : FactualClaim → Prop
  | .officeHeld p o t => m.officeHeld p o t
  | .eventOccurred e t => m.eventOccurred e t
  | .participant a s r => m.participant a s r

inductive Polarity where | positive | negative deriving Repr, DecidableEq

structure FactualReport where
  item : EvidenceItem
  content : FactualClaim
  polarity : Polarity

structure FactualFinding where
  content : FactualClaim
  polarity : Polarity
  finder : SubjectId
  foundAt : Instant

structure TypedEvidenceModel where
  reported : FactualReport → Prop
  accepted : FactualFinding → Prop

/-- A bridge to objective fact requires a separately reviewed soundness premise. -/
theorem positive_finding_to_fact (m : FactualModel) (e : TypedEvidenceModel)
    (sound : ∀ f, e.accepted f → f.polarity = .positive → f.content.holds m)
    (f : FactualFinding) (accepted : e.accepted f)
    (positive : f.polarity = .positive) : f.content.holds m :=
  sound f accepted positive

/-- Negative findings need their own explicit soundness premise. -/
theorem negative_finding_to_not_fact (m : FactualModel) (e : TypedEvidenceModel)
    (sound : ∀ f, e.accepted f → f.polarity = .negative → ¬ f.content.holds m)
    (f : FactualFinding) (accepted : e.accepted f)
    (negative : f.polarity = .negative) : ¬ f.content.holds m :=
  sound f accepted negative

theorem contradictory_accepted_findings_not_both_sound
    (m : FactualModel) (e : TypedEvidenceModel)
    (positiveSound : ∀ f, e.accepted f → f.polarity = .positive → f.content.holds m)
    (negativeSound : ∀ f, e.accepted f → f.polarity = .negative → ¬ f.content.holds m)
    (positive negative : FactualFinding)
    (sameContent : positive.content = negative.content)
    (positivePolarity : positive.polarity = .positive)
    (negativePolarity : negative.polarity = .negative)
    (acceptedPositive : e.accepted positive)
    (acceptedNegative : e.accepted negative) : False := by
  have fact := positive_finding_to_fact m e positiveSound positive
    acceptedPositive positivePolarity
  have notFact := negative_finding_to_not_fact m e negativeSound negative
    acceptedNegative negativePolarity
  exact notFact (sameContent ▸ fact)

def conflictingTypedReports (claim : FactualClaim) : TypedEvidenceModel where
  reported := fun r => r.content = claim
  accepted := fun _ => False

theorem typed_conflict_without_finding (claim : FactualClaim)
    (a b : EvidenceItem) (f : FactualFinding) :
    (conflictingTypedReports claim).reported ⟨a, claim, .positive⟩ ∧
    (conflictingTypedReports claim).reported ⟨b, claim, .negative⟩ ∧
    ¬ (conflictingTypedReports claim).accepted f := by
  simp [conflictingTypedReports]
end CanonLaw.Ontology
