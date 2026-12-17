import CanonLaw.Core.Evidence
import CanonLaw.Sources.Identity

namespace CanonLaw.Ontology
inductive StandardKind where | justCause | graveCause | necessity | competentAuthority deriving Repr, DecidableEq
structure StandardContext where
  provision : ProvisionId
  act : ActId
  decisionMaker : SubjectId
  assessedAt : Instant
  scope : Scope
structure StandardsModel where
  assessed : StandardKind → StandardContext → Prop

/-- A new assessment must state its relevant scope; universal scope is explicit. -/
inductive AssessmentScope where
  | territory : TerritoryId → AssessmentScope
  | institution : InstitutionId → AssessmentScope
  | subject : SubjectId → AssessmentScope
  | universal : AssessmentScope

inductive EvaluativeStandard where
  | justCause | graveCause | necessity
  deriving Repr, DecidableEq

structure ScopedStandardContext where
  provision : ProvisionId
  act : ActId
  decisionMaker : SubjectId
  assessedAt : Instant
  scope : AssessmentScope

inductive AssessmentOutcome where
  | supported | rejected | undetermined
  deriving Repr, DecidableEq

structure StandardAssessment where
  standard : EvaluativeStandard
  context : ScopedStandardContext
  outcome : AssessmentOutcome

structure CompetenceAssessment where
  context : ScopedStandardContext
  jurisdiction : JurisdictionId
  outcome : AssessmentOutcome

/-- Occurrence, recorded outcome, and accepted finding are independent. Legal
    satisfaction has no Stage 3 derivation from any of them. -/
structure AssessmentRecord where
  occurred : StandardAssessment → Prop
  accepted : StandardAssessment → Prop
  accepted_requires_occurred : ∀ a, accepted a → occurred a

theorem accepted_assessment_occurred (m : AssessmentRecord)
    (a : StandardAssessment) (h : m.accepted a) : m.occurred a :=
  m.accepted_requires_occurred a h

structure LegalStandardSatisfaction where
  standard : EvaluativeStandard
  context : ScopedStandardContext

/-- A future judgment layer may supply satisfaction; Stage 3 records it
    separately and proves no implication from an assessment outcome. -/
structure StandardsInterface where
  assessments : AssessmentRecord
  satisfied : LegalStandardSatisfaction → Prop

theorem supported_outcome_need_not_be_satisfied (c : ScopedStandardContext) :
    ∃ m : StandardsInterface,
      m.assessments.occurred ⟨.justCause, c, .supported⟩ ∧
      ¬ m.satisfied ⟨.justCause, c⟩ := by
  exact ⟨⟨⟨fun _ => True, fun _ => False, by intro a h; exact False.elim h⟩,
    fun _ => False⟩, trivial, id⟩

theorem assessment_not_automatically_accepted :
    ∃ m : AssessmentRecord, ∃ a : StandardAssessment,
      m.occurred a ∧ ¬ m.accepted a := by
  let c : ScopedStandardContext :=
    ⟨⟨⟨⟨"code"⟩, 1⟩, none, none⟩, ⟨"act"⟩, .physical ⟨"p"⟩, ⟨0⟩, .universal⟩
  exact ⟨⟨fun _ => True, fun _ => False, by intro a h; exact False.elim h⟩,
    ⟨.justCause, c, .undetermined⟩, trivial, id⟩
end CanonLaw.Ontology
