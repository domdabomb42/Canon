import CanonLaw.Stage4.DispensationAuthorityAndLimits

/-! C.90 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Cause assessment is
indexed to the identified dispensation. `unknown` and an adjudicated doubt
about sufficiency are distinct; neither is silently treated as insufficiency. -/
namespace CanonLaw.Stage4.DispensationCause

open CanonLaw.Ontology

inductive CauseAssessment where
  | sufficient | insufficient | doubtOfSufficiency | unknown
  deriving DecidableEq

structure CauseCase where
  matter : DispensationAuthorityAndLimits.DispensationMatter
  ecclesiasticalLaw : matter.merelyEcclesiastical matter.law
  assessment : ActId → Instant → CauseAssessment
  consideredCircumstances : ActId → Instant → Prop
  consideredLawGravity : ActId → VersionId → Instant → Prop
  sufficientRequiresConsideration :
    assessment matter.proposedAct.identity matter.proposedAct.issuedAt = .sufficient →
      consideredCircumstances matter.proposedAct.identity matter.proposedAct.issuedAt ∧
        consideredLawGravity matter.proposedAct.identity matter.law matter.proposedAct.issuedAt
  doubtRequiresConsideration :
    assessment matter.proposedAct.identity matter.proposedAct.issuedAt = .doubtOfSufficiency →
      consideredCircumstances matter.proposedAct.identity matter.proposedAct.issuedAt ∧
        consideredLawGravity matter.proposedAct.identity matter.law matter.proposedAct.issuedAt
  issuerIsLegislatorOrSuperior : SubjectId → VersionId → Instant → Prop

def JustReasonableCauseAssessed (c : CauseCase) : Prop :=
  c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .sufficient ∧
    c.consideredCircumstances c.matter.proposedAct.identity c.matter.proposedAct.issuedAt ∧
    c.consideredLawGravity c.matter.proposedAct.identity c.matter.law c.matter.proposedAct.issuedAt

/-- The explicit insufficient-cause branch of §1. A separate assessment
of law gravity and circumstances is required for a positive cause judgment. -/
inductive IllicitForInsufficientCauseByCanon90p1 (c : CauseCase) : Prop where
  | insufficient :
      c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .insufficient →
      IllicitForInsufficientCauseByCanon90p1 c

inductive InvalidForInsufficientCauseByCanon90p1 (c : CauseCase) : Prop where
  | ordinaryIssuer :
      c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .insufficient →
      ¬ c.issuerIsLegislatorOrSuperior
        c.matter.proposedAct.issuer c.matter.law c.matter.proposedAct.issuedAt →
      InvalidForInsufficientCauseByCanon90p1 c

/-- This is the c.90 cause-specific route, not a judgment about granting
authority or independent invalidity or illicitness grounds. -/
inductive ValidAndLicitUnderDoubtByCanon90p2 (c : CauseCase) : Prop where
  | establishedDoubt :
      c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .doubtOfSufficiency →
      ValidAndLicitUnderDoubtByCanon90p2 c

theorem insufficient_cause_by_other_issuer_is_illicit_and_invalid
    (c : CauseCase)
    (insufficient : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .insufficient)
    (otherIssuer : ¬ c.issuerIsLegislatorOrSuperior
      c.matter.proposedAct.issuer c.matter.law c.matter.proposedAct.issuedAt) :
    IllicitForInsufficientCauseByCanon90p1 c ∧
      InvalidForInsufficientCauseByCanon90p1 c :=
  ⟨.insufficient insufficient, .ordinaryIssuer insufficient otherIssuer⟩

theorem legislator_exception_removes_this_invalidity_route_only
    (c : CauseCase)
    (legislator : c.issuerIsLegislatorOrSuperior
      c.matter.proposedAct.issuer c.matter.law c.matter.proposedAct.issuedAt) :
    ¬ InvalidForInsufficientCauseByCanon90p1 c := by
  intro invalid
  cases invalid with
  | ordinaryIssuer _ notLegislator => exact notLegislator legislator

theorem adjudicated_doubt_gives_valid_and_licit_canon90_route
    (c : CauseCase)
    (doubt : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt =
      .doubtOfSufficiency) :
    ValidAndLicitUnderDoubtByCanon90p2 c :=
  .establishedDoubt doubt

theorem unknown_cause_does_not_create_insufficient_cause_finding
    (c : CauseCase)
    (unknown : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .unknown) :
    ¬ IllicitForInsufficientCauseByCanon90p1 c ∧
      ¬ ValidAndLicitUnderDoubtByCanon90p2 c := by
  constructor
  · intro insufficient
    cases insufficient with
    | insufficient h => rw [unknown] at h; cases h
  · intro doubt
    cases doubt with
    | establishedDoubt h => rw [unknown] at h; cases h

theorem sufficient_cause_requires_both_contextual_considerations
    (c : CauseCase)
    (assessed : JustReasonableCauseAssessed c) :
    c.consideredCircumstances c.matter.proposedAct.identity c.matter.proposedAct.issuedAt ∧
      c.consideredLawGravity c.matter.proposedAct.identity c.matter.law c.matter.proposedAct.issuedAt :=
  ⟨assessed.2.1, assessed.2.2⟩

theorem sufficient_status_in_coherent_assessment_includes_context
    (c : CauseCase)
    (sufficient : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .sufficient) :
    JustReasonableCauseAssessed c := by
  exact ⟨sufficient, (c.sufficientRequiresConsideration sufficient).1,
    (c.sufficientRequiresConsideration sufficient).2⟩

end CanonLaw.Stage4.DispensationCause
