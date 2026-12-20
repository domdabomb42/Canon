import CanonLaw.Stage4.AgeAdapters
import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Sources.Identity

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.11 and 118. These are witness-relative subject and representation rules,
not certification that a particular law is currently applicable. -/
namespace CanonLaw.Stage4.SubjectAndRepresentation

open CanonLaw.Ontology

/-- An express age provision supplies its own age condition. Without one,
the seven-completed-years boundary of c.11 applies. Membership and effective
use of reason remain independently supplied factual relations. -/
structure EcclesiasticalLawCase where
  version : VersionId
  ageCase : Pilot97.Case
  person : PhysicalPersonId
  merelyEcclesiastical : Prop
  baptizedInCatholicChurch : PhysicalPersonId → Instant → Prop
  receivedIntoCatholicChurch : PhysicalPersonId → Instant → Prop
  effectiveUseOfReason : PhysicalPersonId → Instant → Prop
  expressAgeCondition : Option (Nat → Prop)
  expresslySetsAgeCondition : VersionId → (Nat → Prop) → Prop
  ageConditionSummaryCoherent : ∀ condition,
    expressAgeCondition = some condition ↔ expresslySetsAgeCondition version condition
  ageConditionSurveyComplete : Prop

def Canon11AgeCondition (c : EcclesiasticalLawCase) (years : Nat) : Prop :=
  match c.expressAgeCondition with
  | none => c.ageConditionSurveyComplete ∧ 7 ≤ years
  | some condition => condition years

def Canon11PersonalScope (c : EcclesiasticalLawCase) : Prop :=
  c.merelyEcclesiastical ∧
  (c.baptizedInCatholicChurch c.person c.ageCase.instant ∨
    c.receivedIntoCatholicChurch c.person c.ageCase.instant) ∧
  c.effectiveUseOfReason c.person c.ageCase.instant ∧
  ∃ years, Pilot97.validatedCompletedYears c.ageCase c.person years ∧
    Canon11AgeCondition c years

theorem canon11_default_seven_year_scope (c : EcclesiasticalLawCase)
    (defaultAge : c.expressAgeCondition = none)
    (survey : c.ageConditionSurveyComplete)
    (ecclesiastical : c.merelyEcclesiastical)
    (member : c.baptizedInCatholicChurch c.person c.ageCase.instant ∨
      c.receivedIntoCatholicChurch c.person c.ageCase.instant)
    (reason : c.effectiveUseOfReason c.person c.ageCase.instant)
    (age : Pilot97.validatedCompletedYears c.ageCase c.person 7) :
    Canon11PersonalScope c := by
  refine ⟨ecclesiastical, member, reason, 7, age, ?_⟩
  simp only [Canon11AgeCondition, defaultAge]
  exact ⟨survey, Nat.le_refl 7⟩

theorem canon11_default_six_year_boundary (c : EcclesiasticalLawCase)
    (defaultAge : c.expressAgeCondition = none)
    (age : Pilot97.validatedCompletedYears c.ageCase c.person 6) :
    ¬ Canon11PersonalScope c := by
  intro scope
  rcases scope.2.2.2 with ⟨years, classified, required⟩
  have same := Pilot97.completed_years_unique c.ageCase c.person 6 years age classified
  rw [← same] at required
  simp [Canon11AgeCondition, defaultAge] at required

theorem canon11_requires_effective_reason (c : EcclesiasticalLawCase)
    (scope : Canon11PersonalScope c) :
    c.effectiveUseOfReason c.person c.ageCase.instant := scope.2.2.1

theorem canon11_no_membership_no_personal_scope (c : EcclesiasticalLawCase)
    (noBaptism : ¬ c.baptizedInCatholicChurch c.person c.ageCase.instant)
    (noReception : ¬ c.receivedIntoCatholicChurch c.person c.ageCase.instant) :
    ¬ Canon11PersonalScope c := by
  intro scope
  cases scope.2.1 with
  | inl baptized => exact noBaptism baptized
  | inr received => exact noReception received

theorem canon11_express_age_condition_controls (c : EcclesiasticalLawCase)
    (condition : Nat → Prop) (express : c.expressAgeCondition = some condition)
    (scope : Canon11PersonalScope c) :
    ∃ years, Pilot97.validatedCompletedYears c.ageCase c.person years ∧
      condition years := by
  rcases scope.2.2.2 with ⟨years, age, qualified⟩
  exact ⟨years, age, by simpa [Canon11AgeCondition, express] using qualified⟩

theorem canon11_express_rule_can_include_six_year_old (c : EcclesiasticalLawCase)
    (condition : Nat → Prop) (express : c.expressAgeCondition = some condition)
    (acceptsSix : condition 6)
    (ecclesiastical : c.merelyEcclesiastical)
    (member : c.baptizedInCatholicChurch c.person c.ageCase.instant ∨
      c.receivedIntoCatholicChurch c.person c.ageCase.instant)
    (reason : c.effectiveUseOfReason c.person c.ageCase.instant)
    (age : Pilot97.validatedCompletedYears c.ageCase c.person 6) :
    Canon11PersonalScope c := by
  refine ⟨ecclesiastical, member, reason, 6, age, ?_⟩
  simpa [Canon11AgeCondition, express] using acceptsSix

/-- Canon 118 distinguishes competence to represent, including the
scope of the envisaged act, from actual exercise in the entity's name. -/
structure RepresentationCase where
  entity : CanonLaw.Stage4.JuridicPersons.Entity
  actor : SubjectId
  act : ActId
  facts : FactualModel
  hasJuridicPersonality : JuridicPersonId → Prop
  recognizedPublicity : JuridicPersonId → CanonLaw.Stage4.JuridicPersons.Publicity → Prop
  universalLawCompetence : JuridicPersonId → SubjectId → ActId → Prop
  particularLawCompetence : JuridicPersonId → SubjectId → ActId → Prop
  statuteCompetence : JuridicPersonId → SubjectId → ActId → Prop
  actsInNameOf : ActId → SubjectId → JuridicPersonId → Prop

def Canon118Representative (c : RepresentationCase) : Prop :=
  c.hasJuridicPersonality c.entity.identity ∧
  c.recognizedPublicity c.entity.identity c.entity.publicity ∧
  match c.entity.publicity with
  | .publicEntity =>
      c.universalLawCompetence c.entity.identity c.actor c.act ∨
      c.particularLawCompetence c.entity.identity c.actor c.act ∨
      c.statuteCompetence c.entity.identity c.actor c.act
  | .privateEntity => c.statuteCompetence c.entity.identity c.actor c.act

def Canon118ActsInName (c : RepresentationCase) : Prop :=
  c.facts.participant c.act c.actor .actor ∧
  c.actsInNameOf c.act c.actor c.entity.identity ∧ Canon118Representative c

theorem public_universal_law_representative (c : RepresentationCase)
    (hPublic : c.entity.publicity = .publicEntity)
    (personality : c.hasJuridicPersonality c.entity.identity)
    (publicity : c.recognizedPublicity c.entity.identity c.entity.publicity)
    (recognized : c.universalLawCompetence c.entity.identity c.actor c.act) :
    Canon118Representative c := by
  exact ⟨personality, publicity, by simp [hPublic, recognized]⟩

theorem public_particular_law_representative (c : RepresentationCase)
    (hPublic : c.entity.publicity = .publicEntity)
    (personality : c.hasJuridicPersonality c.entity.identity)
    (publicity : c.recognizedPublicity c.entity.identity c.entity.publicity)
    (recognized : c.particularLawCompetence c.entity.identity c.actor c.act) :
    Canon118Representative c := by
  exact ⟨personality, publicity, by simp [hPublic, recognized]⟩

theorem public_statute_representative (c : RepresentationCase)
    (hPublic : c.entity.publicity = .publicEntity)
    (personality : c.hasJuridicPersonality c.entity.identity)
    (publicity : c.recognizedPublicity c.entity.identity c.entity.publicity)
    (recognized : c.statuteCompetence c.entity.identity c.actor c.act) :
    Canon118Representative c := by
  exact ⟨personality, publicity, by simp [hPublic, recognized]⟩

theorem private_representation_requires_statute (c : RepresentationCase)
    (hPrivate : c.entity.publicity = .privateEntity)
    (h : Canon118ActsInName c) :
    c.statuteCompetence c.entity.identity c.actor c.act := by
  simpa [hPrivate] using h.2.2.2.2

theorem private_statute_authorizes_act (c : RepresentationCase)
    (hPrivate : c.entity.publicity = .privateEntity)
    (personality : c.hasJuridicPersonality c.entity.identity)
    (publicity : c.recognizedPublicity c.entity.identity c.entity.publicity)
    (statute : c.statuteCompetence c.entity.identity c.actor c.act) :
    Canon118Representative c := by
  exact ⟨personality, publicity, by simpa [hPrivate] using statute⟩

theorem competent_representative_acting_in_name (c : RepresentationCase)
    (authority : Canon118Representative c)
    (participates : c.facts.participant c.act c.actor .actor)
    (inName : c.actsInNameOf c.act c.actor c.entity.identity) :
    Canon118ActsInName c :=
  ⟨participates, inName, authority⟩

theorem private_universal_recognition_alone_insufficient (c : RepresentationCase)
    (hPrivate : c.entity.publicity = .privateEntity)
    (_universal : c.universalLawCompetence c.entity.identity c.actor c.act)
    (noStatute : ¬ c.statuteCompetence c.entity.identity c.actor c.act) :
    ¬ Canon118ActsInName c := by
  intro act
  exact noStatute (private_representation_requires_statute c hPrivate act)

end CanonLaw.Stage4.SubjectAndRepresentation
