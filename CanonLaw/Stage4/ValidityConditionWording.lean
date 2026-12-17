import CanonLaw.Stage4.AdministrativeActs

/-! C.39, local Latin and English witnesses in
`data/processed/reconciled-candidate-inventory.json`. The clause expresses
a necessary textual restriction. It does not say that the indicated words
alone validate an act or establish fulfillment of the condition. -/
namespace CanonLaw.Stage4.ValidityConditionWording

open CanonLaw.Ontology

inductive ConditionalParticle where
  | si | nisi | dummodo | other (word : String)
  deriving DecidableEq

def permitsValidityDesignation : ConditionalParticle → Prop
  | .si | .nisi | .dummodo => True
  | .other _ => False

structure WrittenCondition where
  administrativeAct : AdministrativeActs.SingularAct
  conditionId : String
  particle : ConditionalParticle
  expressedIn : ActId → String → ConditionalParticle → Prop

/-- C.39 supplies this necessary gate for considering a written condition
added for validity. This is not a declaration that the condition is met. -/
def EligibleForValidityDesignationByCanon39 (c : WrittenCondition) : Prop :=
  c.expressedIn c.administrativeAct.identity c.conditionId c.particle ∧
    permitsValidityDesignation c.particle

theorem noncanonical_particle_cannot_qualify (c : WrittenCondition)
    (word : String) (other : c.particle = .other word) :
    ¬ EligibleForValidityDesignationByCanon39 c := by
  intro eligible
  have : permitsValidityDesignation c.particle := eligible.2
  rw [other] at this
  exact this

theorem unexpressed_condition_cannot_qualify (c : WrittenCondition)
    (absent : ¬ c.expressedIn c.administrativeAct.identity
      c.conditionId c.particle) :
    ¬ EligibleForValidityDesignationByCanon39 c := by
  intro eligible
  exact absent eligible.1

theorem all_three_named_particles_pass_the_textual_gate
    (c : WrittenCondition) (expressed : c.expressedIn
      c.administrativeAct.identity c.conditionId c.particle) :
    (c.particle = .si ∨ c.particle = .nisi ∨ c.particle = .dummodo) →
      EligibleForValidityDesignationByCanon39 c := by
  intro particle
  rcases particle with h | h | h
  · exact ⟨expressed, by simp [permitsValidityDesignation, h]⟩
  · exact ⟨expressed, by simp [permitsValidityDesignation, h]⟩
  · exact ⟨expressed, by simp [permitsValidityDesignation, h]⟩

theorem qualifying_text_must_use_named_particle (c : WrittenCondition)
    (eligible : EligibleForValidityDesignationByCanon39 c) :
    c.particle = .si ∨ c.particle = .nisi ∨ c.particle = .dummodo := by
  cases h : c.particle with
  | si => exact Or.inl rfl
  | nisi => exact Or.inr (Or.inl rfl)
  | dummodo => exact Or.inr (Or.inr rfl)
  | other word =>
      have impossible : permitsValidityDesignation (.other word) := by
        rw [← h]
        exact eligible.2
      exact False.elim impossible

end CanonLaw.Stage4.ValidityConditionWording
