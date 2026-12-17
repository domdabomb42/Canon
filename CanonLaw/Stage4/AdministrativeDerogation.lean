import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.CodeTransition
import CanonLaw.BookI.Canon4

/-! C.38, local witness in
`data/processed/reconciled-candidate-inventory.json`. Injury, contrariety
and the express derogating clause are indexed to the same act and operative
matter. The effect is limited to the matter and the identified source. -/
namespace CanonLaw.Stage4.AdministrativeDerogation

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs
open CanonLaw.Stage4.CodeTransition

structure DerogationCase where
  act : SingularAct
  matter : String
  acquiredTitle : Option CanonLaw.BookI.Canon4.Title
  injuresTitle : ActId → String → CanonLaw.BookI.Canon4.Title → Prop
  contraryLaw : Option VersionId
  lawConflict : ActId → String → VersionId → Prop
  contraryCustom : Option CustomId
  approvedCustom : CustomId → Prop
  customConflict : ActId → String → CustomId → Prop
  clause : Option WitnessId
  clauseInAct : ActId → WitnessId → Prop
  expresslyDerogatesMatter : WitnessId → String → Prop
  issuerCompetentForDerogation : SubjectId → String → Prop

def InjuresAcquiredRight (c : DerogationCase) : Prop :=
  ∃ title, c.acquiredTitle = some title ∧
    c.injuresTitle c.act.identity c.matter title

def ContraryToLawOrApprovedCustom (c : DerogationCase) : Prop :=
  (∃ law, c.contraryLaw = some law ∧
    c.lawConflict c.act.identity c.matter law) ∨
  (∃ custom, c.contraryCustom = some custom ∧
    c.approvedCustom custom ∧
    c.customConflict c.act.identity c.matter custom)

def CompetentExpressDerogation (c : DerogationCase) : Prop :=
  ∃ clause, c.clause = some clause ∧
    c.clauseInAct c.act.identity clause ∧
    c.expresslyDerogatesMatter clause c.matter ∧
    c.issuerCompetentForDerogation c.act.issuer c.matter

def UnblockedByCanon38 (c : DerogationCase) : Prop :=
  (¬ InjuresAcquiredRight c ∧ ¬ ContraryToLawOrApprovedCustom c) ∨
  CompetentExpressDerogation c

def EffectByCanon38 (c : DerogationCase) (time : Instant) : Prop :=
  c.act.issuerCompetent ∧ effectTriggered c.act time ∧
    UnblockedByCanon38 c

theorem acquired_right_injury_without_express_clause_blocks_matter
    (c : DerogationCase) (injury : InjuresAcquiredRight c)
    (noClause : c.clause = none) (time : Instant) :
    ¬ EffectByCanon38 c time := by
  intro effect
  rcases effect.2.2 with ⟨noInjury, _⟩ | ⟨clause, selected, _, _, _⟩
  · exact noInjury injury
  · rw [noClause] at selected
    cases selected

theorem express_derogation_must_be_competent
    (c : DerogationCase)
    (injury : InjuresAcquiredRight c)
    (effect : EffectByCanon38 c c.act.issuedAt) :
    c.issuerCompetentForDerogation c.act.issuer c.matter := by
  rcases effect.2.2 with ⟨noInjury, _⟩ | ⟨_, _, _, _, competent⟩
  · exact False.elim (noInjury injury)
  · exact competent

theorem unrelated_clause_does_not_derogate_this_matter
    (c : DerogationCase)
    (noMatchingText : ∀ clause, c.clause = some clause →
      ¬ c.expresslyDerogatesMatter clause c.matter) :
    ¬ CompetentExpressDerogation c := by
  intro ⟨clause, selected, _, text, _⟩
  exact noMatchingText clause selected text

end CanonLaw.Stage4.AdministrativeDerogation
