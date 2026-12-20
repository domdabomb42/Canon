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
  acquiredRightOfAnother : CanonLaw.BookI.Canon4.Title → Prop
  injuresTitle : ActId → String → CanonLaw.BookI.Canon4.Title → Prop
  contraryLaw : Option VersionId
  lawConflict : ActId → String → VersionId → Prop
  contraryCustom : Option CustomId
  approvedCustom : CustomId → Prop
  customConflict : ActId → String → CustomId → Prop
  clause : Option WitnessId
  clauseInAct : ActId → WitnessId → Prop
  expresslyDerogatesMatter : WitnessId → String → Prop
  expresslyDerogatesTitle : WitnessId → CanonLaw.BookI.Canon4.Title → Prop
  expresslyDerogatesLaw : WitnessId → VersionId → Prop
  expresslyDerogatesCustom : WitnessId → CustomId → Prop
  issuerCompetentForDerogation : SubjectId → String → Prop

def InjuresAcquiredRight (c : DerogationCase) : Prop :=
  ∃ title, c.acquiredRightOfAnother title ∧
    c.injuresTitle c.act.identity c.matter title

def ContraryToLawOrApprovedCustom (c : DerogationCase) : Prop :=
  (∃ law, c.lawConflict c.act.identity c.matter law) ∨
  (∃ custom, c.approvedCustom custom ∧
    c.customConflict c.act.identity c.matter custom)

def ExpressClauseForMatter (c : DerogationCase) (clause : WitnessId) : Prop :=
  c.clauseInAct c.act.identity clause ∧ c.expresslyDerogatesMatter clause c.matter

/-- Every applicable injury or conflict must be covered by an express
    derogating clause added to this act by a competent authority. -/
def CompetentExpressDerogation (c : DerogationCase) : Prop :=
  c.issuerCompetentForDerogation c.act.issuer c.matter ∧
  (∃ clause, ExpressClauseForMatter c clause) ∧
  (∀ title, c.acquiredRightOfAnother title →
    c.injuresTitle c.act.identity c.matter title →
    ∃ clause, ExpressClauseForMatter c clause ∧ c.expresslyDerogatesTitle clause title) ∧
  (∀ law, c.lawConflict c.act.identity c.matter law →
    ∃ clause, ExpressClauseForMatter c clause ∧ c.expresslyDerogatesLaw clause law) ∧
  (∀ custom, c.approvedCustom custom → c.customConflict c.act.identity c.matter custom →
    ∃ clause, ExpressClauseForMatter c clause ∧ c.expresslyDerogatesCustom clause custom)

def UnblockedByCanon38 (c : DerogationCase) : Prop :=
  (¬ InjuresAcquiredRight c ∧ ¬ ContraryToLawOrApprovedCustom c) ∨
  CompetentExpressDerogation c

def EffectByCanon38 (c : DerogationCase) (time : Instant) : Prop :=
  c.act.issuerCompetent ∧ effectTriggered c.act time ∧
    UnblockedByCanon38 c

theorem acquired_right_injury_without_express_clause_blocks_matter
    (c : DerogationCase) (injury : InjuresAcquiredRight c)
    (noClause : ∀ clause, ¬ c.clauseInAct c.act.identity clause)
    (time : Instant) : ¬ EffectByCanon38 c time := by
  intro effect
  rcases effect.2.2 with ⟨noInjury, _⟩ | derogation
  · exact noInjury injury
  · rcases derogation.2.1 with ⟨clause, inAct, _⟩
    exact noClause clause inAct

theorem express_derogation_must_be_competent
    (c : DerogationCase)
    (injury : InjuresAcquiredRight c)
    (effect : EffectByCanon38 c c.act.issuedAt) :
    c.issuerCompetentForDerogation c.act.issuer c.matter := by
  rcases effect.2.2 with ⟨noInjury, _⟩ | derogation
  · exact False.elim (noInjury injury)
  · exact derogation.1

theorem unrelated_clause_does_not_derogate_this_matter
    (c : DerogationCase)
    (noMatchingText : ∀ clause, c.clauseInAct c.act.identity clause →
      ¬ c.expresslyDerogatesMatter clause c.matter) :
    ¬ CompetentExpressDerogation c := by
  intro derogation
  rcases derogation.2.1 with ⟨clause, inAct, text⟩
  exact noMatchingText clause inAct text

theorem unaddressed_law_conflict_blocks_matter
    (c : DerogationCase) (law : VersionId) (time : Instant)
    (conflict : c.lawConflict c.act.identity c.matter law)
    (noDerogation : ∀ clause, ExpressClauseForMatter c clause →
      ¬ c.expresslyDerogatesLaw clause law) :
    ¬ EffectByCanon38 c time := by
  intro effect
  rcases effect.2.2 with ⟨_, noConflict⟩ | derogation
  · exact noConflict (Or.inl ⟨law, conflict⟩)
  · rcases derogation.2.2.2.1 law conflict with ⟨clause, inMatter, specific⟩
    exact noDerogation clause inMatter specific

end CanonLaw.Stage4.AdministrativeDerogation
