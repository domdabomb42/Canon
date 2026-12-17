import CanonLaw.Stage4.DecreesAndPrecepts

/-! Cc.52–53, local witness in
`data/processed/reconciled-candidate-inventory.json`. These are rules for
the identified decree and matter. They do not certify promulgation,
communication, or applicability of a legislative version. -/
namespace CanonLaw.Stage4.DecreeScopeAndPriority

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

def decreeMatter :
    DecreesAndPrecepts.DecreeContent → String
  | .decision matter | .provision matter => matter

structure DecreeScopeModel where
  decree : DecreesAndPrecepts.DecreeCase
  decides : ActId → String → Prop
  addressedTo : ActId → SubjectId → Prop
  effectiveAt : ActId → Instant → Prop
  otherwiseEvident : ActId → SubjectId → TerritoryId → Prop
  identifiedContent : decides decree.act.identity (decreeMatter decree.content)

/-- The c.52 scope is a necessary limit on the decree's force. -/
def WithinCanon52Scope (m : DecreeScopeModel)
    (matter : String) (person : SubjectId) : Prop :=
  m.decides m.decree.act.identity matter ∧
    m.addressedTo m.decree.act.identity person

/-- Given an independently established effect time, the c.52 default
obligates the named addressee at any territory without an evident exception. -/
def Canon52DefaultObligationAt (m : DecreeScopeModel)
    (matter : String) (person : SubjectId) (place : TerritoryId)
    (time : Instant) : Prop :=
  m.effectiveAt m.decree.act.identity time ∧
    WithinCanon52Scope m matter person ∧
    ¬ m.otherwiseEvident m.decree.act.identity person place

theorem decree_does_not_bind_unaddressed_person (m : DecreeScopeModel)
    (matter : String) (person : SubjectId) (place : TerritoryId)
    (time : Instant)
    (unaddressed : ¬ m.addressedTo m.decree.act.identity person) :
    ¬ Canon52DefaultObligationAt m matter person place time := by
  intro bound
  exact unaddressed bound.2.1.2

theorem decree_does_not_bind_undecided_matter (m : DecreeScopeModel)
    (matter : String) (person : SubjectId) (place : TerritoryId)
    (time : Instant)
    (undecided : ¬ m.decides m.decree.act.identity matter) :
    ¬ Canon52DefaultObligationAt m matter person place time := by
  intro bound
  exact undecided bound.2.1.1

theorem addressed_person_bound_everywhere_absent_exception
    (m : DecreeScopeModel) (matter : String) (person : SubjectId)
    (time : Instant)
    (effect : m.effectiveAt m.decree.act.identity time)
    (decided : m.decides m.decree.act.identity matter)
    (addressed : m.addressedTo m.decree.act.identity person)
    (noException : ∀ place,
      ¬ m.otherwiseEvident m.decree.act.identity person place) :
    ∀ place, Canon52DefaultObligationAt m matter person place time := by
  intro place
  exact ⟨effect, ⟨decided, addressed⟩, noException place⟩

inductive DecreeBreadth where | particular | general deriving DecidableEq
inductive PreferredDecree where | first | second deriving DecidableEq

structure ContraryDecrees where
  first : SingularAct
  second : SingularAct
  firstIsDecree : first.kind = .decree
  secondIsDecree : second.kind = .decree
  breadth : ActId → DecreeBreadth
  specificallyExpresses : ActId → String → Prop
  contraryOn : ActId → ActId → String → Prop

/-- Preference is matter-specific. The later-time rule applies only to
decrees of equal breadth; the particular-over-general rule requires the
matter to be specifically expressed by the particular decree. -/
inductive PriorityByCanon53 (c : ContraryDecrees) (matter : String) :
    PreferredDecree → Prop where
  | firstParticular :
      c.breadth c.first.identity = .particular →
      c.breadth c.second.identity = .general →
      c.specificallyExpresses c.first.identity matter →
      c.contraryOn c.first.identity c.second.identity matter →
      PriorityByCanon53 c matter .first
  | secondParticular :
      c.breadth c.second.identity = .particular →
      c.breadth c.first.identity = .general →
      c.specificallyExpresses c.second.identity matter →
      c.contraryOn c.second.identity c.first.identity matter →
      PriorityByCanon53 c matter .second
  | firstLater :
      c.breadth c.first.identity = c.breadth c.second.identity →
      c.second.issuedAt.tick < c.first.issuedAt.tick →
      c.contraryOn c.first.identity c.second.identity matter →
      PriorityByCanon53 c matter .first
  | secondLater :
      c.breadth c.first.identity = c.breadth c.second.identity →
      c.first.issuedAt.tick < c.second.issuedAt.tick →
      c.contraryOn c.second.identity c.first.identity matter →
      PriorityByCanon53 c matter .second

theorem specifically_expressed_particular_precedes_general
    (c : ContraryDecrees) (matter : String)
    (firstParticular : c.breadth c.first.identity = .particular)
    (secondGeneral : c.breadth c.second.identity = .general)
    (expressed : c.specificallyExpresses c.first.identity matter)
    (contrary : c.contraryOn c.first.identity c.second.identity matter) :
    PriorityByCanon53 c matter .first :=
  .firstParticular firstParticular secondGeneral expressed contrary

theorem equally_general_later_decree_modifies_earlier_on_conflict
    (c : ContraryDecrees) (matter : String)
    (firstGeneral : c.breadth c.first.identity = .general)
    (secondGeneral : c.breadth c.second.identity = .general)
    (later : c.first.issuedAt.tick < c.second.issuedAt.tick)
    (contrary : c.contraryOn c.second.identity c.first.identity matter) :
    PriorityByCanon53 c matter .second :=
  .secondLater (by rw [firstGeneral, secondGeneral]) later contrary

theorem particular_priority_does_not_depend_on_issuance_order
    (c : ContraryDecrees) (matter : String)
    (firstParticular : c.breadth c.first.identity = .particular)
    (secondGeneral : c.breadth c.second.identity = .general)
    (expressed : c.specificallyExpresses c.first.identity matter)
    (contrary : c.contraryOn c.first.identity c.second.identity matter)
    (_laterGeneral : c.first.issuedAt.tick < c.second.issuedAt.tick) :
    PriorityByCanon53 c matter .first :=
  .firstParticular firstParticular secondGeneral expressed contrary

theorem no_contrariety_means_no_canon53_priority
    (c : ContraryDecrees) (matter : String)
    (noFirstContrary : ¬ c.contraryOn c.first.identity c.second.identity matter)
    (noSecondContrary : ¬ c.contraryOn c.second.identity c.first.identity matter) :
    ¬ PriorityByCanon53 c matter .first ∧
      ¬ PriorityByCanon53 c matter .second := by
  constructor
  · intro h
    cases h with
    | firstParticular _ _ _ contrary => exact noFirstContrary contrary
    | firstLater _ _ contrary => exact noFirstContrary contrary
  · intro h
    cases h with
    | secondParticular _ _ _ contrary => exact noSecondContrary contrary
    | secondLater _ _ contrary => exact noSecondContrary contrary

end CanonLaw.Stage4.DecreeScopeAndPriority
