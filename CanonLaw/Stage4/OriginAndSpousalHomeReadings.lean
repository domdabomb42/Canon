import CanonLaw.Stage4.DomicileDerivation

/-! C.101 §§1–2 and c.104, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. The witnesses do not
settle priority among mixed parental homes, overlap between transient and
abandoned-child routes, or mixed domicile and quasi-domicile spouses. These
alternatives are explicit parameters. No unique origin is inferred when
several qualifying home relationships exist. -/
namespace CanonLaw.Stage4.OriginAndSpousalHomeReadings

open CanonLaw.Ontology
open CanonLaw.Stage4.PersonsAndDomicile
open CanonLaw.Stage4.DomicileDerivation

inductive ParentPriority where | commonQuasiFirst | maternalDivergenceFirst
  deriving DecidableEq

structure ParentalOriginCase where
  facts : CoherentFacts
  homes : PlaceFacts
  child : PhysicalPersonId
  father : PhysicalPersonId
  mother : PhysicalPersonId
  distinctParents : father ≠ mother
  birth : Event
  birthOccurred : eventCoherent facts birth
  bornTo : EventId → PhysicalPersonId → Prop
  identifiedChild : bornTo birth.id child
  parentOf : PhysicalPersonId → PhysicalPersonId → Prop
  fatherIsParent : parentOf father child
  motherIsParent : parentOf mother child
  priority : ParentPriority

def CommonDomicile (c : ParentalOriginCase)
    (place : TerritoryId) : Prop :=
  c.homes.domicile c.father place c.birth.occurredAt ∧
  c.homes.domicile c.mother place c.birth.occurredAt

def CommonQuasiDomicile (c : ParentalOriginCase)
    (place : TerritoryId) : Prop :=
  c.homes.quasiDomicile c.father place c.birth.occurredAt ∧
  c.homes.quasiDomicile c.mother place c.birth.occurredAt

def MaternalHome (c : ParentalOriginCase)
    (place : TerritoryId) : Prop :=
  c.homes.domicile c.mother place c.birth.occurredAt ∨
  c.homes.quasiDomicile c.mother place c.birth.occurredAt

def DivergentParentalDomiciles (c : ParentalOriginCase) : Prop :=
  ∃ fatherPlace motherPlace,
    fatherPlace ≠ motherPlace ∧
    c.homes.domicile c.father fatherPlace c.birth.occurredAt ∧
    c.homes.domicile c.mother motherPlace c.birth.occurredAt

inductive OriginByCanon101p1 (c : ParentalOriginCase) :
    TerritoryId → Prop where
  | sharedDomicile (place : TerritoryId) : CommonDomicile c place →
      OriginByCanon101p1 c place
  | sharedQuasi (place : TerritoryId) :
      (∀ p, ¬ CommonDomicile c p) →
      (c.priority = .commonQuasiFirst ∨
        ¬ DivergentParentalDomiciles c) →
      CommonQuasiDomicile c place → OriginByCanon101p1 c place
  | maternal (place : TerritoryId) :
      (∀ p, ¬ CommonDomicile c p) →
      (c.priority = .maternalDivergenceFirst ∧
        DivergentParentalDomiciles c ∨
        ∀ p, ¬ CommonQuasiDomicile c p) →
      MaternalHome c place → OriginByCanon101p1 c place

theorem shared_domicile_is_origin_under_either_priority
    (c : ParentalOriginCase) (place : TerritoryId)
    (shared : CommonDomicile c place) :
    OriginByCanon101p1 c place := .sharedDomicile place shared

theorem maternal_divergence_reading_blocks_shared_quasi_route
    (c : ParentalOriginCase)
    (priority : c.priority = .maternalDivergenceFirst)
    (different : DivergentParentalDomiciles c)
    (place : TerritoryId) :
    ¬ ((c.priority = .commonQuasiFirst ∨
      ¬ DivergentParentalDomiciles c) ∧ CommonQuasiDomicile c place) := by
  intro ⟨choice, _⟩
  rcases choice with choice | noDivergence
  · rw [priority] at choice
    cases choice
  · exact noDivergence different

inductive SpecialOriginPriority where
  | transientFirst | abandonedFirst | bothRoutes
  deriving DecidableEq

structure SpecialOriginCase where
  parental : ParentalOriginCase
  birthPlace : TerritoryId
  bornIn : EventId → TerritoryId → Prop
  identifiedBirthPlace : bornIn parental.birth.id birthPlace
  discovery : Event
  discoveryOccurred : eventCoherent parental.facts discovery
  foundPlace : TerritoryId
  foundIn : EventId → PhysicalPersonId → TerritoryId → Prop
  identifiedFinding : foundIn discovery.id parental.child foundPlace
  abandoned : PhysicalPersonId → Prop
  priority : SpecialOriginPriority

def ChildOfTransients (c : SpecialOriginCase) : Prop :=
  transientAt c.parental.homes c.parental.father
    c.parental.birth.occurredAt ∧
  transientAt c.parental.homes c.parental.mother
    c.parental.birth.occurredAt

inductive OriginByCanon101p2 (c : SpecialOriginCase) :
    TerritoryId → Prop where
  | transients : ChildOfTransients c →
      (¬ c.abandoned c.parental.child ∨
        c.priority = .transientFirst ∨ c.priority = .bothRoutes) →
      OriginByCanon101p2 c c.birthPlace
  | abandoned : c.abandoned c.parental.child →
      (¬ ChildOfTransients c ∨
        c.priority = .abandonedFirst ∨ c.priority = .bothRoutes) →
      OriginByCanon101p2 c c.foundPlace

theorem overlapping_special_routes_can_retain_both_places
    (c : SpecialOriginCase)
    (transient : ChildOfTransients c)
    (abandoned : c.abandoned c.parental.child)
    (both : c.priority = .bothRoutes) :
    OriginByCanon101p2 c c.birthPlace ∧
      OriginByCanon101p2 c c.foundPlace :=
  ⟨.transients transient (Or.inr (Or.inr both)),
    .abandoned abandoned (Or.inr (Or.inr both))⟩

inductive OriginByCanon101 (c : SpecialOriginCase) :
    TerritoryId → Prop where
  | ordinary (place : TerritoryId) :
      ¬ ChildOfTransients c →
      ¬ c.abandoned c.parental.child →
      OriginByCanon101p1 c.parental place →
      OriginByCanon101 c place
  | special (place : TerritoryId) :
      OriginByCanon101p2 c place → OriginByCanon101 c place

theorem abandoned_child_uses_identified_special_route
    (c : SpecialOriginCase)
    (abandoned : c.abandoned c.parental.child)
    (notTransient : ¬ ChildOfTransients c) :
    OriginByCanon101 c c.foundPlace :=
  .special c.foundPlace (.abandoned abandoned (Or.inl notTransient))

inductive CommonHomeReading where | sameKind | eitherKind
  deriving DecidableEq

structure SpousalHomeReadingCase where
  spouses : SpousesHomeCase
  reading : CommonHomeReading

def CommonHomeByCanon104 (c : SpousalHomeReadingCase)
    (place : TerritoryId) : Prop :=
  match c.reading with
  | .sameKind =>
      (c.spouses.facts.domicile c.spouses.spouseOne place c.spouses.instant ∧
        c.spouses.facts.domicile c.spouses.spouseTwo place c.spouses.instant) ∨
      (c.spouses.facts.quasiDomicile c.spouses.spouseOne place c.spouses.instant ∧
        c.spouses.facts.quasiDomicile c.spouses.spouseTwo place c.spouses.instant)
  | .eitherKind =>
      hasHomeAt c.spouses.facts c.spouses.spouseOne place c.spouses.instant ∧
      hasHomeAt c.spouses.facts c.spouses.spouseTwo place c.spouses.instant

def CommonHomeDutySatisfiedByCanon104
    (c : SpousalHomeReadingCase) : Prop :=
  Canon104CommonHomeDuty c.spouses →
    ∃ place, CommonHomeByCanon104 c place

theorem legitimate_separation_does_not_require_shared_factual_home
    (c : SpousalHomeReadingCase)
    (separated : c.spouses.legitimateSeparation) :
    CommonHomeDutySatisfiedByCanon104 c := by
  intro duty
  exact False.elim (by
    unfold Canon104CommonHomeDuty at duty
    exact duty.1 separated)

theorem same_kind_common_home_is_common_on_either_kind_reading
    (c : SpousalHomeReadingCase) (place : TerritoryId)
    (same : CommonHomeByCanon104 { c with reading := .sameKind } place) :
    CommonHomeByCanon104 { c with reading := .eitherKind } place := by
  rcases same with ⟨first, second⟩ | ⟨first, second⟩
  · exact ⟨Or.inl first, Or.inl second⟩
  · exact ⟨Or.inr first, Or.inr second⟩

end CanonLaw.Stage4.OriginAndSpousalHomeReadings
