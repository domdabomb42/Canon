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
  fatherOf : PhysicalPersonId → PhysicalPersonId → Prop
  motherOf : PhysicalPersonId → PhysicalPersonId → Prop
  fatherIsParent : fatherOf father child
  motherIsParent : motherOf mother child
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
  ((∀ other, ¬ c.homes.domicile c.mother other c.birth.occurredAt) ∧
    c.homes.quasiDomicile c.mother place c.birth.occurredAt)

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

structure TransientBirthEvidence where
  parental : ParentalOriginCase
  birthPlace : TerritoryId
  bornIn : EventId → TerritoryId → Prop
  identifiedBirthPlace : bornIn parental.birth.id birthPlace
  fatherTransient : transientAt parental.homes parental.father parental.birth.occurredAt
  motherTransient : transientAt parental.homes parental.mother parental.birth.occurredAt

structure AbandonedFindingEvidence where
  facts : CoherentFacts
  child : PhysicalPersonId
  discovery : Event
  discoveryOccurred : eventCoherent facts discovery
  foundPlace : TerritoryId
  foundIn : EventId → PhysicalPersonId → TerritoryId → Prop
  identifiedFinding : foundIn discovery.id child foundPlace

/-- Neither parentage nor place of birth must be known for the abandoned-child
route, and discovery is not required for the child-of-transients route. -/
structure SpecialOriginCase where
  child : PhysicalPersonId
  facts : CoherentFacts
  childOfTransients : PhysicalPersonId → Prop
  abandoned : PhysicalPersonId → Prop
  acceptsBirthEvidence : TransientBirthEvidence → Prop
  acceptsFindingEvidence : AbandonedFindingEvidence → Prop
  priority : SpecialOriginPriority

def ChildOfTransients (c : SpecialOriginCase) : Prop :=
  c.childOfTransients c.child

inductive OriginByCanon101p2 (c : SpecialOriginCase) :
    TerritoryId → Prop where
  | transients (b : TransientBirthEvidence) : ChildOfTransients c →
      c.acceptsBirthEvidence b →
      b.parental.child = c.child → b.parental.facts = c.facts →
      (¬ c.abandoned c.child ∨
        c.priority = .transientFirst ∨ c.priority = .bothRoutes) →
      OriginByCanon101p2 c b.birthPlace
  | abandoned (f : AbandonedFindingEvidence) : c.abandoned c.child →
      c.acceptsFindingEvidence f →
      f.child = c.child → f.facts = c.facts →
      (¬ ChildOfTransients c ∨
        c.priority = .abandonedFirst ∨ c.priority = .bothRoutes) →
      OriginByCanon101p2 c f.foundPlace

theorem overlapping_special_routes_can_retain_both_places
    (c : SpecialOriginCase)
    (b : TransientBirthEvidence) (f : AbandonedFindingEvidence)
    (transient : ChildOfTransients c) (abandoned : c.abandoned c.child)
    (birthAccepted : c.acceptsBirthEvidence b) (findingAccepted : c.acceptsFindingEvidence f)
    (sameChildBirth : b.parental.child = c.child) (sameFactsBirth : b.parental.facts = c.facts)
    (sameChildFinding : f.child = c.child) (sameFactsFinding : f.facts = c.facts)
    (both : c.priority = .bothRoutes) :
    OriginByCanon101p2 c b.birthPlace ∧
      OriginByCanon101p2 c f.foundPlace :=
  ⟨.transients b transient birthAccepted sameChildBirth sameFactsBirth (Or.inr (Or.inr both)),
    .abandoned f abandoned findingAccepted sameChildFinding sameFactsFinding (Or.inr (Or.inr both))⟩

inductive OriginByCanon101 (c : SpecialOriginCase) :
    TerritoryId → Prop where
  | ordinary (place : TerritoryId) (parental : ParentalOriginCase) :
      parental.child = c.child → parental.facts = c.facts →
      ¬ ChildOfTransients c →
      ¬ c.abandoned c.child →
      OriginByCanon101p1 parental place → OriginByCanon101 c place
  | special (place : TerritoryId) :
      OriginByCanon101p2 c place → OriginByCanon101 c place

theorem abandoned_child_uses_identified_special_route
    (c : SpecialOriginCase) (f : AbandonedFindingEvidence)
    (abandoned : c.abandoned c.child)
    (accepted : c.acceptsFindingEvidence f)
    (sameChild : f.child = c.child) (sameFacts : f.facts = c.facts)
    (route : ¬ ChildOfTransients c ∨ c.priority = .abandonedFirst ∨ c.priority = .bothRoutes) :
    OriginByCanon101 c f.foundPlace :=
  .special f.foundPlace (.abandoned f abandoned accepted sameChild sameFacts route)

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
