import CanonLaw.Stage4.PersonsAndDomicile
import CanonLaw.Stage4.LawPromulgationAndForce

/-! Cc.12–13, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. Binding routes are
conditional on an identified version's force at a place and time. A
person's actual place, home, sustained residence, and traveler or transient
status are kept distinct. No version is certified currently in force. -/
namespace CanonLaw.Stage4.TerritorialLawScope

open CanonLaw.Ontology
open CanonLaw.Stage4.PersonsAndDomicile
open CanonLaw.Stage4.LawPromulgationAndForce

structure TerritorialLawCase where
  law : VersionId
  reach : LawReach
  person : PhysicalPersonId
  time : Instant
  place : TerritoryId
  presentPlace : PhysicalPersonId → Instant → TerritoryId
  actuallyPresent : presentPlace person time = place
  home : PlaceFacts
  presenceMatchesHomeFacts : ∀ p territory t,
    home.presentAt p territory t ↔ presentPlace p t = territory
  lawTerritory : TerritoryId
  issuedFor : VersionId → PhysicalPersonId → Prop
  inForceAt : VersionId → TerritoryId → Instant → Prop
  actualResidence : PhysicalPersonId → TerritoryId → Instant → Prop
  residenceImpliesPresence : ∀ p territory t,
    actualResidence p territory t → presentPlace p t = territory
  residenceMatchesHomeFacts : ∀ p territory t,
    actualResidence p territory t ↔ home.resides p territory t
  personallyDirected : VersionId → Prop
  evidentPersonal : Option VersionId
  identifiesPersonalException : VersionId → VersionId → Prop
  personalRequiresEvidence : personallyDirected law →
    ∃ witness, identifiesPersonalException witness law
  evidenceEstablishesPersonal : ∀ witness,
    identifiesPersonalException witness law → personallyDirected law
  exceptionSurveyComplete : Prop
  transgressionPrejudicesTerritory : VersionId → PhysicalPersonId → TerritoryId → Instant → Prop
  publicOrder : VersionId → Prop
  actFormalities : VersionId → Prop
  immovableIn : VersionId → TerritoryId → Prop

def BoundByCanon12p1 (c : TerritorialLawCase) : Prop :=
  c.reach = .universal ∧ c.issuedFor c.law c.person ∧
  c.inForceAt c.law c.place c.time

theorem universal_law_binds_its_intended_subject_where_in_force
    (c : TerritorialLawCase)
    (universal : c.reach = .universal)
    (subject : c.issuedFor c.law c.person)
    (force : c.inForceAt c.law c.place c.time) :
    BoundByCanon12p1 c := ⟨universal, subject, force⟩

theorem universal_law_does_not_bind_a_person_outside_its_subject_scope
    (c : TerritorialLawCase)
    (notSubject : ¬ c.issuedFor c.law c.person) :
    ¬ BoundByCanon12p1 c :=
  fun bound => notSubject bound.2.1

def ExemptByCanon12p2 (c : TerritorialLawCase) : Prop :=
  c.reach = .universal ∧
  ¬ c.inForceAt c.law c.place c.time

def BoundByCanon12p3 (c : TerritorialLawCase) : Prop :=
  c.reach = .particular ∧ c.issuedFor c.law c.person ∧
  (c.home.domicile c.person c.lawTerritory c.time ∨
    c.home.quasiDomicile c.person c.lawTerritory c.time) ∧
  c.actualResidence c.person c.lawTerritory c.time ∧
  c.inForceAt c.law c.lawTerritory c.time

def TerritorialPresumptionByCanon13p1
    (c : TerritorialLawCase) : Prop :=
  c.reach = .particular ∧ c.exceptionSurveyComplete ∧
  ¬ (∃ witness, c.identifiesPersonalException witness c.law)

theorem presumed_territorial_law_is_not_established_personal
    (c : TerritorialLawCase)
    (territorial : TerritorialPresumptionByCanon13p1 c) :
    ¬ c.personallyDirected c.law :=
  fun personal => by
    rcases c.personalRequiresEvidence personal with ⟨witness, identifies⟩
    exact territorial.2.2 ⟨witness, identifies⟩

/-- Contrary evidence defeats the territorial presumption independently of
    whether it has been selected into the summary field. -/
theorem personal_evidence_blocks_territorial_presumption
    (c : TerritorialLawCase) (witness : VersionId)
    (identifies : c.identifiesPersonalException witness c.law) :
    ¬ TerritorialPresumptionByCanon13p1 c := by
  intro territorial
  exact territorial.2.2 ⟨witness, identifies⟩

def TravelerAtDestination (c : TerritorialLawCase) : Prop :=
  travelerAt c.home c.person c.place c.time

def TerritorialLawCase.harmInHomeTerritory (c : TerritorialLawCase)
    (law : VersionId) (person : PhysicalPersonId) (territory : TerritoryId) : Prop :=
  c.transgressionPrejudicesTerritory law person territory c.time

def TravelerOwnLawExceptionByCanon13n1
    (c : TerritorialLawCase) : Prop :=
  c.reach = .particular ∧
  c.place ≠ c.lawTerritory ∧
  TravelerAtDestination c ∧
  (c.home.domicile c.person c.lawTerritory c.time ∨
    c.home.quasiDomicile c.person c.lawTerritory c.time) ∧
  (c.harmInHomeTerritory c.law c.person c.lawTerritory ∨
    c.personallyDirected c.law)

def TravelerDestinationLawExceptionByCanon13n2
    (c : TerritorialLawCase) : Prop :=
  c.reach = .particular ∧ c.place = c.lawTerritory ∧
  TravelerAtDestination c ∧
  (c.publicOrder c.law ∨ c.actFormalities c.law ∨
    c.immovableIn c.law c.place)

def BoundTravelerByCanon13n1 (c : TerritorialLawCase) : Prop :=
  TravelerOwnLawExceptionByCanon13n1 c ∧
  c.issuedFor c.law c.person ∧
  c.inForceAt c.law c.lawTerritory c.time

def BoundTravelerByCanon13n2 (c : TerritorialLawCase) : Prop :=
  TravelerDestinationLawExceptionByCanon13n2 c ∧
  c.issuedFor c.law c.person ∧
  c.inForceAt c.law c.place c.time

def BoundTransientByCanon13p3 (c : TerritorialLawCase) : Prop :=
  transientAt c.home c.person c.time ∧
  c.inForceAt c.law c.place c.time ∧
  c.issuedFor c.law c.person

theorem universal_law_without_local_force_does_not_bind_by_canon12
    (c : TerritorialLawCase)
    (noLocalForce : ¬ c.inForceAt c.law c.place c.time) :
    ¬ BoundByCanon12p1 c :=
  fun bound => noLocalForce bound.2.2

theorem canon12_particular_binding_requires_presence_in_law_territory
    (c : TerritorialLawCase) (bound : BoundByCanon12p3 c) :
    c.place = c.lawTerritory := by
  have present := c.residenceImpliesPresence c.person c.lawTerritory
    c.time bound.2.2.2.1
  exact c.actuallyPresent.symm.trans present

theorem traveler_absent_from_home_needs_harm_or_personal_law
    (c : TerritorialLawCase)
    (noHarm : ¬ c.harmInHomeTerritory c.law c.person c.lawTerritory)
    (notPersonal : ¬ c.personallyDirected c.law) :
    ¬ BoundTravelerByCanon13n1 c := by
  intro bound
  rcases bound.1.2.2.2.2 with harm | personal
  · exact noHarm harm
  · exact notPersonal personal

theorem traveler_own_law_requires_home_in_law_territory
    (c : TerritorialLawCase) (bound : BoundTravelerByCanon13n1 c) :
    c.home.domicile c.person c.lawTerritory c.time ∨
      c.home.quasiDomicile c.person c.lawTerritory c.time :=
  bound.1.2.2.2.1

theorem ordinary_destination_law_does_not_bind_traveler_by_canon13
    (c : TerritorialLawCase)
    (noOrder : ¬ c.publicOrder c.law)
    (noFormality : ¬ c.actFormalities c.law)
    (noImmovable : ¬ c.immovableIn c.law c.place) :
    ¬ BoundTravelerByCanon13n2 c := by
  intro bound
  rcases bound.1.2.2.2 with order | formality | immovable
  · exact noOrder order
  · exact noFormality formality
  · exact noImmovable immovable

theorem traveler_without_either_listed_exception_is_unbound_by_canon13p2
    (c : TerritorialLawCase)
    (noHomeHarm : ¬ c.harmInHomeTerritory c.law c.person c.lawTerritory)
    (notPersonal : ¬ c.personallyDirected c.law)
    (noPublicOrder : ¬ c.publicOrder c.law)
    (noFormality : ¬ c.actFormalities c.law)
    (noImmovable : ¬ c.immovableIn c.law c.place) :
    ¬ (BoundTravelerByCanon13n1 c ∨ BoundTravelerByCanon13n2 c) := by
  intro bound
  rcases bound with ownLaw | destinationLaw
  · exact (traveler_absent_from_home_needs_harm_or_personal_law
      c noHomeHarm notPersonal) ownLaw
  · exact (ordinary_destination_law_does_not_bind_traveler_by_canon13
      c noPublicOrder noFormality noImmovable) destinationLaw

theorem traveler_home_and_destination_exception_routes_are_disjoint
    (c : TerritorialLawCase) :
    ¬ (TravelerOwnLawExceptionByCanon13n1 c ∧
      TravelerDestinationLawExceptionByCanon13n2 c) := by
  intro both
  exact both.1.2.1 both.2.2.1

theorem transient_with_local_force_and_subject_scope_is_bound
    (c : TerritorialLawCase)
    (transient : transientAt c.home c.person c.time)
    (force : c.inForceAt c.law c.place c.time)
    (subject : c.issuedFor c.law c.person) :
    BoundTransientByCanon13p3 c := ⟨transient, force, subject⟩

end CanonLaw.Stage4.TerritorialLawScope
