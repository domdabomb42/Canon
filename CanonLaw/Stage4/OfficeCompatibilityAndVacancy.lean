import CanonLaw.Stage4.Offices

/-! Cc.152–153, local witness in
`data/processed/reconciled-candidate-inventory.json`. Concurrent office
fulfillment, vacancy at provision, fixed-term anticipation, and promises are
separate questions. -/
namespace CanonLaw.Stage4.OfficeCompatibilityAndVacancy

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

structure JointOfficeCase where
  facts : FactualModel
  person : PhysicalPersonId
  first : OfficeDefinition
  second : OfficeDefinition
  different : first.identity ≠ second.identity
  firstConferral : ActId
  secondConferral : ActId
  firstConferredTo : ActId → PhysicalPersonId → OfficeId → Prop
  secondConferredTo : ActId → PhysicalPersonId → OfficeId → Prop
  firstActual : firstConferredTo firstConferral person first.identity
  secondActual : secondConferredTo secondConferral person second.identity
  assessment : Instant
  firstHeld : facts.officeHeld person first.identity assessment
  secondHeld : facts.officeHeld person second.identity assessment
  canFulfillTogether : PhysicalPersonId → OfficeId → OfficeId → Instant → Prop
  officeConflictSound : first.incompatibleWith second.identity →
    ¬ canFulfillTogether person first.identity second.identity assessment

def ProhibitedJointConferralByCanon152 (c : JointOfficeCase) : Prop :=
  ¬ c.canFulfillTogether c.person c.first.identity c.second.identity
    c.assessment

theorem declared_incompatibility_prohibits_joint_conferral
    (c : JointOfficeCase)
    (incompatible : c.first.incompatibleWith c.second.identity) :
    ProhibitedJointConferralByCanon152 c :=
  c.officeConflictSound incompatible

theorem actual_joint_fulfillability_excludes_canon152_conflict
    (c : JointOfficeCase)
    (possible : c.canFulfillTogether c.person c.first.identity
      c.second.identity c.assessment) :
    ¬ ProhibitedJointConferralByCanon152 c := by
  intro prohibited
  exact prohibited possible

structure VacancyProvisionCase where
  facts : FactualModel
  office : OfficeId
  candidate : PhysicalPersonId
  act : ActId
  providedAt : Instant
  authority : SubjectId
  actor : facts.participant act authority .actor
  provisionFor : ActId → OfficeId → PhysicalPersonId → Prop
  actualProvision : provisionFor act office candidate
  vacantByLawAt : OfficeId → Instant → Prop
  laterVacancyAt : Option Instant
  laterVacancyCoherent : ∀ t, laterVacancyAt = some t →
    providedAt.tick < t.tick ∧ vacantByLawAt office t
  fixedTermExpiresAt : Option Instant
  sixMonthsBefore : Instant → Instant

inductive InvalidByCanon153p1 (c : VacancyProvisionCase) : Prop where
  | nonvacant : ¬ c.vacantByLawAt c.office c.providedAt →
      InvalidByCanon153p1 c

theorem later_vacancy_does_not_validate_nonvacant_provision
    (c : VacancyProvisionCase)
    (occupied : ¬ c.vacantByLawAt c.office c.providedAt)
    (_later : c.laterVacancyAt.isSome) :
    InvalidByCanon153p1 c := by
  exact .nonvacant occupied

def AnticipatoryProvisionByCanon153p2 (c : VacancyProvisionCase) : Prop :=
  ∃ expires,
    c.fixedTermExpiresAt = some expires ∧
    (c.sixMonthsBefore expires).tick ≤ c.providedAt.tick ∧
    c.providedAt.tick < expires.tick ∧
    c.vacantByLawAt c.office expires

def EffectTimeByCanon153p2 (c : VacancyProvisionCase) (t : Instant) : Prop :=
  AnticipatoryProvisionByCanon153p2 c ∧
  ∃ expires, c.fixedTermExpiresAt = some expires ∧
    expires.tick ≤ t.tick

theorem anticipatory_provision_has_no_effect_before_vacancy
    (c : VacancyProvisionCase) (t : Instant)
    (expires : Instant) (fixed : c.fixedTermExpiresAt = some expires)
    (early : t.tick < expires.tick) :
    ¬ EffectTimeByCanon153p2 c t := by
  intro effect
  rcases effect.2 with ⟨deadline, same, after⟩
  rw [fixed] at same
  cases same
  exact (Nat.not_lt_of_ge after) early

theorem provision_more_than_six_months_early_has_no_anticipatory_route
    (c : VacancyProvisionCase) (expires : Instant)
    (fixed : c.fixedTermExpiresAt = some expires)
    (tooEarly : c.providedAt.tick <
      (c.sixMonthsBefore expires).tick) :
    ¬ AnticipatoryProvisionByCanon153p2 c := by
  intro anticipatory
  rcases anticipatory with ⟨deadline, same, within, _, _⟩
  rw [fixed] at same
  cases same
  exact (Nat.not_lt_of_ge within) tooEarly

structure OfficePromiseCase where
  facts : FactualModel
  promiseAct : ActId
  promisor : SubjectId
  candidate : PhysicalPersonId
  office : OfficeId
  actor : facts.participant promiseAct promisor .actor
  promisesOffice : ActId → PhysicalPersonId → OfficeId → Prop
  actualPromise : promisesOffice promiseAct candidate office

/-- This type deliberately has no constructor. It rules out a juridic effect
from the promise alone; a later independent provision is not excluded. -/
inductive JuridicEffectFromPromiseAloneByCanon153p3
    (_c : OfficePromiseCase) : Prop

theorem promise_alone_has_no_juridic_effect
    (c : OfficePromiseCase) :
    ¬ JuridicEffectFromPromiseAloneByCanon153p3 c := by
  intro effect
  cases effect

end CanonLaw.Stage4.OfficeCompatibilityAndVacancy
