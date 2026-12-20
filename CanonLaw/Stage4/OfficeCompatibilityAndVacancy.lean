import CanonLaw.Stage4.Offices
import CanonLaw.Stage4.TimeComputation

/-! Cc.152–153, local witness in
`data/processed/reconciled-candidate-inventory.json`. Concurrent office
fulfillment, vacancy at provision, fixed-term anticipation, and promises are
separate questions. -/
namespace CanonLaw.Stage4.OfficeCompatibilityAndVacancy

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

structure JointOfficeCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  offices : List OfficeDefinition
  atLeastTwo : 2 ≤ offices.length
  distinct : (offices.map OfficeDefinition.identity).Nodup
  assessment : Instant
  proposedConferral : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  continuingAssignment : PhysicalPersonId → OfficeId → Instant → Prop
  relevantCombination : ∀ office ∈ offices,
    continuingAssignment person office.identity assessment ∨
      ∃ act, proposedConferral act person office.identity assessment
  newConferralProposed : ∃ office ∈ offices, ∃ act,
    proposedConferral act person office.identity assessment
  actualConferral : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  canFulfillTogether : PhysicalPersonId → List OfficeId → Instant → Prop
  officeConflictSound : ∀ first second, first ∈ offices → second ∈ offices →
    first.incompatibleWith second.identity →
    ¬ canFulfillTogether person (offices.map OfficeDefinition.identity) assessment

def ProhibitedJointConferralByCanon152 (c : JointOfficeCase) : Prop :=
  ¬ c.canFulfillTogether c.person (c.offices.map OfficeDefinition.identity) c.assessment

def ActualConferralInCombination (c : JointOfficeCase) (office : OfficeDefinition) : Prop :=
  ∃ act event time, c.facts.actEvent act = some event ∧ c.facts.facts.eventOccurred event time ∧
    time.tick ≤ c.assessment.tick ∧
    c.proposedConferral act c.person office.identity c.assessment ∧
    c.actualConferral act c.person office.identity time

def ConferralViolatesCanon152 (c : JointOfficeCase) : Prop :=
  ProhibitedJointConferralByCanon152 c ∧
  (∃ office ∈ c.offices, ActualConferralInCombination c office) ∧
  ∀ office ∈ c.offices, c.continuingAssignment c.person office.identity c.assessment ∨
    ActualConferralInCombination c office

theorem declared_incompatibility_prohibits_joint_conferral
    (c : JointOfficeCase) (first second : OfficeDefinition)
    (firstMember : first ∈ c.offices) (secondMember : second ∈ c.offices)
    (incompatible : first.incompatibleWith second.identity) :
    ProhibitedJointConferralByCanon152 c :=
  c.officeConflictSound first second firstMember secondMember incompatible

theorem actual_joint_fulfillability_excludes_canon152_conflict
    (c : JointOfficeCase)
    (possible : c.canFulfillTogether c.person
      (c.offices.map OfficeDefinition.identity) c.assessment) :
    ¬ ProhibitedJointConferralByCanon152 c :=
  fun prohibited => prohibited possible

structure VacancyProvisionCase where
  facts : CoherentFacts
  office : OfficeId
  candidate : PhysicalPersonId
  act : ActId
  providedAt : Instant
  authority : SubjectId
  actor : facts.facts.participant act authority .actor
  provisionEvent : Event
  provisionOccurred : eventCoherent facts provisionEvent
  eventLink : facts.actEvent act = some provisionEvent.id
  provisionTimeMatches : provisionEvent.occurredAt = providedAt
  provisionFor : ActId → OfficeId → PhysicalPersonId → Prop
  actualProvision : provisionFor act office candidate
  vacantByLawAt : OfficeId → Instant → Prop
  laterVacancyAt : Option Instant
  laterVacancyCoherent : ∀ t, laterVacancyAt = some t →
    providedAt.tick < t.tick ∧ vacantByLawAt office t
  fixedTermExpiresAt : Option Instant
  incumbentTerm : ActId
  legalFixedTermExpiresAt : OfficeId → ActId → Instant → Instant → Prop
  legalFixedTermUnique : ∀ a b,
    legalFixedTermExpiresAt office incumbentTerm providedAt a →
    legalFixedTermExpiresAt office incumbentTerm providedAt b → a = b
  anticipatorySurveyComplete : Prop
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  sixMonthsEarlierMonth : CalendarDate → Nat × Nat
  sixMonthsEarlierMonthCoherent : ∀ date,
    let earlier := sixMonthsEarlierMonth date
    calendar.monthSerial earlier.1 earlier.2 + 6 = calendar.monthSerial date.year date.month
  legalVacancyOfTerm : EventId → OfficeId → ActId → Prop

/-- Continuous six months are calendar months under c.202 §2. Anchor the
backward window to the legally determined expiration date and use the
corresponding day or the earlier month's last day. -/
def SixMonthsPriorDateByCanon153p2 (c : VacancyProvisionCase) (expires : Instant) : CalendarDate :=
  let expiryDate := c.dateAt expires
  let earlier := c.sixMonthsEarlierMonth expiryDate
  ⟨earlier.1,earlier.2,TimeComputation.correspondingOrLast expiryDate.day
    (c.calendar.model.lastDay earlier.1 earlier.2)⟩

def AnticipatoryProvisionByCanon153p2 (c : VacancyProvisionCase) : Prop :=
  ∃ expires,
    c.legalFixedTermExpiresAt c.office c.incumbentTerm c.providedAt expires ∧
    c.calendar.ordinalDay (SixMonthsPriorDateByCanon153p2 c expires) ≤
      c.calendar.ordinalDay (c.dateAt c.providedAt) ∧
    c.providedAt.tick < expires.tick

inductive InvalidByCanon153p1 (c : VacancyProvisionCase) : Prop where
  | nonvacant : ¬ c.vacantByLawAt c.office c.providedAt →
      c.anticipatorySurveyComplete → ¬ AnticipatoryProvisionByCanon153p2 c →
      InvalidByCanon153p1 c

theorem later_vacancy_does_not_validate_nonvacant_provision
    (c : VacancyProvisionCase)
    (occupied : ¬ c.vacantByLawAt c.office c.providedAt)
    (complete : c.anticipatorySurveyComplete)
    (noException : ¬ AnticipatoryProvisionByCanon153p2 c)
    (_later : c.laterVacancyAt.isSome) :
    InvalidByCanon153p1 c :=
  .nonvacant occupied complete noException

theorem permitted_anticipatory_provision_excludes_canon153p1_invalidity
    (c : VacancyProvisionCase) (anticipatory : AnticipatoryProvisionByCanon153p2 c) :
    ¬ InvalidByCanon153p1 c := by
  intro invalid
  cases invalid with
  | nonvacant _ _ noException => exact noException anticipatory

def VacancyOfTermByCanon153p2 (c : VacancyProvisionCase) (vacancy : Instant) : Prop :=
  ∃ event, c.facts.facts.eventOccurred event vacancy ∧
    c.legalVacancyOfTerm event c.office c.incumbentTerm ∧
    c.providedAt.tick ≤ vacancy.tick ∧ c.vacantByLawAt c.office vacancy

/-- The effect begins on the actual legal vacancy day, not automatically on
the scheduled expiration date (see c.186's loss by written notification). -/
def EffectDayByCanon153p2 (c : VacancyProvisionCase) (date : CalendarDate) : Prop :=
  AnticipatoryProvisionByCanon153p2 c ∧
  ∃ vacancy, VacancyOfTermByCanon153p2 c vacancy ∧ c.dateAt vacancy = date

def EffectTimeByCanon153p2 (c : VacancyProvisionCase) (t : Instant) : Prop :=
  AnticipatoryProvisionByCanon153p2 c ∧
  ∃ vacancy, VacancyOfTermByCanon153p2 c vacancy ∧ vacancy.tick ≤ t.tick

theorem anticipatory_provision_has_no_effect_before_vacancy
    (c : VacancyProvisionCase) (t : Instant)
    (early : ∀ vacancy, VacancyOfTermByCanon153p2 c vacancy → t.tick < vacancy.tick) :
    ¬ EffectTimeByCanon153p2 c t := by
  rintro ⟨_,vacancy,actual,after⟩
  exact (Nat.not_lt_of_ge after) (early vacancy actual)

theorem provision_more_than_six_months_early_has_no_anticipatory_route
    (c : VacancyProvisionCase) (expires : Instant)
    (fixed : c.legalFixedTermExpiresAt c.office c.incumbentTerm c.providedAt expires)
    (tooEarly : c.calendar.ordinalDay (c.dateAt c.providedAt) <
      c.calendar.ordinalDay (SixMonthsPriorDateByCanon153p2 c expires)) :
    ¬ AnticipatoryProvisionByCanon153p2 c := by
  rintro ⟨deadline,term,within,_⟩
  rw [c.legalFixedTermUnique deadline expires term fixed] at within
  exact (Nat.not_lt_of_ge within) tooEarly

structure OfficePromiseCase where
  facts : CoherentFacts
  promiseAct : ActId
  event : Event
  eventLink : facts.actEvent promiseAct = some event.id
  occurred : eventCoherent facts event
  promisor : SubjectId
  candidate : PhysicalPersonId
  office : OfficeId
  actor : facts.facts.participant promiseAct promisor .actor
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
