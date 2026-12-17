import CanonLaw.Stage4.JuridicAggregates
import CanonLaw.Stage4.TimeComputation
import CanonLaw.Stage4.RightsAdapters

/-! C.120 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Legitimate
suppression, a century without action, statutory private dissolution and a
competent foundation judgment are separate extinction routes. -/
namespace CanonLaw.Stage4.JuridicContinuance

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

inductive PrivateAggregateForm where | association | foundation

structure ContinuanceCase where
  entity : Entity
  assessment : Instant
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  centuryAdvance : ∀ date,
    calendar.ordinalDay date < calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model date (.years 100)).date
  inactivityStart : Instant
  startBeforeAssessment : inactivityStart.tick ≤ assessment.tick
  actedAt : JuridicPersonId → Instant → Prop
  noActionAfterStart : ∀ t, inactivityStart.tick < t.tick →
    t.tick ≤ assessment.tick → ¬ actedAt entity.identity t
  suppressionAct : ActId
  legitimatelySuppressed : ActId → JuridicPersonId → Prop
  competentSuppressor : ActId → JuridicPersonId → Prop
  privateForm : PrivateAggregateForm
  dissolvedAccordingToStatutes : JuridicPersonId → Prop
  competentFoundationCessationJudgment : JuridicPersonId → Prop
  foundationCessationAccordingToStatutes : JuridicPersonId → Prop

def CenturyWithoutAction (c : ContinuanceCase) : Prop :=
  c.calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint c.calendar.model
        (c.dateAt c.inactivityStart) (.years 100)).date ≤
    c.calendar.ordinalDay (c.dateAt c.assessment)

inductive ExtinctByCanon120p1 (c : ContinuanceCase) : Prop where
  | suppression :
      c.legitimatelySuppressed c.suppressionAct c.entity.identity →
      c.competentSuppressor c.suppressionAct c.entity.identity →
      ExtinctByCanon120p1 c
  | inactiveCentury : CenturyWithoutAction c → ExtinctByCanon120p1 c
  | privateAssociation :
      c.entity.publicity = .privateEntity →
      c.privateForm = .association →
      c.dissolvedAccordingToStatutes c.entity.identity →
      ExtinctByCanon120p1 c
  | privateFoundation :
      c.entity.publicity = .privateEntity →
      c.privateForm = .foundation →
      c.competentFoundationCessationJudgment c.entity.identity →
      c.foundationCessationAccordingToStatutes c.entity.identity →
      ExtinctByCanon120p1 c

theorem century_without_action_extinguishes_juridic_person
    (c : ContinuanceCase) (elapsed : CenturyWithoutAction c) :
    ExtinctByCanon120p1 c :=
  .inactiveCentury elapsed

theorem no_extinction_route_yields_canon120_perpetuity
    (c : ContinuanceCase)
    (noSuppression : ¬ (c.legitimatelySuppressed c.suppressionAct
      c.entity.identity ∧ c.competentSuppressor c.suppressionAct
        c.entity.identity))
    (active : ¬ CenturyWithoutAction c)
    (noPrivateDissolution : ¬ c.dissolvedAccordingToStatutes c.entity.identity)
    (noFoundationJudgment : ¬ c.competentFoundationCessationJudgment
      c.entity.identity) :
    ¬ ExtinctByCanon120p1 c := by
  intro extinct
  cases extinct with
  | suppression legitimate competent =>
      exact noSuppression ⟨legitimate, competent⟩
  | inactiveCentury elapsed => exact active elapsed
  | privateAssociation _ _ dissolved => exact noPrivateDissolution dissolved
  | privateFoundation _ _ judgment _ => exact noFoundationJudgment judgment

theorem private_dissolution_does_not_extinguish_public_entity_by_this_route
    (c : ContinuanceCase)
    (publicStatus : c.entity.publicity = .publicEntity) :
    ¬ (c.entity.publicity = .privateEntity ∧
      c.privateForm = .association ∧
      c.dissolvedAccordingToStatutes c.entity.identity) := by
  intro route
  rw [publicStatus] at route
  cases route.1

structure SurvivingMemberCase where
  aggregate : JuridicAggregates.PersonsAggregateCase
  survivor : PhysicalPersonId
  assessment : Instant
  member : aggregate.entity.members survivor
  aliveAt : PhysicalPersonId → Instant → Prop
  surviving : aliveAt survivor assessment
  collegialDecision : ActId
  collegial : JuridicAggregates.CollegialByCanon115p2
    aggregate collegialDecision
  aggregateCeasedUnderStatutes : JuridicPersonId → Prop
  rightsOfAggregate : JuridicPersonId → Pilot98.RightId → Prop

inductive MayExerciseAggregateRightByCanon120p2
    (c : SurvivingMemberCase) (right : Pilot98.RightId) : Prop where
  | survivor :
      ¬ c.aggregateCeasedUnderStatutes c.aggregate.entity.identity →
      c.rightsOfAggregate c.aggregate.entity.identity right →
      MayExerciseAggregateRightByCanon120p2 c right

theorem surviving_member_can_exercise_each_existing_aggregate_right
    (c : SurvivingMemberCase) (right : Pilot98.RightId)
    (continues : ¬ c.aggregateCeasedUnderStatutes c.aggregate.entity.identity)
    (held : c.rightsOfAggregate c.aggregate.entity.identity right) :
    MayExerciseAggregateRightByCanon120p2 c right :=
  .survivor continues held

theorem statutory_cessation_blocks_survivor_route
    (c : SurvivingMemberCase)
    (ceased : c.aggregateCeasedUnderStatutes c.aggregate.entity.identity)
    (right : Pilot98.RightId) :
    ¬ MayExerciseAggregateRightByCanon120p2 c right := by
  intro exercise
  cases exercise with
  | survivor continues _ => exact continues ceased

end CanonLaw.Stage4.JuridicContinuance
