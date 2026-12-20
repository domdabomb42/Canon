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
  constitutedAt : Instant
  actualJuridicConstitution : JuridicPersonId → Instant → Prop
  constituted : actualJuridicConstitution entity.identity constitutedAt
  assessment : Instant
  constitutedBeforeAssessment : constitutedAt.tick ≤ assessment.tick
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  centuryAdvance : ∀ date,
    calendar.ordinalDay date < calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model date (.years 100)).date
  actedAt : JuridicPersonId → Instant → Prop
  legitimatelySuppressed : ActId → JuridicPersonId → Instant → Prop
  competentSuppressor : ActId → JuridicPersonId → Instant → Prop
  privateForm : PrivateAggregateForm
  dissolvedAccordingToStatutes : JuridicPersonId → Instant → Prop
  competentFoundationCessationJudgment : ActId → JuridicPersonId → Instant → Instant → Prop
  foundationCessationAccordingToStatutes : JuridicPersonId → Instant → Prop
  extinctionSurveyComplete : Prop

/-- A complete historical century of inactivity after constitution matters,
even if an act is purportedly performed after the extinction boundary. -/
def CenturyWithoutAction (c : ContinuanceCase) : Prop :=
  ∃ start finish, c.constitutedAt.tick ≤ start.tick ∧
    start.tick ≤ finish.tick ∧ finish.tick ≤ c.assessment.tick ∧
    c.calendar.ordinalDay (c.dateAt finish) =
      c.calendar.ordinalDay
        (TimeComputation.defaultFinalEndpoint c.calendar.model
          (c.dateAt start) (.years 100)).date + 1 ∧
    (∀ t, t.tick < finish.tick →
      c.calendar.ordinalDay (c.dateAt t) < c.calendar.ordinalDay (c.dateAt finish)) ∧
    ∀ t, start.tick < t.tick → t.tick < finish.tick → ¬ c.actedAt c.entity.identity t

def SuppressionByCanon120p1 (c : ContinuanceCase) : Prop :=
  ∃ act time, c.constitutedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessment.tick ∧
    c.legitimatelySuppressed act c.entity.identity time ∧
    c.competentSuppressor act c.entity.identity time

def PrivateAssociationExtinctionByCanon120p1 (c : ContinuanceCase) : Prop :=
  c.entity.publicity = .privateEntity ∧ c.entity.kind = .persons ∧
  c.privateForm = .association ∧
  ∃ time, c.constitutedAt.tick ≤ time.tick ∧ time.tick ≤ c.assessment.tick ∧
    c.dissolvedAccordingToStatutes c.entity.identity time

def PrivateFoundationExtinctionByCanon120p1 (c : ContinuanceCase) : Prop :=
  c.entity.publicity = .privateEntity ∧ c.entity.kind = .things ∧
  c.privateForm = .foundation ∧
  ∃ act cessation judgment, c.constitutedAt.tick ≤ cessation.tick ∧
    cessation.tick ≤ judgment.tick ∧ judgment.tick ≤ c.assessment.tick ∧
    c.competentFoundationCessationJudgment act c.entity.identity cessation judgment ∧
    c.foundationCessationAccordingToStatutes c.entity.identity cessation

inductive ExtinctByCanon120p1 (c : ContinuanceCase) : Prop where
  | suppression : SuppressionByCanon120p1 c → ExtinctByCanon120p1 c
  | inactiveCentury : CenturyWithoutAction c → ExtinctByCanon120p1 c
  | privateAssociation : PrivateAssociationExtinctionByCanon120p1 c → ExtinctByCanon120p1 c
  | privateFoundation : PrivateFoundationExtinctionByCanon120p1 c → ExtinctByCanon120p1 c

def ContinuesByCanon120p1 (c : ContinuanceCase) : Prop :=
  c.extinctionSurveyComplete ∧ ¬ ExtinctByCanon120p1 c

theorem century_without_action_extinguishes_juridic_person
    (c : ContinuanceCase) (elapsed : CenturyWithoutAction c) :
    ExtinctByCanon120p1 c :=
  .inactiveCentury elapsed

theorem no_extinction_route_yields_canon120_perpetuity
    (c : ContinuanceCase) (review : c.extinctionSurveyComplete)
    (noSuppression : ¬ SuppressionByCanon120p1 c)
    (active : ¬ CenturyWithoutAction c)
    (noPrivateDissolution : ¬ PrivateAssociationExtinctionByCanon120p1 c)
    (noFoundationJudgment : ¬ PrivateFoundationExtinctionByCanon120p1 c) :
    ContinuesByCanon120p1 c := by
  refine ⟨review, ?_⟩
  intro extinct
  cases extinct with
  | suppression route => exact noSuppression route
  | inactiveCentury elapsed => exact active elapsed
  | privateAssociation route => exact noPrivateDissolution route
  | privateFoundation route => exact noFoundationJudgment route

theorem private_dissolution_does_not_extinguish_public_entity_by_this_route
    (c : ContinuanceCase)
    (publicStatus : c.entity.publicity = .publicEntity) :
    ¬ PrivateAssociationExtinctionByCanon120p1 c := by
  intro route
  have privateStatus := route.1
  rw [publicStatus] at privateStatus
  cases privateStatus

structure SurvivingMemberCase where
  aggregate : JuridicAggregates.PersonsAggregateCase
  survivor : PhysicalPersonId
  assessment : Instant
  continuance : ContinuanceCase
  sameEntity : continuance.entity = aggregate.entity
  sameAssessment : continuance.assessment = assessment
  member : aggregate.entity.members survivor
  aliveAt : PhysicalPersonId → Instant → Prop
  surviving : aliveAt survivor assessment
  memberRosterComplete : Prop
  collegial : JuridicAggregates.CollegialByCanon115p2 aggregate
  aggregateCeasedUnderStatutes : JuridicPersonId → Instant → Prop
  rightsOfAggregate : JuridicPersonId → Pilot98.RightId → Instant → Prop

def SoleSurvivingMember (c : SurvivingMemberCase) : Prop :=
  c.memberRosterComplete ∧
  ∀ member, c.aggregate.entity.members member → c.aliveAt member c.assessment →
    member = c.survivor

inductive MayExerciseAggregateRightByCanon120p2
    (c : SurvivingMemberCase) (right : Pilot98.RightId) : Prop where
  | survivor :
      SoleSurvivingMember c →
      ContinuesByCanon120p1 c.continuance →
      ¬ c.aggregateCeasedUnderStatutes c.aggregate.entity.identity c.assessment →
      c.rightsOfAggregate c.aggregate.entity.identity right c.assessment →
      MayExerciseAggregateRightByCanon120p2 c right

theorem surviving_member_can_exercise_each_existing_aggregate_right
    (c : SurvivingMemberCase) (right : Pilot98.RightId)
    (sole : SoleSurvivingMember c)
    (notExtinct : ContinuesByCanon120p1 c.continuance)
    (continues : ¬ c.aggregateCeasedUnderStatutes c.aggregate.entity.identity c.assessment)
    (held : c.rightsOfAggregate c.aggregate.entity.identity right c.assessment) :
    MayExerciseAggregateRightByCanon120p2 c right :=
  .survivor sole notExtinct continues held

theorem statutory_cessation_blocks_survivor_route
    (c : SurvivingMemberCase)
    (ceased : c.aggregateCeasedUnderStatutes c.aggregate.entity.identity c.assessment)
    (right : Pilot98.RightId) :
    ¬ MayExerciseAggregateRightByCanon120p2 c right := by
  intro exercise
  cases exercise with
  | survivor _ _ continues _ => exact continues ceased

end CanonLaw.Stage4.JuridicContinuance
