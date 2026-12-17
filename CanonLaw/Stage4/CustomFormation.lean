import CanonLaw.Stage4.CodeTransition

/-! Cc.23–26, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. The community,
intention, continuous observation, elapsed calendar period and express
approval are separate. A calendar correspondence supplies the thirty-year
endpoint; no universal calendar rule is built into the ontology. -/
namespace CanonLaw.Stage4.CustomFormation

open CanonLaw.Ontology
open CanonLaw.Stage4.CodeTransition

inductive RelationToLaw where | conforming | contrary | beyondLaw
  deriving DecidableEq

structure FormationCase where
  custom : CustomId
  community : InstitutionId
  law : VersionId
  relation : RelationToLaw
  observation : Interval
  observedAt : CustomId → InstitutionId → Instant → Prop
  continuousObservation : ∀ t,
    observation.start.tick ≤ t.tick → t.tick ≤ observation.finish.tick →
    observedAt custom community t
  calendarDateAt : Instant → CalendarDate
  thirtyYearEnd : CalendarDate → Instant
  thirtyYearLater : observation.start.tick <
    (thirtyYearEnd (calendarDateAt observation.start)).tick
  introducedByFaithful : CustomId → InstitutionId → Prop
  capableOfReceivingLaw : InstitutionId → Prop
  intendsToIntroduceLaw : InstitutionId → CustomId → Prop
  contraryToDivineLaw : CustomId → Prop
  reasonable : CustomId → Prop
  expresslyReprobated : VersionId → CustomId → Prop
  legislator : SubjectId
  competentFor : SubjectId → VersionId → Prop
  specificallyApproves : SubjectId → CustomId → Prop
  prohibitsFutureCustoms : VersionId → Prop
  centenary : CustomId → Prop
  immemorial : CustomId → Prop

def ThirtyContinuousCompleteYears (c : FormationCase) : Prop :=
  (c.thirtyYearEnd (c.calendarDateAt c.observation.start)).tick ≤
    c.observation.finish.tick

def ReasonableByCanon24p2 (c : FormationCase) : Prop :=
  c.reasonable c.custom ∧
  ¬ c.expresslyReprobated c.law c.custom

def DurationOrApprovalByCanon26 (c : FormationCase) : Prop :=
  (c.competentFor c.legislator c.law ∧
    c.specificallyApproves c.legislator c.custom) ∨
  ThirtyContinuousCompleteYears c

def FutureCustomAllowedByCanon26 (c : FormationCase) : Prop :=
  ¬ c.prohibitsFutureCustoms c.law ∨
  c.centenary c.custom ∨ c.immemorial c.custom

def ApprovedByCanon23 (c : FormationCase) : Prop :=
  (c.competentFor c.legislator c.law ∧
    c.specificallyApproves c.legislator c.custom) ∨
  (c.relation ≠ .conforming ∧ ThirtyContinuousCompleteYears c)

def QualifiedCustomByCanons23to26 (c : FormationCase) : Prop :=
  (c.introducedByFaithful c.custom c.community ∧
  c.capableOfReceivingLaw c.community ∧
  c.intendsToIntroduceLaw c.community c.custom ∧
  ¬ c.contraryToDivineLaw c.custom ∧
  (c.relation = .conforming ∨ ReasonableByCanon24p2 c) ∧
  (c.relation = .conforming ∨
    (DurationOrApprovalByCanon26 c ∧ FutureCustomAllowedByCanon26 c))) ∧
  ApprovedByCanon23 c

theorem divine_law_conflict_blocks_custom_force
    (c : FormationCase) (conflict : c.contraryToDivineLaw c.custom) :
    ¬ QualifiedCustomByCanons23to26 c :=
  fun qualified => qualified.1.2.2.2.1 conflict

theorem express_reprobation_blocks_contrary_custom_force
    (c : FormationCase)
    (contrary : c.relation = .contrary)
    (reprobated : c.expresslyReprobated c.law c.custom) :
    ¬ QualifiedCustomByCanons23to26 c := by
  intro qualified
  rcases qualified with ⟨⟨_, _, _, _, route, _⟩, _⟩
  rcases route with conforming | reasonable
  · rw [contrary] at conforming
    cases conforming
  · exact reasonable.2 reprobated

theorem thirty_year_route_requires_completed_period
    (c : FormationCase)
    (noApproval : ¬ c.specificallyApproves c.legislator c.custom)
    (qualified : QualifiedCustomByCanons23to26 c)
    (contrary : c.relation = .contrary) :
    ThirtyContinuousCompleteYears c := by
  rcases qualified with ⟨⟨_, _, _, _, _, duration⟩, _⟩
  rcases duration with conforming | ⟨route, _⟩
  · rw [contrary] at conforming
    cases conforming
  · rcases route with ⟨_, approval⟩ | elapsed
    · exact False.elim (noApproval approval)
    · exact elapsed

theorem prohibitory_clause_requires_ancient_custom
    (c : FormationCase)
    (prohibited : c.prohibitsFutureCustoms c.law)
    (qualified : QualifiedCustomByCanons23to26 c)
    (beyond : c.relation = .beyondLaw) :
    c.centenary c.custom ∨ c.immemorial c.custom := by
  rcases qualified with ⟨⟨_, _, _, _, _, duration⟩, _⟩
  rcases duration with conforming | ⟨_, allowed⟩
  · rw [beyond] at conforming
    cases conforming
  · rcases allowed with noProhibition | ancient
    · exact False.elim (noProhibition prohibited)
    · exact ancient

end CanonLaw.Stage4.CustomFormation
