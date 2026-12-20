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
  /-- Legal qualification of the same observation interval for c.26. -/
  legitimatelyObserved : CustomId → InstitutionId → Interval → Prop
  introducedByFaithful : CustomId → InstitutionId → Prop
  capableOfReceivingLaw : InstitutionId → Prop
  /-- Intent of introducing law during the identified period of observation. -/
  intendsToIntroduceLaw : InstitutionId → CustomId → Interval → Prop
  contraryToDivineLaw : CustomId → Prop
  reasonable : CustomId → Prop
  /-- Express reprobation in an applicable legal version for this custom. -/
  expresslyReprobated : VersionId → CustomId → Prop
  legislator : SubjectId
  competentFor : SubjectId → VersionId → Prop
  specificallyApproves : SubjectId → CustomId → Prop
  approvesAccordingToCanons : SubjectId → CustomId → Prop
  prohibitsFutureCustoms : VersionId → Prop
  centenary : CustomId → Prop
  immemorial : CustomId → Prop

def ThirtyContinuousCompleteYears (c : FormationCase) : Prop :=
  (c.thirtyYearEnd (c.calendarDateAt c.observation.start)).tick ≤
    c.observation.finish.tick

def ReasonableByCanon24p2 (c : FormationCase) : Prop :=
  c.reasonable c.custom ∧
  (∀ law, ¬ c.expresslyReprobated law c.custom)

def LegitimatelyObservedThirtyYearsByCanon26 (c : FormationCase) : Prop :=
  ThirtyContinuousCompleteYears c ∧
    c.legitimatelyObserved c.custom c.community c.observation

def SpecificApprovalByCanon26 (c : FormationCase) : Prop :=
  ∃ legislator, c.competentFor legislator c.law ∧ c.specificallyApproves legislator c.custom

def LegislatorApprovalByCanon23 (c : FormationCase) : Prop :=
  ∃ legislator, c.competentFor legislator c.law ∧
    (c.specificallyApproves legislator c.custom ∨ c.approvesAccordingToCanons legislator c.custom)

def DurationOrApprovalByCanon26 (c : FormationCase) : Prop :=
  SpecificApprovalByCanon26 c ∨
  LegitimatelyObservedThirtyYearsByCanon26 c

def FutureCustomAllowedByCanon26 (c : FormationCase) : Prop :=
  c.relation ≠ .contrary ∨ ¬ c.prohibitsFutureCustoms c.law ∨
  c.centenary c.custom ∨ c.immemorial c.custom

def ApprovedByCanon23 (c : FormationCase) : Prop :=
  LegislatorApprovalByCanon23 c ∨
  (c.relation ≠ .conforming ∧ LegitimatelyObservedThirtyYearsByCanon26 c)

def QualifiedCustomByCanons23to26 (c : FormationCase) : Prop :=
  (c.introducedByFaithful c.custom c.community ∧
  c.capableOfReceivingLaw c.community ∧
  c.intendsToIntroduceLaw c.community c.custom c.observation ∧
  ¬ c.contraryToDivineLaw c.custom ∧
  (c.relation = .conforming ∨ ReasonableByCanon24p2 c) ∧
  (c.relation = .conforming ∨
    (DurationOrApprovalByCanon26 c ∧ FutureCustomAllowedByCanon26 c))) ∧
  ApprovedByCanon23 c

theorem custom_without_legislative_approval_or_thirty_year_route_lacks_canon23_approval
    (c : FormationCase)
    (notApproved : ¬ LegislatorApprovalByCanon23 c)
    (notElapsed : ¬ ThirtyContinuousCompleteYears c) :
    ¬ ApprovedByCanon23 c := by
  intro approval
  rcases approval with actual | ⟨_, elapsed⟩
  · exact notApproved actual
  · exact notElapsed elapsed.1

theorem no_canon23_approval_blocks_qualified_custom
    (c : FormationCase)
    (notApproved : ¬ ApprovedByCanon23 c) :
    ¬ QualifiedCustomByCanons23to26 c :=
  fun qualified => notApproved qualified.2

theorem custom_without_law_receiving_community_lacks_canon25_force
    (c : FormationCase)
    (notCapable : ¬ c.capableOfReceivingLaw c.community) :
    ¬ QualifiedCustomByCanons23to26 c := by
  intro qualified
  exact notCapable qualified.1.2.1

theorem custom_without_legal_intent_lacks_canon25_force
    (c : FormationCase)
    (notIntent : ¬ c.intendsToIntroduceLaw c.community c.custom c.observation) :
    ¬ QualifiedCustomByCanons23to26 c :=
  fun qualified => notIntent qualified.1.2.2.1

theorem qualified_custom_requires_intent_in_observation_period
    (c : FormationCase) (qualified : QualifiedCustomByCanons23to26 c) :
    c.intendsToIntroduceLaw c.community c.custom c.observation :=
  qualified.1.2.2.1

theorem custom_not_introduced_by_faithful_lacks_canon25_force
    (c : FormationCase)
    (notIntroduced : ¬ c.introducedByFaithful c.custom c.community) :
    ¬ QualifiedCustomByCanons23to26 c :=
  fun qualified => notIntroduced qualified.1.1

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
  · exact reasonable.2 c.law reprobated

theorem any_express_reprobation_blocks_nonconforming_custom_force
    (c : FormationCase) (law : VersionId)
    (nonconforming : c.relation ≠ .conforming)
    (reprobated : c.expresslyReprobated law c.custom) :
    ¬ QualifiedCustomByCanons23to26 c := by
  intro qualified
  rcases qualified.1.2.2.2.2.1 with conforming | reasonable
  · exact nonconforming conforming
  · exact reasonable.2 law reprobated

theorem thirty_year_route_requires_completed_period
    (c : FormationCase)
    (noApproval : ¬ SpecificApprovalByCanon26 c)
    (qualified : QualifiedCustomByCanons23to26 c)
    (contrary : c.relation = .contrary) :
    ThirtyContinuousCompleteYears c := by
  rcases qualified with ⟨⟨_, _, _, _, _, duration⟩, _⟩
  rcases duration with conforming | ⟨route, _⟩
  · rw [contrary] at conforming
    cases conforming
  · rcases route with approval | elapsed
    · exact False.elim (noApproval approval)
    · exact elapsed.1

/-- A thirty-year period alone is insufficient if it was not legitimately observed. -/
theorem unlawful_observation_without_approval_lacks_canon26_route
    (c : FormationCase)
    (noApproval : ¬ SpecificApprovalByCanon26 c)
    (notLegitimate : ¬ c.legitimatelyObserved c.custom c.community c.observation) :
    ¬ DurationOrApprovalByCanon26 c := by
  intro route
  cases route with
  | inl approved => exact noApproval approved
  | inr observed => exact notLegitimate observed.2

theorem prohibitory_clause_requires_ancient_custom
    (c : FormationCase)
    (prohibited : c.prohibitsFutureCustoms c.law)
    (qualified : QualifiedCustomByCanons23to26 c)
    (contrary : c.relation = .contrary) :
    c.centenary c.custom ∨ c.immemorial c.custom := by
  rcases qualified with ⟨⟨_, _, _, _, _, duration⟩, _⟩
  rcases duration with conforming | ⟨_, allowed⟩
  · rw [contrary] at conforming
    cases conforming
  · rcases allowed with noncontrary | noProhibition | ancient
    · exact False.elim (noncontrary contrary)
    · exact False.elim (noProhibition prohibited)
    · exact ancient

theorem beyond_law_custom_does_not_need_ancient_prohibition_exception
    (c : FormationCase) (beyond : c.relation = .beyondLaw) :
    FutureCustomAllowedByCanon26 c := by
  apply Or.inl
  intro contrary
  rw [beyond] at contrary
  cases contrary

end CanonLaw.Stage4.CustomFormation
