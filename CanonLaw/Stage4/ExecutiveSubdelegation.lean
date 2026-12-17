import CanonLaw.Stage4.GovernancePowerRules

/-! C.137 §§1–4, local witness in
`data/processed/reconciled-candidate-inventory.json`. A mandate's matter
scope, origin and delegation depth determine the available routes. -/
namespace CanonLaw.Stage4.ExecutiveSubdelegation

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

inductive GrantScope where
  | single (act : ActId)
  | determined (acts : List ActId)
  | allCases

def GrantScope.covers : GrantScope → ActId → Prop
  | .single chosen, act => act = chosen
  | .determined acts, act => act ∈ acts
  | .allCases, _ => True

def ScopeWithin (smaller larger : GrantScope) : Prop :=
  ∀ act, smaller.covers act → larger.covers act

theorem single_scope_within_all_cases (act : ActId) :
    ScopeWithin (.single act) .allCases := by
  intro _ _
  trivial

theorem different_single_acts_are_not_contained
    (first second : ActId) (different : first ≠ second) :
    ¬ ScopeWithin (.single first) (.single second) := by
  intro within
  exact different (within first rfl)

inductive GrantOrigin where
  | ordinary | apostolicSee | otherOrdinary
  deriving DecidableEq

structure ExecutiveGrantCase where
  facts : CoherentFacts
  original : Mandate
  originalScope : GrantScope
  originalScopeMatches : ∀ act,
    original.coversMatter act ↔ originalScope.covers act
  grantOrigin : GrantOrigin
  grantorHolder : PhysicalPersonId
  apostolicSee : SubjectId
  isApostolicSee : SubjectId → Prop
  identifiedSee : isApostolicSee apostolicSee
  ordinaryGrantorCoherent :
    grantOrigin = .ordinary ∨ grantOrigin = .otherOrdinary →
      original.grantor = .physical grantorHolder
  apostolicGrantorCoherent : grantOrigin = .apostolicSee →
    original.grantor = apostolicSee
  grantorOfficePower : OrdinaryOfficePower
  executiveKind : grantorOfficePower.powerKind = .executive
  grantAt : Instant
  grantorOrdinaryPower :
    grantOrigin = .ordinary ∨ grantOrigin = .otherOrdinary →
      ordinaryGround facts grantorHolder grantorOfficePower grantAt
  actualDelegation : facts.facts.delegatedBy original.grantor
    original.delegate original.jurisdiction grantAt
  subdelegate : SubjectId
  subdelegationAct : ActId
  subScope : GrantScope
  validSubdelegationForm : ActId → Prop
  subdelegationOf : ActId → SubjectId → SubjectId → JurisdictionId → Prop
  identifiedSubdelegation : subdelegationOf subdelegationAct
    original.delegate subdelegate original.jurisdiction
  lawExpresslyProvidesOtherwise : Prop
  selectedForPersonalQualifications : Prop
  subdelegationExpresslyForbidden : Prop
  expressPermissionFromOriginalGrantor : Prop
  alreadySubdelegated : Prop
  expressPermissionForFurtherSubdelegation : Prop

def OrdinaryDelegationRouteByCanon137p1 (c : ExecutiveGrantCase) : Prop :=
  c.grantOrigin = .ordinary ∧
  ¬ c.lawExpresslyProvidesOtherwise

theorem ordinary_executive_power_can_delegate_single_or_all_cases
    (c : ExecutiveGrantCase)
    (ordinary : c.grantOrigin = .ordinary)
    (noException : ¬ c.lawExpresslyProvidesOtherwise)
    (_scope : (∃ act, c.originalScope = .single act) ∨
      c.originalScope = .allCases) :
    OrdinaryDelegationRouteByCanon137p1 c := by
  exact ⟨ordinary, noException⟩

theorem express_law_exception_blocks_ordinary_delegation_default
    (c : ExecutiveGrantCase)
    (exception : c.lawExpresslyProvidesOtherwise) :
    ¬ OrdinaryDelegationRouteByCanon137p1 c := by
  intro allowed
  exact allowed.2 exception

def ApostolicSubdelegationByCanon137p2 (c : ExecutiveGrantCase) : Prop :=
  c.grantOrigin = .apostolicSee ∧
  ¬ c.alreadySubdelegated ∧
  ¬ c.selectedForPersonalQualifications ∧
  ¬ c.subdelegationExpresslyForbidden ∧
  c.validSubdelegationForm c.subdelegationAct ∧
  ScopeWithin c.subScope c.originalScope

theorem personal_selection_blocks_apostolic_subdelegation
    (c : ExecutiveGrantCase)
    (personal : c.selectedForPersonalQualifications) :
    ¬ ApostolicSubdelegationByCanon137p2 c := by
  intro allowed
  exact allowed.2.2.1 personal

theorem overbroad_subdelegation_is_not_authorized
    (c : ExecutiveGrantCase)
    (outside : ¬ ScopeWithin c.subScope c.originalScope) :
    ¬ ApostolicSubdelegationByCanon137p2 c := by
  intro allowed
  exact outside allowed.2.2.2.2.2

def OtherOrdinarySubdelegationByCanon137p3
    (c : ExecutiveGrantCase) : Prop :=
  c.grantOrigin = .otherOrdinary ∧
  ¬ c.alreadySubdelegated ∧
  c.validSubdelegationForm c.subdelegationAct ∧
  ScopeWithin c.subScope c.originalScope ∧
  ((c.originalScope = .allCases ∧
      ∃ act, c.subScope = .single act) ∨
    ((∃ act, c.originalScope = .single act) ∨
      (∃ acts, c.originalScope = .determined acts)) ∧
      c.expressPermissionFromOriginalGrantor)

theorem all_cases_from_other_ordinary_permits_only_single_case_by_default
    (c : ExecutiveGrantCase)
    (allowed : OtherOrdinarySubdelegationByCanon137p3 c)
    (all : c.originalScope = .allCases) :
    ∃ act, c.subScope = .single act := by
  rcases allowed.2.2.2.2 with ⟨_, act, single⟩ | ⟨restricted, _⟩
  · exact ⟨act, single⟩
  · rcases restricted with ⟨act, eq⟩ | ⟨acts, eq⟩
    · rw [all] at eq
      cases eq
    · rw [all] at eq
      cases eq

theorem determined_scope_needs_express_subdelegation_grant
    (c : ExecutiveGrantCase)
    (allowed : OtherOrdinarySubdelegationByCanon137p3 c)
    (acts : List ActId)
    (determined : c.originalScope = .determined acts) :
    c.expressPermissionFromOriginalGrantor := by
  rcases allowed.2.2.2.2 with ⟨all, _⟩ | ⟨_, express⟩
  · rw [determined] at all
    cases all
  · exact express

def FurtherSubdelegationByCanon137p4 (c : ExecutiveGrantCase) : Prop :=
  c.alreadySubdelegated ∧
  c.expressPermissionForFurtherSubdelegation ∧
  c.validSubdelegationForm c.subdelegationAct ∧
  ScopeWithin c.subScope c.originalScope

theorem no_express_permission_blocks_second_subdelegation
    (c : ExecutiveGrantCase)
    (noPermission : ¬ c.expressPermissionForFurtherSubdelegation) :
    ¬ FurtherSubdelegationByCanon137p4 c := by
  intro permitted
  exact noPermission permitted.2.1

end CanonLaw.Stage4.ExecutiveSubdelegation
