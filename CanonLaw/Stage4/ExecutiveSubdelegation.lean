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

/-- Explicit grant ancestry identifies the original delegating
authority and prevents bare subdelegation-depth metadata from supplying
a further-subdelegation route. Each successive grant is factually linked
to its predecessor and cannot enlarge the original power. -/
inductive ExecutiveGrantLineage (facts : CoherentFacts) (directGrant : Mandate → Prop) :
    Mandate → SubjectId → Nat → Prop where
  | direct (m : Mandate) (atTime : Instant) :
      directGrant m →
      facts.facts.delegatedBy m.grantor m.delegate m.jurisdiction atTime →
      atTime.tick ≤ m.start.tick →
      ExecutiveGrantLineage facts directGrant m m.grantor 0
  | successive (parent child : Mandate) (root : SubjectId) (depth : Nat)
      (atTime : Instant) :
      ExecutiveGrantLineage facts directGrant parent root depth →
      child.grantor = parent.delegate → child.jurisdiction = parent.jurisdiction →
      facts.facts.delegatedBy child.grantor child.delegate child.jurisdiction atTime →
      parent.start.tick ≤ atTime.tick → atTime.tick ≤ child.start.tick →
      child.finish.tick ≤ parent.finish.tick → ¬ parent.revokedAt atTime →
      (∀ act, child.coversMatter act → parent.coversMatter act) →
      (∀ person, child.coversPerson person → parent.coversPerson person) →
      ExecutiveGrantLineage facts directGrant child root (depth + 1)

structure ExecutiveGrantCase where
  facts : CoherentFacts
  original : Mandate
  originalScope : GrantScope
  caseWithinJurisdiction : JurisdictionId → ActId → Prop
  originalScopeMatches : ∀ act,
    original.coversMatter act ↔ caseWithinJurisdiction original.jurisdiction act ∧ originalScope.covers act
  grantOrigin : GrantOrigin
  grantorHolder : PhysicalPersonId
  isApostolicSee : SubjectId → Prop
  ordinaryGrantorCoherent :
    grantOrigin = .ordinary ∨ grantOrigin = .otherOrdinary →
      original.grantor = .physical grantorHolder
  apostolicGrantorCoherent : grantOrigin = .apostolicSee →
    isApostolicSee original.grantor
  grantorOfficePower : OrdinaryOfficePower
  executiveKind : grantorOfficePower.powerKind = .executive
  grantAt : Instant
  grantEvent : Event
  grantOccurred : eventCoherent facts grantEvent
  grantEventTime : grantEvent.occurredAt = grantAt
  grantorOrdinaryPower :
    grantOrigin = .ordinary ∨ grantOrigin = .otherOrdinary →
      ordinaryGround facts grantorHolder grantorOfficePower grantAt
  actualDelegation : facts.facts.delegatedBy original.grantor
    original.delegate original.jurisdiction grantAt
  grantedExecutivePower : EventId → SubjectId → SubjectId → JurisdictionId → Prop
  actualExecutiveGrant : grantedExecutivePower grantEvent.id original.grantor original.delegate original.jurisdiction
  subdelegate : SubjectId
  subdelegationAct : ActId
  subScope : GrantScope
  proposedSubgrant : Mandate
  subgrantGrantor : proposedSubgrant.grantor = original.delegate
  subgrantDelegate : proposedSubgrant.delegate = subdelegate
  sameJurisdiction : proposedSubgrant.jurisdiction = original.jurisdiction
  subScopeMatches : ∀ act,
    proposedSubgrant.coversMatter act ↔ caseWithinJurisdiction original.jurisdiction act ∧ subScope.covers act
  subdelegationAt : Instant
  validSubdelegationForm : ActId → Prop
  subdelegationOf : ActId → SubjectId → SubjectId → JurisdictionId → Prop
  plannedSubdelegation : subdelegationOf subdelegationAct
    original.delegate subdelegate original.jurisdiction
  grantTermsReviewed : Prop
  selectedPersonallyByGrant : EventId → SubjectId → JurisdictionId → Prop
  expresslyForbidsSubdelegationByGrant : EventId → SubjectId → JurisdictionId → Prop
  grantsExpressSubdelegationPermission : WitnessId → SubjectId → SubjectId → JurisdictionId → GrantScope → ActId → Prop
  permissionOperative : WitnessId → Instant → Prop
  directGrantOrigin : Mandate → Prop
  lineageRoot : SubjectId
  lineageDepth : Nat
  actualLineage : ExecutiveGrantLineage facts directGrantOrigin original lineageRoot lineageDepth
  expressFurtherPermissionBy : WitnessId → SubjectId → SubjectId → JurisdictionId → ActId → GrantScope → Prop

def ExecutiveGrantCase.alreadySubdelegated (c : ExecutiveGrantCase) : Prop :=
  0 < c.lineageDepth

def ExecutiveGrantCase.expressPermissionForFurtherSubdelegation (c : ExecutiveGrantCase) : Prop :=
  ∃ witness, c.expressFurtherPermissionBy witness c.lineageRoot c.original.delegate
      c.original.jurisdiction c.subdelegationAct c.subScope ∧
    c.permissionOperative witness c.subdelegationAt

def ExecutiveGrantCase.selectedForPersonalQualifications (c : ExecutiveGrantCase) : Prop :=
  c.selectedPersonallyByGrant c.grantEvent.id c.original.delegate c.original.jurisdiction

def ExecutiveGrantCase.subdelegationExpresslyForbidden (c : ExecutiveGrantCase) : Prop :=
  c.expresslyForbidsSubdelegationByGrant c.grantEvent.id c.original.delegate c.original.jurisdiction

def ExecutiveGrantCase.expressPermissionFromOriginalGrantor (c : ExecutiveGrantCase) : Prop :=
  ∃ witness,
    c.grantsExpressSubdelegationPermission witness c.original.grantor c.original.delegate
      c.original.jurisdiction c.subScope c.subdelegationAct ∧
    c.permissionOperative witness c.subdelegationAt

/-- A subgrant cannot extend the power of the original mandate in
matter, persons, or time. Origin of grant and subdelegation depth are
tested by the respective clauses. -/
def SubdelegationPreservesGrantedScope (c : ExecutiveGrantCase) : Prop :=
  ScopeWithin c.subScope c.originalScope ∧
  (∀ person, c.proposedSubgrant.coversPerson person → c.original.coversPerson person) ∧
  c.grantAt.tick ≤ c.subdelegationAt.tick ∧
  c.original.start.tick ≤ c.subdelegationAt.tick ∧
  c.subdelegationAt.tick ≤ c.original.finish.tick ∧
  ¬ c.original.revokedAt c.subdelegationAt ∧
  c.subdelegationAt.tick ≤ c.proposedSubgrant.start.tick ∧
  c.proposedSubgrant.finish.tick ≤ c.original.finish.tick

/-- The ordinary's authorization to grant executive power exists
before the delegation takes place, and concerns the same jurisdiction,
actual possessed power and scope contemplated in the proposed grant. -/
structure OrdinaryExecutiveDelegationCase where
  facts : CoherentFacts
  grantor : PhysicalPersonId
  recipient : SubjectId
  power : OrdinaryOfficePower
  executiveKind : power.powerKind = .executive
  instant : Instant
  holdsOrdinaryPower : ordinaryGround facts grantor power instant
  proposedGrant : ActId
  proposedScope : GrantScope
  caseWithinPower : JurisdictionId → ActId → Prop
  legallyCompetentToDelegate : PhysicalPersonId → JurisdictionId → GrantScope → Instant → Prop
  exceptionSurveyComplete : Prop
  restrictingLawApplies : VersionId → ActId → JurisdictionId → Instant → Prop
  expresslyRestrictsDelegation : VersionId → PhysicalPersonId → SubjectId → GrantScope → Prop

def OrdinaryDelegationLawExceptionByCanon137p1 (c : OrdinaryExecutiveDelegationCase) : Prop :=
  ∃ law, c.restrictingLawApplies law c.proposedGrant c.power.jurisdiction c.instant ∧
    c.expresslyRestrictsDelegation law c.grantor c.recipient c.proposedScope

def OrdinaryDelegationScopeByCanon137p1 (c : OrdinaryExecutiveDelegationCase) : Prop :=
  match c.proposedScope with
  | .single act => c.caseWithinPower c.power.jurisdiction act
  | .determined acts => acts ≠ [] ∧ ∀ act, act ∈ acts → c.caseWithinPower c.power.jurisdiction act
  | .allCases => True

def OrdinaryDelegationRouteByCanon137p1 (c : OrdinaryExecutiveDelegationCase) : Prop :=
  OrdinaryDelegationScopeByCanon137p1 c ∧
  c.legallyCompetentToDelegate c.grantor c.power.jurisdiction c.proposedScope c.instant ∧
  c.exceptionSurveyComplete ∧ ¬ OrdinaryDelegationLawExceptionByCanon137p1 c

theorem ordinary_executive_power_can_delegate_single_or_all_cases
    (c : OrdinaryExecutiveDelegationCase)
    (scope : OrdinaryDelegationScopeByCanon137p1 c)
    (competent : c.legallyCompetentToDelegate c.grantor c.power.jurisdiction c.proposedScope c.instant)
    (survey : c.exceptionSurveyComplete)
    (noException : ¬ OrdinaryDelegationLawExceptionByCanon137p1 c) :
    OrdinaryDelegationRouteByCanon137p1 c :=
  ⟨scope,competent,survey,noException⟩

theorem express_law_exception_blocks_ordinary_delegation_default
    (c : OrdinaryExecutiveDelegationCase)
    (exception : OrdinaryDelegationLawExceptionByCanon137p1 c) :
    ¬ OrdinaryDelegationRouteByCanon137p1 c :=
  fun allowed => allowed.2.2.2 exception

def ApostolicSubdelegationByCanon137p2 (c : ExecutiveGrantCase) : Prop :=
  c.grantOrigin = .apostolicSee ∧
  ¬ c.alreadySubdelegated ∧
  ¬ c.selectedForPersonalQualifications ∧
  ¬ c.subdelegationExpresslyForbidden ∧
  c.grantTermsReviewed ∧
  c.validSubdelegationForm c.subdelegationAct ∧
  SubdelegationPreservesGrantedScope c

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
  exact outside allowed.2.2.2.2.2.2.1

def OtherOrdinarySubdelegationByCanon137p3
    (c : ExecutiveGrantCase) : Prop :=
  c.grantOrigin = .otherOrdinary ∧
  ¬ c.isApostolicSee c.original.grantor ∧
  ¬ c.alreadySubdelegated ∧
  c.grantTermsReviewed ∧
  ¬ c.subdelegationExpresslyForbidden ∧
  c.validSubdelegationForm c.subdelegationAct ∧
  SubdelegationPreservesGrantedScope c ∧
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
  rcases allowed.2.2.2.2.2.2.2 with ⟨_, act, single⟩ | ⟨restricted, _⟩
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
  rcases allowed.2.2.2.2.2.2.2 with ⟨all, _⟩ | ⟨_, express⟩
  · rw [determined] at all
    cases all
  · exact express

def FurtherSubdelegationByCanon137p4 (c : ExecutiveGrantCase) : Prop :=
  c.alreadySubdelegated ∧
  c.expressPermissionForFurtherSubdelegation ∧
  c.grantTermsReviewed ∧ ¬ c.subdelegationExpresslyForbidden ∧
  c.validSubdelegationForm c.subdelegationAct ∧
  SubdelegationPreservesGrantedScope c

theorem no_express_permission_blocks_second_subdelegation
    (c : ExecutiveGrantCase)
    (noPermission : ¬ c.expressPermissionForFurtherSubdelegation) :
    ¬ FurtherSubdelegationByCanon137p4 c := by
  intro permitted
  exact noPermission permitted.2.1

end CanonLaw.Stage4.ExecutiveSubdelegation
