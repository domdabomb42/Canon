import CanonLaw.Stage4.DispensationAuthorityAndLimits

/-! Cc.87–88, local witness in
`data/processed/reconciled-candidate-inventory.json`. The authority routes
are attached to a particular law, act, territory, subject, and time. The
judgments and legal classifications remain explicit contextual premises. -/
namespace CanonLaw.Stage4.DispensationCompetence

open CanonLaw.Ontology
open CanonLaw.Stage4.DispensationAuthorityAndLimits

inductive DisciplinaryLawOrigin where
  | universal | supremeParticular | diocesan | plenaryCouncil
  | provincialCouncil | bishopsConference
  deriving DecidableEq

structure DispensationCompetenceCase where
  authority : GrantingAuthorityModel
  territory : TerritoryId
  faithful : SubjectId
  sameBeneficiary : faithful = authority.matter.proposedAct.beneficiary
  faithfulAt : SubjectId → Instant → Prop
  origin : DisciplinaryLawOrigin
  lawOrigin : VersionId → DisciplinaryLawOrigin → Prop
  originMatches : lawOrigin authority.matter.law origin
  diocesanBishopOf : SubjectId → TerritoryId → Instant → Prop
  localOrdinaryOf : SubjectId → TerritoryId → Instant → Prop
  ordinaryAt : SubjectId → Instant → Prop
  subjectOf : SubjectId → SubjectId → Instant → Prop
  actuallyPresentIn : SubjectId → TerritoryId → Instant → Prop
  lawIssuedForTerritory : VersionId → TerritoryId → Prop
  lawIssuedForSubject : VersionId → SubjectId → Prop
  disciplinary : VersionId → Prop
  procedural : VersionId → Prop
  penal : VersionId → Prop
  reservedToApostolicSee : VersionId → Prop
  reservedToOtherAuthority : VersionId → Prop
  judgesContributesToSpiritualGood : SubjectId → SubjectId → ActId → Prop
  judgesContributesToGoodOfFaithful : SubjectId → SubjectId → ActId → Prop
  difficultRecourseToHolySee : ActId → Instant → Prop
  graveHarmInDelay : ActId → Instant → Prop
  holySeeCustomarilyGrantsInCircumstances : VersionId → ActId → Instant → Prop
  canon291LimitSatisfied : ActId → Prop

def ScopeOfCanon87p1 (c : DispensationCompetenceCase) : Prop :=
  let actor := c.authority.matter.proposedAct.issuer
  let atTime := c.authority.matter.proposedAct.issuedAt
  (c.lawIssuedForTerritory c.authority.matter.law c.territory ∧
    (c.subjectOf c.faithful actor atTime ∨ c.actuallyPresentIn c.faithful c.territory atTime)) ∨
  (c.lawIssuedForSubject c.authority.matter.law c.faithful ∧
    c.subjectOf c.faithful actor atTime)

def SubjectMatterOfCanon87 (c : DispensationCompetenceCase) : Prop :=
  (c.origin = .universal ∨ c.origin = .supremeParticular) ∧
  c.disciplinary c.authority.matter.law ∧
  ¬ c.procedural c.authority.matter.law ∧
  ¬ c.penal c.authority.matter.law

def BishopRouteByCanon87p1 (c : DispensationCompetenceCase) : Prop :=
  c.authority.matter.merelyEcclesiastical c.authority.matter.law ∧
  c.faithfulAt c.faithful c.authority.matter.proposedAct.issuedAt ∧
  c.diocesanBishopOf c.authority.matter.proposedAct.issuer c.territory
    c.authority.matter.proposedAct.issuedAt ∧
  ScopeOfCanon87p1 c ∧ SubjectMatterOfCanon87 c ∧
  ¬ c.reservedToApostolicSee c.authority.matter.law ∧
  ¬ c.reservedToOtherAuthority c.authority.matter.law ∧
  c.judgesContributesToSpiritualGood c.authority.matter.proposedAct.issuer
    c.faithful c.authority.matter.proposedAct.identity

def EmergencyOrdinaryRouteByCanon87p2
    (c : DispensationCompetenceCase) : Prop :=
  c.authority.matter.merelyEcclesiastical c.authority.matter.law ∧
  c.faithfulAt c.faithful c.authority.matter.proposedAct.issuedAt ∧
  c.ordinaryAt c.authority.matter.proposedAct.issuer
    c.authority.matter.proposedAct.issuedAt ∧
  ScopeOfCanon87p1 c ∧ SubjectMatterOfCanon87 c ∧
  ¬ c.reservedToOtherAuthority c.authority.matter.law ∧
  c.difficultRecourseToHolySee c.authority.matter.proposedAct.identity
    c.authority.matter.proposedAct.issuedAt ∧
  c.graveHarmInDelay c.authority.matter.proposedAct.identity
    c.authority.matter.proposedAct.issuedAt ∧
  c.holySeeCustomarilyGrantsInCircumstances c.authority.matter.law
    c.authority.matter.proposedAct.identity c.authority.matter.proposedAct.issuedAt ∧
  c.canon291LimitSatisfied c.authority.matter.proposedAct.identity

theorem apostolic_reservation_blocks_bishop_default
    (c : DispensationCompetenceCase)
    (reserved : c.reservedToApostolicSee c.authority.matter.law) :
    ¬ BishopRouteByCanon87p1 c := by
  intro route
  exact route.2.2.2.2.2.1 reserved

theorem apostolic_reservation_does_not_bar_emergency_route
    (c : DispensationCompetenceCase)
    (route : EmergencyOrdinaryRouteByCanon87p2 c)
    (reserved : c.reservedToApostolicSee c.authority.matter.law) :
    EmergencyOrdinaryRouteByCanon87p2 c ∧
      ¬ BishopRouteByCanon87p1 c :=
  ⟨route, apostolic_reservation_blocks_bishop_default c reserved⟩

theorem no_grave_harm_blocks_emergency_route
    (c : DispensationCompetenceCase)
    (noHarm : ¬ c.graveHarmInDelay c.authority.matter.proposedAct.identity
      c.authority.matter.proposedAct.issuedAt) :
    ¬ EmergencyOrdinaryRouteByCanon87p2 c := by
  intro route
  exact noHarm route.2.2.2.2.2.2.2.1

def LocalOrdinaryRouteByCanon88 (c : DispensationCompetenceCase) : Prop :=
  c.authority.matter.merelyEcclesiastical c.authority.matter.law ∧
  c.faithfulAt c.faithful c.authority.matter.proposedAct.issuedAt ∧
  c.localOrdinaryOf c.authority.matter.proposedAct.issuer c.territory
    c.authority.matter.proposedAct.issuedAt ∧
  c.lawIssuedForTerritory c.authority.matter.law c.territory ∧
  (c.subjectOf c.faithful c.authority.matter.proposedAct.issuer c.authority.matter.proposedAct.issuedAt ∨
    c.actuallyPresentIn c.faithful c.territory c.authority.matter.proposedAct.issuedAt) ∧
  (c.origin = .diocesan ∨
    ((c.origin = .plenaryCouncil ∨ c.origin = .provincialCouncil ∨
        c.origin = .bishopsConference) ∧
      c.judgesContributesToGoodOfFaithful c.authority.matter.proposedAct.issuer
        c.faithful c.authority.matter.proposedAct.identity))

theorem diocesan_law_does_not_need_council_good_judgment
    (c : DispensationCompetenceCase)
    (base : c.authority.matter.merelyEcclesiastical c.authority.matter.law)
    (faithful : c.faithfulAt c.faithful c.authority.matter.proposedAct.issuedAt)
    (ordinary : c.localOrdinaryOf c.authority.matter.proposedAct.issuer
      c.territory c.authority.matter.proposedAct.issuedAt)
    (scope : c.lawIssuedForTerritory c.authority.matter.law c.territory)
    (subjectOrPresent : c.subjectOf c.faithful c.authority.matter.proposedAct.issuer c.authority.matter.proposedAct.issuedAt ∨
      c.actuallyPresentIn c.faithful c.territory c.authority.matter.proposedAct.issuedAt)
    (origin : c.origin = .diocesan) :
    LocalOrdinaryRouteByCanon88 c :=
  ⟨base, faithful, ordinary, scope, subjectOrPresent, Or.inl origin⟩

theorem council_law_requires_good_judgment
    (c : DispensationCompetenceCase)
    (route : LocalOrdinaryRouteByCanon88 c)
    (notDiocesan : c.origin ≠ .diocesan) :
    c.judgesContributesToGoodOfFaithful c.authority.matter.proposedAct.issuer
      c.faithful c.authority.matter.proposedAct.identity := by
  rcases route.2.2.2.2.2 with diocesan | ⟨_, good⟩
  · exact False.elim (notDiocesan diocesan)
  · exact good

end CanonLaw.Stage4.DispensationCompetence
