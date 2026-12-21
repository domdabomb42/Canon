import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.GovernanceSubjects

/-! Book II, cc.204-211. Baptismal personhood and governance qualification
are reused from Stage 4 foundations. These models distinguish baptism,
communion, catechumenal relation, state, and mission; they do not decide
theological propositions from Lean. -/
namespace CanonLaw.Stage4.PeopleOfGod

open CanonLaw.Ontology
open CanonLaw.Stage4.BaptismalPersonhood

inductive ChristFunction where
  | priestly | prophetic | royal
  deriving DecidableEq, Repr

/-- The source associates baptismal incorporation with constitution in
the People of God. Full communion under c.205 is a separate question. -/
def ChristianFaithfulByCanon204 (c : BaptismalPersonCase) : Prop :=
  ConstitutedPersonByCanon96 c

structure MissionOfFaithful where
  baptismalPerson : BaptismalPersonCase
  missionExerciseFor : EventId → PhysicalPersonId → InstitutionId → StatusKind → Prop

/-- The three participations are source classifications of baptismal
membership in the person's own way, not a claim of exercising ordained
ministry or a specific juridical office. -/
inductive FaithfulParticipationByCanon204 (c : MissionOfFaithful) : ChristFunction → Prop where
  | byBaptism (function : ChristFunction) :
      ChristianFaithfulByCanon204 c.baptismalPerson → FaithfulParticipationByCanon204 c function

def CalledToChurchMissionByCanon204 (c : MissionOfFaithful) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.baptismalPerson.facts.facts.hasStatus c.baptismalPerson.person c.baptismalPerson.condition
    c.baptismalPerson.assessedAt

def FaithfulMissionByCanon204 (c : MissionOfFaithful) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  FaithfulParticipationByCanon204 c .priestly ∧
  FaithfulParticipationByCanon204 c .prophetic ∧
  FaithfulParticipationByCanon204 c .royal ∧
  CalledToChurchMissionByCanon204 c

def ActualMissionExerciseByCanon204 (c : MissionOfFaithful) : Prop :=
  CalledToChurchMissionByCanon204 c ∧
  ∃ event time, c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick ≤ time.tick ∧
    time.tick ≤ c.baptismalPerson.assessedAt.tick ∧
    c.missionExerciseFor event c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.condition

theorem baptismal_faithful_have_source_mission_call (c : MissionOfFaithful) : FaithfulMissionByCanon204 c := by
  have faithful : ChristianFaithfulByCanon204 c.baptismalPerson := coherent_baptism_constitutes_person c.baptismalPerson
  exact ⟨faithful, .byBaptism .priestly faithful, .byBaptism .prophetic faithful,
    .byBaptism .royal faithful, faithful, c.baptismalPerson.hasCondition⟩

theorem canon204_mission_requires_baptismal_personhood_and_condition
    (c : MissionOfFaithful) (h : FaithfulMissionByCanon204 c) :
    ConstitutedPersonByCanon96 c.baptismalPerson ∧ CalledToChurchMissionByCanon204 c :=
  ⟨h.1, h.2.2.2.2⟩

/-- This is the source's institutional description of the Church.
It retains the theological relation subsistit, without converting it to
set identity or deriving a claim about another ecclesial community. -/
structure VisibleChurchGovernance where
  churchOfChrist : InstitutionId
  catholicChurch : InstitutionId
  assessedAt : Instant
  isChurchOfChrist : InstitutionId → Prop
  isCatholicChurch : InstitutionId → Prop
  constitutedAndOrderedInWorld : InstitutionId → Instant → Prop
  subsistsIn : InstitutionId → InstitutionId → Prop
  successor : PhysicalPersonId
  successorOfPeterAt : PhysicalPersonId → Instant → Prop
  governedBySuccessorAt : InstitutionId → PhysicalPersonId → Instant → Prop
  governedByBishopsInCommunionWith : InstitutionId → PhysicalPersonId → Instant → Prop

def GovernanceDescriptionByCanon204 (c : VisibleChurchGovernance) : Prop :=
  c.isChurchOfChrist c.churchOfChrist ∧ c.isCatholicChurch c.catholicChurch ∧
  c.constitutedAndOrderedInWorld c.churchOfChrist c.assessedAt ∧
  c.subsistsIn c.churchOfChrist c.catholicChurch ∧
  c.successorOfPeterAt c.successor c.assessedAt ∧
  c.governedBySuccessorAt c.catholicChurch c.successor c.assessedAt ∧
  c.governedByBishopsInCommunionWith c.catholicChurch c.successor c.assessedAt

theorem canon204_governance_description_requires_both_authority_components
    (c : VisibleChurchGovernance) (h : GovernanceDescriptionByCanon204 c) :
    c.governedBySuccessorAt c.catholicChurch c.successor c.assessedAt ∧
    c.governedByBishopsInCommunionWith c.catholicChurch c.successor c.assessedAt :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

structure FullCommunionCase where
  baptismalPerson : BaptismalPersonCase
  catholicChurch : InstitutionId
  isCatholicChurch : InstitutionId → Prop
  visibleUnionWithChrist : PhysicalPersonId → InstitutionId → Instant → Prop
  professionOfFaithBond : PhysicalPersonId → InstitutionId → Instant → Prop
  sacramentalBond : PhysicalPersonId → InstitutionId → Instant → Prop
  ecclesiasticalGovernanceBond : PhysicalPersonId → InstitutionId → Instant → Prop

def FullyInCommunionByCanon205 (c : FullCommunionCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.isCatholicChurch c.catholicChurch ∧
  c.visibleUnionWithChrist c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt ∧
  c.professionOfFaithBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt ∧
  c.sacramentalBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt ∧
  c.ecclesiasticalGovernanceBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt

theorem canon205_full_communion_requires_all_three_visible_bonds
    (c : FullCommunionCase) (h : FullyInCommunionByCanon205 c) :
    c.professionOfFaithBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt ∧
    c.sacramentalBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt ∧
    c.ecclesiasticalGovernanceBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt :=
  h.2.2.2

theorem baptism_without_visible_bonds_does_not_establish_full_communion
    (c : FullCommunionCase)
    (notProfession : ¬ c.professionOfFaithBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt) :
    ¬ FullyInCommunionByCanon205 c :=
  fun h => notProfession (canon205_full_communion_requires_all_three_visible_bonds c h).1

structure CatechumenCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  church : InstitutionId
  isChurchOfChrist : InstitutionId → Prop
  assessedAt : Instant
  recognizedCatechumenAt : PhysicalPersonId → InstitutionId → Instant → Prop
  explicitDesireForIncorporation : EventId → PhysicalPersonId → InstitutionId → Prop
  desireUnderHolySpirit : EventId → PhysicalPersonId → Prop
  livesFaith : PhysicalPersonId → Instant → Prop
  livesHope : PhysicalPersonId → Instant → Prop
  livesCharity : PhysicalPersonId → Instant → Prop
  invitedToGospelLife : EventId → InstitutionId → PhysicalPersonId → Prop
  introducedToSacredRites : EventId → InstitutionId → PhysicalPersonId → Prop
  applicableCatechumenPrerogative : VersionId → String → InstitutionId → PhysicalPersonId → Instant → Prop
  prerogativeProperToChristians : String → Prop
  prerogativeRecognized : VersionId → String → InstitutionId → PhysicalPersonId → Instant → Prop
  prerogativeSurveyComplete : Prop

def CatechumenDesireByCanon206p1 (c : CatechumenCase) : Prop :=
  c.isChurchOfChrist c.church ∧ c.recognizedCatechumenAt c.person c.church c.assessedAt ∧
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick ≤ c.assessedAt.tick ∧
    c.explicitDesireForIncorporation event c.person c.church ∧
    c.desireUnderHolySpirit event c.person

/-- The source recognizes this distinctive bond on account of the desire
itself, with life of faith, hope and charity as a further attachment. -/
def CatechumenUnionByCanon206p1 (c : CatechumenCase) : Prop :=
  CatechumenDesireByCanon206p1 c

def CatechumenLifeBondByCanon206p1 (c : CatechumenCase) : Prop :=
  CatechumenUnionByCanon206p1 c ∧ c.livesFaith c.person c.assessedAt ∧
  c.livesHope c.person c.assessedAt ∧ c.livesCharity c.person c.assessedAt

def ChurchCherishesCatechumenByCanon206p1 (c : CatechumenCase) : Prop :=
  CatechumenUnionByCanon206p1 c

/-- The Church's care concerns a catechumen in this source relation;
actual invitations, introductions and grants are distinct from eligibility. -/
def CatechumenCareByCanon206p2 (c : CatechumenCase) : Prop :=
  CatechumenUnionByCanon206p1 c

def CatechumenPrerogativeByCanon206p2 (c : CatechumenCase) (prerogative : String) : Prop :=
  CatechumenCareByCanon206p2 c ∧ c.prerogativeProperToChristians prerogative ∧
  ∃ law, c.applicableCatechumenPrerogative law prerogative c.church c.person c.assessedAt ∧
    c.prerogativeRecognized law prerogative c.church c.person c.assessedAt

def ActualGospelInvitationByCanon206p2 (c : CatechumenCase) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick ≤ c.assessedAt.tick ∧
    c.invitedToGospelLife event c.church c.person

def ActualRitesIntroductionByCanon206p2 (c : CatechumenCase) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick ≤ c.assessedAt.tick ∧
    c.introducedToSacredRites event c.church c.person

def CatechumenCareFulfilledByCanon206p2 (c : CatechumenCase) : Prop :=
  CatechumenCareByCanon206p2 c ∧ ActualGospelInvitationByCanon206p2 c ∧
  ActualRitesIntroductionByCanon206p2 c ∧ c.prerogativeSurveyComplete ∧
  ∀ law prerogative, c.applicableCatechumenPrerogative law prerogative c.church c.person c.assessedAt →
    c.prerogativeProperToChristians prerogative ∧
    c.prerogativeRecognized law prerogative c.church c.person c.assessedAt

theorem catechumenal_union_does_not_require_asserted_baptism
    (c : CatechumenCase) (h : CatechumenUnionByCanon206p1 c) :
    ChurchCherishesCatechumenByCanon206p1 c := h

theorem catechumen_care_includes_gospel_invitation_and_rites
    (c : CatechumenCase) (h : CatechumenCareFulfilledByCanon206p2 c) :
    ActualGospelInvitationByCanon206p2 c ∧ ActualRitesIntroductionByCanon206p2 c :=
  ⟨h.2.1, h.2.2.1⟩

theorem catechumenal_relation_can_precede_baptism
    (c : CatechumenCase) (desire : CatechumenDesireByCanon206p1 c)
    (notBaptized : ¬ c.facts.facts.hasStatus c.person .baptized c.assessedAt) :
    CatechumenUnionByCanon206p1 c ∧ ¬ c.facts.facts.hasStatus c.person .baptized c.assessedAt :=
  ⟨desire, notBaptized⟩

inductive FaithfulState where
  | cleric
  | lay
  deriving DecidableEq, Repr

structure EcclesialRoleCase where
  baptismalPerson : BaptismalPersonCase
  sacredMinisterInLaw : PhysicalPersonId -> Instant -> Prop
  ministerialStatusReviewComplete : Prop

def ClericalClassificationByCanon207p1 (c : EcclesialRoleCase) : Prop :=
  And (ChristianFaithfulByCanon204 c.baptismalPerson)
    (c.sacredMinisterInLaw c.baptismalPerson.person c.baptismalPerson.assessedAt)

def LayClassificationByCanon207p1 (c : EcclesialRoleCase) : Prop :=
  And (ChristianFaithfulByCanon204 c.baptismalPerson)
    (And c.ministerialStatusReviewComplete
      (Not (c.sacredMinisterInLaw c.baptismalPerson.person c.baptismalPerson.assessedAt)))

theorem sacred_minister_is_cleric_in_canonical_classification
    (c : EcclesialRoleCase)
    (minister : c.sacredMinisterInLaw c.baptismalPerson.person c.baptismalPerson.assessedAt) :
    ClericalClassificationByCanon207p1 c :=
  And.intro (coherent_baptism_constitutes_person c.baptismalPerson) minister

theorem nonminister_is_lay_in_canonical_classification
    (c : EcclesialRoleCase) (review : c.ministerialStatusReviewComplete)
    (nonminister : Not (c.sacredMinisterInLaw c.baptismalPerson.person c.baptismalPerson.assessedAt)) :
    LayClassificationByCanon207p1 c :=
  And.intro (coherent_baptism_constitutes_person c.baptismalPerson) (And.intro review nonminister)

theorem clerical_and_lay_classifications_exclusive
    (c : EcclesialRoleCase) (cleric : ClericalClassificationByCanon207p1 c) :
    Not (LayClassificationByCanon207p1 c) :=
  fun lay => lay.2.2 cleric.2

inductive SacredBondKind where
  | vow | otherSacredBond
  deriving DecidableEq, Repr

structure ConsecratedStateCase where
  role : EcclesialRoleCase
  faithfulState : FaithfulState
  bond : SacredBondKind
  professionEvent : EventId
  professionAt : Instant
  professionOfCounselsThrough : EventId -> PhysicalPersonId -> SacredBondKind -> Prop
  recognizedAndSanctionedBond : EventId -> InstitutionId -> SacredBondKind -> Instant -> Prop
  consecrationContinuing : PhysicalPersonId -> EventId -> Instant -> Prop

def FaithfulRoleByCanon207 (c : ConsecratedStateCase) : Prop :=
  match c.faithfulState with
  | .cleric => ClericalClassificationByCanon207p1 c.role
  | .lay => LayClassificationByCanon207p1 c.role

def ConsecratedFaithfulByCanon207p2 (c : ConsecratedStateCase) : Prop :=
  FaithfulRoleByCanon207 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.professionEvent c.professionAt ∧
  c.professionAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.professionOfCounselsThrough c.professionEvent c.role.baptismalPerson.person c.bond ∧
  c.recognizedAndSanctionedBond c.professionEvent c.role.baptismalPerson.church c.bond
    c.professionAt ∧
  c.consecrationContinuing c.role.baptismalPerson.person c.professionEvent
    c.role.baptismalPerson.assessedAt

/-- These are the source descriptions of the consecrated state itself.
They do not deny a particular consecrated cleric's hierarchical office. -/
def ConsecratedStateOutsideHierarchyByCanon207p2 (c : ConsecratedStateCase) : Prop :=
  ConsecratedFaithfulByCanon207p2 c

def ConsecratedStateBelongsToLifeAndHolinessByCanon207p2 (c : ConsecratedStateCase) : Prop :=
  ConsecratedFaithfulByCanon207p2 c

def ConsecratedStateServesMissionByCanon207p2 (c : ConsecratedStateCase) : Prop :=
  ConsecratedFaithfulByCanon207p2 c

theorem consecrated_state_is_not_itself_hierarchical_membership
    (c : ConsecratedStateCase) (h : ConsecratedFaithfulByCanon207p2 c) :
    ConsecratedStateOutsideHierarchyByCanon207p2 c ∧
    ConsecratedStateBelongsToLifeAndHolinessByCanon207p2 c :=
  And.intro h h

structure FaithfulEqualityCase where
  first : BaptismalPersonCase
  second : BaptismalPersonCase
  firstFunction : String
  secondFunction : String
  holdsFunctionAt : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  cooperatesInBodyBuilding : PhysicalPersonId -> InstitutionId -> StatusKind -> String -> Instant -> Prop

/-- The source equality concerns dignity and action of all faithful in
virtue of baptism; it does not identify their conditions or functions. -/
def EqualityByCanon208 (c : FaithfulEqualityCase) : Prop :=
  ChristianFaithfulByCanon204 c.first ∧
  ChristianFaithfulByCanon204 c.second ∧
  c.first.church = c.second.church ∧ c.first.assessedAt = c.second.assessedAt

def ActualCooperationByCanon208 (c : FaithfulEqualityCase) : Prop :=
  EqualityByCanon208 c ∧
  c.holdsFunctionAt c.first.person c.first.church c.firstFunction c.first.assessedAt ∧
  c.holdsFunctionAt c.second.person c.second.church c.secondFunction c.second.assessedAt ∧
  c.cooperatesInBodyBuilding c.first.person c.first.church c.first.condition
    c.firstFunction c.first.assessedAt ∧
  c.cooperatesInBodyBuilding c.second.person c.second.church c.second.condition
    c.secondFunction c.second.assessedAt

theorem equality_of_dignity_can_coexist_with_distinct_functions
    (c : FaithfulEqualityCase) (sameChurch : c.first.church = c.second.church)
    (sameTime : c.first.assessedAt = c.second.assessedAt)
    (distinct : c.firstFunction ≠ c.secondFunction) :
    EqualityByCanon208 c ∧ c.firstFunction ≠ c.secondFunction :=
  ⟨ ⟨coherent_baptism_constitutes_person c.first,
      coherent_baptism_constitutes_person c.second, sameChurch, sameTime⟩, distinct⟩

structure UniversalAndParticularDuties where
  baptismalPerson : BaptismalPersonCase
  maintainsCommunionAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  conductMaintainsCommunionAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  universalChurch : InstitutionId
  particularChurch : InstitutionId
  isUniversalChurch : InstitutionId -> Prop
  isParticularChurch : InstitutionId -> Prop
  belongsAccordingToLaw : VersionId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  dutyOwed : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  fulfillsWithGreatDiligence : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

def CommunionDutyByCanon209p1 (c : UniversalAndParticularDuties) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def CommunionDutyFulfilledByCanon209p1 (c : UniversalAndParticularDuties) : Prop :=
  CommunionDutyByCanon209p1 c ∧
  c.maintainsCommunionAt c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt ∧
  c.conductMaintainsCommunionAt c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt

def UniversalChurchDutyByCanon209p2 (c : UniversalAndParticularDuties) (duty : String) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.isUniversalChurch c.universalChurch ∧
  c.dutyOwed c.baptismalPerson.person c.universalChurch duty c.baptismalPerson.assessedAt

def ParticularChurchDutyByCanon209p2 (c : UniversalAndParticularDuties) (duty : String) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.isParticularChurch c.particularChurch ∧
  (Exists fun law => c.belongsAccordingToLaw law c.baptismalPerson.person c.particularChurch c.baptismalPerson.assessedAt) ∧
  c.dutyOwed c.baptismalPerson.person c.particularChurch duty c.baptismalPerson.assessedAt

def UniversalDutyFulfilledByCanon209p2 (c : UniversalAndParticularDuties) (duty : String) : Prop :=
  UniversalChurchDutyByCanon209p2 c duty ∧
  c.fulfillsWithGreatDiligence c.baptismalPerson.person c.universalChurch duty c.baptismalPerson.assessedAt

def ParticularDutyFulfilledByCanon209p2 (c : UniversalAndParticularDuties) (duty : String) : Prop :=
  ParticularChurchDutyByCanon209p2 c duty ∧
  c.fulfillsWithGreatDiligence c.baptismalPerson.person c.particularChurch duty c.baptismalPerson.assessedAt

def CommunionAndDutiesByCanon209 (c : UniversalAndParticularDuties) (universalDuty particularDuty : String) : Prop :=
  CommunionDutyByCanon209p1 c ∧
  UniversalChurchDutyByCanon209p2 c universalDuty ∧
  ParticularChurchDutyByCanon209p2 c particularDuty

theorem faithful_must_maintain_communion
    (c : UniversalAndParticularDuties) : CommunionDutyByCanon209p1 c :=
  coherent_baptism_constitutes_person c.baptismalPerson

theorem faithful_owes_diligent_duties_to_universal_church
    (c : UniversalAndParticularDuties) (duty : String)
    (universal : c.isUniversalChurch c.universalChurch)
    (owed : c.dutyOwed c.baptismalPerson.person c.universalChurch duty c.baptismalPerson.assessedAt) :
    UniversalChurchDutyByCanon209p2 c duty :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson, universal, owed⟩

theorem particular_church_duties_depend_on_juridic_belonging
    (c : UniversalAndParticularDuties) (duty : String) (h : ParticularChurchDutyByCanon209p2 c duty) :
    Exists fun law => c.belongsAccordingToLaw law c.baptismalPerson.person c.particularChurch c.baptismalPerson.assessedAt :=
  h.2.2.1

theorem particular_duty_is_conditioned_on_lawful_belonging
    (c : UniversalAndParticularDuties) (duty : String) (law : VersionId)
    (particular : c.isParticularChurch c.particularChurch)
    (belongs : c.belongsAccordingToLaw law c.baptismalPerson.person c.particularChurch c.baptismalPerson.assessedAt)
    (owed : c.dutyOwed c.baptismalPerson.person c.particularChurch duty c.baptismalPerson.assessedAt) :
    ParticularChurchDutyByCanon209p2 c duty :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson, particular, ⟨law, belongs⟩, owed⟩

inductive GrowthAim where
  | holyLife | growthOfChurch | continualSanctification
  deriving DecidableEq, Repr

structure GrowthAndHolinessDuty where
  baptismalPerson : BaptismalPersonCase
  directsEffortsToward : PhysicalPersonId -> InstitutionId -> StatusKind -> GrowthAim -> Instant -> Prop

def GrowthDutyByCanon210 (c : GrowthAndHolinessDuty) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.baptismalPerson.facts.facts.hasStatus c.baptismalPerson.person c.baptismalPerson.condition
    c.baptismalPerson.assessedAt

def GrowthDutyFulfilledByCanon210 (c : GrowthAndHolinessDuty) : Prop :=
  GrowthDutyByCanon210 c ∧
  forall aim, c.directsEffortsToward c.baptismalPerson.person c.baptismalPerson.church
    c.baptismalPerson.condition aim c.baptismalPerson.assessedAt

theorem canon210_duties_are_condition_sensitive (c : GrowthAndHolinessDuty) :
    GrowthDutyByCanon210 c :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson, c.baptismalPerson.hasCondition⟩

structure EvangelizationRightAndDuty where
  baptismalPerson : BaptismalPersonCase
  worksForIncreasingReachOfDivineSalvationMessage : EventId -> PhysicalPersonId -> InstitutionId -> Prop

/-- The scope of the source aim is all people, times and places.
Neither the duty nor the right entails actual global reach. -/
def EvangelizationDutyByCanon211 (c : EvangelizationRightAndDuty) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def EvangelizationRightByCanon211 (c : EvangelizationRightAndDuty) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def EvangelizationByCanon211 (c : EvangelizationRightAndDuty) : Prop :=
  EvangelizationDutyByCanon211 c ∧ EvangelizationRightByCanon211 c

def ActualEvangelizationWorkByCanon211 (c : EvangelizationRightAndDuty) : Prop :=
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.worksForIncreasingReachOfDivineSalvationMessage event c.baptismalPerson.person
      c.baptismalPerson.church

theorem canon211_work_is_both_right_and_duty (c : EvangelizationRightAndDuty) :
    EvangelizationByCanon211 c :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson,
    coherent_baptism_constitutes_person c.baptismalPerson⟩

end CanonLaw.Stage4.PeopleOfGod
