import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.GovernanceSubjects

/-! Book II, cc.204-211. Baptismal personhood and governance qualification
are reused from Stage 4 foundations. These models distinguish baptism,
communion, catechumenal relation, state, and mission; they do not decide
theological propositions from Lean. -/
namespace CanonLaw.Stage4.PeopleOfGod

open CanonLaw.Ontology
open CanonLaw.Stage4.BaptismalPersonhood

structure MissionOfFaithful where
  baptismalPerson : BaptismalPersonCase
  priestlyFunction : Prop
  propheticFunction : Prop
  royalFunction : Prop
  conditionProperToPerson : Prop
  calledToChurchMission : Prop

def FaithfulMissionByCanon204 (c : MissionOfFaithful) : Prop :=
  ConstitutedPersonByCanon96 c.baptismalPerson ∧
    (c.priestlyFunction ∧ c.propheticFunction ∧ c.royalFunction) ∧
    c.conditionProperToPerson ∧ c.calledToChurchMission

theorem canon204_mission_requires_baptismal_personhood_and_condition
    (c : MissionOfFaithful) (h : FaithfulMissionByCanon204 c) :
    ConstitutedPersonByCanon96 c.baptismalPerson ∧
      c.conditionProperToPerson ∧ c.calledToChurchMission :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

structure VisibleChurchGovernance where
  churchSocietyOrdered : Prop
  subsistsInCatholicChurch : Prop
  governedBySuccessorOfPeter : Prop
  bishopsInCommunionWithSuccessor : Prop

def GovernanceDescriptionByCanon204 (c : VisibleChurchGovernance) : Prop :=
  c.churchSocietyOrdered ∧ c.subsistsInCatholicChurch ∧
    c.governedBySuccessorOfPeter ∧ c.bishopsInCommunionWithSuccessor

theorem canon204_governance_description_requires_both_authority_components
    (c : VisibleChurchGovernance) (h : GovernanceDescriptionByCanon204 c) :
    c.governedBySuccessorOfPeter ∧ c.bishopsInCommunionWithSuccessor :=
  ⟨h.2.2.1, h.2.2.2⟩

structure FullCommunionCase where
  baptized : Prop
  visibleUnionWithChrist : Prop
  professionOfFaithBond : Prop
  sacramentalBond : Prop
  ecclesiasticalGovernanceBond : Prop

def FullyInCommunionByCanon205 (c : FullCommunionCase) : Prop :=
  c.baptized ∧ c.visibleUnionWithChrist ∧ c.professionOfFaithBond ∧
    c.sacramentalBond ∧ c.ecclesiasticalGovernanceBond

theorem canon205_full_communion_requires_all_three_visible_bonds
    (c : FullCommunionCase) (h : FullyInCommunionByCanon205 c) :
    c.professionOfFaithBond ∧ c.sacramentalBond ∧ c.ecclesiasticalGovernanceBond :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem baptism_without_visible_bonds_does_not_establish_full_communion
    (c : FullCommunionCase) (notProfession : ¬ c.professionOfFaithBond) :
    ¬ FullyInCommunionByCanon205 c := by
  intro h
  exact notProfession h.2.2.1

structure CatechumenCase where
  baptized : Prop
  explicitDesireForIncorporation : Prop
  faithHopeCharityLife : Prop
  churchSpecialUnion : Prop
  churchCherishesAsOwn : Prop
  invitedToGospelLife : Prop
  introducedToSacredRites : Prop
  receivesSpecifiedChristianPrerogatives : Prop

def CatechumenUnionByCanon206p1 (c : CatechumenCase) : Prop :=
  c.explicitDesireForIncorporation ∧ c.faithHopeCharityLife ∧
    c.churchSpecialUnion ∧ c.churchCherishesAsOwn

def CatechumenCareByCanon206p2 (c : CatechumenCase) : Prop :=
  c.invitedToGospelLife ∧ c.introducedToSacredRites ∧
    c.receivesSpecifiedChristianPrerogatives

theorem catechumenal_union_does_not_require_asserted_baptism
    (c : CatechumenCase) (h : CatechumenUnionByCanon206p1 c) :
    c.explicitDesireForIncorporation ∧ c.faithHopeCharityLife := ⟨h.1, h.2.1⟩

theorem catechumen_care_includes_gospel_invitation_and_rites
    (c : CatechumenCase) (h : CatechumenCareByCanon206p2 c) :
    c.invitedToGospelLife ∧ c.introducedToSacredRites := ⟨h.1, h.2.1⟩

theorem catechumenal_relation_can_precede_baptism :
    ∃ c : CatechumenCase, CatechumenUnionByCanon206p1 c ∧ ¬ c.baptized := by
  refine ⟨⟨False, True, True, True, True, True, True, True⟩, ?_, by simp⟩
  exact ⟨trivial, trivial, trivial, trivial⟩

inductive FaithfulState where
  | cleric
  | lay
  deriving DecidableEq, Repr

structure EcclesialRoleCase where
  memberOfFaithful : Prop
  sacredMinister : Prop
  calledClericInLaw : Prop
  notSacredMinister : Prop
  calledLayInLaw : Prop

def ClericalClassificationByCanon207p1 (c : EcclesialRoleCase) : Prop :=
  (c.memberOfFaithful ∧ c.sacredMinister) → c.calledClericInLaw

def LayClassificationByCanon207p1 (c : EcclesialRoleCase) : Prop :=
  (c.memberOfFaithful ∧ c.notSacredMinister) → c.calledLayInLaw

theorem sacred_minister_is_cleric_in_canonical_classification
    (c : EcclesialRoleCase) (h : ClericalClassificationByCanon207p1 c)
    (faithful : c.memberOfFaithful) (minister : c.sacredMinister) :
    c.calledClericInLaw := h ⟨faithful, minister⟩

theorem nonminister_is_lay_in_canonical_classification
    (c : EcclesialRoleCase) (h : LayClassificationByCanon207p1 c)
    (faithful : c.memberOfFaithful) (nonminister : c.notSacredMinister) :
    c.calledLayInLaw := h ⟨faithful, nonminister⟩

structure ConsecratedStateCase where
  faithfulState : FaithfulState
  professionOfEvangelicalCounsels : Prop
  vowsOrOtherSacredBond : Prop
  bondRecognizedAndSanctionedByChurch : Prop
  consecratedToGod : Prop
  servesSalvificMission : Prop
  outsideHierarchicalStructure : Prop
  belongsToChurchLifeAndHoliness : Prop

def ConsecratedFaithfulByCanon207p2 (c : ConsecratedStateCase) : Prop :=
  c.professionOfEvangelicalCounsels ∧ c.vowsOrOtherSacredBond ∧
    c.bondRecognizedAndSanctionedByChurch ∧ c.consecratedToGod ∧
    c.servesSalvificMission ∧ c.outsideHierarchicalStructure ∧
    c.belongsToChurchLifeAndHoliness

theorem consecrated_state_is_not_itself_hierarchical_membership
    (c : ConsecratedStateCase) (h : ConsecratedFaithfulByCanon207p2 c) :
    c.outsideHierarchicalStructure ∧ c.belongsToChurchLifeAndHoliness :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

structure FaithfulEqualityCase where
  sameBaptismalDignity : Prop
  sameActionEquality : Prop
  personsHaveDifferentConditionOrFunction : Prop
  cooperateAccordingToOwnCondition : Prop
  cooperateInBuildingBodyOfChrist : Prop

def EqualityByCanon208 (c : FaithfulEqualityCase) : Prop :=
  c.sameBaptismalDignity ∧ c.sameActionEquality ∧
    c.cooperateAccordingToOwnCondition ∧ c.cooperateInBuildingBodyOfChrist

theorem equality_of_dignity_can_coexist_with_distinct_functions :
    ∃ c : FaithfulEqualityCase,
      EqualityByCanon208 c ∧ c.personsHaveDifferentConditionOrFunction := by
  refine ⟨⟨True, True, True, True, True⟩, ?_, trivial⟩
  exact ⟨trivial, trivial, trivial, trivial⟩

structure UniversalAndParticularDuties where
  faithful : Prop
  maintainsCommunionWithChurch : Prop
  diligentInUniversalChurchDuties : Prop
  diligentInProperParticularChurchDuties : Prop
  belongsAccordingToLaw : Prop

def CommunionAndDutiesByCanon209 (c : UniversalAndParticularDuties) : Prop :=
  c.faithful ∧ c.maintainsCommunionWithChurch ∧
    c.diligentInUniversalChurchDuties ∧
    (c.belongsAccordingToLaw → c.diligentInProperParticularChurchDuties)

def CommunionDutyByCanon209p1 (c : UniversalAndParticularDuties) : Prop :=
  c.faithful → c.maintainsCommunionWithChurch

def UniversalChurchDutyByCanon209p2 (c : UniversalAndParticularDuties) : Prop :=
  c.faithful → c.diligentInUniversalChurchDuties

theorem faithful_must_maintain_communion
    (c : UniversalAndParticularDuties) (h : CommunionDutyByCanon209p1 c)
    (faithful : c.faithful) : c.maintainsCommunionWithChurch := h faithful

theorem faithful_owes_diligent_duties_to_universal_church
    (c : UniversalAndParticularDuties) (h : UniversalChurchDutyByCanon209p2 c)
    (faithful : c.faithful) : c.diligentInUniversalChurchDuties := h faithful

theorem particular_church_duties_depend_on_juridic_belonging
    (c : UniversalAndParticularDuties) (h : CommunionAndDutiesByCanon209 c)
    (belongs : c.belongsAccordingToLaw) :
    c.diligentInProperParticularChurchDuties := h.2.2.2 belongs

theorem particular_duty_is_conditioned_on_lawful_belonging
    (c : UniversalAndParticularDuties)
    (h : CommunionAndDutiesByCanon209 c)
    (belongs : c.belongsAccordingToLaw) :
    c.diligentInProperParticularChurchDuties := h.2.2.2 belongs

structure GrowthAndHolinessDuty where
  faithful : Prop
  conditionProperToPerson : Prop
  leadsHolyLife : Prop
  promotesChurchGrowth : Prop
  promotesContinualSanctification : Prop

def GrowthDutyByCanon210 (c : GrowthAndHolinessDuty) : Prop :=
  c.faithful → (c.conditionProperToPerson ∧ c.leadsHolyLife ∧
    c.promotesChurchGrowth ∧ c.promotesContinualSanctification)

theorem canon210_duties_are_condition_sensitive
    (c : GrowthAndHolinessDuty) (h : GrowthDutyByCanon210 c)
    (faithful : c.faithful) : c.conditionProperToPerson ∧ c.leadsHolyLife ∧
    c.promotesChurchGrowth ∧ c.promotesContinualSanctification := h faithful

structure EvangelizationRightAndDuty where
  faithful : Prop
  worksForUniversalReach : Prop
  divineMessageOfSalvation : Prop
  allPeopleAllTimesAllPlaces : Prop

def EvangelizationByCanon211 (c : EvangelizationRightAndDuty) : Prop :=
  c.faithful → (c.worksForUniversalReach ∧ c.divineMessageOfSalvation ∧
    c.allPeopleAllTimesAllPlaces)

theorem canon211_work_is_both_right_and_duty
    (c : EvangelizationRightAndDuty) (h : EvangelizationByCanon211 c)
    (faithful : c.faithful) : c.worksForUniversalReach := (h faithful).1

end CanonLaw.Stage4.PeopleOfGod
