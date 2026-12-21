import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.JuridicContinuance
import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.ParticularChurches

/-! Book II, cc.573-606. Models the canonical state of consecrated life,
institute identity and governance, religious profession, and erection of
religious houses. Factual vocation and the theological nature of vows are not
reduced to canonical status predicates. -/
namespace CanonLaw.Stage4.ConsecratedLife

inductive ConsecrationBond where
  | publicVows | otherSacredBonds
  deriving DecidableEq, Repr

inductive InstituteForm where
  | religiousInstitute | secularInstitute | societyOfApostolicLife
  deriving DecidableEq, Repr

structure ConsecratedState where
  baptizedFaithful : Prop
  evangelicalCounselsProfession : Prop
  publicVowsOrOtherSacredBonds : Prop
  stableCanonicalState : Prop
  ecclesiasticalAuthorityRecognizes : Prop
  lifeConsecratedToGod : Prop
  charityPerfectionSought : Prop
  salvationOfWorldAndChurchService : Prop
  clericByConsecratedStateAlone : Prop
  recognizedAsStateInChurch : Prop
  consecratedLifeContributesToChurchLifeAndHoliness : Prop
  faithfulCalledToConsecratedLife : Prop
  callIncludesSpecialGiftForChurchMission : Prop
  evangelicalCounselsAreDivineGift : Prop
  ChurchReceivesGiftAndApprovesStableForms : Prop
  competentAuthorityInterpretsCounsels : Prop
  competentAuthorityRegulatesCounselPractice : Prop
  competentAuthorityApprovesStableForms : Prop
  multipleFormsOfConsecratedLife : Prop
  formsDifferByCharismAndGrace : Prop
  founderIntentApprovedByAuthority : Prop
  founderIntentDefinesNaturePurposeAndSpirit : Prop
  soundTraditionsPreserved : Prop

def ConsecratedLifeByCanon573p1 (c : ConsecratedState) : Prop :=
  (c.baptizedFaithful ∧ c.evangelicalCounselsProfession ∧
    c.publicVowsOrOtherSacredBonds ∧ c.ecclesiasticalAuthorityRecognizes) →
      (c.stableCanonicalState ∧ c.lifeConsecratedToGod)

def CounselProfessionEndByCanon573p2 (c : ConsecratedState) : Prop :=
  c.charityPerfectionSought ∧ c.salvationOfWorldAndChurchService

def ConsecrationNotClericalByCanon588 (c : ConsecratedState) : Prop :=
  ¬ c.clericByConsecratedStateAlone

def EcclesialPlaceByCanon574p1 (c : ConsecratedState) : Prop :=
  c.recognizedAsStateInChurch ∧ c.consecratedLifeContributesToChurchLifeAndHoliness

def ConsecratedVocationByCanon574p2 (c : ConsecratedState) : Prop :=
  c.faithfulCalledToConsecratedLife → c.callIncludesSpecialGiftForChurchMission

def DivineCounselGiftByCanon575 (c : ConsecratedState) : Prop :=
  c.evangelicalCounselsAreDivineGift ∧ c.ChurchReceivesGiftAndApprovesStableForms

def CompetentInterpretationByCanon576 (c : ConsecratedState) : Prop :=
  c.competentAuthorityInterpretsCounsels ∧ c.competentAuthorityRegulatesCounselPractice ∧
    c.competentAuthorityApprovesStableForms

def CharismaticFormsByCanon577 (c : ConsecratedState) : Prop :=
  c.multipleFormsOfConsecratedLife ∧ c.formsDifferByCharismAndGrace

def FounderCharismByCanon578 (c : ConsecratedState) : Prop :=
  c.founderIntentApprovedByAuthority ∧ c.founderIntentDefinesNaturePurposeAndSpirit ∧
    c.soundTraditionsPreserved

theorem public_profession_recognized_by_authority_establishes_consecrated_state
    (c : ConsecratedState) (h : ConsecratedLifeByCanon573p1 c)
    (baptized : c.baptizedFaithful) (profession : c.evangelicalCounselsProfession)
    (bond : c.publicVowsOrOtherSacredBonds) (recognized : c.ecclesiasticalAuthorityRecognizes) :
    c.stableCanonicalState ∧ c.lifeConsecratedToGod := h ⟨baptized, profession, bond, recognized⟩

theorem consecrated_state_alone_does_not_make_one_a_cleric
    (c : ConsecratedState) (h : ConsecrationNotClericalByCanon588 c) :
    ¬ c.clericByConsecratedStateAlone := h

theorem canon574p1_consecrated_life_has_recognized_place_in_church_life
    (c : ConsecratedState) (h : EcclesialPlaceByCanon574p1 c) :
    c.recognizedAsStateInChurch ∧ c.consecratedLifeContributesToChurchLifeAndHoliness := h

theorem canon574p2_special_vocation_is_related_to_church_mission
    (c : ConsecratedState) (h : ConsecratedVocationByCanon574p2 c)
    (called : c.faithfulCalledToConsecratedLife) : c.callIncludesSpecialGiftForChurchMission := h called

theorem canon575_church_receives_divine_counsel_gift
    (c : ConsecratedState) (h : DivineCounselGiftByCanon575 c) :
    c.evangelicalCounselsAreDivineGift ∧ c.ChurchReceivesGiftAndApprovesStableForms := h

theorem canon576_competent_authority_interprets_and_regulates_counsels
    (c : ConsecratedState) (h : CompetentInterpretationByCanon576 c) :
    c.competentAuthorityInterpretsCounsels ∧ c.competentAuthorityRegulatesCounselPractice ∧
      c.competentAuthorityApprovesStableForms := h

theorem canon577_consecrated_life_has_distinct_charismatic_forms
    (c : ConsecratedState) (h : CharismaticFormsByCanon577 c) :
    c.multipleFormsOfConsecratedLife ∧ c.formsDifferByCharismAndGrace := h

theorem canon578_approved_founder_intent_and_sound_traditions_define_institute_identity
    (c : ConsecratedState) (h : FounderCharismByCanon578 c) :
    c.founderIntentApprovedByAuthority ∧ c.founderIntentDefinesNaturePurposeAndSpirit ∧
      c.soundTraditionsPreserved := h

structure InstituteIdentity where
  form : InstituteForm
  evangelicalCounselsProfession : Prop
  publicEcclesialProfession : Prop
  commonLife : Prop
  ownCharism : Prop
  properLaw : Prop
  competentAuthorityApproval : Prop
  ecclesialMission : Prop
  apostolicActivity : Prop
  instituteDistinctFromAssociation : Prop
  instituteJuridicPersonality : Prop
  supremeModerator : Prop
  generalChapter : Prop
  ownAutonomyOfLifeAndGovernance : Prop

def InstituteIdentityByCanon573p2 (i : InstituteIdentity) : Prop :=
  i.ownCharism ∧ i.properLaw ∧ i.competentAuthorityApproval ∧ i.ecclesialMission

def InstituteJuridicPersonByCanon634p1 (i : InstituteIdentity) : Prop :=
  i.instituteJuridicPersonality

def InstituteGovernanceByCanon617 (i : InstituteIdentity) : Prop :=
  i.supremeModerator ∧ i.generalChapter ∧ i.ownAutonomyOfLifeAndGovernance

theorem institute_identity_includes_approved_charism_law_and_mission
    (i : InstituteIdentity) (h : InstituteIdentityByCanon573p2 i) :
    i.ownCharism ∧ i.properLaw ∧ i.competentAuthorityApproval ∧ i.ecclesialMission := h

theorem canon573p2_profession_unites_faithful_to_church_by_charity
    (c : ConsecratedState) (h : CounselProfessionEndByCanon573p2 c) :
    c.charityPerfectionSought ∧ c.salvationOfWorldAndChurchService := h

/-! Versioned c.604 §3 authority from the separately registered 2022 witness.
The model distinguishes diocesan from national competence and bounds each by
its own territory; it does not backdate the provision into the archived Latin
consolidation. -/
structure ConsecratedVirginAssociationCompetence where
  diocesanAssociation : Prop
  diocesanBishopRecognizesAndErects : Prop
  withinDiocesanTerritory : Prop
  nationalAssociation : Prop
  bishopsConferenceRecognizesAndErects : Prop
  withinConferenceTerritory : Prop

def ConsecratedVirginAssociationAuthorityByCanon604p3
    (a : ConsecratedVirginAssociationCompetence) : Prop :=
  (a.diocesanAssociation →
    (a.diocesanBishopRecognizesAndErects ∧ a.withinDiocesanTerritory)) ∧
  (a.nationalAssociation →
    (a.bishopsConferenceRecognizesAndErects ∧ a.withinConferenceTerritory))

theorem canon604p3_association_recognition_competence_is_level_and_territory_bounded
    (a : ConsecratedVirginAssociationCompetence)
    (h : ConsecratedVirginAssociationAuthorityByCanon604p3 a)
    (diocesan : a.diocesanAssociation) (national : a.nationalAssociation) :
    (a.diocesanBishopRecognizesAndErects ∧ a.withinDiocesanTerritory) ∧
      (a.bishopsConferenceRecognizesAndErects ∧ a.withinConferenceTerritory) :=
  ⟨h.1 diocesan, h.2 national⟩

theorem canon573p2_evangelical_counsels_seek_charity_perfection_and_church_service
    (c : ConsecratedState) (h : CounselProfessionEndByCanon573p2 c) :
    c.charityPerfectionSought ∧ c.salvationOfWorldAndChurchService := h

theorem institute_governance_has_moderator_chapter_and_proper_autonomy
    (i : InstituteIdentity) (h : InstituteGovernanceByCanon617 i) :
    i.supremeModerator ∧ i.generalChapter ∧ i.ownAutonomyOfLifeAndGovernance := h

structure ErectionOfInstitute where
  authorityCompetentByLaw : Prop
  consultsLocalOrdinary : Prop
  priorWrittenApostolicSeeLicense : Prop
  instituteErectedByFormalDecree : Prop
  instituteApprovedByHolySee : Prop
  instituteSuppressedByHolySee : Prop
  suppressionConsultsModerator : Prop
  suppressionProtectsAcquiredRights : Prop
  instituteJuridicPersonByLaw : Prop

def ErectionByCanon579 (e : ErectionOfInstitute) : Prop :=
  (e.authorityCompetentByLaw ∧ e.priorWrittenApostolicSeeLicense) → e.instituteErectedByFormalDecree

def ErectionByCanon579WrittenLicense2020 (e : ErectionOfInstitute) : Prop :=
  (e.authorityCompetentByLaw ∧ e.priorWrittenApostolicSeeLicense) → e.instituteErectedByFormalDecree

def HolySeeApprovalByCanon583 (e : ErectionOfInstitute) : Prop :=
  e.instituteApprovedByHolySee

def InstituteSuppressionByCanon584 (e : ErectionOfInstitute) : Prop :=
  e.instituteSuppressedByHolySee ∧ e.suppressionConsultsModerator ∧ e.suppressionProtectsAcquiredRights

def PersonalityByCanon634 (e : ErectionOfInstitute) : Prop :=
  e.instituteErectedByFormalDecree → e.instituteJuridicPersonByLaw

theorem institute_erection_requires_prior_written_apostolic_license
    (e : ErectionOfInstitute) (h : ErectionByCanon579 e)
    (competent : e.authorityCompetentByLaw) (license : e.priorWrittenApostolicSeeLicense) :
    e.instituteErectedByFormalDecree := h ⟨competent, license⟩

theorem canon579_amendment_requires_prior_written_apostolic_license
    (e : ErectionOfInstitute) (h : ErectionByCanon579WrittenLicense2020 e)
    (competent : e.authorityCompetentByLaw) (license : e.priorWrittenApostolicSeeLicense) :
    e.instituteErectedByFormalDecree := h ⟨competent, license⟩

theorem legitimate_institute_decree_confers_juridic_personality
    (e : ErectionOfInstitute) (h : PersonalityByCanon634 e)
    (erected : e.instituteErectedByFormalDecree) : e.instituteJuridicPersonByLaw := h erected

structure ReligiousLife where
  instituteCanonicalStatus : Prop
  publicVows : Prop
  commonFraternalLife : Prop
  livedUnderProperLaw : Prop
  religiousHouse : Prop
  houseErectedByCompetentSuperior : Prop
  diocesanBishopWrittenConsent : Prop
  consentForFirstHouse : Prop
  houseCanBeSuppressedByCompetentSuperior : Prop
  localOrdinaryConsultedBeforeSuppression : Prop
  religiousHouseHasPublicWorship : Prop
  stableCommunityEstablished : Prop
  apostolicSeePermissionForChurch : Prop
  superiorAppointedByProperLaw : Prop
  superiorReceivesMembersAccordingToProperLaw : Prop
  superiorExercisesAuthorityAccordingToLaw : Prop
  memberObedience : Prop
  publicWitnessSeparationAdaptedToInstitute : Prop
  houseUnderDesignatedSuperior : Prop
  houseOratory : Prop
  eucharistIsCommunityCenter : Prop
  monasteryOfNuns : Prop
  apostolicSeeLicenseForNunsMonastery : Prop
  houseServesChurchAndInstitute : Prop
  religiousLifeRequirementsSecured : Prop
  prudentProvisionForCommunityNeeds : Prop
  instituteWorksWithinDiocesanConsent : Prop
  clericalInstituteChurchAndMinistryPermitted : Prop
  changeToApostolicWorks : Prop
  diocesanConsentForChangeOfWorks : Prop
  changeOnlyInternalGovernanceOrDiscipline : Prop
  houseOfCanonsOrMonksSuiIuris : Prop
  ownModeratorAndAutonomousRegime : Prop
  ownModeratorIsMajorSuperior : Prop
  associatedNunsMonastery : Prop
  nunsMonasteryOwnLifeAndRegime : Prop
  associationMutualRightsDefined : Prop
  suiIurisMonasteryWithoutMajorSuperior : Prop
  lacksAssociationSuperiorWithTruePower : Prop
  diocesanBishopSpecialCare : Prop
  properLawDisposesOfSuppressedHouseGoods : Prop
  founderAndDonorRightsPreservedOnSuppression : Prop
  onlyHouseOfInstitute : Prop
  apostolicSeeSuppressesOnlyHouse : Prop
  apostolicSeeDeterminesOnlyHouseGoods : Prop
  suiIurisHouseSuppressedByGeneralChapter : Prop
  suiIurisNunsMonastery : Prop
  apostolicSeeSuppressesNunsMonastery : Prop

def ReligiousLifeByCanon607p1 (r : ReligiousLife) : Prop :=
  r.instituteCanonicalStatus ∧ r.publicVows ∧ r.commonFraternalLife ∧ r.livedUnderProperLaw

def ReligiousWitnessByCanon607p3 (r : ReligiousLife) : Prop :=
  r.publicWitnessSeparationAdaptedToInstitute

def CommunityHouseByCanon608 (r : ReligiousLife) : Prop :=
  r.religiousHouse ∧ r.houseUnderDesignatedSuperior ∧ r.houseOratory ∧ r.eucharistIsCommunityCenter

def ReligiousHouseErectionByCanon609 (r : ReligiousLife) : Prop :=
  (r.houseErectedByCompetentSuperior ∧ r.diocesanBishopWrittenConsent) → r.religiousHouse

def NunsMonasteryLicenseByCanon609p2 (r : ReligiousLife) : Prop :=
  r.monasteryOfNuns → r.apostolicSeeLicenseForNunsMonastery

def HouseUtilityByCanon610p1 (r : ReligiousLife) : Prop :=
  r.houseServesChurchAndInstitute ∧ r.religiousLifeRequirementsSecured

def HouseSustenanceByCanon610p2 (r : ReligiousLife) : Prop :=
  r.prudentProvisionForCommunityNeeds

def HouseRightsByCanon611 (r : ReligiousLife) : Prop :=
  r.diocesanBishopWrittenConsent →
    (r.instituteWorksWithinDiocesanConsent ∧ r.clericalInstituteChurchAndMinistryPermitted)

def ChangeOfWorksByCanon612 (r : ReligiousLife) : Prop :=
  (r.changeToApostolicWorks ∧ ¬ r.changeOnlyInternalGovernanceOrDiscipline) →
    r.diocesanConsentForChangeOfWorks

def AutonomousMonasteryByCanon613 (r : ReligiousLife) : Prop :=
  r.houseOfCanonsOrMonksSuiIuris → r.ownModeratorAndAutonomousRegime

def AutonomousModeratorStatusByCanon613p2 (r : ReligiousLife) : Prop :=
  r.houseOfCanonsOrMonksSuiIuris → r.ownModeratorIsMajorSuperior

def AssociatedNunsByCanon614 (r : ReligiousLife) : Prop :=
  r.associatedNunsMonastery → (r.nunsMonasteryOwnLifeAndRegime ∧ r.associationMutualRightsDefined)

def MonasterySpecialCareByCanon615 (r : ReligiousLife) : Prop :=
  (r.suiIurisMonasteryWithoutMajorSuperior ∧ r.lacksAssociationSuperiorWithTruePower) →
    r.diocesanBishopSpecialCare

def OrdinaryHouseSuppressionByCanon616p1 (r : ReligiousLife) : Prop :=
  r.houseCanBeSuppressedByCompetentSuperior ∧ r.localOrdinaryConsultedBeforeSuppression ∧
    r.properLawDisposesOfSuppressedHouseGoods ∧ r.founderAndDonorRightsPreservedOnSuppression

def SoleHouseSuppressionByCanon616p2 (r : ReligiousLife) : Prop :=
  r.onlyHouseOfInstitute →
    (r.apostolicSeeSuppressesOnlyHouse ∧ r.apostolicSeeDeterminesOnlyHouseGoods)

def SuiIurisHouseSuppressionByCanon616p3 (r : ReligiousLife) : Prop :=
  r.houseOfCanonsOrMonksSuiIuris → r.suiIurisHouseSuppressedByGeneralChapter

def NunsMonasterySuppressionByCanon616p4 (r : ReligiousLife) : Prop :=
  r.suiIurisNunsMonastery → r.apostolicSeeSuppressesNunsMonastery

def FirstHouseConsentByCanon609p1 (r : ReligiousLife) : Prop :=
  r.consentForFirstHouse

def HouseSuppressionByCanon616 (r : ReligiousLife) : Prop :=
  (r.houseCanBeSuppressedByCompetentSuperior ∧ r.localOrdinaryConsultedBeforeSuppression)

def ReligiousAuthorityByCanon618 (r : ReligiousLife) : Prop :=
  r.superiorExercisesAuthorityAccordingToLaw ∧ r.memberObedience

theorem religious_institute_life_combines_public_vows_common_life_and_proper_law
    (r : ReligiousLife) (h : ReligiousLifeByCanon607p1 r) :
    r.instituteCanonicalStatus ∧ r.publicVows ∧ r.commonFraternalLife ∧ r.livedUnderProperLaw := h

theorem religious_house_erection_requires_competent_superior_and_bishop_consent
    (r : ReligiousLife) (h : ReligiousHouseErectionByCanon609 r)
    (superior : r.houseErectedByCompetentSuperior) (consent : r.diocesanBishopWrittenConsent) :
    r.religiousHouse := h ⟨superior, consent⟩

theorem canon607p3_public_witness_is_proportionate_to_institute_character
    (r : ReligiousLife) (h : ReligiousWitnessByCanon607p3 r) :
    r.publicWitnessSeparationAdaptedToInstitute := h

theorem canon608_religious_community_lives_under_superior_with_eucharistic_center
    (r : ReligiousLife) (h : CommunityHouseByCanon608 r) :
    r.religiousHouse ∧ r.houseUnderDesignatedSuperior ∧ r.houseOratory ∧ r.eucharistIsCommunityCenter := h

theorem canon609p2_nuns_monastery_requires_apostolic_license
    (r : ReligiousLife) (h : NunsMonasteryLicenseByCanon609p2 r)
    (monastery : r.monasteryOfNuns) : r.apostolicSeeLicenseForNunsMonastery := h monastery

theorem canon610_house_erection_serves_church_and_secures_community_needs
    (r : ReligiousLife) (utility : HouseUtilityByCanon610p1 r)
    (sustainability : HouseSustenanceByCanon610p2 r) :
    r.houseServesChurchAndInstitute ∧ r.religiousLifeRequirementsSecured ∧ r.prudentProvisionForCommunityNeeds :=
  ⟨utility.1, utility.2, sustainability⟩

theorem canon611_bishop_consent_bounds_institute_rights_in_diocese
    (r : ReligiousLife) (h : HouseRightsByCanon611 r)
    (consent : r.diocesanBishopWrittenConsent) :
    r.instituteWorksWithinDiocesanConsent ∧ r.clericalInstituteChurchAndMinistryPermitted := h consent

theorem canon612_changed_apostolic_works_require_diocesan_consent_except_internal_change
    (r : ReligiousLife) (h : ChangeOfWorksByCanon612 r)
    (changed : r.changeToApostolicWorks)
    (notInternal : ¬ r.changeOnlyInternalGovernanceOrDiscipline) : r.diocesanConsentForChangeOfWorks :=
  h ⟨changed, notInternal⟩

theorem canon613_autonomous_monastery_follows_own_moderator_regime
    (r : ReligiousLife) (h : AutonomousMonasteryByCanon613 r)
    (monastery : r.houseOfCanonsOrMonksSuiIuris) : r.ownModeratorAndAutonomousRegime := h monastery

theorem canon613p2_autonomous_house_moderator_is_major_superior
    (r : ReligiousLife) (h : AutonomousModeratorStatusByCanon613p2 r)
    (monastery : r.houseOfCanonsOrMonksSuiIuris) : r.ownModeratorIsMajorSuperior := h monastery

theorem canon614_associated_nuns_monastery_retains_own_regime_and_defined_mutual_rights
    (r : ReligiousLife) (h : AssociatedNunsByCanon614 r)
    (associated : r.associatedNunsMonastery) : r.nunsMonasteryOwnLifeAndRegime ∧ r.associationMutualRightsDefined :=
  h associated

theorem canon615_qualifying_sui_iuris_monastery_remains_under_bishops_special_care
    (r : ReligiousLife) (h : MonasterySpecialCareByCanon615 r)
    (noMajorSuperior : r.suiIurisMonasteryWithoutMajorSuperior)
    (noTrueAssociationPower : r.lacksAssociationSuperiorWithTruePower) : r.diocesanBishopSpecialCare :=
  h ⟨noMajorSuperior, noTrueAssociationPower⟩

theorem canon616p1_house_suppression_consults_bishop_and_preserves_donor_rights
    (r : ReligiousLife) (h : OrdinaryHouseSuppressionByCanon616p1 r) :
    r.houseCanBeSuppressedByCompetentSuperior ∧ r.localOrdinaryConsultedBeforeSuppression ∧
      r.properLawDisposesOfSuppressedHouseGoods ∧ r.founderAndDonorRightsPreservedOnSuppression := h

theorem canon616p2_suppression_of_only_institute_house_is_reserved_to_see
    (r : ReligiousLife) (h : SoleHouseSuppressionByCanon616p2 r)
    (onlyHouse : r.onlyHouseOfInstitute) : r.apostolicSeeSuppressesOnlyHouse := (h onlyHouse).1

theorem canon616p2_goods_of_suppressed_only_house_are_determined_by_see
    (r : ReligiousLife) (h : SoleHouseSuppressionByCanon616p2 r)
    (onlyHouse : r.onlyHouseOfInstitute) : r.apostolicSeeDeterminesOnlyHouseGoods :=
  (h onlyHouse).2

theorem canon616p3_sui_iuris_house_suppression_belongs_to_general_chapter
    (r : ReligiousLife) (h : SuiIurisHouseSuppressionByCanon616p3 r)
    (suiIuris : r.houseOfCanonsOrMonksSuiIuris) : r.suiIurisHouseSuppressedByGeneralChapter := h suiIuris

theorem canon616p4_suppression_of_sui_iuris_nuns_monastery_is_reserved_to_see
    (r : ReligiousLife) (h : NunsMonasterySuppressionByCanon616p4 r)
    (monastery : r.suiIurisNunsMonastery) : r.apostolicSeeSuppressesNunsMonastery := h monastery

theorem religious_authority_and_obedience_remain_bounded_by_proper_law
    (r : ReligiousLife) (h : ReligiousAuthorityByCanon618 r) :
    r.superiorExercisesAuthorityAccordingToLaw ∧ r.memberObedience := h

structure InstituteGovernanceProcedure where
  superiorAppointedAccordingToConstitutions : Prop
  superiorsStableTerm : Prop
  properLawDefinesTerm : Prop
  membersReceivedAccordingToConstitutions : Prop
  generalChapterRepresentsWholeInstitute : Prop
  chapterSupremeAuthorityAccordingToConstitutions : Prop
  chapterUniversalLawObserved : Prop
  chapterElectsModerator : Prop
  electionObservedUniversalAndProperLaw : Prop
  administrationOfGoods : Prop
  temporalGoodsLawObserved : Prop

structure ReligiousGovernanceNorms where
  authorityReceivedThroughChurch : Prop
  superiorExercisesService : Prop
  superiorRespectsHumanDignity : Prop
  obedienceFreelyUndertaken : Prop
  superiorFostersFraternalCommunity : Prop
  communitySeeksGodAboveAll : Prop
  superiorNourishesMembersWithWordAndPrayer : Prop
  superiorAttendsToMemberNeeds : Prop
  majorSuperiorGovernsInstituteProvinceOrSuiIurisHouse : Prop
  provinceCanonicalErection : Prop
  provinceJoinsHousesUnderSameSuperior : Prop
  supremeModeratorGovernsAllMembersAndHouses : Prop
  otherSuperiorPowerWithinOffice : Prop
  candidateHasRequiredTimeAfterPerpetualProfession : Prop
  requiredTimeDefinedByProperLaw : Prop
  superiorConstitutedAccordingToConstitutions : Prop
  supremeModeratorDesignatedAccordingToConstitutions : Prop
  superiorTermAppropriateToInstitute : Prop
  properLawLimitsContinuousTerms : Prop
  superiorRemovedOrTransferredForProperCause : Prop
  bishopPresidesReservedElections : Prop
  electionOfCanon615MonasteryOrDiocesanInstituteModerator : Prop
  electedSuperiorRequiresConfirmation : Prop
  appointedSuperiorPrecededByConsultation : Prop
  appointmentsAndElectionsFollowUniversalAndProperLaw : Prop
  abuseAndFavoritismAvoided : Prop
  superiorUsesOwnCouncil : Prop
  properLawSpecifiesConsentAndAdviceCases : Prop
  superiorVisitsHousesAndMembers : Prop
  diocesanBishopVisitsCanon615MonasteryAndDiocesanHouses : Prop
  membersAnswerVisitorTruthfullyInCharity : Prop
  noOneObstructsVisitation : Prop
  superiorResidesInOwnHouse : Prop
  memberFreedomInConfessionAndConscience : Prop
  suitableConfessorsAvailable : Prop
  ordinaryConfessorsProvidedWhereRequired : Prop
  noObligationToUseSpecificConfessor : Prop
  superiorHearsConfessionOnlyIfMemberFreelyRequests : Prop
  memberMayFreelyOpenMindToSuperiors : Prop
  superiorDoesNotCompelConscienceDisclosure : Prop
  chapterScopeDefinedInConstitutions : Prop
  memberMayFreelySendSuggestionsToGeneralChapter : Prop
  properLawDefinesOtherChaptersAndAssemblies : Prop
  participationOrgansExpressAllMembersForCommonGood : Prop
  participationOrgansFaithfullyFulfillAssignedTask : Prop
  participationOrgansFollowUniversalAndProperLaw : Prop
  participationUsedWithPrudentDiscretion : Prop
  participationMethodConformsToInstituteNatureAndPurpose : Prop
  instituteAvoidsLuxuryAndExcessiveProfit : Prop
  instituteAvoidsImmoderateAccumulationOfGoods : Prop
  instituteAndProvinceHaveEconomistDistinctFromSuperior : Prop
  economistAdministersUnderMajorSuperiorDirection : Prop
  administratorsRenderAccountsToCompetentAuthority : Prop
  autonomousMonasteryRendersAnnualAccountToOrdinary : Prop
  ordinaryMayExamineDiocesanInstituteAccounts : Prop
  properLawDefinesOrdinaryAndExtraordinaryAdministration : Prop
  properLawDefinesOrdinaryAdministrationLimits : Prop
  properLawDesignatesOfficialsForOrdinaryActs : Prop
  ordinaryActPerformedByCompetentSuperiorOrDesignatedOfficial : Prop
  alienationOrPatrimonialWorseningAct : Prop
  competentSuperiorAndCouncilWrittenAlienationLicense : Prop
  actExceedsAmountSetByApplicableLaw : Prop
  apostolicSeePermissionForHighValueAct : Prop
  transactionForPiousCause : Prop
  apostolicSeePermissionForPiousCause : Prop
  diocesanInstituteOrCanon615HouseNeedsWrittenOrdinaryConsent : Prop
  juridicPersonContractsAuthorizedDebt : Prop
  juridicPersonAnswersForAuthorizedDebt : Prop
  memberContractsOwnGoodsWithPermission : Prop
  memberPersonallyAnswersOwnDebt : Prop
  memberActsInstituteBusinessBySuperiorMandate : Prop
  instituteAnswersForMandatedBusiness : Prop
  memberContractsWithoutAnySuperiorLicense : Prop
  memberPersonallyAnswersUnauthorizedDebt : Prop
  instituteGoodsEnrichedByTransaction : Prop
  instituteActionForEnrichmentAvailable : Prop
  superiorPermitsDebt : Prop
  customaryRevenueCoversInterestAndPrincipal : Prop
  instituteGivesCollectiveWitnessOfCharityAndPoverty : Prop
  instituteContributesToChurchAndPoorAccordingToMeans : Prop

def SuperiorServiceByCanon618 (g : ReligiousGovernanceNorms) : Prop :=
  g.authorityReceivedThroughChurch ∧ g.superiorExercisesService ∧
    g.superiorRespectsHumanDignity ∧ g.obedienceFreelyUndertaken

def SuperiorCommunityCareByCanon619 (g : ReligiousGovernanceNorms) : Prop :=
  g.superiorFostersFraternalCommunity ∧ g.communitySeeksGodAboveAll ∧
    g.superiorNourishesMembersWithWordAndPrayer ∧ g.superiorAttendsToMemberNeeds

def MajorSuperiorByCanon620 (g : ReligiousGovernanceNorms) : Prop :=
  g.majorSuperiorGovernsInstituteProvinceOrSuiIurisHouse

def ProvinceByCanon621 (g : ReligiousGovernanceNorms) : Prop :=
  g.provinceCanonicalErection ∧ g.provinceJoinsHousesUnderSameSuperior

def SuperiorJurisdictionByCanon622 (g : ReligiousGovernanceNorms) : Prop :=
  g.supremeModeratorGovernsAllMembersAndHouses ∧ g.otherSuperiorPowerWithinOffice

def SuperiorEligibilityByCanon623 (g : ReligiousGovernanceNorms) : Prop :=
  g.candidateHasRequiredTimeAfterPerpetualProfession ∧ g.requiredTimeDefinedByProperLaw

def SuperiorConstitutionByCanon625p1 (g : ReligiousGovernanceNorms) : Prop :=
  g.supremeModeratorDesignatedAccordingToConstitutions

def ReservedElectionPresidencyByCanon625p2 (g : ReligiousGovernanceNorms) : Prop :=
  g.electionOfCanon615MonasteryOrDiocesanInstituteModerator → g.bishopPresidesReservedElections

def CanonicalSuperiorTermByCanon624 (g : ReligiousGovernanceNorms) : Prop :=
  g.superiorTermAppropriateToInstitute ∧ g.properLawLimitsContinuousTerms

def SuperiorAppointmentByCanon625 (g : ReligiousGovernanceNorms) : Prop :=
  g.electedSuperiorRequiresConfirmation ∧ g.appointedSuperiorPrecededByConsultation

def SuperiorTransferByCanon624p3 (g : ReligiousGovernanceNorms) : Prop :=
  g.superiorRemovedOrTransferredForProperCause

def SuperiorSelectionByCanon626 (g : ReligiousGovernanceNorms) : Prop :=
  g.appointmentsAndElectionsFollowUniversalAndProperLaw ∧ g.abuseAndFavoritismAvoided

def SuperiorCouncilByCanon627 (g : ReligiousGovernanceNorms) : Prop :=
  g.superiorUsesOwnCouncil ∧ g.properLawSpecifiesConsentAndAdviceCases

def VisitationByCanon628 (g : ReligiousGovernanceNorms) : Prop :=
  g.superiorVisitsHousesAndMembers ∧ g.membersAnswerVisitorTruthfullyInCharity ∧
    g.noOneObstructsVisitation

def OrdinaryVisitationByCanon628p2 (g : ReligiousGovernanceNorms) : Prop :=
  g.diocesanBishopVisitsCanon615MonasteryAndDiocesanHouses

def ResidenceByCanon629 (g : ReligiousGovernanceNorms) : Prop :=
  g.superiorResidesInOwnHouse

def ConscienceRightsByCanon630 (g : ReligiousGovernanceNorms) : Prop :=
  g.memberFreedomInConfessionAndConscience ∧ g.suitableConfessorsAvailable ∧
    g.ordinaryConfessorsProvidedWhereRequired ∧ g.noObligationToUseSpecificConfessor ∧
    g.superiorHearsConfessionOnlyIfMemberFreelyRequests ∧ g.memberMayFreelyOpenMindToSuperiors ∧
    g.superiorDoesNotCompelConscienceDisclosure

def ChapterConstitutionByCanon631p2p3 (g : ReligiousGovernanceNorms) : Prop :=
  g.chapterScopeDefinedInConstitutions ∧ g.memberMayFreelySendSuggestionsToGeneralChapter

def OtherAssembliesByCanon632 (g : ReligiousGovernanceNorms) : Prop :=
  g.properLawDefinesOtherChaptersAndAssemblies

def ParticipationOrganFaithfulnessByCanon633p1 (g : ReligiousGovernanceNorms) : Prop :=
  g.participationOrgansFaithfullyFulfillAssignedTask ∧
    g.participationOrgansFollowUniversalAndProperLaw ∧
    g.participationOrgansExpressAllMembersForCommonGood

def ParticipationExpressionByCanon633p2 (g : ReligiousGovernanceNorms) : Prop :=
  g.participationUsedWithPrudentDiscretion ∧
    g.participationMethodConformsToInstituteNatureAndPurpose

def ParticipationByCanon633 (g : ReligiousGovernanceNorms) : Prop :=
  ParticipationOrganFaithfulnessByCanon633p1 g ∧ ParticipationExpressionByCanon633p2 g

def CollectivePovertyByCanon634p2 (g : ReligiousGovernanceNorms) : Prop :=
  g.instituteAvoidsLuxuryAndExcessiveProfit ∧ g.instituteAvoidsImmoderateAccumulationOfGoods

def InstituteEconomistByCanon636 (g : ReligiousGovernanceNorms) : Prop :=
  g.instituteAndProvinceHaveEconomistDistinctFromSuperior ∧
    g.economistAdministersUnderMajorSuperiorDirection ∧ g.administratorsRenderAccountsToCompetentAuthority

def MonasteryAccountsByCanon637 (g : ReligiousGovernanceNorms) : Prop :=
  g.autonomousMonasteryRendersAnnualAccountToOrdinary ∧ g.ordinaryMayExamineDiocesanInstituteAccounts

def InstituteAdministrationByCanon638 (g : ReligiousGovernanceNorms) : Prop :=
  g.properLawDefinesOrdinaryAndExtraordinaryAdministration ∧ g.properLawDefinesOrdinaryAdministrationLimits

def OrdinaryActsByCanon638p2 (g : ReligiousGovernanceNorms) : Prop :=
  g.properLawDesignatesOfficialsForOrdinaryActs ∧
    g.ordinaryActPerformedByCompetentSuperiorOrDesignatedOfficial

def AlienationByCanon638p3 (g : ReligiousGovernanceNorms) : Prop :=
  (g.alienationOrPatrimonialWorseningAct → g.competentSuperiorAndCouncilWrittenAlienationLicense) ∧
    (g.actExceedsAmountSetByApplicableLaw → g.apostolicSeePermissionForHighValueAct) ∧
    (g.transactionForPiousCause → g.apostolicSeePermissionForPiousCause)

def DiocesanConsentByCanon638p4 (g : ReligiousGovernanceNorms) : Prop :=
  g.diocesanInstituteOrCanon615HouseNeedsWrittenOrdinaryConsent

/-- The juridic person that actually contracts the identified obligation
answers for it, whether or not a superior's permission was granted. -/
structure JuridicDebtCaseByCanon639p1 where
  facts : CanonLaw.Ontology.CoherentFacts
  debtor : CanonLaw.Ontology.JuridicPersonId
  obligation : String
  contract : CanonLaw.Ontology.EventId
  contractedAt : CanonLaw.Ontology.Instant
  assessedAt : CanonLaw.Ontology.Instant
  juridicPersonAt : CanonLaw.Ontology.JuridicPersonId -> CanonLaw.Ontology.Instant -> Prop
  contractsOwnDebtOrObligation : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.JuridicPersonId -> String -> Prop
  superiorLicenseForContract : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.JuridicPersonId -> Prop

def JuridicDebtLiabilityByCanon639p1 (c : JuridicDebtCaseByCanon639p1) : Prop :=
  c.juridicPersonAt c.debtor c.contractedAt ∧
  c.facts.facts.eventOccurred c.contract c.contractedAt ∧
  c.contractedAt.tick <= c.assessedAt.tick ∧
  c.contractsOwnDebtOrObligation c.contract c.debtor c.obligation

/-- The right to institute an action against the actual beneficiary of
the contract is distinct from either the contracting party's liability or
the result of litigation. Claimant standing is a scoped procedural input. -/
structure EnrichmentActionCaseByCanon639p4 where
  facts : CanonLaw.Ontology.CoherentFacts
  claimant : CanonLaw.Ontology.SubjectId
  beneficiary : CanonLaw.Ontology.SubjectId
  contract : CanonLaw.Ontology.EventId
  contractedAt : CanonLaw.Ontology.Instant
  assessedAt : CanonLaw.Ontology.Instant
  benefit : String
  enteredContract : CanonLaw.Ontology.EventId -> Prop
  benefitFromContract : CanonLaw.Ontology.EventId -> String -> CanonLaw.Ontology.SubjectId -> Prop
  claimantHasStandingForAction : CanonLaw.Ontology.SubjectId -> CanonLaw.Ontology.EventId -> CanonLaw.Ontology.SubjectId -> CanonLaw.Ontology.Instant -> Prop
  actionInstitutedAgainst : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.SubjectId -> CanonLaw.Ontology.SubjectId -> CanonLaw.Ontology.EventId -> Prop

def EnrichmentActionAvailableByCanon639p4 (c : EnrichmentActionCaseByCanon639p4) : Prop :=
  c.facts.facts.eventOccurred c.contract c.contractedAt ∧
  c.contractedAt.tick <= c.assessedAt.tick ∧
  c.enteredContract c.contract ∧ c.benefitFromContract c.contract c.benefit c.beneficiary ∧
  c.claimantHasStandingForAction c.claimant c.contract c.beneficiary c.assessedAt

def ActualEnrichmentActionByCanon639p4 (c : EnrichmentActionCaseByCanon639p4) : Prop :=
  Exists fun event => Exists fun time =>
    c.facts.facts.eventOccurred event time ∧ c.contractedAt.tick <= time.tick ∧
    time.tick <= c.assessedAt.tick ∧
    c.actionInstitutedAgainst event c.claimant c.beneficiary c.contract

/-- The separate clauses on member contracts and permission to assume
debt retain their existing shared projection until their own review. -/
def InstituteDebtByCanon639 (g : ReligiousGovernanceNorms) : Prop :=
  (g.memberContractsOwnGoodsWithPermission -> g.memberPersonallyAnswersOwnDebt) ∧
    (g.memberActsInstituteBusinessBySuperiorMandate -> g.instituteAnswersForMandatedBusiness) ∧
    (g.memberContractsWithoutAnySuperiorLicense -> g.memberPersonallyAnswersUnauthorizedDebt) ∧
    (g.superiorPermitsDebt -> g.customaryRevenueCoversInterestAndPrincipal)

structure InstituteCharityCaseByCanon640 where
  facts : CanonLaw.Ontology.CoherentFacts
  institute : CanonLaw.Ontology.JuridicPersonId
  locality : CanonLaw.Ontology.TerritoryId
  assessedAt : CanonLaw.Ontology.Instant
  religiousInstituteAt : CanonLaw.Ontology.JuridicPersonId -> CanonLaw.Ontology.Instant -> Prop
  localConditionsConsidered : CanonLaw.Ontology.JuridicPersonId -> CanonLaw.Ontology.TerritoryId -> CanonLaw.Ontology.Instant -> Prop
  strivesForCollectiveCharityAndPoverty : CanonLaw.Ontology.JuridicPersonId -> CanonLaw.Ontology.TerritoryId -> CanonLaw.Ontology.Instant -> Prop
  goods : String
  amount : Nat
  ownsGoodsImmediatelyBeforeContribution : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.JuridicPersonId -> String -> CanonLaw.Ontology.Instant -> Prop
  contributionAccordingToMeansImmediatelyBefore : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.JuridicPersonId -> String -> Nat -> CanonLaw.Ontology.Instant -> Prop
  actualContributionForChurchNeeds : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.JuridicPersonId -> String -> Nat -> Prop
  actualContributionForPoorSupport : CanonLaw.Ontology.EventId -> CanonLaw.Ontology.JuridicPersonId -> String -> Nat -> Prop

def InstituteAlmsgivingByCanon640 (c : InstituteCharityCaseByCanon640) : Prop :=
  c.religiousInstituteAt c.institute c.assessedAt

def ActualCollectiveWitnessEffortByCanon640 (c : InstituteCharityCaseByCanon640) : Prop :=
  InstituteAlmsgivingByCanon640 c ∧
  c.localConditionsConsidered c.institute c.locality c.assessedAt ∧
  c.strivesForCollectiveCharityAndPoverty c.institute c.locality c.assessedAt

/-- Each case identifies the goods and amount of one contribution. Ownership
and means are evaluated immediately before the actual contribution, since
that transfer can end the institute's ownership. Separate cases may identify
different amounts for the Church and the poor. -/
def AppropriateOwnGoodsContributionByCanon640 (c : InstituteCharityCaseByCanon640)
    (event : CanonLaw.Ontology.EventId) (time : CanonLaw.Ontology.Instant) : Prop :=
  c.religiousInstituteAt c.institute time ∧
  c.ownsGoodsImmediatelyBeforeContribution event c.institute c.goods time ∧
  0 < c.amount ∧ c.contributionAccordingToMeansImmediatelyBefore event c.institute c.goods c.amount time

def ActualContributionToChurchByCanon640 (c : InstituteCharityCaseByCanon640) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick <= c.assessedAt.tick ∧
    AppropriateOwnGoodsContributionByCanon640 c event time ∧
    c.actualContributionForChurchNeeds event c.institute c.goods c.amount

def ActualContributionToPoorByCanon640 (c : InstituteCharityCaseByCanon640) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick <= c.assessedAt.tick ∧
    AppropriateOwnGoodsContributionByCanon640 c event time ∧
    c.actualContributionForPoorSupport event c.institute c.goods c.amount

theorem canon618_superior_power_is_received_as_service_and_respects_person
    (g : ReligiousGovernanceNorms) (h : SuperiorServiceByCanon618 g) :
    g.authorityReceivedThroughChurch ∧ g.superiorExercisesService ∧
      g.superiorRespectsHumanDignity ∧ g.obedienceFreelyUndertaken := h

theorem canon619_superiors_build_prayerful_fraternal_community
    (g : ReligiousGovernanceNorms) (h : SuperiorCommunityCareByCanon619 g) :
    g.superiorFostersFraternalCommunity ∧ g.communitySeeksGodAboveAll ∧
      g.superiorNourishesMembersWithWordAndPrayer ∧ g.superiorAttendsToMemberNeeds := h

theorem canon620_major_superior_governs_institute_province_or_sui_iuris_house
    (g : ReligiousGovernanceNorms) (h : MajorSuperiorByCanon620 g) :
    g.majorSuperiorGovernsInstituteProvinceOrSuiIurisHouse := h

theorem canon621_province_is_canonically_erected_group_of_houses_under_superior
    (g : ReligiousGovernanceNorms) (h : ProvinceByCanon621 g) :
    g.provinceCanonicalErection ∧ g.provinceJoinsHousesUnderSameSuperior := h

theorem canon622_supreme_moderator_governs_all_while_other_superiors_are_limited
    (g : ReligiousGovernanceNorms) (h : SuperiorJurisdictionByCanon622 g) :
    g.supremeModeratorGovernsAllMembersAndHouses ∧ g.otherSuperiorPowerWithinOffice := h

theorem canon623_superior_candidate_meets_profession_period_set_by_proper_law
    (g : ReligiousGovernanceNorms) (h : SuperiorEligibilityByCanon623 g) :
    g.candidateHasRequiredTimeAfterPerpetualProfession ∧ g.requiredTimeDefinedByProperLaw := h

theorem canon624_superior_terms_are_suitable_and_proper_law_limits_continuity
    (g : ReligiousGovernanceNorms) (h : CanonicalSuperiorTermByCanon624 g) :
    g.superiorTermAppropriateToInstitute ∧ g.properLawLimitsContinuousTerms := h

theorem canon624p3_superior_may_be_removed_or_transferred_for_proper_cause
    (g : ReligiousGovernanceNorms) (h : SuperiorTransferByCanon624p3 g) :
    g.superiorRemovedOrTransferredForProperCause := h

theorem canon625p1_supreme_moderator_is_designated_under_constitutions
    (g : ReligiousGovernanceNorms) (h : SuperiorConstitutionByCanon625p1 g) :
    g.supremeModeratorDesignatedAccordingToConstitutions := h

theorem canon625p2_bishop_presides_reserved_elections
    (g : ReligiousGovernanceNorms) (h : ReservedElectionPresidencyByCanon625p2 g)
    (reservedElection : g.electionOfCanon615MonasteryOrDiocesanInstituteModerator) :
    g.bishopPresidesReservedElections := h reservedElection

theorem canon625_other_superior_appointment_respects_confirmation_or_consultation
    (g : ReligiousGovernanceNorms) (h : SuperiorAppointmentByCanon625 g) :
    g.electedSuperiorRequiresConfirmation ∧ g.appointedSuperiorPrecededByConsultation := h

theorem canon626_selections_follow_law_and_exclude_favoritism
    (g : ReligiousGovernanceNorms) (h : SuperiorSelectionByCanon626 g) :
    g.appointmentsAndElectionsFollowUniversalAndProperLaw ∧ g.abuseAndFavoritismAvoided := h

theorem canon627_superior_uses_council_and_proper_law_sets_consultation_cases
    (g : ReligiousGovernanceNorms) (h : SuperiorCouncilByCanon627 g) :
    g.superiorUsesOwnCouncil ∧ g.properLawSpecifiesConsentAndAdviceCases := h

theorem canon628_visitations_are_regular_truthful_and_unobstructed
    (g : ReligiousGovernanceNorms) (h : VisitationByCanon628 g) :
    g.superiorVisitsHousesAndMembers ∧ g.membersAnswerVisitorTruthfullyInCharity ∧
      g.noOneObstructsVisitation := h

theorem canon628p2_bishop_visits_reserved_monasteries_and_diocesan_houses
    (g : ReligiousGovernanceNorms) (h : OrdinaryVisitationByCanon628p2 g) :
    g.diocesanBishopVisitsCanon615MonasteryAndDiocesanHouses := h

theorem canon629_superiors_reside_in_their_own_house
    (g : ReligiousGovernanceNorms) (h : ResidenceByCanon629 g) : g.superiorResidesInOwnHouse := h

theorem canon630_member_conscience_is_free_and_superior_may_not_compel_disclosure
    (g : ReligiousGovernanceNorms) (h : ConscienceRightsByCanon630 g) :
    g.memberFreedomInConfessionAndConscience ∧ g.suitableConfessorsAvailable ∧
      g.ordinaryConfessorsProvidedWhereRequired ∧ g.noObligationToUseSpecificConfessor ∧
      g.superiorHearsConfessionOnlyIfMemberFreelyRequests ∧ g.memberMayFreelyOpenMindToSuperiors ∧
      g.superiorDoesNotCompelConscienceDisclosure := h

theorem canon631_chapter_scope_and_member_suggestions_follow_constitutions
    (g : ReligiousGovernanceNorms) (h : ChapterConstitutionByCanon631p2p3 g) :
    g.chapterScopeDefinedInConstitutions ∧ g.memberMayFreelySendSuggestionsToGeneralChapter := h

theorem canon632_proper_law_defines_other_chapters_and_assemblies
    (g : ReligiousGovernanceNorms) (h : OtherAssembliesByCanon632 g) :
    g.properLawDefinesOtherChaptersAndAssemblies := h

theorem canon633p1_participation_organs_faithfully_follow_law
    (g : ReligiousGovernanceNorms) (h : ParticipationOrganFaithfulnessByCanon633p1 g) :
    g.participationOrgansFaithfullyFulfillAssignedTask ∧
      g.participationOrgansFollowUniversalAndProperLaw ∧
      g.participationOrgansExpressAllMembersForCommonGood := h

theorem canon633p2_organs_prudently_express_all_members_concern
    (g : ReligiousGovernanceNorms) (h : ParticipationExpressionByCanon633p2 g) :
    g.participationUsedWithPrudentDiscretion ∧
      g.participationMethodConformsToInstituteNatureAndPurpose := h

theorem canon634p2_institute_avoids_luxury_excess_profit_and_accumulation
    (g : ReligiousGovernanceNorms) (h : CollectivePovertyByCanon634p2 g) :
    g.instituteAvoidsLuxuryAndExcessiveProfit ∧ g.instituteAvoidsImmoderateAccumulationOfGoods := h

theorem canon636_economist_is_distinct_and_accountable
    (g : ReligiousGovernanceNorms) (h : InstituteEconomistByCanon636 g) :
    g.instituteAndProvinceHaveEconomistDistinctFromSuperior ∧
      g.economistAdministersUnderMajorSuperiorDirection ∧ g.administratorsRenderAccountsToCompetentAuthority := h

theorem canon637_autonomous_monastery_accounts_annually_to_ordinary
    (g : ReligiousGovernanceNorms) (h : MonasteryAccountsByCanon637 g) :
    g.autonomousMonasteryRendersAnnualAccountToOrdinary ∧ g.ordinaryMayExamineDiocesanInstituteAccounts := h

theorem canon638_administration_and_alienation_require_proper_law_and_written_licenses
    (g : ReligiousGovernanceNorms) (h : InstituteAdministrationByCanon638 g) :
    g.properLawDefinesOrdinaryAndExtraordinaryAdministration ∧
      g.properLawDefinesOrdinaryAdministrationLimits := h

theorem canon638p2_ordinary_acts_follow_proper_law_designations
    (g : ReligiousGovernanceNorms) (h : OrdinaryActsByCanon638p2 g) :
    g.properLawDesignatesOfficialsForOrdinaryActs ∧
      g.ordinaryActPerformedByCompetentSuperiorOrDesignatedOfficial := h

theorem canon638p3_alienation_requires_written_permission_and_reserved_approvals
    (g : ReligiousGovernanceNorms) (h : AlienationByCanon638p3 g)
    (alienation : g.alienationOrPatrimonialWorseningAct)
    (highValue : g.actExceedsAmountSetByApplicableLaw)
    (pious : g.transactionForPiousCause) :
    g.competentSuperiorAndCouncilWrittenAlienationLicense ∧
      g.apostolicSeePermissionForHighValueAct ∧ g.apostolicSeePermissionForPiousCause :=
  ⟨h.1 alienation, h.2.1 highValue, h.2.2 pious⟩

theorem canon638p4_written_ordinary_consent_required_for_reserved_houses
    (g : ReligiousGovernanceNorms) (h : DiocesanConsentByCanon638p4 g) :
    g.diocesanInstituteOrCanon615HouseNeedsWrittenOrdinaryConsent := h

theorem canon639_debt_liability_follows_juridic_personal_and_transactional_capacity
    (g : ReligiousGovernanceNorms) (h : InstituteDebtByCanon639 g) :
    (g.memberContractsOwnGoodsWithPermission -> g.memberPersonallyAnswersOwnDebt) ∧
      (g.memberActsInstituteBusinessBySuperiorMandate -> g.instituteAnswersForMandatedBusiness) ∧
      (g.memberContractsWithoutAnySuperiorLicense -> g.memberPersonallyAnswersUnauthorizedDebt) ∧
      (g.superiorPermitsDebt -> g.customaryRevenueCoversInterestAndPrincipal) := h

theorem juridic_person_answers_for_own_contracted_debt_by_canon639p1
    (c : JuridicDebtCaseByCanon639p1) (h : JuridicDebtLiabilityByCanon639p1 c) :
    c.contractsOwnDebtOrObligation c.contract c.debtor c.obligation := h.2.2.2

theorem action_available_against_contract_beneficiary_by_canon639p4
    (c : EnrichmentActionCaseByCanon639p4) (h : EnrichmentActionAvailableByCanon639p4 c) :
    c.benefitFromContract c.contract c.benefit c.beneficiary := h.2.2.2.1

theorem canon640_appropriate_contribution_uses_own_goods_and_means_at_transfer
    (c : InstituteCharityCaseByCanon640) event time
    (h : AppropriateOwnGoodsContributionByCanon640 c event time) :
    c.ownsGoodsImmediatelyBeforeContribution event c.institute c.goods time ∧
    c.contributionAccordingToMeansImmediatelyBefore event c.institute c.goods c.amount time :=
  ⟨h.2.1, h.2.2.2⟩

def SuperiorProvisionByCanon625 (g : InstituteGovernanceProcedure) : Prop :=
  g.superiorAppointedAccordingToConstitutions

def SuperiorTermByCanon624 (g : InstituteGovernanceProcedure) : Prop :=
  g.superiorsStableTerm ∧ g.properLawDefinesTerm

def GeneralChapterByCanon631 (g : InstituteGovernanceProcedure) : Prop :=
  g.generalChapterRepresentsWholeInstitute ∧ g.chapterSupremeAuthorityAccordingToConstitutions ∧
    g.chapterUniversalLawObserved

def InstituteElectionByCanon625 (g : InstituteGovernanceProcedure) : Prop :=
  g.chapterElectsModerator → g.electionObservedUniversalAndProperLaw

def InstituteGoodsByCanon635 (g : InstituteGovernanceProcedure) : Prop :=
  g.administrationOfGoods → g.temporalGoodsLawObserved

theorem general_chapter_represents_institute_and_observes_universal_law
    (g : InstituteGovernanceProcedure) (h : GeneralChapterByCanon631 g) :
    g.generalChapterRepresentsWholeInstitute ∧ g.chapterSupremeAuthorityAccordingToConstitutions ∧
      g.chapterUniversalLawObserved := h

theorem institute_election_observes_universal_and_proper_law
    (g : InstituteGovernanceProcedure) (h : InstituteElectionByCanon625 g)
    (elects : g.chapterElectsModerator) : g.electionObservedUniversalAndProperLaw := h elects

theorem institute_goods_are_administered_under_temporal_goods_law
    (g : InstituteGovernanceProcedure) (h : InstituteGoodsByCanon635 g)
    (administers : g.administrationOfGoods) : g.temporalGoodsLawObserved := h administers

end CanonLaw.Stage4.ConsecratedLife
