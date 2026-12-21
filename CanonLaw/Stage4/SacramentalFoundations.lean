import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.Governance

/-! Book IV, cc.834-848. Public liturgy, sacramental access, authority over
validity requirements versus licit celebration, and preparation are modeled
as distinct canonical relations. These predicates do not certify a concrete
sacrament's theological validity. -/
namespace CanonLaw.Stage4.SacramentalFoundations

structure LiturgicalAuthorityByCanon838 where
  liturgicalModerationDependsSolelyOnChurchAuthority : Prop
  apostolicSeeHasAuthorityForLiturgicalModeration : Prop
  diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw : Prop
  apostolicSeeOrdersUniversalLiturgy : Prop
  apostolicSeePublishesLiturgicalBooks : Prop
  apostolicSeeRecognizesConferenceAdaptations : Prop
  apostolicSeeSupervisesFaithfulObservance : Prop
  conferencePreparesAndApprovesVernacularTranslations : Prop
  apostolicSeeConfirmsBeforeRegionalPublication : Prop
  diocesanBishopGivesNormsWithinCompetence : Prop
  allSubjectToDiocesanNorms : Prop

def LiturgicalModerationByCanon838p1 (a : LiturgicalAuthorityByCanon838) : Prop :=
  a.liturgicalModerationDependsSolelyOnChurchAuthority ∧
    a.apostolicSeeHasAuthorityForLiturgicalModeration ∧
    a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw

theorem canon838p1_magnum_principium_2017_allocates_liturgical_moderation_authority
    (a : LiturgicalAuthorityByCanon838) (rule : LiturgicalModerationByCanon838p1 a) :
    a.liturgicalModerationDependsSolelyOnChurchAuthority ∧
      a.apostolicSeeHasAuthorityForLiturgicalModeration ∧
      a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw := rule

def UniversalLiturgicalAuthorityByCanon838p2 (a : LiturgicalAuthorityByCanon838) : Prop :=
  a.apostolicSeeOrdersUniversalLiturgy /\ a.apostolicSeePublishesLiturgicalBooks /\
    a.apostolicSeeRecognizesConferenceAdaptations /\ a.apostolicSeeSupervisesFaithfulObservance

def ConferenceLiturgicalAuthorityByCanon838p3 (a : LiturgicalAuthorityByCanon838) : Prop :=
  a.conferencePreparesAndApprovesVernacularTranslations /\
    a.apostolicSeeConfirmsBeforeRegionalPublication

def DiocesanLiturgicalAuthorityByCanon838p4 (a : LiturgicalAuthorityByCanon838) : Prop :=
  a.diocesanBishopGivesNormsWithinCompetence /\ a.allSubjectToDiocesanNorms

inductive SacramentKind where
  | baptism | confirmation | eucharist | penance | anointing | orders | matrimony
  deriving DecidableEq, Repr

inductive SanctifyingRole where
  | bishop | presbyter | deacon | faithful | parent
  deriving DecidableEq, Repr

/-- Source-relative theological description; the supplied propositions do not
constitute an independent judgment of sacramental validity. -/
structure SanctifyingLiturgyByCanon834p1 where
  exercisesChristPriestlyOffice : Prop
  sanctificationSignifiedByVisibleSigns : Prop
  sanctificationEffectedInMannerProperToEachSign : Prop
  wholePublicWorshipOfGodByMysticalBodyHeadAndMembers : Prop
  churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy : Prop

def SanctifyingLiturgy (l : SanctifyingLiturgyByCanon834p1) : Prop :=
  l.exercisesChristPriestlyOffice ∧ l.sanctificationSignifiedByVisibleSigns ∧
    l.sanctificationEffectedInMannerProperToEachSign ∧
    l.wholePublicWorshipOfGodByMysticalBodyHeadAndMembers ∧
    l.churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy

theorem canon834p1_liturgy_exercises_christ_priestly_office_and_sanctifies_by_signs
    (l : SanctifyingLiturgyByCanon834p1) (h : SanctifyingLiturgy l) :
    l.exercisesChristPriestlyOffice ∧ l.sanctificationSignifiedByVisibleSigns ∧
    l.sanctificationEffectedInMannerProperToEachSign ∧
    l.wholePublicWorshipOfGodByMysticalBodyHeadAndMembers ∧
    l.churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy := h

structure PublicLiturgicalAct where
  personsLegitimatelyDeputated : Prop
  actsApprovedByEcclesiasticalAuthority : Prop
  performedInNameOfChurch : Prop

def PublicWorshipByCanon834p2 (a : PublicLiturgicalAct) : Prop :=
  a.personsLegitimatelyDeputated /\ a.actsApprovedByEcclesiasticalAuthority /\
    a.performedInNameOfChurch

theorem canon834p2_public_worship_requires_deputated_persons_and_approved_act
    (a : PublicLiturgicalAct) (h : PublicWorshipByCanon834p2 a) :
    a.personsLegitimatelyDeputated /\ a.actsApprovedByEcclesiasticalAuthority /\
      a.performedInNameOfChurch := h

structure SanctifyingMinistryByCanon835 where
  bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch : Prop
  bishopsExerciseSanctifyingFunctionInFirstPlace : Prop
  bishopsAreHighPriests : Prop
  bishopsPrincipalDispensersOfMysteriesOfGod : Prop
  presbyterServesUnderBishopAuthority : Prop
  presbytersExerciseSanctifyingFunction : Prop
  presbytersShareInChristsPriesthood : Prop
  presbytersAreChristsMinisters : Prop
  presbytersConsecratedToCelebrateDivineWorship : Prop
  presbytersConsecratedToSanctifyPeople : Prop
  deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts : Prop
  otherFaithfulHaveOwnPartInSanctifyingFunction : Prop
  otherFaithfulActivelyParticipateInLiturgyInOwnWay : Prop
  otherFaithfulParticipationEspeciallyEucharistic : Prop
  parentsShareInSanctifyingFunctionInParticularWay : Prop
  parentsLeadConjugalLifeInChristianSpirit : Prop
  parentsProvideChristianEducationOfChildren : Prop

def BishopLiturgicalModerationByCanon835p1 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch ∧
    m.bishopsExerciseSanctifyingFunctionInFirstPlace ∧ m.bishopsAreHighPriests ∧
    m.bishopsPrincipalDispensersOfMysteriesOfGod

def PresbyterSanctifyingMinistryByCanon835p2 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.presbyterServesUnderBishopAuthority ∧ m.presbytersExerciseSanctifyingFunction ∧
    m.presbytersShareInChristsPriesthood ∧ m.presbytersAreChristsMinisters ∧
    m.presbytersConsecratedToCelebrateDivineWorship ∧ m.presbytersConsecratedToSanctifyPeople

def DeaconSanctifyingParticipationByCanon835p3 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts

def OtherFaithfulSanctifyingRoleByCanon835p4 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.otherFaithfulHaveOwnPartInSanctifyingFunction ∧
    m.otherFaithfulActivelyParticipateInLiturgyInOwnWay ∧
    m.otherFaithfulParticipationEspeciallyEucharistic

def ParentSanctifyingRoleByCanon835p4 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.parentsShareInSanctifyingFunctionInParticularWay ∧
    m.parentsLeadConjugalLifeInChristianSpirit ∧ m.parentsProvideChristianEducationOfChildren

def FaithfulSanctifyingParticipationByCanon835p4 (m : SanctifyingMinistryByCanon835) : Prop :=
  OtherFaithfulSanctifyingRoleByCanon835p4 m ∧ ParentSanctifyingRoleByCanon835p4 m

def SanctifyingRolesByCanon835 (m : SanctifyingMinistryByCanon835) : Prop :=
  BishopLiturgicalModerationByCanon835p1 m ∧ PresbyterSanctifyingMinistryByCanon835p2 m ∧
    DeaconSanctifyingParticipationByCanon835p3 m ∧ FaithfulSanctifyingParticipationByCanon835p4 m

theorem canon835p1_bishop_moderates_promotes_and_guards_liturgy
    (m : SanctifyingMinistryByCanon835) (h : BishopLiturgicalModerationByCanon835p1 m) :
    m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch ∧
      m.bishopsExerciseSanctifyingFunctionInFirstPlace ∧ m.bishopsAreHighPriests ∧
      m.bishopsPrincipalDispensersOfMysteriesOfGod := h

theorem canon835p2_presbyter_sanctifies_under_bishop_authority
    (m : SanctifyingMinistryByCanon835) (h : PresbyterSanctifyingMinistryByCanon835p2 m) :
    m.presbyterServesUnderBishopAuthority ∧ m.presbytersExerciseSanctifyingFunction ∧
      m.presbytersShareInChristsPriesthood ∧ m.presbytersAreChristsMinisters ∧
      m.presbytersConsecratedToCelebrateDivineWorship ∧ m.presbytersConsecratedToSanctifyPeople := h

theorem canon835p3_deacon_participates_according_to_law
    (m : SanctifyingMinistryByCanon835) (h : DeaconSanctifyingParticipationByCanon835p3 m) :
    m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts := h

theorem canon835p4_faithful_and_parents_participate_in_sanctifying_mission
    (m : SanctifyingMinistryByCanon835) (h : FaithfulSanctifyingParticipationByCanon835p4 m) :
    OtherFaithfulSanctifyingRoleByCanon835p4 m ∧ ParentSanctifyingRoleByCanon835p4 m := h

theorem canon835_distinguishes_episcopal_presbyteral_diaconal_and_faithful_roles
    (m : SanctifyingMinistryByCanon835) (h : SanctifyingRolesByCanon835 m) :
    BishopLiturgicalModerationByCanon835p1 m ∧ PresbyterSanctifyingMinistryByCanon835p2 m ∧
      DeaconSanctifyingParticipationByCanon835p3 m ∧ FaithfulSanctifyingParticipationByCanon835p4 m := h

structure FaithGroundedWorshipByCanon836 where
  worshipProceedsFromFaith : Prop
  worshipRestsOnFaith : Prop
  christianWorshipExercisesCommonPriesthoodOfFaithful : Prop
  sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith : Prop
  ministryOfWordEspeciallyServesThisCharge : Prop
  ministryOfWordGivesBirthToFaithAndNourishesFaith : Prop

def FaithGroundedWorship (w : FaithGroundedWorshipByCanon836) : Prop :=
  w.worshipProceedsFromFaith ∧ w.worshipRestsOnFaith ∧
    w.christianWorshipExercisesCommonPriesthoodOfFaithful ∧
    w.sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith ∧
    w.ministryOfWordEspeciallyServesThisCharge ∧ w.ministryOfWordGivesBirthToFaithAndNourishesFaith

theorem canon836_ministers_nourish_faith_that_underlies_worship
    (w : FaithGroundedWorshipByCanon836) (h : FaithGroundedWorship w) :
    w.worshipProceedsFromFaith ∧ w.worshipRestsOnFaith ∧
      w.christianWorshipExercisesCommonPriesthoodOfFaithful ∧
      w.sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith ∧
      w.ministryOfWordEspeciallyServesThisCharge ∧ w.ministryOfWordGivesBirthToFaithAndNourishesFaith := h

structure OtherSanctifyingMeansByCanon839 where
  ecclesialPrayer : Prop
  worksOfPenanceAndCharity : Prop
  prayerAndWorksBuildUpKingdomInSouls : Prop
  prayerAndWorksContributeToWorldSalvation : Prop
  localOrdinaryEnsuresDevotionsConformToChurchNorms : Prop

def OtherSanctifyingMeansByCanon839p1 (m : OtherSanctifyingMeansByCanon839) : Prop :=
  m.ecclesialPrayer /\ m.worksOfPenanceAndCharity /\
  m.prayerAndWorksBuildUpKingdomInSouls /\ m.prayerAndWorksContributeToWorldSalvation

def DevotionalNormOversightByCanon839p2 (m : OtherSanctifyingMeansByCanon839) : Prop :=
  m.localOrdinaryEnsuresDevotionsConformToChurchNorms

theorem canon839p1_prayer_penitence_and_charity_are_sanctifying_means
    (m : OtherSanctifyingMeansByCanon839) (h : OtherSanctifyingMeansByCanon839p1 m) :
    m.ecclesialPrayer /\ m.worksOfPenanceAndCharity /\
    m.prayerAndWorksBuildUpKingdomInSouls /\ m.prayerAndWorksContributeToWorldSalvation := h

theorem canon839p2_ordinary_preserves_conformity_of_devotions_to_norms
    (m : OtherSanctifyingMeansByCanon839) (h : DevotionalNormOversightByCanon839p2 m) :
    m.localOrdinaryEnsuresDevotionsConformToChurchNorms := h

structure NewCovenantSacramentByCanon840 where
  institutedByChristAndEntrustedToChurch : Prop
  expressesAndStrengthensFaith : Prop
  rendersWorshipToGod : Prop
  effectsHumanSanctification : Prop
  fostersEcclesialCommunion : Prop
  ministersAndFaithfulActWithReverenceAndDiligence : Prop

def SacramentalCelebrationByCanon840 (s : NewCovenantSacramentByCanon840) : Prop :=
  s.institutedByChristAndEntrustedToChurch /\ s.expressesAndStrengthensFaith /\
  s.rendersWorshipToGod /\ s.effectsHumanSanctification /\
  s.fostersEcclesialCommunion /\ s.ministersAndFaithfulActWithReverenceAndDiligence

theorem canon840_sacraments_express_faith_and_build_communion_with_due_care
    (s : NewCovenantSacramentByCanon840) (h : SacramentalCelebrationByCanon840 s) :
    s.institutedByChristAndEntrustedToChurch /\ s.expressesAndStrengthensFaith /\
    s.rendersWorshipToGod /\ s.effectsHumanSanctification /\
    s.fostersEcclesialCommunion /\ s.ministersAndFaithfulActWithReverenceAndDiligence := h

structure LiturgicalAssemblyByCanon837 where
  celebrationIsEcclesialNotPrivate : Prop
  churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops : Prop
  belongsToWholeChurchBody : Prop
  manifestsAndAffectsWholeChurchBody : Prop
  touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation : Prop
  liturgicalActionByNatureEntailsCommonCelebration : Prop
  commonCelebrationPossible : Prop
  boundToCelebrateWithPresenceOfFaithful : Prop
  boundToCelebrateWithActiveParticipationOfFaithful : Prop

def EcclesialNatureByCanon837p1 (a : LiturgicalAssemblyByCanon837) : Prop :=
  a.celebrationIsEcclesialNotPrivate ∧
    a.churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops ∧
    a.belongsToWholeChurchBody ∧ a.manifestsAndAffectsWholeChurchBody ∧
    a.touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation

def CommonParticipationByCanon837p2 (a : LiturgicalAssemblyByCanon837) : Prop :=
  a.liturgicalActionByNatureEntailsCommonCelebration ∧ a.commonCelebrationPossible →
    a.boundToCelebrateWithPresenceOfFaithful ∧ a.boundToCelebrateWithActiveParticipationOfFaithful

def EcclesialLiturgicalAssembly (a : LiturgicalAssemblyByCanon837) : Prop :=
  EcclesialNatureByCanon837p1 a ∧ CommonParticipationByCanon837p2 a

theorem canon837_liturgy_is_ecclesial_and_fosters_common_active_participation
    (a : LiturgicalAssemblyByCanon837) (h : EcclesialLiturgicalAssembly a) :
    EcclesialNatureByCanon837p1 a ∧ CommonParticipationByCanon837p2 a := h

theorem canon837p1_liturgy_is_the_action_of_the_whole_church
    (a : LiturgicalAssemblyByCanon837) (h : EcclesialNatureByCanon837p1 a) :
    a.celebrationIsEcclesialNotPrivate ∧
    a.churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops ∧
    a.belongsToWholeChurchBody ∧ a.manifestsAndAffectsWholeChurchBody ∧
    a.touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation := h

theorem canon837p2_common_celebration_requires_presence_and_active_participation
    (a : LiturgicalAssemblyByCanon837) (rule : CommonParticipationByCanon837p2 a)
    (scope : a.liturgicalActionByNatureEntailsCommonCelebration ∧ a.commonCelebrationPossible) :
    a.boundToCelebrateWithPresenceOfFaithful ∧ a.boundToCelebrateWithActiveParticipationOfFaithful := rule scope

structure SacramentalNormAuthorityByCanon841 where
  validityRequirementsDefinedBySupremeAuthority : Prop
  competentAuthorityEstablishesLicitCelebrationRules : Prop
  competentAuthorityEstablishesLicitAdministrationRules : Prop
  competentAuthorityEstablishesLicitReceptionRules : Prop
  celebrationOrderIsRegulated : Prop

def SacramentalNormAllocation (n : SacramentalNormAuthorityByCanon841) : Prop :=
  n.validityRequirementsDefinedBySupremeAuthority /\
  n.competentAuthorityEstablishesLicitCelebrationRules /\
  n.competentAuthorityEstablishesLicitAdministrationRules /\
  n.competentAuthorityEstablishesLicitReceptionRules /\ n.celebrationOrderIsRegulated

theorem canon841_separates_supreme_validity_norms_from_licit_use_norms
    (n : SacramentalNormAuthorityByCanon841) (h : SacramentalNormAllocation n) :
    n.validityRequirementsDefinedBySupremeAuthority /\
    n.competentAuthorityEstablishesLicitCelebrationRules /\
    n.competentAuthorityEstablishesLicitAdministrationRules /\
    n.competentAuthorityEstablishesLicitReceptionRules /\ n.celebrationOrderIsRegulated := h

inductive SacramentalNormDomain where
  | validityRequirements
  | licitCelebration
  | licitAdministration
  | licitReception
  deriving DecidableEq, Repr

inductive NormMakingAuthority where
  | supremeEcclesiasticalAuthority
  | competentEcclesiasticalAuthority
  deriving DecidableEq, Repr

def authorityForSacramentalNormDomain : SacramentalNormDomain -> NormMakingAuthority
  | .validityRequirements => .supremeEcclesiasticalAuthority
  | .licitCelebration => .competentEcclesiasticalAuthority
  | .licitAdministration => .competentEcclesiasticalAuthority
  | .licitReception => .competentEcclesiasticalAuthority

theorem canon841_validity_rulemaking_is_reserved_separately
    (domain : SacramentalNormDomain) (validity : domain = .validityRequirements) :
    authorityForSacramentalNormDomain domain = .supremeEcclesiasticalAuthority := by
  cases domain <;> simp_all [authorityForSacramentalNormDomain]

theorem canon841_licit_rulemaking_uses_competent_authority
    (domain : SacramentalNormDomain) (liceity : domain ≠ .validityRequirements) :
    authorityForSacramentalNormDomain domain = .competentEcclesiasticalAuthority := by
  cases domain <;> simp_all [authorityForSacramentalNormDomain]

example : authorityForSacramentalNormDomain .validityRequirements ≠
    authorityForSacramentalNormDomain .licitReception := by decide

structure SacramentalAccessByCanon842 where
  baptized : Prop
  admittedToAnotherSacrament : Prop
  baptismReceived : Prop
  baptismalConfirmationEucharistTogetherCompleteInitiation : Prop

def OtherSacramentAdmission (a : SacramentalAccessByCanon842) : Prop :=
  a.admittedToAnotherSacrament -> a.baptismReceived

def FullInitiation (a : SacramentalAccessByCanon842) : Prop :=
  a.baptized /\ a.baptismalConfirmationEucharistTogetherCompleteInitiation

theorem canon842p1_baptism_is_required_for_admission_to_other_sacraments
    (a : SacramentalAccessByCanon842) (h : OtherSacramentAdmission a)
    (admitted : a.admittedToAnotherSacrament) : a.baptismReceived := h admitted

theorem canon842p1_unbaptized_person_cannot_be_admitted_under_this_rule
    (a : SacramentalAccessByCanon842) (h : OtherSacramentAdmission a)
    (notBaptized : Not a.baptismReceived) : Not a.admittedToAnotherSacrament := by
  intro admitted
  exact notBaptized (h admitted)

theorem canon842p2_full_initiation_names_baptism_confirmation_and_eucharist
    (a : SacramentalAccessByCanon842) (h : FullInitiation a) :
    a.baptized /\ a.baptismalConfirmationEucharistTogetherCompleteInitiation := h

structure SacramentalRequestByCanon843 where
  opportunePetition : Prop
  recipientProperlyDisposed : Prop
  recipientNotProhibitedByLaw : Prop
  ministerAdministers : Prop
  recipientPreparedByEvangelizationAndCatechesis : Prop
  pastorOrFaithfulFulfillsPreparatoryOffice : Prop

def MustAdministerRequestedSacrament (r : SacramentalRequestByCanon843) : Prop :=
  (r.opportunePetition /\ r.recipientProperlyDisposed /\ r.recipientNotProhibitedByLaw) ->
    r.ministerAdministers

def SacramentalPreparationDuty (r : SacramentalRequestByCanon843) : Prop :=
  r.pastorOrFaithfulFulfillsPreparatoryOffice -> r.recipientPreparedByEvangelizationAndCatechesis

theorem canon843p1_qualified_request_must_not_be_denied
    (r : SacramentalRequestByCanon843) (h : MustAdministerRequestedSacrament r)
    (request : r.opportunePetition /\ r.recipientProperlyDisposed /\ r.recipientNotProhibitedByLaw) :
    r.ministerAdministers := h request

def nonqualifiedRequestByCanon843 : SacramentalRequestByCanon843 where
  opportunePetition := True
  recipientProperlyDisposed := True
  recipientNotProhibitedByLaw := False
  ministerAdministers := False
  recipientPreparedByEvangelizationAndCatechesis := False
  pastorOrFaithfulFulfillsPreparatoryOffice := False

theorem canon843p1_prohibition_blocks_the_mandatory_request_route :
    MustAdministerRequestedSacrament nonqualifiedRequestByCanon843 /\
      Not nonqualifiedRequestByCanon843.ministerAdministers := by
  constructor
  · intro qualified
    exact False.elim qualified.2.2
  · exact id

example : Not nonqualifiedRequestByCanon843.ministerAdministers := by
  exact (canon843p1_prohibition_blocks_the_mandatory_request_route).2

theorem canon843p2_pastoral_office_includes_evangilization_and_catechesis
    (r : SacramentalRequestByCanon843) (h : SacramentalPreparationDuty r)
    (office : r.pastorOrFaithfulFulfillsPreparatoryOffice) :
    r.recipientPreparedByEvangelizationAndCatechesis := h office

structure SacramentalAccessByCanon844 where
  catholicMinister : Prop
  catholicFaithfulRecipient : Prop
  nonCatholicMinister : Prop
  nonCatholicMinisterSacramentValid : Prop
  ministerAdministersLicitly : Prop
  recipientReceivesLicitly : Prop
  physicalOrMoralImpossibility : Prop
  necessityOrTrueSpiritualAdvantage : Prop
  dangerOfErrorAvoided : Prop
  dangerOfIndifferentismAvoided : Prop
  eligiblePenanceEucharistOrAnointing : Prop
  easternChurchWithoutFullCommunion : Prop
  recipientSeeksOnOwnAccord : Prop
  recipientProperlyDisposed : Prop
  apostolicSeeJudgesOtherChurchEquivalent : Prop
  dangerOfDeath : Prop
  graveNecessityJudgedByBishopOrConference : Prop
  cannotApproachOwnCommunityMinister : Prop
  recipientManifestsCatholicSacramentalFaith : Prop
  bishopOrConferenceIssuesGeneralNorms : Prop
  interestedNonCatholicAuthorityConsulted : Prop
  casesUnderParagraphsTwoThroughFour : Prop

def CatholicOnlySacramentalLiceityByCanon844p1 (a : SacramentalAccessByCanon844) : Prop :=
  (a.ministerAdministersLicitly -> (a.catholicMinister /\ a.catholicFaithfulRecipient)) /\
    (a.recipientReceivesLicitly -> (a.catholicFaithfulRecipient /\ a.catholicMinister))

def NonCatholicMinisterReceptionByCanon844p2 (a : SacramentalAccessByCanon844) : Prop :=
  (a.physicalOrMoralImpossibility /\ a.necessityOrTrueSpiritualAdvantage /\
    a.dangerOfErrorAvoided /\ a.dangerOfIndifferentismAvoided /\
    a.eligiblePenanceEucharistOrAnointing /\ a.nonCatholicMinister /\
    a.nonCatholicMinisterSacramentValid) -> a.recipientReceivesLicitly

def EasternChurchCatholicMinisterByCanon844p3 (a : SacramentalAccessByCanon844) : Prop :=
  (a.easternChurchWithoutFullCommunion /\ a.recipientSeeksOnOwnAccord /\
    a.recipientProperlyDisposed) -> a.ministerAdministersLicitly

def OtherChristianDangerReceptionByCanon844p4 (a : SacramentalAccessByCanon844) : Prop :=
  ((a.dangerOfDeath \/ a.graveNecessityJudgedByBishopOrConference) /\
    a.cannotApproachOwnCommunityMinister /\ a.recipientSeeksOnOwnAccord /\
    a.recipientManifestsCatholicSacramentalFaith /\ a.recipientProperlyDisposed) ->
      a.ministerAdministersLicitly

def NonCatholicConsultationByCanon844p5 (a : SacramentalAccessByCanon844) : Prop :=
  (a.casesUnderParagraphsTwoThroughFour /\ a.bishopOrConferenceIssuesGeneralNorms) ->
    a.interestedNonCatholicAuthorityConsulted

structure ApprovedRitualByCanon846 where
  approvedLiturgicalBook : Prop
  celebrationFollowsApprovedBook : Prop
  ministerAddsNothingOnOwnAuthority : Prop
  ministerOmitsNothingOnOwnAuthority : Prop
  ministerChangesNothingOnOwnAuthority : Prop
  properRiteObserved : Prop

def RitualFidelity (r : ApprovedRitualByCanon846) : Prop :=
  r.approvedLiturgicalBook /\ r.celebrationFollowsApprovedBook /\
  r.ministerAddsNothingOnOwnAuthority /\ r.ministerOmitsNothingOnOwnAuthority /\
  r.ministerChangesNothingOnOwnAuthority /\ r.properRiteObserved

def ApprovedBooksAndNoPrivateAlterationByCanon846p1 (r : ApprovedRitualByCanon846) : Prop :=
  r.approvedLiturgicalBook /\ r.celebrationFollowsApprovedBook /\
    r.ministerAddsNothingOnOwnAuthority /\ r.ministerOmitsNothingOnOwnAuthority /\
    r.ministerChangesNothingOnOwnAuthority

def MinisterUsesProperRiteByCanon846p2 (r : ApprovedRitualByCanon846) : Prop :=
  r.properRiteObserved

structure CharacterBearingSacramentByCanon845 where
  baptismConfirmationOrOrders : Prop
  sacramentalCharacterImprinted : Prop
  repeated : Prop
  prudentDoubtAfterDiligentInquiry : Prop
  conditionalConferral : Prop

def NonRepeatableSacramentByCanon845p1 (s : CharacterBearingSacramentByCanon845) : Prop :=
  (s.baptismConfirmationOrOrders /\ s.sacramentalCharacterImprinted) -> Not s.repeated

def ConditionalConferralByCanon845p2 (s : CharacterBearingSacramentByCanon845) : Prop :=
  s.prudentDoubtAfterDiligentInquiry -> s.conditionalConferral

theorem canon845p1_character_bearing_sacrament_is_not_repeated
    (s : CharacterBearingSacramentByCanon845) (h : NonRepeatableSacramentByCanon845p1 s)
    (character : s.baptismConfirmationOrOrders /\ s.sacramentalCharacterImprinted) :
    Not s.repeated := h character

theorem canon845p2_prudent_residual_doubt_uses_conditional_conferral
    (s : CharacterBearingSacramentByCanon845) (h : ConditionalConferralByCanon845p2 s)
    (doubt : s.prudentDoubtAfterDiligentInquiry) : s.conditionalConferral := h doubt

structure SacredOilUseByCanon847 where
  oilOfOliveOrOtherPlant : Prop
  oilConsecratedOrBlessedByBishop : Prop
  oilIsRecent : Prop
  necessityForOlderOil : Prop
  ministerUsesOldOil : Prop
  pastorObtainsOilFromOwnBishop : Prop
  pastorStoresOilDecentlyAndCarefully : Prop

def SacredOilUseByCanon847p1 (o : SacredOilUseByCanon847) : Prop :=
  o.oilOfOliveOrOtherPlant /\ o.oilConsecratedOrBlessedByBishop /\
  (o.ministerUsesOldOil -> o.necessityForOlderOil) /\
  (Not o.ministerUsesOldOil -> o.oilIsRecent)

def SacredOilCustodyByCanon847p2 (o : SacredOilUseByCanon847) : Prop :=
  o.pastorObtainsOilFromOwnBishop /\ o.pastorStoresOilDecentlyAndCarefully

theorem canon847p1_old_oil_is_confined_to_necessity_exception
    (o : SacredOilUseByCanon847) (h : SacredOilUseByCanon847p1 o)
    (usesOld : o.ministerUsesOldOil) : o.necessityForOlderOil := h.2.2.1 usesOld

theorem canon847p1_non_old_oil_must_be_recent
    (o : SacredOilUseByCanon847) (h : SacredOilUseByCanon847p1 o)
    (notOld : Not o.ministerUsesOldOil) : o.oilIsRecent := h.2.2.2 notOld

theorem canon847p2_pastor_obtains_and_carefully_preserves_sacred_oils
    (o : SacredOilUseByCanon847) (h : SacredOilCustodyByCanon847p2 o) :
    o.pastorObtainsOilFromOwnBishop /\ o.pastorStoresOilDecentlyAndCarefully := h

theorem canon846_sacramental_celebration_is_bound_to_approved_books_and_rite
    (r : ApprovedRitualByCanon846) (h : RitualFidelity r) :
    r.approvedLiturgicalBook /\ r.celebrationFollowsApprovedBook /\
    r.ministerAddsNothingOnOwnAuthority /\ r.ministerOmitsNothingOnOwnAuthority /\
    r.ministerChangesNothingOnOwnAuthority /\ r.properRiteObserved := h

theorem canon846p1_minister_may_not_add_omit_or_change_approved_rite
    (r : ApprovedRitualByCanon846) (h : ApprovedBooksAndNoPrivateAlterationByCanon846p1 r) :
    r.approvedLiturgicalBook /\ r.celebrationFollowsApprovedBook /\
    r.ministerAddsNothingOnOwnAuthority /\ r.ministerOmitsNothingOnOwnAuthority /\
    r.ministerChangesNothingOnOwnAuthority := h

theorem canon846p2_minister_observes_own_rite
    (r : ApprovedRitualByCanon846) (h : MinisterUsesProperRiteByCanon846p2 r) :
    r.properRiteObserved := h

structure SacramentalOfferingByCanon848 where
  offeringWithinCompetentAuthoritySchedule : Prop
  ministerRequestsMoreThanDefinedOffering : Prop
  personIsPoor : Prop
  poorPersonDeniedSacramentForPoverty : Prop

def SacramentalOfferingRule (o : SacramentalOfferingByCanon848) : Prop :=
  (o.offeringWithinCompetentAuthoritySchedule ->
    Not o.ministerRequestsMoreThanDefinedOffering) /\
  (o.personIsPoor -> Not o.poorPersonDeniedSacramentForPoverty)

theorem canon848_poverty_cannot_be_a_ground_to_deny_sacramental_aid
    (o : SacramentalOfferingByCanon848) (h : SacramentalOfferingRule o)
    (poor : o.personIsPoor) : Not o.poorPersonDeniedSacramentForPoverty := h.2 poor

end CanonLaw.Stage4.SacramentalFoundations
