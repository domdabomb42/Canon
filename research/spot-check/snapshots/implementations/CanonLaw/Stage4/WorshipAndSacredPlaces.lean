import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.HolyOrders

/-! Book IV cc.1166-1253. This file models sacramentals, the Liturgy of the
Hours, funerals, sacred places, sacred times, and public worship. Source gaps
and case-specific judgments remain explicit rather than being filled in. -/
namespace CanonLaw.Stage4.WorshipAndSacredPlaces

structure WorshipDiscipline where
  sacramentalIsEcclesialSacredSign : Prop
  sacramentalSignifiesSpiritualEffect : Prop
  sacramentalEffectSoughtThroughChurchPrayer : Prop
  holySeeConstitutesOrAuthenticallyInterpretsSacramental : Prop
  approvedChurchRitesAndFormulasObserved : Prop
  sacramentalMinisterIsAuthorizedCleric : Prop
  laySacramentalMinisterPermittedByLiturgicalBook : Prop
  localOrdinaryJudgesLayMinisterSuitable : Prop
  layMinisterHasRequiredQualities : Prop
  consecrationOrDedicationMinisterHasEpiscopalCharacter : Prop
  presbyterHasLawfulConsecrationDelegation : Prop
  blessingNotReservedToPopeOrBishop : Prop
  ministerIsPresbyter : Prop
  deaconBlessingExpresslyPermitted : Prop
  blessingRecipientCatholic : Prop
  blessingRecipientCatechumen : Prop
  blessingRecipientNonCatholic : Prop
  noChurchProhibitionToNonCatholicBlessing : Prop
  sacredObjectTreatedReverently : Prop
  sacredObjectNotPutToProfaneOrImproperUse : Prop
  exorcismPerformed : Prop
  localOrdinaryExpresslyLicensesExorcist : Prop
  exorcistIsPresbyter : Prop
  exorcistHasPietyKnowledgePrudenceIntegrity : Prop
  churchCelebratesLiturgyOfHours : Prop
  clericBoundToHoursUnderCanon276 : Prop
  consecratedMemberBoundByConstitutions : Prop
  otherFaithfulInvitedToHoursAsCircumstancesPermit : Prop
  trueTimeOfEachHourObservedWhenPossible : Prop
  faithfulDeadGivenFuneralAccordingToLaw : Prop
  funeralUsesApprovedLiturgicalNorms : Prop
  burialCustomEncouraged : Prop
  cremationChosenForAntiChristianReason : Prop
  generalFaithfulFuneralInOwnParish : Prop
  otherFuneralChurchChosen : Prop
  governingPersonConsentsToOtherChurch : Prop
  properPastorNotifiedOfOtherChurch : Prop
  deathOutsideOwnParish : Prop
  bodyNotTransferredToOwnParish : Prop
  noOtherChurchLegitimatelyChosen : Prop
  funeralInDeathParish : Prop
  particularLawDesignatesOtherFuneralParish : Prop
  diocesanBishopFuneralInCathedral : Prop
  diocesanBishopChoseDifferentChurch : Prop
  religiousFuneralInHouseChurchOrOratory : Prop
  religiousInstitutionIsClerical : Prop
  religiousSuperiorCelebratesFuneral : Prop
  chaplainCelebratesFuneral : Prop
  parishHasCemetery : Prop
  burialInParishCemetery : Prop
  otherCemeteryLegitimatelyChosen : Prop
  cemeteryChoiceNotProhibitedByLaw : Prop
  funeralOfferingsFollowParticularNorms : Prop
  noClassDistinctionAtFuneral : Prop
  poorNotDeprivedOfDueFuneral : Prop
  burialRecordedUnderParticularLaw : Prop
  deceasedIsCatechumen : Prop
  deceasedChildParentsIntendedBaptism : Prop
  ordinaryPermitsFuneralForUnbaptizedChild : Prop
  deceasedBaptizedNonCatholic : Prop
  ordinaryPrudentlyPermitsNonCatholicFuneral : Prop
  contraryFuneralWishKnown : Prop
  ownMinisterUnavailable : Prop
  notoriousApostasyHeresyOrSchism : Prop
  antiChristianCremationChoice : Prop
  manifestSinnerWouldCausePublicScandalAtFuneral : Prop
  penanceSignBeforeDeath : Prop
  ecclesiasticalFuneralDenied : Prop
  doubtAboutFuneralExclusion : Prop
  localOrdinaryConsultedForDoubt : Prop
  funeralMassDeniedWhenFuneralDenied : Prop

structure DevotionalDiscipline where
  blessedMaryFilialVenerationPromoted : Prop
  blessedMaryIsMotherOfGod : Prop
  blessedMaryIsMotherOfAllPeople : Prop
  otherSaintsTrueAuthenticCultPromoted : Prop
  saintsExampleBuildsFaithful : Prop
  saintsIntercessionSustainsFaithful : Prop
  publicCultServantCanonizedOrBeatified : Prop
  sacredImagesModerateInNumberAndOrder : Prop
  imagesAvoidUnhealthyWonderOrMisguidedDevotion : Prop
  preciousImageRequiresWrittenOrdinaryRestorationLicense : Prop
  relicSaleAttempted : Prop
  relicSaleForbidden : Prop
  majorOrHighlyVeneratedRelicAlienatedOrTransferred : Prop
  apostolicLicenseForRelicAlienationOrTransfer : Prop
  highlyVeneratedImageAlienatedOrTransferred : Prop
  vowDeliberateFreePromiseToGodOfPossibleBetterGood : Prop
  vowFulfilled : Prop
  vowerHasUseOfReason : Prop
  vowerNotProhibitedByLaw : Prop
  vowEmittedUnderGraveUnjustFearOrFraud : Prop
  vowNullByLaw : Prop
  vowAcceptedInChurchNameByLegitimateSuperior : Prop
  vowPublic : Prop
  solemnVowRecognizedByChurch : Prop
  vowIsSolemn : Prop
  vowIsPublic : Prop
  vowIsPersonalOrRealOrMixed : Prop
  vowObligationBindsVowerOnly : Prop
  vowTermExpired : Prop
  vowMaterialSubstantiallyChanged : Prop
  vowConditionOrFinalCauseFailed : Prop
  vowDispensed : Prop
  vowCommuted : Prop
  vowerControlsVowSubjectMatter : Prop
  vowFulfillmentWouldCausePrejudiceToVower : Prop
  vowSuspendedByCompetentHolder : Prop
  privateVowDispensedForJustCause : Prop
  dispensationHarmsAcquiredRightOfAnother : Prop
  ordinaryOrPastorDispensesSubjectOrTravelerVow : Prop
  religiousSuperiorDispensesHouseholdSubjectVow : Prop
  delegatedVowDispensationAuthority : Prop
  vowerCommutatesToEqualOrGreaterGood : Prop
  lowerGoodCommutationByDispensingAuthority : Prop
  vowBeforeReligiousProfession : Prop
  vowerRemainsInReligiousInstitute : Prop
  preprofessionVowSuspended : Prop
  oathInvokesGodAsWitnessToTruth : Prop
  oathGivenInTruthJudgmentAndJustice : Prop
  canonicallyRequiredOathByProxy : Prop
  promissoryOathFreelyTaken : Prop
  promissoryOathFulfilled : Prop
  oathExtortedByFraudForceOrGraveFear : Prop
  oathNullByLaw : Prop
  oathFollowsNatureAndConditionsOfUnderlyingAct : Prop
  underlyingActHarmsOthersOrPublicGoodOrEternalSalvation : Prop
  oathConfersNoAdditionalStabilityOnHarmfulAct : Prop
  oathObligationRemittedByBeneficiary : Prop
  swornMatterSubstantiallyChanged : Prop
  changedCircumstancesMakeOathEvilOrIndifferent : Prop
  oathBlocksGreaterGood : Prop
  oathFinalCauseOrConditionFailed : Prop
  oathDispensedOrCommuted : Prop
  holderCanSuspendOrDispenseVow : Prop
  oathDispensationHarmsThirdPartyRight : Prop
  oathStrictlyInterpretedByLawAndIntent : Prop

structure SacredPlaceDiscipline where
  placeDedicatedOrBlessedByPrescribedRite : Prop
  dedicationMinisterIsDiocesanBishopOrEquivalent : Prop
  dedicationDelegatedToBishop : Prop
  exceptionalDedicationDelegatedToPresbyter : Prop
  ordinaryBlessesSacredPlace : Prop
  churchBlessingReservedToDiocesanBishop : Prop
  priestDelegatedToBlessChurch : Prop
  dedicationOrBlessingDocumentPrepared : Prop
  curiaCopyAndChurchArchiveCopyKept : Prop
  oneTrustworthyWitnessProvesDedicationOrBlessing : Prop
  noOtherPersonIsHarmedByProof : Prop
  sacredPlaceAdmitsOnlyWorshipPietyOrReligionUse : Prop
  ordinaryPermitsOtherUseBySingleAct : Prop
  otherUseDoesNotContradictSacredness : Prop
  graveProfanationWithScandal : Prop
  graveProfanationWithScandalOccurred : Prop
  ordinaryJudgesActionGravelyContraryToSacredness : Prop
  worshipProhibitedUntilReparation : Prop
  placeDestroyedInLargePart : Prop
  placePermanentlyReducedToProfaneUse : Prop
  competentOrdinaryDecreedProfaneUse : Prop
  sacredPlaceLosesDedicationOrBlessing : Prop
  ecclesiasticalAuthorityExercisesPowerInSacredPlace : Prop
  churchBuildingDedicatedToDivineWorship : Prop
  faithfulHaveAccessForPublicWorship : Prop
  newChurchConstructionProposed : Prop
  bishopGivesExpressWrittenConsent : Prop
  presbyteralCouncilAndNearbyRectorsConsulted : Prop
  newChurchServesSoulsAndHasNecessaryMeans : Prop
  religiousInstituteHasBishopConsentForHouse : Prop
  religiousChurchHasSeparateSiteLicense : Prop
  expertAdviceAndSacredArtNormsObserved : Prop
  newChurchDedicatedOrBlessedPromptly : Prop
  churchIsCathedralOrParish : Prop
  churchDedicatedBySolemnRite : Prop
  churchHasTitle : Prop
  titleChangedAfterDedication : Prop
  allDivineWorshipPermittedInChurch : Prop
  parishRightsPreserved : Prop
  churchCleanAndDecorous : Prop
  unworthyUseExcludedFromChurch : Prop
  sacredGoodsProtectedByMaintenanceAndSecurity : Prop
  churchMaintainedByOrdinaryConservationAndSecurity : Prop
  churchEntryFreeDuringSacredCelebrations : Prop
  churchTotallyUnusableForWorship : Prop
  noPossibilityToRepairChurch : Prop
  diocesanBishopReducesChurchToNonSordidProfaneUse : Prop
  graveCauseToCeaseWorshipInChurch : Prop
  presbyteralCouncilHeardBeforeReduction : Prop
  rightsHoldersConsentToChurchReduction : Prop
  oratoryAssignedForCommunityOrFaithfulGroup : Prop
  ordinaryLicensesOratory : Prop
  otherFaithfulAdmittedWithSuperiorConsent : Prop
  ordinaryOrDelegateInspectedOratoryBeforeLicense : Prop
  oratoryDecentlyFurnished : Prop
  ordinaryAuthorizesProfaneOratoryUse : Prop
  oratoryConvertedToProfaneUse : Prop
  sacredCelebrationsAllowedInOratory : Prop
  lawOrOrdinaryOrLiturgicalNormExcludesCelebration : Prop
  privateChapelAssignedForPersonOrPersons : Prop
  privateChapelHasLocalOrdinaryLicense : Prop
  bishopPrivateChapelHasOratoryRights : Prop
  massOrLiturgyInPrivateChapel : Prop
  localOrdinaryLicensesPrivateChapelCelebration : Prop
  privateChapelOrOratoryBlessedByApprovedRite : Prop
  chapelReservedOnlyForDivineWorship : Prop
  chapelFreeOfDomesticUses : Prop
  sanctuaryIsApprovedChurchOrSacredPlaceOfPilgrimage : Prop
  localOrdinaryApprovesSanctuary : Prop
  conferenceApprovesNationalSanctuary : Prop
  holySeeApprovesInternationalSanctuary : Prop
  diocesanOrdinaryApprovesDiocesanSanctuaryStatutes : Prop
  conferenceApprovesNationalSanctuaryStatutes : Prop
  holySeeApprovesInternationalSanctuaryStatutes : Prop
  sanctuaryStatutesSetPurposeRectorAuthorityAndGoods : Prop
  sanctuaryPrivilegesSuitCircumstancesPilgrimsAndFaithful : Prop
  sanctuaryProvidesWordSacramentsAndApprovedPopularPiety : Prop
  votiveArtAndPietyDisplaysSafely : Prop
  altarIsFixed : Prop
  fixedAltarAttachedToFloorAndImmovable : Prop
  altarIsMobile : Prop
  fixedAltarInEveryChurchRecommended : Prop
  otherWorshipPlaceHasFixedOrMobileAltar : Prop
  fixedAltarTableStoneOrOtherDignifiedSolidMaterial : Prop
  fixedAltarTopIsSingleNaturalStoneWhenUsed : Prop
  altarBaseSolidAndDignified : Prop
  mobileAltarSolidAndLiturgicallySuitable : Prop
  fixedAltarDedicatedByApprovedRite : Prop
  mobileAltarDedicatedOrBlessedByApprovedRite : Prop
  relicsOfMartyrsOrSaintsPreservedUnderFixedAltar : Prop
  altarLosesDedicationUnderCanon1212 : Prop
  churchReducedToProfaneUse : Prop
  altarKeepsDedicationWhenChurchProfaned : Prop
  altarReservedOnlyToDivineWorship : Prop
  profaneAltarUseOccurs : Prop
  corpseBuriedUnderAltar : Prop
  massCelebratedOnAltar : Prop
  properChurchCemeteryAvailable : Prop
  churchCemeteryOrBlessedCivilSpaceAvailable : Prop
  eachGraveIndividuallyBlessedWhenNoCemetery : Prop
  parishOrReligiousInstituteOwnsCemetery : Prop
  juridicPersonOrFamilyHasSpecialCemetery : Prop
  ordinaryJudgesSpecialCemeteryShouldBeBlessed : Prop
  corpseBuriedInsideChurch : Prop
  deceasedIsRomanPontiffOrCardinalOrDiocesanBishop : Prop
  diocesanBishopBuriedInOwnChurch : Prop
  cemeteryDisciplineSetByParticularLaw : Prop

structure SacredTimeDiscipline where
  supremeAuthoritySetsOrTransfersUniversalFeastOrPenanceDay : Prop
  diocesanBishopDesignatesLocalDayByAct : Prop
  pastorDispensesOrCommutatesForJustCause : Prop
  diocesanPrescriptsObservedForDispensation : Prop
  clericalReligiousSuperiorDispensesHouseholdMembers : Prop
  sundayMassObligationObserved : Prop
  feastMassObligationObserved : Prop
  universalFeastListObserved : Prop
  conferenceTransfersOrAbolishesFeast : Prop
  apostolicApprovalForConferenceFeastChange : Prop
  workOrBusinessInterferesWithWorshipOrRest : Prop
  catholicRiteMassAttendedOnFeastOrPriorEvening : Prop
  sacredMinisterUnavailableOrGraveCause : Prop
  wordLiturgyOrPersonalFamilyPrayerObserved : Prop
  bishopNormsForWordLiturgyObserved : Prop
  allFaithfulDoPenanceByDivineLaw : Prop
  commonPenitentialDaysUniteFaithful : Prop
  prayerPietyCharitySelfDenialAndDutiesObserved : Prop
  fridaysOfYearAndLentArePenitentialTimes : Prop
  fridayAbstinenceOrConferenceSubstituteObserved : Prop
  solemnityCoincidesWithFriday : Prop
  ashWednesdayAndGoodFridayFastingAndAbstinenceObserved : Prop
  personAge : Nat
  personSubjectToAbstinenceLaw : Prop
  personSubjectToFastingLaw : Prop
  pastorsAndParentsFormYoungInPenance : Prop
  conferenceDeterminesFastingAndAbstinencePractice : Prop
  conferenceSubstitutesOtherPenanceForFastOrAbstinence : Prop
  substituteIsCharityOrPiety : Prop

def SacramentalNatureByCanon1166 (w : WorshipDiscipline) : Prop :=
  w.sacramentalIsEcclesialSacredSign /\ w.sacramentalSignifiesSpiritualEffect /\
    w.sacramentalEffectSoughtThroughChurchPrayer

def SacramentalAuthorityByCanon1167p1 (w : WorshipDiscipline) : Prop :=
  w.holySeeConstitutesOrAuthenticallyInterpretsSacramental

def SacramentalRiteByCanon1167p2 (w : WorshipDiscipline) : Prop :=
  w.approvedChurchRitesAndFormulasObserved

def SacramentalMinisterByCanon1168 (w : WorshipDiscipline) : Prop :=
  w.sacramentalMinisterIsAuthorizedCleric \/
    (w.laySacramentalMinisterPermittedByLiturgicalBook /\ w.localOrdinaryJudgesLayMinisterSuitable /\
      w.layMinisterHasRequiredQualities)

def ConsecrationMinisterByCanon1169p1 (w : WorshipDiscipline) : Prop :=
  w.consecrationOrDedicationMinisterHasEpiscopalCharacter \/ w.presbyterHasLawfulConsecrationDelegation

def PresbyterBlessingByCanon1169p2 (w : WorshipDiscipline) : Prop :=
  w.ministerIsPresbyter /\ w.blessingNotReservedToPopeOrBishop

def DeaconBlessingByCanon1169p3 (w : WorshipDiscipline) : Prop :=
  w.deaconBlessingExpresslyPermitted

def BlessingRecipientsByCanon1170 (w : WorshipDiscipline) : Prop :=
  w.blessingRecipientCatholic \/ w.blessingRecipientCatechumen \/
    (w.blessingRecipientNonCatholic /\ w.noChurchProhibitionToNonCatholicBlessing)

def SacredObjectUseByCanon1171 (w : WorshipDiscipline) : Prop :=
  w.sacredObjectTreatedReverently /\ w.sacredObjectNotPutToProfaneOrImproperUse

def ExorcismLicenseByCanon1172p1 (w : WorshipDiscipline) : Prop :=
  w.exorcismPerformed -> w.localOrdinaryExpresslyLicensesExorcist

def ExorcistQualificationByCanon1172p2 (w : WorshipDiscipline) : Prop :=
  w.exorcistIsPresbyter /\ w.exorcistHasPietyKnowledgePrudenceIntegrity

def LiturgyOfHoursByCanon1173 (w : WorshipDiscipline) : Prop :=
  w.churchCelebratesLiturgyOfHours

def HoursObligationByCanon1174p1 (w : WorshipDiscipline) : Prop :=
  w.clericBoundToHoursUnderCanon276 /\ w.consecratedMemberBoundByConstitutions

def HoursParticipationByCanon1174p2 (w : WorshipDiscipline) : Prop :=
  w.otherFaithfulInvitedToHoursAsCircumstancesPermit

def HoursTimingByCanon1175 (w : WorshipDiscipline) : Prop :=
  w.trueTimeOfEachHourObservedWhenPossible

def FuneralEligibilityAndRiteByCanon1176 (w : WorshipDiscipline) : Prop :=
  w.faithfulDeadGivenFuneralAccordingToLaw /\ w.funeralUsesApprovedLiturgicalNorms /\
    w.burialCustomEncouraged /\ Not w.cremationChosenForAntiChristianReason

def FuneralPlaceByCanon1177p1 (w : WorshipDiscipline) : Prop :=
  (w.generalFaithfulFuneralInOwnParish \/
    (w.otherFuneralChurchChosen /\ w.governingPersonConsentsToOtherChurch /\ w.properPastorNotifiedOfOtherChurch)) /\
    (w.deathOutsideOwnParish /\ w.bodyNotTransferredToOwnParish /\ w.noOtherChurchLegitimatelyChosen ->
      (w.funeralInDeathParish \/ w.particularLawDesignatesOtherFuneralParish))

def BishopFuneralByCanon1178 (w : WorshipDiscipline) : Prop :=
  w.diocesanBishopFuneralInCathedral \/ w.diocesanBishopChoseDifferentChurch

def ReligiousFuneralByCanon1179 (w : WorshipDiscipline) : Prop :=
  w.religiousFuneralInHouseChurchOrOratory /\
    (w.religiousInstitutionIsClerical -> w.religiousSuperiorCelebratesFuneral) /\
    (Not w.religiousInstitutionIsClerical -> w.chaplainCelebratesFuneral)

def ParishCemeteryDefaultByCanon1180p1 (w : WorshipDiscipline) : Prop :=
  w.parishHasCemetery -> (w.burialInParishCemetery \/ w.otherCemeteryLegitimatelyChosen)

def CemeteryChoiceByCanon1180p2 (w : WorshipDiscipline) : Prop :=
  w.cemeteryChoiceNotProhibitedByLaw

def FuneralOfferingByCanon1181 (w : WorshipDiscipline) : Prop :=
  w.funeralOfferingsFollowParticularNorms /\ w.noClassDistinctionAtFuneral /\ w.poorNotDeprivedOfDueFuneral

def BurialRegisterByCanon1182 (w : WorshipDiscipline) : Prop :=
  w.burialRecordedUnderParticularLaw

def FuneralForCatechumenByCanon1183p1 (w : WorshipDiscipline) : Prop :=
  w.deceasedIsCatechumen \/
    (w.deceasedChildParentsIntendedBaptism /\ w.ordinaryPermitsFuneralForUnbaptizedChild) \/
    (w.deceasedBaptizedNonCatholic /\ w.ordinaryPrudentlyPermitsNonCatholicFuneral /\
      Not w.contraryFuneralWishKnown /\ w.ownMinisterUnavailable)

def FuneralExclusionByCanon1184p1 (w : WorshipDiscipline) : Prop :=
  ((w.notoriousApostasyHeresyOrSchism \/ w.antiChristianCremationChoice \/
    w.manifestSinnerWouldCausePublicScandalAtFuneral) /\ Not w.penanceSignBeforeDeath) ->
      w.ecclesiasticalFuneralDenied

def ApostasyFuneralExclusionByCanon1184p1i1 (w : WorshipDiscipline) : Prop :=
  (w.notoriousApostasyHeresyOrSchism /\ Not w.penanceSignBeforeDeath) -> w.ecclesiasticalFuneralDenied

def CremationFuneralExclusionByCanon1184p1i2 (w : WorshipDiscipline) : Prop :=
  (w.antiChristianCremationChoice /\ Not w.penanceSignBeforeDeath) -> w.ecclesiasticalFuneralDenied

def ScandalFuneralExclusionByCanon1184p1i3 (w : WorshipDiscipline) : Prop :=
  (w.manifestSinnerWouldCausePublicScandalAtFuneral /\ Not w.penanceSignBeforeDeath) -> w.ecclesiasticalFuneralDenied

def FuneralExclusionDoubtByCanon1184p2 (w : WorshipDiscipline) : Prop :=
  w.doubtAboutFuneralExclusion -> w.localOrdinaryConsultedForDoubt

def FuneralMassByCanon1185 (w : WorshipDiscipline) : Prop :=
  w.funeralMassDeniedWhenFuneralDenied

def PublicSaintCultByCanon1187 (d : DevotionalDiscipline) : Prop :=
  d.publicCultServantCanonizedOrBeatified

def MarianAndSaintsCultByCanon1186 (d : DevotionalDiscipline) : Prop :=
  d.blessedMaryFilialVenerationPromoted /\ d.blessedMaryIsMotherOfGod /\
    d.blessedMaryIsMotherOfAllPeople /\ d.otherSaintsTrueAuthenticCultPromoted /\
    d.saintsExampleBuildsFaithful /\ d.saintsIntercessionSustainsFaithful

def SacredImageDisplayByCanon1188 (d : DevotionalDiscipline) : Prop :=
  d.sacredImagesModerateInNumberAndOrder /\ d.imagesAvoidUnhealthyWonderOrMisguidedDevotion

def PreciousImageRestorationByCanon1189 (d : DevotionalDiscipline) : Prop :=
  d.preciousImageRequiresWrittenOrdinaryRestorationLicense

def RelicSaleByCanon1190p1 (d : DevotionalDiscipline) : Prop :=
  d.relicSaleAttempted -> d.relicSaleForbidden

def RelicAlienationByCanon1190p2 (d : DevotionalDiscipline) : Prop :=
  d.majorOrHighlyVeneratedRelicAlienatedOrTransferred -> d.apostolicLicenseForRelicAlienationOrTransfer

def VeneratedImageAlienationByCanon1190p3 (d : DevotionalDiscipline) : Prop :=
  d.highlyVeneratedImageAlienatedOrTransferred -> d.apostolicLicenseForRelicAlienationOrTransfer

def VowDutyByCanon1191p1 (d : DevotionalDiscipline) : Prop :=
  d.vowDeliberateFreePromiseToGodOfPossibleBetterGood -> d.vowFulfilled

def VowCapacityByCanon1191p2 (d : DevotionalDiscipline) : Prop :=
  d.vowerHasUseOfReason /\ d.vowerNotProhibitedByLaw

def VowInvalidityByCanon1191p3 (d : DevotionalDiscipline) : Prop :=
  d.vowEmittedUnderGraveUnjustFearOrFraud -> d.vowNullByLaw

def VowPublicnessByCanon1192p1 (d : DevotionalDiscipline) : Prop :=
  d.vowPublic ↔ d.vowAcceptedInChurchNameByLegitimateSuperior

def VowSolemnityByCanon1192p2 (d : DevotionalDiscipline) : Prop :=
  d.vowIsSolemn ↔ d.solemnVowRecognizedByChurch

def VowKindsByCanon1192p3 (d : DevotionalDiscipline) : Prop :=
  d.vowIsPersonalOrRealOrMixed

def VowObligationByCanon1193 (d : DevotionalDiscipline) : Prop :=
  d.vowObligationBindsVowerOnly

def VowCessationByCanon1194 (d : DevotionalDiscipline) : Prop :=
  d.vowTermExpired \/ d.vowMaterialSubstantiallyChanged \/ d.vowConditionOrFinalCauseFailed \/
    d.vowDispensed \/ d.vowCommuted

def VowSuspensionByCanon1195 (d : DevotionalDiscipline) : Prop :=
  (d.vowerControlsVowSubjectMatter /\ d.vowFulfillmentWouldCausePrejudiceToVower) -> d.vowSuspendedByCompetentHolder

def PrivateVowDispensationByCanon1196 (d : DevotionalDiscipline) : Prop :=
  d.privateVowDispensedForJustCause /\ Not d.dispensationHarmsAcquiredRightOfAnother

def VowDispensingAuthorityByCanon1196 (d : DevotionalDiscipline) : Prop :=
  d.ordinaryOrPastorDispensesSubjectOrTravelerVow \/ d.religiousSuperiorDispensesHouseholdSubjectVow \/
    d.delegatedVowDispensationAuthority

def OrdinaryVowDispensationByCanon1196maini1 (d : DevotionalDiscipline) : Prop :=
  d.ordinaryOrPastorDispensesSubjectOrTravelerVow

def ReligiousSuperiorVowDispensationByCanon1196maini2 (d : DevotionalDiscipline) : Prop :=
  d.religiousSuperiorDispensesHouseholdSubjectVow

def DelegatedVowDispensationByCanon1196maini3 (d : DevotionalDiscipline) : Prop :=
  d.delegatedVowDispensationAuthority

def VowCommutationByCanon1197 (d : DevotionalDiscipline) : Prop :=
  d.vowerCommutatesToEqualOrGreaterGood \/ d.lowerGoodCommutationByDispensingAuthority

def VowSuspensionInInstituteByCanon1198 (d : DevotionalDiscipline) : Prop :=
  (d.vowBeforeReligiousProfession /\ d.vowerRemainsInReligiousInstitute) -> d.preprofessionVowSuspended

def OathTruthByCanon1199 (d : DevotionalDiscipline) : Prop :=
  d.oathInvokesGodAsWitnessToTruth /\ d.oathGivenInTruthJudgmentAndJustice

def OathPersonalActByCanon1199p2 (d : DevotionalDiscipline) : Prop :=
  Not d.canonicallyRequiredOathByProxy

def PromissoryOathByCanon1200p1 (d : DevotionalDiscipline) : Prop :=
  d.promissoryOathFreelyTaken -> d.promissoryOathFulfilled

def ExtortedOathByCanon1200p2 (d : DevotionalDiscipline) : Prop :=
  d.oathExtortedByFraudForceOrGraveFear -> d.oathNullByLaw

def OathTracksActByCanon1201p1 (d : DevotionalDiscipline) : Prop :=
  d.oathFollowsNatureAndConditionsOfUnderlyingAct

def HarmfulActOathByCanon1201p2 (d : DevotionalDiscipline) : Prop :=
  d.underlyingActHarmsOthersOrPublicGoodOrEternalSalvation -> d.oathConfersNoAdditionalStabilityOnHarmfulAct

def PromissoryOathCessationByCanon1202 (d : DevotionalDiscipline) : Prop :=
  d.oathObligationRemittedByBeneficiary \/ d.swornMatterSubstantiallyChanged \/
    d.changedCircumstancesMakeOathEvilOrIndifferent \/ d.oathBlocksGreaterGood \/
    d.oathFinalCauseOrConditionFailed \/ d.oathDispensedOrCommuted

def OathRemissionByCanon1202maini1 (d : DevotionalDiscipline) : Prop :=
  d.oathObligationRemittedByBeneficiary

def OathChangeByCanon1202maini2 (d : DevotionalDiscipline) : Prop :=
  d.swornMatterSubstantiallyChanged \/ d.changedCircumstancesMakeOathEvilOrIndifferent \/ d.oathBlocksGreaterGood

def OathCauseFailureByCanon1202maini3 (d : DevotionalDiscipline) : Prop :=
  d.oathFinalCauseOrConditionFailed

def OathDispensationByCanon1202maini4 (d : DevotionalDiscipline) : Prop :=
  d.oathDispensedOrCommuted

def VowAuthorityAppliesToOathByCanon1203 (d : DevotionalDiscipline) : Prop :=
  d.holderCanSuspendOrDispenseVow /\ Not d.oathDispensationHarmsThirdPartyRight

def OathInterpretationByCanon1204 (d : DevotionalDiscipline) : Prop :=
  d.oathStrictlyInterpretedByLawAndIntent

def SacredPlaceByCanon1205 (s : SacredPlaceDiscipline) : Prop :=
  s.placeDedicatedOrBlessedByPrescribedRite

def DedicationAuthorityByCanon1206 (s : SacredPlaceDiscipline) : Prop :=
  s.dedicationMinisterIsDiocesanBishopOrEquivalent /\
    (s.dedicationDelegatedToBishop \/ s.exceptionalDedicationDelegatedToPresbyter)

def BlessingAuthorityByCanon1207 (s : SacredPlaceDiscipline) : Prop :=
  s.ordinaryBlessesSacredPlace /\ s.churchBlessingReservedToDiocesanBishop /\ s.priestDelegatedToBlessChurch

def DedicationRecordByCanon1208 (s : SacredPlaceDiscipline) : Prop :=
  s.dedicationOrBlessingDocumentPrepared /\ s.curiaCopyAndChurchArchiveCopyKept

def DedicationProofByCanon1209 (s : SacredPlaceDiscipline) : Prop :=
  s.oneTrustworthyWitnessProvesDedicationOrBlessing /\ s.noOtherPersonIsHarmedByProof

def SacredPlaceUseByCanon1210 (s : SacredPlaceDiscipline) : Prop :=
  s.sacredPlaceAdmitsOnlyWorshipPietyOrReligionUse /\
    (s.ordinaryPermitsOtherUseBySingleAct -> s.otherUseDoesNotContradictSacredness)

def SacredPlaceViolationByCanon1211 (s : SacredPlaceDiscipline) : Prop :=
  (s.graveProfanationWithScandalOccurred /\ s.ordinaryJudgesActionGravelyContraryToSacredness) ->
    s.worshipProhibitedUntilReparation

def SacredPlaceStatusLossByCanon1212 (s : SacredPlaceDiscipline) : Prop :=
  (s.placeDestroyedInLargePart \/ s.placePermanentlyReducedToProfaneUse \/ s.competentOrdinaryDecreedProfaneUse) ->
    s.sacredPlaceLosesDedicationOrBlessing

def SacredAuthorityExerciseByCanon1213 (s : SacredPlaceDiscipline) : Prop :=
  s.ecclesiasticalAuthorityExercisesPowerInSacredPlace

def ChurchDefinitionByCanon1214 (s : SacredPlaceDiscipline) : Prop :=
  s.churchBuildingDedicatedToDivineWorship /\ s.faithfulHaveAccessForPublicWorship

def NewChurchConsentByCanon1215p1 (s : SacredPlaceDiscipline) : Prop :=
  s.newChurchConstructionProposed -> s.bishopGivesExpressWrittenConsent

def NewChurchNeedByCanon1215p2 (s : SacredPlaceDiscipline) : Prop :=
  s.presbyteralCouncilAndNearbyRectorsConsulted /\ s.newChurchServesSoulsAndHasNecessaryMeans

def ReligiousChurchSiteByCanon1215p3 (s : SacredPlaceDiscipline) : Prop :=
  s.religiousInstituteHasBishopConsentForHouse /\ s.religiousChurchHasSeparateSiteLicense

def SacredArtConstructionByCanon1216 (s : SacredPlaceDiscipline) : Prop :=
  s.expertAdviceAndSacredArtNormsObserved

def NewChurchRiteByCanon1217p1 (s : SacredPlaceDiscipline) : Prop :=
  s.newChurchDedicatedOrBlessedPromptly

def SolemnChurchRiteByCanon1217p2 (s : SacredPlaceDiscipline) : Prop :=
  s.churchIsCathedralOrParish -> s.churchDedicatedBySolemnRite

def ChurchTitleByCanon1218 (s : SacredPlaceDiscipline) : Prop :=
  s.churchHasTitle /\ Not s.titleChangedAfterDedication

def ChurchWorshipByCanon1219 (s : SacredPlaceDiscipline) : Prop :=
  s.allDivineWorshipPermittedInChurch /\ s.parishRightsPreserved

def ChurchCleanlinessByCanon1220p1 (s : SacredPlaceDiscipline) : Prop :=
  s.churchCleanAndDecorous /\ s.unworthyUseExcludedFromChurch

def ChurchSecurityByCanon1220p2 (s : SacredPlaceDiscipline) : Prop :=
  s.sacredGoodsProtectedByMaintenanceAndSecurity /\ s.churchMaintainedByOrdinaryConservationAndSecurity

def FreeChurchAccessByCanon1221 (s : SacredPlaceDiscipline) : Prop :=
  s.churchEntryFreeDuringSacredCelebrations

def UnusableChurchReductionByCanon1222p1 (s : SacredPlaceDiscipline) : Prop :=
  (s.churchTotallyUnusableForWorship /\ s.noPossibilityToRepairChurch) ->
    s.diocesanBishopReducesChurchToNonSordidProfaneUse

def GraveCauseChurchReductionByCanon1222p2 (s : SacredPlaceDiscipline) : Prop :=
  (s.graveCauseToCeaseWorshipInChurch /\ s.presbyteralCouncilHeardBeforeReduction /\
    s.rightsHoldersConsentToChurchReduction) -> s.diocesanBishopReducesChurchToNonSordidProfaneUse

def OratoryByCanon1223 (s : SacredPlaceDiscipline) : Prop :=
  s.oratoryAssignedForCommunityOrFaithfulGroup /\ s.ordinaryLicensesOratory /\
    (s.otherFaithfulAdmittedWithSuperiorConsent)

def OratoryLicenseByCanon1224p1 (s : SacredPlaceDiscipline) : Prop :=
  s.ordinaryOrDelegateInspectedOratoryBeforeLicense /\ s.oratoryDecentlyFurnished

def OratoryProfaneUseByCanon1224p2 (s : SacredPlaceDiscipline) : Prop :=
  s.oratoryConvertedToProfaneUse -> s.ordinaryAuthorizesProfaneOratoryUse

def OratoryCelebrationsByCanon1225 (s : SacredPlaceDiscipline) : Prop :=
  s.sacredCelebrationsAllowedInOratory /\ Not s.lawOrOrdinaryOrLiturgicalNormExcludesCelebration

def PrivateChapelByCanon1226 (s : SacredPlaceDiscipline) : Prop :=
  s.privateChapelAssignedForPersonOrPersons /\ s.privateChapelHasLocalOrdinaryLicense

def BishopChapelByCanon1227 (s : SacredPlaceDiscipline) : Prop :=
  s.bishopPrivateChapelHasOratoryRights

def PrivateChapelCelebrationByCanon1228 (s : SacredPlaceDiscipline) : Prop :=
  s.massOrLiturgyInPrivateChapel -> (s.bishopPrivateChapelHasOratoryRights \/ s.localOrdinaryLicensesPrivateChapelCelebration)

def PrivateChapelUseByCanon1229 (s : SacredPlaceDiscipline) : Prop :=
  s.privateChapelOrOratoryBlessedByApprovedRite /\ s.chapelReservedOnlyForDivineWorship /\ s.chapelFreeOfDomesticUses

def SanctuaryByCanon1230 (s : SacredPlaceDiscipline) : Prop :=
  s.sanctuaryIsApprovedChurchOrSacredPlaceOfPilgrimage /\ s.localOrdinaryApprovesSanctuary

def SanctuaryLevelByCanon1231 (s : SacredPlaceDiscipline) : Prop :=
  (s.conferenceApprovesNationalSanctuary \/ s.holySeeApprovesInternationalSanctuary)

def SanctuaryStatutesAuthorityByCanon1232p1 (s : SacredPlaceDiscipline) : Prop :=
  s.diocesanOrdinaryApprovesDiocesanSanctuaryStatutes /\
    s.conferenceApprovesNationalSanctuaryStatutes /\ s.holySeeApprovesInternationalSanctuaryStatutes

def SanctuaryStatutesContentByCanon1232p2 (s : SacredPlaceDiscipline) : Prop :=
  s.sanctuaryStatutesSetPurposeRectorAuthorityAndGoods

def SanctuaryPrivilegesByCanon1233 (s : SacredPlaceDiscipline) : Prop :=
  s.sanctuaryPrivilegesSuitCircumstancesPilgrimsAndFaithful

def SanctuaryMinistryByCanon1234p1 (s : SacredPlaceDiscipline) : Prop :=
  s.sanctuaryProvidesWordSacramentsAndApprovedPopularPiety

def SanctuaryVotivesByCanon1234p2 (s : SacredPlaceDiscipline) : Prop :=
  s.votiveArtAndPietyDisplaysSafely

def AltarTypeByCanon1235p1 (s : SacredPlaceDiscipline) : Prop :=
  (s.altarIsFixed -> s.fixedAltarAttachedToFloorAndImmovable) /\
    (s.altarIsMobile -> s.mobileAltarSolidAndLiturgicallySuitable)

def AltarLocationsByCanon1235p2 (s : SacredPlaceDiscipline) : Prop :=
  s.fixedAltarInEveryChurchRecommended /\ s.otherWorshipPlaceHasFixedOrMobileAltar

def FixedAltarMaterialsByCanon1236p1 (s : SacredPlaceDiscipline) : Prop :=
  s.fixedAltarTableStoneOrOtherDignifiedSolidMaterial /\ s.fixedAltarTopIsSingleNaturalStoneWhenUsed /\
    s.altarBaseSolidAndDignified

def MobileAltarMaterialByCanon1236p2 (s : SacredPlaceDiscipline) : Prop :=
  s.mobileAltarSolidAndLiturgicallySuitable

def AltarRiteByCanon1237p1 (s : SacredPlaceDiscipline) : Prop :=
  s.fixedAltarDedicatedByApprovedRite /\ s.mobileAltarDedicatedOrBlessedByApprovedRite

def RelicsUnderFixedAltarByCanon1237p2 (s : SacredPlaceDiscipline) : Prop :=
  s.relicsOfMartyrsOrSaintsPreservedUnderFixedAltar

def AltarDedicationLossByCanon1238p1 (s : SacredPlaceDiscipline) : Prop :=
  s.altarLosesDedicationUnderCanon1212

def ProfanedChurchAltarStatusByCanon1238p2 (s : SacredPlaceDiscipline) : Prop :=
  s.churchReducedToProfaneUse -> s.altarKeepsDedicationWhenChurchProfaned

def AltarUseByCanon1239p1 (s : SacredPlaceDiscipline) : Prop :=
  s.altarReservedOnlyToDivineWorship /\ Not s.profaneAltarUseOccurs

def AltarBurialByCanon1239p2 (s : SacredPlaceDiscipline) : Prop :=
  s.corpseBuriedUnderAltar -> Not s.massCelebratedOnAltar

def CemeteryProvisionByCanon1240p1 (s : SacredPlaceDiscipline) : Prop :=
  s.properChurchCemeteryAvailable \/ s.churchCemeteryOrBlessedCivilSpaceAvailable

def GraveBlessingByCanon1240p2 (s : SacredPlaceDiscipline) : Prop :=
  s.eachGraveIndividuallyBlessedWhenNoCemetery

def CemeteryOwnershipByCanon1241 (s : SacredPlaceDiscipline) : Prop :=
  s.parishOrReligiousInstituteOwnsCemetery \/
    (s.juridicPersonOrFamilyHasSpecialCemetery /\ s.ordinaryJudgesSpecialCemeteryShouldBeBlessed)

def ChurchBurialByCanon1242 (s : SacredPlaceDiscipline) : Prop :=
  s.corpseBuriedInsideChurch -> (s.deceasedIsRomanPontiffOrCardinalOrDiocesanBishop /\ s.diocesanBishopBuriedInOwnChurch)

def CemeteryDisciplineByCanon1243 (s : SacredPlaceDiscipline) : Prop :=
  s.cemeteryDisciplineSetByParticularLaw

def UniversalDaysAuthorityByCanon1244p1 (t : SacredTimeDiscipline) : Prop :=
  t.supremeAuthoritySetsOrTransfersUniversalFeastOrPenanceDay

def LocalDaysByCanon1244p2 (t : SacredTimeDiscipline) : Prop :=
  t.diocesanBishopDesignatesLocalDayByAct

def LocalDayDispensationByCanon1245 (t : SacredTimeDiscipline) : Prop :=
  t.pastorDispensesOrCommutatesForJustCause /\ t.diocesanPrescriptsObservedForDispensation /\
    t.clericalReligiousSuperiorDispensesHouseholdMembers

def UniversalFeastObligationByCanon1246p1 (t : SacredTimeDiscipline) : Prop :=
  t.sundayMassObligationObserved /\ t.universalFeastListObserved

def ConferenceFeastTransferByCanon1246p2 (t : SacredTimeDiscipline) : Prop :=
  t.conferenceTransfersOrAbolishesFeast -> t.apostolicApprovalForConferenceFeastChange

def SundayRestByCanon1247 (t : SacredTimeDiscipline) : Prop :=
  t.sundayMassObligationObserved /\ t.feastMassObligationObserved /\ Not t.workOrBusinessInterferesWithWorshipOrRest

def MassObligationFulfillmentByCanon1248p1 (t : SacredTimeDiscipline) : Prop :=
  t.catholicRiteMassAttendedOnFeastOrPriorEvening

def NoMassAlternativeByCanon1248p2 (t : SacredTimeDiscipline) : Prop :=
  t.sacredMinisterUnavailableOrGraveCause -> (t.wordLiturgyOrPersonalFamilyPrayerObserved /\ t.bishopNormsForWordLiturgyObserved)

def PenitentialDutyByCanon1249 (t : SacredTimeDiscipline) : Prop :=
  t.allFaithfulDoPenanceByDivineLaw /\ t.commonPenitentialDaysUniteFaithful /\ t.prayerPietyCharitySelfDenialAndDutiesObserved

def PenitentialCalendarByCanon1250 (t : SacredTimeDiscipline) : Prop :=
  t.fridaysOfYearAndLentArePenitentialTimes

def AbstinenceAndFastByCanon1251 (t : SacredTimeDiscipline) : Prop :=
  (t.fridayAbstinenceOrConferenceSubstituteObserved \/ t.solemnityCoincidesWithFriday) /\
    t.ashWednesdayAndGoodFridayFastingAndAbstinenceObserved

def AbstinenceAgeByCanon1252 (t : SacredTimeDiscipline) : Prop :=
  t.personAge >= 14 -> t.personSubjectToAbstinenceLaw

def FastingAgeByCanon1252 (t : SacredTimeDiscipline) : Prop :=
  (t.personAge >= 18 /\ t.personAge < 60) -> t.personSubjectToFastingLaw

def YoungPenanceFormationByCanon1252 (t : SacredTimeDiscipline) : Prop :=
  t.pastorsAndParentsFormYoungInPenance

def ConferencePenanceNormsByCanon1253 (t : SacredTimeDiscipline) : Prop :=
  t.conferenceDeterminesFastingAndAbstinencePractice /\
    (t.conferenceSubstitutesOtherPenanceForFastOrAbstinence -> t.substituteIsCharityOrPiety)

theorem canon1167p1_constitution_and_interpretation_of_sacramentals_is_reserved
    (w : WorshipDiscipline) (h : SacramentalAuthorityByCanon1167p1 w) :
    w.holySeeConstitutesOrAuthenticallyInterpretsSacramental := h

theorem canon1166_sacramental_is_sacred_sign_for_spiritual_effect
    (w : WorshipDiscipline) (h : SacramentalNatureByCanon1166 w) :
    w.sacramentalIsEcclesialSacredSign /\ w.sacramentalSignifiesSpiritualEffect /\
      w.sacramentalEffectSoughtThroughChurchPrayer := h

theorem canon1167p2_approved_rites_and_formulas_are_observed
    (w : WorshipDiscipline) (h : SacramentalRiteByCanon1167p2 w) :
    w.approvedChurchRitesAndFormulasObserved := h

theorem canon1168_sacramentals_use_authorized_cleric_or_qualified_permitted_layperson
    (w : WorshipDiscipline) (h : SacramentalMinisterByCanon1168 w) :
    w.sacramentalMinisterIsAuthorizedCleric \/
      (w.laySacramentalMinisterPermittedByLiturgicalBook /\ w.localOrdinaryJudgesLayMinisterSuitable /\
        w.layMinisterHasRequiredQualities) := h

theorem canon1169p1_dedication_and_consecration_require_episcopal_character_or_delegation
    (w : WorshipDiscipline) (h : ConsecrationMinisterByCanon1169p1 w) :
    w.consecrationOrDedicationMinisterHasEpiscopalCharacter \/ w.presbyterHasLawfulConsecrationDelegation := h

theorem canon1169p2_presbyter_blesses_nonreserved_blessings
    (w : WorshipDiscipline) (h : PresbyterBlessingByCanon1169p2 w) :
    w.ministerIsPresbyter /\ w.blessingNotReservedToPopeOrBishop := h

theorem canon1169p3_deacon_blesses_only_when_expressly_permitted
    (w : WorshipDiscipline) (h : DeaconBlessingByCanon1169p3 w) :
    w.deaconBlessingExpresslyPermitted := h

theorem canon1170_blessings_extend_to_catechumens_and_permitted_non_catholics
    (w : WorshipDiscipline) (h : BlessingRecipientsByCanon1170 w) :
    w.blessingRecipientCatholic \/ w.blessingRecipientCatechumen \/
      (w.blessingRecipientNonCatholic /\ w.noChurchProhibitionToNonCatholicBlessing) := h

theorem canon1171_sacred_objects_remain_reverently_used_for_proper_purpose
    (w : WorshipDiscipline) (h : SacredObjectUseByCanon1171 w) :
    w.sacredObjectTreatedReverently /\ w.sacredObjectNotPutToProfaneOrImproperUse := h

theorem canon1172p1_exorcism_requires_express_local_ordinary_license
    (w : WorshipDiscipline) (h : ExorcismLicenseByCanon1172p1 w)
    (exorcism : w.exorcismPerformed) : w.localOrdinaryExpresslyLicensesExorcist := h exorcism

theorem canon1172p2_exorcist_must_be_priest_with_required_qualities
    (w : WorshipDiscipline) (h : ExorcistQualificationByCanon1172p2 w) :
    w.exorcistIsPresbyter /\ w.exorcistHasPietyKnowledgePrudenceIntegrity := h

theorem canon1173_church_prays_and_praises_through_liturgy_of_hours
    (w : WorshipDiscipline) (h : LiturgyOfHoursByCanon1173 w) :
    w.churchCelebratesLiturgyOfHours := h

theorem canon1174p1_hours_bind_clerics_and_constitution_bound_members
    (w : WorshipDiscipline) (h : HoursObligationByCanon1174p1 w) :
    w.clericBoundToHoursUnderCanon276 /\ w.consecratedMemberBoundByConstitutions := h

theorem canon1174p2_other_faithful_are_invited_as_circumstances_permit
    (w : WorshipDiscipline) (h : HoursParticipationByCanon1174p2 w) :
    w.otherFaithfulInvitedToHoursAsCircumstancesPermit := h

theorem canon1175_hours_are_prayed_at_their_true_time_when_possible
    (w : WorshipDiscipline) (h : HoursTimingByCanon1175 w) :
    w.trueTimeOfEachHourObservedWhenPossible := h

theorem canon1176_faithful_dead_receive_funeral_rites_with_burial_custom_preserved
    (w : WorshipDiscipline) (h : FuneralEligibilityAndRiteByCanon1176 w) :
    w.faithfulDeadGivenFuneralAccordingToLaw /\ w.funeralUsesApprovedLiturgicalNorms /\
      w.burialCustomEncouraged /\ Not w.cremationChosenForAntiChristianReason := h

theorem canon1177p1_funeral_location_respects_parish_default_and_proper_selection
    (w : WorshipDiscipline) (h : FuneralPlaceByCanon1177p1 w) :
    (w.generalFaithfulFuneralInOwnParish \/
      (w.otherFuneralChurchChosen /\ w.governingPersonConsentsToOtherChurch /\ w.properPastorNotifiedOfOtherChurch)) /\
      (w.deathOutsideOwnParish /\ w.bodyNotTransferredToOwnParish /\ w.noOtherChurchLegitimatelyChosen ->
        (w.funeralInDeathParish \/ w.particularLawDesignatesOtherFuneralParish)) := h

theorem canon1178_bishop_funeral_is_in_cathedral_unless_otherwise_chosen
    (w : WorshipDiscipline) (h : BishopFuneralByCanon1178 w) :
    w.diocesanBishopFuneralInCathedral \/ w.diocesanBishopChoseDifferentChurch := h

theorem canon1179_religious_funeral_uses_house_church_and_proper_minister
    (w : WorshipDiscipline) (h : ReligiousFuneralByCanon1179 w) :
    w.religiousFuneralInHouseChurchOrOratory /\
    (w.religiousInstitutionIsClerical -> w.religiousSuperiorCelebratesFuneral) /\
    (Not w.religiousInstitutionIsClerical -> w.chaplainCelebratesFuneral) := h

theorem canon1180_burial_uses_parish_cemetery_or_lawful_choice
    (w : WorshipDiscipline) (h : ParishCemeteryDefaultByCanon1180p1 w)
    (hasCemetery : w.parishHasCemetery) :
    w.burialInParishCemetery \/ w.otherCemeteryLegitimatelyChosen := h hasCemetery

theorem canon1180p2_any_person_may_choose_cemetery_unless_prohibited
    (w : WorshipDiscipline) (h : CemeteryChoiceByCanon1180p2 w) :
    w.cemeteryChoiceNotProhibitedByLaw := h

theorem canon1181_funeral_offerings_follow_norms_without_class_preference_or_poverty_exclusion
    (w : WorshipDiscipline) (h : FuneralOfferingByCanon1181 w) :
    w.funeralOfferingsFollowParticularNorms /\ w.noClassDistinctionAtFuneral /\ w.poorNotDeprivedOfDueFuneral := h

theorem canon1182_burial_is_recorded_under_particular_law
    (w : WorshipDiscipline) (h : BurialRegisterByCanon1182 w) : w.burialRecordedUnderParticularLaw := h

theorem canon1183p1_catechumens_and_conditional_other_cases_can_receive_funeral
    (w : WorshipDiscipline) (h : FuneralForCatechumenByCanon1183p1 w) :
    w.deceasedIsCatechumen \/
      (w.deceasedChildParentsIntendedBaptism /\ w.ordinaryPermitsFuneralForUnbaptizedChild) \/
      (w.deceasedBaptizedNonCatholic /\ w.ordinaryPrudentlyPermitsNonCatholicFuneral /\
        Not w.contraryFuneralWishKnown /\ w.ownMinisterUnavailable) := h

theorem canon1184p2_funeral_exclusion_doubt_is_referred_to_local_ordinary
    (w : WorshipDiscipline) (h : FuneralExclusionDoubtByCanon1184p2 w)
    (doubt : w.doubtAboutFuneralExclusion) : w.localOrdinaryConsultedForDoubt := h doubt

theorem canon1184p1_funeral_exclusion_requires_listed_condition_and_no_repentance_sign
    (w : WorshipDiscipline) (h : FuneralExclusionByCanon1184p1 w)
    (condition : (w.notoriousApostasyHeresyOrSchism \/ w.antiChristianCremationChoice \/
      w.manifestSinnerWouldCausePublicScandalAtFuneral) /\ Not w.penanceSignBeforeDeath) :
    w.ecclesiasticalFuneralDenied := h condition

theorem canon1184p1i1_public_apostasy_heresy_or_schism_with_no_penitence_sign
    (w : WorshipDiscipline) (h : ApostasyFuneralExclusionByCanon1184p1i1 w)
    (condition : w.notoriousApostasyHeresyOrSchism /\ Not w.penanceSignBeforeDeath) :
    w.ecclesiasticalFuneralDenied := h condition

theorem canon1184p1i2_anti_christian_cremation_with_no_penitence_sign
    (w : WorshipDiscipline) (h : CremationFuneralExclusionByCanon1184p1i2 w)
    (condition : w.antiChristianCremationChoice /\ Not w.penanceSignBeforeDeath) :
    w.ecclesiasticalFuneralDenied := h condition

theorem canon1184p1i3_manifest_sinner_public_scandal_with_no_penitence_sign
    (w : WorshipDiscipline) (h : ScandalFuneralExclusionByCanon1184p1i3 w)
    (condition : w.manifestSinnerWouldCausePublicScandalAtFuneral /\ Not w.penanceSignBeforeDeath) :
    w.ecclesiasticalFuneralDenied := h condition

theorem canon1185_funeral_mass_is_denied_when_funeral_rites_are_denied
    (w : WorshipDiscipline) (h : FuneralMassByCanon1185 w) : w.funeralMassDeniedWhenFuneralDenied := h

theorem canon1187_public_cult_requires_ecclesial_enrollment_as_saint_or_blessed
    (d : DevotionalDiscipline) (h : PublicSaintCultByCanon1187 d) :
    d.publicCultServantCanonizedOrBeatified := h

theorem canon1188_sacred_images_are_moderate_orderly_and_avoid_misguided_devotion
    (d : DevotionalDiscipline) (h : SacredImageDisplayByCanon1188 d) :
    d.sacredImagesModerateInNumberAndOrder /\ d.imagesAvoidUnhealthyWonderOrMisguidedDevotion := h

theorem canon1189_precious_image_restoration_requires_written_ordinary_license
    (d : DevotionalDiscipline) (h : PreciousImageRestorationByCanon1189 d) :
    d.preciousImageRequiresWrittenOrdinaryRestorationLicense := h

theorem canon1190p1_sale_of_sacred_relic_is_forbidden
    (d : DevotionalDiscipline) (h : RelicSaleByCanon1190p1 d)
    (sale : d.relicSaleAttempted) : d.relicSaleForbidden := h sale

theorem canon1190p2_relic_transfer_requires_apostolic_license
    (d : DevotionalDiscipline) (h : RelicAlienationByCanon1190p2 d)
    (transfer : d.majorOrHighlyVeneratedRelicAlienatedOrTransferred) :
    d.apostolicLicenseForRelicAlienationOrTransfer := h transfer

theorem canon1190p3_highly_venerated_images_follow_relic_transfer_rule
    (d : DevotionalDiscipline) (h : VeneratedImageAlienationByCanon1190p3 d)
    (transfer : d.highlyVeneratedImageAlienatedOrTransferred) :
    d.apostolicLicenseForRelicAlienationOrTransfer := h transfer

theorem canon1191p1_deliberate_free_vow_is_fulfilled
    (d : DevotionalDiscipline) (h : VowDutyByCanon1191p1 d)
    (vow : d.vowDeliberateFreePromiseToGodOfPossibleBetterGood) : d.vowFulfilled := h vow

theorem canon1191p2_vower_needs_reason_and_no_prohibition
    (d : DevotionalDiscipline) (h : VowCapacityByCanon1191p2 d) :
    d.vowerHasUseOfReason /\ d.vowerNotProhibitedByLaw := h

theorem canon1191p3_grave_unjust_fear_or_fraud_makes_vow_null
    (d : DevotionalDiscipline) (h : VowInvalidityByCanon1191p3 d)
    (invalidatingCause : d.vowEmittedUnderGraveUnjustFearOrFraud) : d.vowNullByLaw := h invalidatingCause

theorem canon1192p1_public_vow_is_accepted_in_name_of_church
    (d : DevotionalDiscipline) (h : VowPublicnessByCanon1192p1 d) :
    d.vowPublic ↔ d.vowAcceptedInChurchNameByLegitimateSuperior := h

theorem canon1192p2_solemn_vow_is_recognized_as_such_by_church
    (d : DevotionalDiscipline) (h : VowSolemnityByCanon1192p2 d) :
    d.vowIsSolemn ↔ d.solemnVowRecognizedByChurch := h

theorem canon1192p3_vow_types_include_personal_real_and_mixed
    (d : DevotionalDiscipline) (h : VowKindsByCanon1192p3 d) : d.vowIsPersonalOrRealOrMixed := h

theorem canon1193_vow_obligation_binds_its_maker
    (d : DevotionalDiscipline) (h : VowObligationByCanon1193 d) : d.vowObligationBindsVowerOnly := h

theorem canon1194_vow_ends_by_time_change_failed_condition_dispensation_or_commutation
    (d : DevotionalDiscipline) (h : VowCessationByCanon1194 d) :
    d.vowTermExpired \/ d.vowMaterialSubstantiallyChanged \/ d.vowConditionOrFinalCauseFailed \/
      d.vowDispensed \/ d.vowCommuted := h

theorem canon1195_vow_holder_may_suspend_when_performance_prejudices_holder
    (d : DevotionalDiscipline) (h : VowSuspensionByCanon1195 d)
    (condition : d.vowerControlsVowSubjectMatter /\ d.vowFulfillmentWouldCausePrejudiceToVower) :
    d.vowSuspendedByCompetentHolder := h condition

theorem canon1196_private_vow_dispensation_requires_cause_and_respects_acquired_rights
    (d : DevotionalDiscipline) (h : PrivateVowDispensationByCanon1196 d) :
    d.privateVowDispensedForJustCause /\ Not d.dispensationHarmsAcquiredRightOfAnother := h

theorem canon1196_dispensing_authority_has_ordinary_superior_and_delegated_routes
    (d : DevotionalDiscipline) (h : VowDispensingAuthorityByCanon1196 d) :
    d.ordinaryOrPastorDispensesSubjectOrTravelerVow \/ d.religiousSuperiorDispensesHouseholdSubjectVow \/
      d.delegatedVowDispensationAuthority := h

theorem canon1196maini1_ordinary_or_pastor_dispenses_subject_or_traveler_private_vows
    (d : DevotionalDiscipline) (h : OrdinaryVowDispensationByCanon1196maini1 d) :
    d.ordinaryOrPastorDispensesSubjectOrTravelerVow := h

theorem canon1196maini2_religious_superior_dispenses_covered_household_vows
    (d : DevotionalDiscipline) (h : ReligiousSuperiorVowDispensationByCanon1196maini2 d) :
    d.religiousSuperiorDispensesHouseholdSubjectVow := h

theorem canon1196maini3_delegated_authority_may_dispense_private_vows
    (d : DevotionalDiscipline) (h : DelegatedVowDispensationByCanon1196maini3 d) :
    d.delegatedVowDispensationAuthority := h

theorem canon1197_vower_may_commutate_to_equal_or_greater_good
    (d : DevotionalDiscipline) (h : VowCommutationByCanon1197 d) :
    d.vowerCommutatesToEqualOrGreaterGood \/ d.lowerGoodCommutationByDispensingAuthority := h

theorem canon1198_preprofession_vows_are_suspended_while_in_institute
    (d : DevotionalDiscipline) (h : VowSuspensionInInstituteByCanon1198 d)
    (condition : d.vowBeforeReligiousProfession /\ d.vowerRemainsInReligiousInstitute) :
    d.preprofessionVowSuspended := h condition

theorem canon1199_oath_is_truthful_just_and_not_by_proxy
    (d : DevotionalDiscipline) (h : OathTruthByCanon1199 d) :
    d.oathInvokesGodAsWitnessToTruth /\ d.oathGivenInTruthJudgmentAndJustice := h

theorem canon1199p2_required_or_admitted_oath_is_not_validly_made_by_proxy
    (d : DevotionalDiscipline) (h : OathPersonalActByCanon1199p2 d) :
    Not d.canonicallyRequiredOathByProxy := h

theorem canon1200p1_freely_taken_promissory_oath_binds_to_fulfill
    (d : DevotionalDiscipline) (h : PromissoryOathByCanon1200p1 d)
    (freely : d.promissoryOathFreelyTaken) : d.promissoryOathFulfilled := h freely

theorem canon1200p2_extorted_oath_is_null
    (d : DevotionalDiscipline) (h : ExtortedOathByCanon1200p2 d)
    (extorted : d.oathExtortedByFraudForceOrGraveFear) : d.oathNullByLaw := h extorted

theorem canon1201p1_promissory_oath_tracks_underlying_act
    (d : DevotionalDiscipline) (h : OathTracksActByCanon1201p1 d) :
    d.oathFollowsNatureAndConditionsOfUnderlyingAct := h

theorem canon1201p2_oath_does_not_strengthen_harmful_act
    (d : DevotionalDiscipline) (h : HarmfulActOathByCanon1201p2 d)
    (harmful : d.underlyingActHarmsOthersOrPublicGoodOrEternalSalvation) :
    d.oathConfersNoAdditionalStabilityOnHarmfulAct := h harmful

theorem canon1202_promissory_oath_ends_on_remission_change_failed_cause_or_dispensation
    (d : DevotionalDiscipline) (h : PromissoryOathCessationByCanon1202 d) :
    d.oathObligationRemittedByBeneficiary \/ d.swornMatterSubstantiallyChanged \/
      d.changedCircumstancesMakeOathEvilOrIndifferent \/ d.oathBlocksGreaterGood \/
      d.oathFinalCauseOrConditionFailed \/ d.oathDispensedOrCommuted := h

theorem canon1202maini1_beneficiary_can_remit_promissory_oath
    (d : DevotionalDiscipline) (h : OathRemissionByCanon1202maini1 d) :
    d.oathObligationRemittedByBeneficiary := h

theorem canon1202maini2_material_or_circumstance_change_can_end_oath
    (d : DevotionalDiscipline) (h : OathChangeByCanon1202maini2 d) :
    d.swornMatterSubstantiallyChanged \/ d.changedCircumstancesMakeOathEvilOrIndifferent \/ d.oathBlocksGreaterGood := h

theorem canon1202maini3_failed_final_cause_or_condition_ends_oath
    (d : DevotionalDiscipline) (h : OathCauseFailureByCanon1202maini3 d) :
    d.oathFinalCauseOrConditionFailed := h

theorem canon1202maini4_dispensation_or_commutation_ends_oath
    (d : DevotionalDiscipline) (h : OathDispensationByCanon1202maini4 d) :
    d.oathDispensedOrCommuted := h

theorem canon1203_vow_authority_applies_to_oath_without_harming_third_party
    (d : DevotionalDiscipline) (h : VowAuthorityAppliesToOathByCanon1203 d) :
    d.holderCanSuspendOrDispenseVow /\ Not d.oathDispensationHarmsThirdPartyRight := h

theorem canon1204_oath_interpretation_follows_law_and_intention
    (d : DevotionalDiscipline) (h : OathInterpretationByCanon1204 d) :
    d.oathStrictlyInterpretedByLawAndIntent := h

theorem canon1205_sacred_place_is_designated_by_prescribed_dedication_or_blessing
    (s : SacredPlaceDiscipline) (h : SacredPlaceByCanon1205 s) :
    s.placeDedicatedOrBlessedByPrescribedRite := h

theorem canon1206_dedication_belongs_to_bishop_or_lawful_delegate
    (s : SacredPlaceDiscipline) (h : DedicationAuthorityByCanon1206 s) :
    s.dedicationMinisterIsDiocesanBishopOrEquivalent /\
      (s.dedicationDelegatedToBishop \/ s.exceptionalDedicationDelegatedToPresbyter) := h

theorem canon1207_blessing_authority_and_delegation_are_separate
    (s : SacredPlaceDiscipline) (h : BlessingAuthorityByCanon1207 s) :
    s.ordinaryBlessesSacredPlace /\ s.churchBlessingReservedToDiocesanBishop /\ s.priestDelegatedToBlessChurch := h

theorem canon1208_dedication_document_has_curial_and_church_archive_copies
    (s : SacredPlaceDiscipline) (h : DedicationRecordByCanon1208 s) :
    s.dedicationOrBlessingDocumentPrepared /\ s.curiaCopyAndChurchArchiveCopyKept := h

theorem canon1209_one_qualified_witness_can_prove_dedication_without_harm
    (s : SacredPlaceDiscipline) (h : DedicationProofByCanon1209 s) :
    s.oneTrustworthyWitnessProvesDedicationOrBlessing /\ s.noOtherPersonIsHarmedByProof := h

theorem canon1210_sacred_place_uses_are_religious_and_other_use_is_limited
    (s : SacredPlaceDiscipline) (h : SacredPlaceUseByCanon1210 s) :
    s.sacredPlaceAdmitsOnlyWorshipPietyOrReligionUse /\
      (s.ordinaryPermitsOtherUseBySingleAct -> s.otherUseDoesNotContradictSacredness) := h

theorem canon1211_grave_scandalous_profanation_stops_worship_until_reparation
    (s : SacredPlaceDiscipline) (h : SacredPlaceViolationByCanon1211 s)
    (act : s.graveProfanationWithScandalOccurred /\ s.ordinaryJudgesActionGravelyContraryToSacredness) :
    s.worshipProhibitedUntilReparation := h act

theorem canon1212_destruction_or_permanent_profane_use_ends_sacred_status
    (s : SacredPlaceDiscipline) (h : SacredPlaceStatusLossByCanon1212 s)
    (condition : s.placeDestroyedInLargePart \/ s.placePermanentlyReducedToProfaneUse \/
      s.competentOrdinaryDecreedProfaneUse) : s.sacredPlaceLosesDedicationOrBlessing := h condition

theorem canon1213_church_authority_exercises_power_freely_in_sacred_places
    (s : SacredPlaceDiscipline) (h : SacredAuthorityExerciseByCanon1213 s) :
    s.ecclesiasticalAuthorityExercisesPowerInSacredPlace := h

theorem canon1214_church_is_building_for_divine_worship_and_public_access
    (s : SacredPlaceDiscipline) (h : ChurchDefinitionByCanon1214 s) :
    s.churchBuildingDedicatedToDivineWorship /\ s.faithfulHaveAccessForPublicWorship := h

theorem canon1215p1_new_church_requires_express_written_episcopal_consent
    (s : SacredPlaceDiscipline) (h : NewChurchConsentByCanon1215p1 s)
    (proposed : s.newChurchConstructionProposed) : s.bishopGivesExpressWrittenConsent := h proposed

theorem canon1215p2_new_church_consent_uses_consultation_and_pastoral_need
    (s : SacredPlaceDiscipline) (h : NewChurchNeedByCanon1215p2 s) :
    s.presbyteralCouncilAndNearbyRectorsConsulted /\ s.newChurchServesSoulsAndHasNecessaryMeans := h

theorem canon1215p3_religious_house_consent_does_not_replace_site_license
    (s : SacredPlaceDiscipline) (h : ReligiousChurchSiteByCanon1215p3 s) :
    s.religiousInstituteHasBishopConsentForHouse /\ s.religiousChurchHasSeparateSiteLicense := h

theorem canon1216_construction_and_repair_observe_expert_and_sacred_art_norms
    (s : SacredPlaceDiscipline) (h : SacredArtConstructionByCanon1216 s) :
    s.expertAdviceAndSacredArtNormsObserved := h

theorem canon1217p1_new_church_is_dedicated_or_at_least_blessed_promptly
    (s : SacredPlaceDiscipline) (h : NewChurchRiteByCanon1217p1 s) :
    s.newChurchDedicatedOrBlessedPromptly := h

theorem canon1217p2_cathedrals_and_parish_churches_receive_solemn_dedication
    (s : SacredPlaceDiscipline) (h : SolemnChurchRiteByCanon1217p2 s)
    (specialChurch : s.churchIsCathedralOrParish) : s.churchDedicatedBySolemnRite := h specialChurch

theorem canon1218_dedicated_church_keeps_its_title
    (s : SacredPlaceDiscipline) (h : ChurchTitleByCanon1218 s) :
    s.churchHasTitle /\ Not s.titleChangedAfterDedication := h

theorem canon1219_worship_in_dedicated_church_respects_parish_rights
    (s : SacredPlaceDiscipline) (h : ChurchWorshipByCanon1219 s) :
    s.allDivineWorshipPermittedInChurch /\ s.parishRightsPreserved := h

theorem canon1220p1_church_is_clean_and_free_of_unworthy_use
    (s : SacredPlaceDiscipline) (h : ChurchCleanlinessByCanon1220p1 s) :
    s.churchCleanAndDecorous /\ s.unworthyUseExcludedFromChurch := h

theorem canon1220p2_sacred_goods_receive_conservation_and_security
    (s : SacredPlaceDiscipline) (h : ChurchSecurityByCanon1220p2 s) :
    s.sacredGoodsProtectedByMaintenanceAndSecurity /\ s.churchMaintainedByOrdinaryConservationAndSecurity := h

theorem canon1221_access_during_sacred_celebration_is_free
    (s : SacredPlaceDiscipline) (h : FreeChurchAccessByCanon1221 s) :
    s.churchEntryFreeDuringSacredCelebrations := h

theorem canon1222p1_unusable_unrepairable_church_can_be_reduced_to_non_sordid_use
    (s : SacredPlaceDiscipline) (h : UnusableChurchReductionByCanon1222p1 s)
    (condition : s.churchTotallyUnusableForWorship /\ s.noPossibilityToRepairChurch) :
    s.diocesanBishopReducesChurchToNonSordidProfaneUse := h condition

theorem canon1222p2_other_grave_cause_requires_council_and_rights_holder_consent
    (s : SacredPlaceDiscipline) (h : GraveCauseChurchReductionByCanon1222p2 s)
    (condition : s.graveCauseToCeaseWorshipInChurch /\ s.presbyteralCouncilHeardBeforeReduction /\
      s.rightsHoldersConsentToChurchReduction) : s.diocesanBishopReducesChurchToNonSordidProfaneUse := h condition

theorem canon1223_oratory_is_licensed_for_community_with_controlled_other_access
    (s : SacredPlaceDiscipline) (h : OratoryByCanon1223 s) :
    s.oratoryAssignedForCommunityOrFaithfulGroup /\ s.ordinaryLicensesOratory /\
      s.otherFaithfulAdmittedWithSuperiorConsent := h

theorem canon1224p1_oratory_license_follows_inspection_and_decent_furnishing
    (s : SacredPlaceDiscipline) (h : OratoryLicenseByCanon1224p1 s) :
    s.ordinaryOrDelegateInspectedOratoryBeforeLicense /\ s.oratoryDecentlyFurnished := h

theorem canon1224p2_profane_oratory_use_requires_ordinary_authority
    (s : SacredPlaceDiscipline) (h : OratoryProfaneUseByCanon1224p2 s)
    (converted : s.oratoryConvertedToProfaneUse) :
    s.ordinaryAuthorizesProfaneOratoryUse := h converted

theorem canon1225_oratory_celebrations_are_allowed_unless_law_or_norm_excludes
    (s : SacredPlaceDiscipline) (h : OratoryCelebrationsByCanon1225 s) :
    s.sacredCelebrationsAllowedInOratory /\ Not s.lawOrOrdinaryOrLiturgicalNormExcludesCelebration := h

theorem canon1226_private_chapel_is_assigned_and_licensed
    (s : SacredPlaceDiscipline) (h : PrivateChapelByCanon1226 s) :
    s.privateChapelAssignedForPersonOrPersons /\ s.privateChapelHasLocalOrdinaryLicense := h

theorem canon1227_bishops_private_chapel_has_oratory_rights
    (s : SacredPlaceDiscipline) (h : BishopChapelByCanon1227 s) : s.bishopPrivateChapelHasOratoryRights := h

theorem canon1228_private_chapel_celebration_requires_permission_except_bishop_chapel
    (s : SacredPlaceDiscipline) (h : PrivateChapelCelebrationByCanon1228 s)
    (celebrates : s.massOrLiturgyInPrivateChapel) :
    s.bishopPrivateChapelHasOratoryRights \/ s.localOrdinaryLicensesPrivateChapelCelebration := h celebrates

theorem canon1229_private_chapel_is_blessed_and_excluded_from_domestic_use
    (s : SacredPlaceDiscipline) (h : PrivateChapelUseByCanon1229 s) :
    s.privateChapelOrOratoryBlessedByApprovedRite /\ s.chapelReservedOnlyForDivineWorship /\
      s.chapelFreeOfDomesticUses := h

theorem canon1230_sanctuary_is_pilgrimage_place_approved_by_ordinary
    (s : SacredPlaceDiscipline) (h : SanctuaryByCanon1230 s) :
    s.sanctuaryIsApprovedChurchOrSacredPlaceOfPilgrimage /\ s.localOrdinaryApprovesSanctuary := h

theorem canon1231_national_and_international_sanctuaries_have_higher_approval
    (s : SacredPlaceDiscipline) (h : SanctuaryLevelByCanon1231 s) :
    s.conferenceApprovesNationalSanctuary \/ s.holySeeApprovesInternationalSanctuary := h

theorem canon1232p1_sanctuary_statutes_approved_at_corresponding_level
    (s : SacredPlaceDiscipline) (h : SanctuaryStatutesAuthorityByCanon1232p1 s) :
    s.diocesanOrdinaryApprovesDiocesanSanctuaryStatutes /\
      s.conferenceApprovesNationalSanctuaryStatutes /\ s.holySeeApprovesInternationalSanctuaryStatutes := h

theorem canon1232p2_sanctuary_statutes_set_purpose_governance_and_goods
    (s : SacredPlaceDiscipline) (h : SanctuaryStatutesContentByCanon1232p2 s) :
    s.sanctuaryStatutesSetPurposeRectorAuthorityAndGoods := h

theorem canon1233_sanctuary_privileges_suit_pilgrims_and_faithful
    (s : SacredPlaceDiscipline) (h : SanctuaryPrivilegesByCanon1233 s) :
    s.sanctuaryPrivilegesSuitCircumstancesPilgrimsAndFaithful := h

theorem canon1234p1_sanctuary_provides_word_sacraments_and_approved_piety
    (s : SacredPlaceDiscipline) (h : SanctuaryMinistryByCanon1234p1 s) :
    s.sanctuaryProvidesWordSacramentsAndApprovedPopularPiety := h

theorem canon1234p2_votive_art_is_displayed_and_safely_kept
    (s : SacredPlaceDiscipline) (h : SanctuaryVotivesByCanon1234p2 s) :
    s.votiveArtAndPietyDisplaysSafely := h

theorem canon1235p1_fixed_and_mobile_altars_are_distinguished_by_mobility
    (s : SacredPlaceDiscipline) (h : AltarTypeByCanon1235p1 s) :
    (s.altarIsFixed -> s.fixedAltarAttachedToFloorAndImmovable) /\
      (s.altarIsMobile -> s.mobileAltarSolidAndLiturgicallySuitable) := h

theorem canon1235p2_fixed_altar_is_recommended_in_churches
    (s : SacredPlaceDiscipline) (h : AltarLocationsByCanon1235p2 s) :
    s.fixedAltarInEveryChurchRecommended /\ s.otherWorshipPlaceHasFixedOrMobileAltar := h

theorem canon1236p1_fixed_altar_material_is_stone_or_dignified_solid_with_proper_base
    (s : SacredPlaceDiscipline) (h : FixedAltarMaterialsByCanon1236p1 s) :
    s.fixedAltarTableStoneOrOtherDignifiedSolidMaterial /\ s.fixedAltarTopIsSingleNaturalStoneWhenUsed /\
      s.altarBaseSolidAndDignified := h

theorem canon1236p2_mobile_altar_uses_solid_suitable_material
    (s : SacredPlaceDiscipline) (h : MobileAltarMaterialByCanon1236p2 s) :
    s.mobileAltarSolidAndLiturgicallySuitable := h

theorem canon1237p1_fixed_altar_is_dedicated_and_mobile_dedicated_or_blessed
    (s : SacredPlaceDiscipline) (h : AltarRiteByCanon1237p1 s) :
    s.fixedAltarDedicatedByApprovedRite /\ s.mobileAltarDedicatedOrBlessedByApprovedRite := h

theorem canon1237p2_traditional_relics_under_fixed_altar_are_preserved
    (s : SacredPlaceDiscipline) (h : RelicsUnderFixedAltarByCanon1237p2 s) :
    s.relicsOfMartyrsOrSaintsPreservedUnderFixedAltar := h

theorem canon1238p1_altar_loses_dedication_when_canon1212_applies
    (s : SacredPlaceDiscipline) (h : AltarDedicationLossByCanon1238p1 s) :
    s.altarLosesDedicationUnderCanon1212 := h

theorem canon1238p2_church_profane_reduction_does_not_strip_altar_dedication
    (s : SacredPlaceDiscipline) (h : ProfanedChurchAltarStatusByCanon1238p2 s)
    (reduced : s.churchReducedToProfaneUse) : s.altarKeepsDedicationWhenChurchProfaned := h reduced

theorem canon1239p1_altar_is_reserved_to_divine_worship
    (s : SacredPlaceDiscipline) (h : AltarUseByCanon1239p1 s) :
    s.altarReservedOnlyToDivineWorship /\ Not s.profaneAltarUseOccurs := h

theorem canon1239p2_burial_under_altar_precludes_mass_there
    (s : SacredPlaceDiscipline) (h : AltarBurialByCanon1239p2 s)
    (burial : s.corpseBuriedUnderAltar) : Not s.massCelebratedOnAltar := h burial

theorem canon1240p1_church_cemetery_or_blessed_civil_space_is_provided
    (s : SacredPlaceDiscipline) (h : CemeteryProvisionByCanon1240p1 s) :
    s.properChurchCemeteryAvailable \/ s.churchCemeteryOrBlessedCivilSpaceAvailable := h

theorem canon1240p2_individual_graves_are_blessed_when_no_cemetery_obtained
    (s : SacredPlaceDiscipline) (h : GraveBlessingByCanon1240p2 s) :
    s.eachGraveIndividuallyBlessedWhenNoCemetery := h

theorem canon1241_cemeteries_are_owned_by_qualified_entities_and_blessed
    (s : SacredPlaceDiscipline) (h : CemeteryOwnershipByCanon1241 s) :
    s.parishOrReligiousInstituteOwnsCemetery \/
      (s.juridicPersonOrFamilyHasSpecialCemetery /\ s.ordinaryJudgesSpecialCemeteryShouldBeBlessed) := h

theorem canon1242_burial_inside_church_is_reserved_to_named_higher_prelates
    (s : SacredPlaceDiscipline) (h : ChurchBurialByCanon1242 s)
    (burial : s.corpseBuriedInsideChurch) :
    s.deceasedIsRomanPontiffOrCardinalOrDiocesanBishop /\ s.diocesanBishopBuriedInOwnChurch := h burial

theorem canon1243_cemetery_discipline_is_set_by_particular_law
    (s : SacredPlaceDiscipline) (h : CemeteryDisciplineByCanon1243 s) :
    s.cemeteryDisciplineSetByParticularLaw := h

theorem canon1244p1_universal_holy_and_penitential_days_are_reserved_to_supreme_authority
    (t : SacredTimeDiscipline) (h : UniversalDaysAuthorityByCanon1244p1 t) :
    t.supremeAuthoritySetsOrTransfersUniversalFeastOrPenanceDay := h

theorem canon1244p2_bishop_designates_local_days_by_act
    (t : SacredTimeDiscipline) (h : LocalDaysByCanon1244p2 t) :
    t.diocesanBishopDesignatesLocalDayByAct := h

theorem canon1245_pastor_or_qualified_superior_may_dispense_or_commute_for_cause
    (t : SacredTimeDiscipline) (h : LocalDayDispensationByCanon1245 t) :
    t.pastorDispensesOrCommutatesForJustCause /\ t.diocesanPrescriptsObservedForDispensation /\
      t.clericalReligiousSuperiorDispensesHouseholdMembers := h

theorem canon1246p1_sunday_and_universal_feasts_are_observed
    (t : SacredTimeDiscipline) (h : UniversalFeastObligationByCanon1246p1 t) :
    t.sundayMassObligationObserved /\ t.universalFeastListObserved := h

theorem canon1246p2_conference_feast_transfer_requires_apostolic_approval
    (t : SacredTimeDiscipline) (h : ConferenceFeastTransferByCanon1246p2 t)
    (transfer : t.conferenceTransfersOrAbolishesFeast) : t.apostolicApprovalForConferenceFeastChange := h transfer

theorem canon1247_faithful_attend_mass_and_avoid_work_impeding_worship_or_rest
    (t : SacredTimeDiscipline) (h : SundayRestByCanon1247 t) :
    t.sundayMassObligationObserved /\ t.feastMassObligationObserved /\ Not t.workOrBusinessInterferesWithWorshipOrRest := h

theorem canon1248p1_catholic_rite_mass_on_feast_or_prior_evening_fulfills_obligation
    (t : SacredTimeDiscipline) (h : MassObligationFulfillmentByCanon1248p1 t) :
    t.catholicRiteMassAttendedOnFeastOrPriorEvening := h

theorem canon1248p2_when_mass_is_impossible_faithful_pray_or_join_word_liturgy
    (t : SacredTimeDiscipline) (h : NoMassAlternativeByCanon1248p2 t)
    (impossible : t.sacredMinisterUnavailableOrGraveCause) :
    t.wordLiturgyOrPersonalFamilyPrayerObserved /\ t.bishopNormsForWordLiturgyObserved := h impossible

theorem canon1249_divine_penitential_duty_has_common_prayer_and_practice
    (t : SacredTimeDiscipline) (h : PenitentialDutyByCanon1249 t) :
    t.allFaithfulDoPenanceByDivineLaw /\ t.commonPenitentialDaysUniteFaithful /\
      t.prayerPietyCharitySelfDenialAndDutiesObserved := h

theorem canon1250_fridays_and_lent_are_universal_penitential_times
    (t : SacredTimeDiscipline) (h : PenitentialCalendarByCanon1250 t) :
    t.fridaysOfYearAndLentArePenitentialTimes := h

theorem canon1251_friday_abstinence_and_ash_wednesday_good_friday_fast
    (t : SacredTimeDiscipline) (h : AbstinenceAndFastByCanon1251 t) :
    (t.fridayAbstinenceOrConferenceSubstituteObserved \/ t.solemnityCoincidesWithFriday) /\
      t.ashWednesdayAndGoodFridayFastingAndAbstinenceObserved := h

theorem canon1252_abstinence_binds_from_completed_fourteenth_year
    (t : SacredTimeDiscipline) (h : AbstinenceAgeByCanon1252 t)
    (age : t.personAge >= 14) : t.personSubjectToAbstinenceLaw := h age

theorem canon1252_fasting_binds_adults_until_the_sixtieth_year_begins
    (t : SacredTimeDiscipline) (h : FastingAgeByCanon1252 t)
    (age : t.personAge >= 18 /\ t.personAge < 60) : t.personSubjectToFastingLaw := h age

theorem canon1252_young_people_are_formed_even_before_obligation_age
    (t : SacredTimeDiscipline) (h : YoungPenanceFormationByCanon1252 t) :
    t.pastorsAndParentsFormYoungInPenance := h

theorem canon1253_conference_defines_penitential_practice_and_substitutions
    (t : SacredTimeDiscipline) (h : ConferencePenanceNormsByCanon1253 t) :
    t.conferenceDeterminesFastingAndAbstinencePractice /\
      (t.conferenceSubstitutesOtherPenanceForFastOrAbstinence -> t.substituteIsCharityOrPiety) := h

end CanonLaw.Stage4.WorshipAndSacredPlaces
