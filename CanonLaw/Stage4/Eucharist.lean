import CanonLaw.Stage4.SacramentalFoundations

/-! Book IV cc.897-920: Eucharistic celebration and reception discipline.
Validity-bearing claims are intentionally kept outside the completed coverage
until qualified theological review. -/
namespace CanonLaw.Stage4.Eucharist

structure EucharisticDiscipline where
  christContainedOfferedReceived : Prop
  churchLivesAndGrowsByEucharist : Prop
  eucharisticSacrificeSummitAndSource : Prop
  eucharistSignifiesAndEffectsPeopleUnity : Prop
  eucharistBuildsBodyOfChrist : Prop
  otherSacramentsAndApostolateOrderedToEucharist : Prop
  celebrationChristActionThroughPriest : Prop
  christOffersHimselfToFather : Prop
  faithfulUnitedWithOffering : Prop
  christGivesSpiritualFood : Prop
  validlyOrdainedPriestMinister : Prop
  faithfulHonorEucharist : Prop
  faithfulParticipateActively : Prop
  faithfulReceiveFrequentlyAndDevoutly : Prop
  faithfulAdoreEucharist : Prop
  pastorsDiligentlyTeachEucharistObligation : Prop
  peopleOfGodGatheredForEucharisticSynaxis : Prop
  assemblyLedByBishop : Prop
  assemblyLedByPresbyter : Prop
  presbyterPresidesUnderBishopAuthority : Prop
  presidingMinisterActsInPersonaChristi : Prop
  allPresentFaithfulParticipate : Prop
  participationFollowsOrdersAndLiturgicalFunctions : Prop
  celebrationOrderedForFruitfulParticipation : Prop
  priestNotCanonicallyImpeded : Prop
  priestObservesApplicableCelebrationNorms : Prop
  priestMayApplyMassForLivingOrDead : Prop
  faithfulWelfareRequiresOrAdvisesOtherwiseForConcelebration : Prop
  concelebrationPermitted : Prop
  individualCelebrationFreedomPreserved : Prop
  individualCelebrationConcurrentWithConcelebrationInSameChurchOrOratory : Prop
  celebrantUnknownToChurchRector : Prop
  celebrantHasRecentCommendatoryLetter : Prop
  celebrantKnownReliableByRector : Prop
  priestPreparesByPrayer : Prop
  priestGivesThanksAfterCelebration : Prop
  priestCelebratesFrequently : Prop
  dailyCelebrationCommended : Prop
  priestCelebratesMoreThanOnceToday : Prop
  multipleCelebrationPermittedByLaw : Prop
  localOrdinaryGrantsSecondOrThirdMass : Prop
  priestShortage : Prop
  justCauseForSecondMass : Prop
  pastoralNecessityForThirdMassOnSundayOrHolyDay : Prop
  atLeastOneFaithfulParticipates : Prop
  justAndReasonableCauseWithoutFaithful : Prop
  deaconOrLayperson : Prop
  actReservedToCelebratingPriest : Prop
  catholicConcelebrationWithNonCatholicMinister : Prop
  viaticumMinisterHasPastorVicarChaplainOrSuperiorOffice : Prop
  ministerIsBishopPresbyterOrDeacon : Prop
  extraordinaryMinisterDulyDeputized : Prop
  ordinaryViaticumMinisterAvailable : Prop
  viaticumMinisterHasDutyAndRight : Prop
  necessityOrPresumedPermission : Prop
  laterNoticeToResponsiblePastorOrSuperior : Prop
  recipientBaptized : Prop
  recipientNotProhibitedByLaw : Prop
  childHasSufficientKnowledge : Prop
  childCarefullyPrepared : Prop
  childDistinguishesEucharistFromCommonFood : Prop
  childReceivesReverently : Prop
  childInDangerOfDeath : Prop
  parentsAndPastorEnsurePreparation : Prop
  confessionPrecedesFirstCommunion : Prop
  recipientSubjectToDeclaredOrImposedCensure : Prop
  recipientExcommunicatedOrInterdictedAfterPenalty : Prop
  recipientObstinatelyPersistsInManifestGraveSin : Prop
  graveSinConscience : Prop
  priorSacramentalConfession : Prop
  graveReasonForCommunionWithoutConfession : Prop
  noOpportunityForConfession : Prop
  recipientMakesActOfPerfectContrition : Prop
  recipientAlreadyCommunicatedToday : Prop
  secondReceptionWithinMassParticipated : Prop
  viaticumExceptionApplies : Prop
  justCauseForCommunionOutsideMass : Prop
  liturgicalRiteObservedOutsideMass : Prop
  communionFastObservedForHour : Prop
  waterOrMedicineOnlyDuringFast : Prop
  priestCelebratesTwiceOrThreeTimesToday : Prop
  foodBeforeLaterCelebration : Prop
  elderlyOrIllOrCaregiver : Prop
  foodTakenWithinHour : Prop
  recipientMayReceiveDespiteFast : Prop
  faithfulCommunicatesAtLeastAnnually : Prop
  paschalTimeObserved : Prop
  justCauseForAnnualCommunionOutsidePaschalTime : Prop
  recipientInDangerOfDeath : Prop
  recipientReceivesViaticum : Prop
  viaticumCommunionReceivedToday : Prop
  renewedViaticumCommunionRecommended : Prop
  dangerPersists : Prop
  viaticumOnDistinctDaysRecommended : Prop
  viaticumNotUndulyDelayed : Prop
  pastoralCaregiverEnsuresFullConsciousnessWhenPossible : Prop
  recipientMayCommunicateInAnyCatholicRite : Prop
  canon844RestrictionObserved : Prop
  breadAndWineUsed : Prop
  waterMixedWithWine : Prop
  breadIsWheat : Prop
  breadIsFresh : Prop
  breadUncorrupted : Prop
  wineIsNaturalGrape : Prop
  wineUncorrupted : Prop
  communionUnderBreadSpecies : Prop
  communionUnderBothSpeciesAllowedByLiturgicalLaw : Prop
  necessityCommunionUnderWineSpecies : Prop
  latinRiteUsesUnleavenedBread : Prop
  matterConsecratedTogetherWithinEucharisticCelebration : Prop
  approvedLiturgicalTextUsed : Prop
  languagePermittedForCelebration : Prop
  clericWearsRubricalVestments : Prop
  priestCannotStand : Prop
  priestCelebratesSeated : Prop
  celebrationBeforePeople : Prop
  ordinaryPermitsPublicSeatedCelebration : Prop
  priestHasVisualOrOtherIllness : Prop
  approvedMissalTextUsed : Prop
  assistantPresentWhenNeeded : Prop
  celebrationAtPermittedDayAndHour : Prop
  celebrationAtSacredPlace : Prop
  particularNecessityOutsideSacredPlace : Prop
  outsidePlaceIsHonest : Prop
  altarDedicatedOrBlessed : Prop
  suitableTableOutsideSacredPlace : Prop
  altarClothAndCorporalUsed : Prop
  nonCatholicChurchCelebrationCause : Prop
  localOrdinaryExpressLicense : Prop
  scandalRemoved : Prop
  reservationRequiredInCathedralOrParishChurch : Prop
  reservationAllowedInOtherApprovedSacredPlace : Prop
  ordinaryGrantsReservationPermission : Prop
  reservationRequiredAtCathedralParishOrReligiousChurch : Prop
  reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace : Prop
  responsiblePersonAlwaysPresentWhenReserved : Prop
  priestCelebratesThereTwiceMonthlyWhenPossible : Prop
  personRetainsEucharistPrivatelyOrCarriesInTravel : Prop
  pastoralNecessityForPrivateCarrying : Prop
  diocesanBishopNormsObserved : Prop
  religiousHouseUsesChurchOrPrincipalOratory : Prop
  ordinaryPermitsSecondaryOratory : Prop
  reservedChurchOpenSeveralHoursDaily : Prop
  graveReasonPreventsDailyOpening : Prop
  reservedChurchOpenToFaithful : Prop
  faithfulCanPrayBeforeReservedSacrament : Prop
  oneTabernacleUsedHabitually : Prop
  tabernacleProminentVisibleOrnateAndPrayerSuitable : Prop
  tabernacleImmovableSolidOpaqueAndSecure : Prop
  tabernacleIsInmovable : Prop
  tabernacleMaterialSolidAndOpaque : Prop
  tabernacleLockedAgainstDesecration : Prop
  graveCauseForSaferNightStorage : Prop
  alternateStoragePlaceIsSafeAndDecorous : Prop
  caretakerSafeguardsTabernacleKey : Prop
  hostsMeetFaithfulNeeds : Prop
  hostsRenewedFrequentlyAndOldOnesConsumed : Prop
  perpetualLampBurnsBeforeTabernacle : Prop
  expositionAllowedByLiturgicalNorms : Prop
  expositionDuringMassInSameNave : Prop
  annualSolemnExpositionRecommended : Prop
  expositionMinisterIsPriestOrDeacon : Prop
  specialMinisterExposesAndReposesWithoutBenediction : Prop
  diocesanBishopJudgesPublicProcessionFeasible : Prop
  publicEucharisticProcessionHeld : Prop
  diocesanBishopRegulatesProcession : Prop
  priestReceivesStipendForMassIntention : Prop
  priestCelebratesForNeedyWithoutStipendRecommended : Prop
  priestMayReceiveOfferedStipendForSpecificIntention : Prop
  unstipendedMassForNeedyCommended : Prop
  faithfulStipendSupportsChurchAndMinisters : Prop
  commercialExchangeForMassStipend : Prop
  separateStipendsAcceptedForSeparateIntentions : Prop
  MassObligationUnfulfilled : Prop
  receivedStipendLostWithoutPriestFault : Prop
  unspecifiedStipendMassCountDeterminedByLocalRate : Prop
  contraryDonorIntentionLegitimatelyPresumed : Prop
  numberOfMassesNotSpecified : Prop
  priestCelebratesMultipleStipendedMassesToday : Prop
  priestMayApplyEachMassToItsOfferedIntention : Prop
  remainingStipendsEntrustedToOrdinaryPrescribedEnds : Prop
  extrinsicTitleRemunerationMayBeReceived : Prop
  nativityExceptionApplies : Prop
  priestKeepsOnlyOneStipendExceptNativity : Prop
  secondConcelebratedMassSameDay : Prop
  stipendReceivedForSecondConcelebration : Prop
  provincialBishopsSetStipendByDecree : Prop
  priestDemandsMoreThanSetAmount : Prop
  diocesanCustomRateApplies : Prop
  religiousMemberObservesDecreeOrCustom : Prop
  acceptedMassesExceedAnnualCapacity : Prop
  priestAcceptsMassesBeyondAnnualCapacity : Prop
  celebrantCanFulfillWithinYear : Prop
  donorObjectsToCelebrationElsewhere : Prop
  overloadedMassesCelebratedElsewhere : Prop
  entrustedPriestIsSuitable : Prop
  fullStipendTransferred : Prop
  dateReceivedStartsFulfillmentPeriod : Prop
  delegationAndReceiptRecorded : Prop
  celebrantRecordsAcceptedAndFulfilledMasses : Prop
  unpaidMassObligationsTransferredToOrdinary : Prop
  ordinaryOrSuperiorOverseesMassObligations : Prop
  stipendRegisterRecordsNumberIntentionAmountAndCelebration : Prop
  ordinaryReviewsStipendBooksAnnually : Prop

def EucharisticHonorByCanon898 (e : EucharisticDiscipline) : Prop :=
  (e.faithfulHonorEucharist /\ e.faithfulParticipateActively /\
    e.faithfulReceiveFrequentlyAndDevoutly /\ e.faithfulAdoreEucharist) /\
    e.pastorsDiligentlyTeachEucharistObligation

def EucharisticCulmenAndSourceByCanon897 (e : EucharisticDiscipline) : Prop :=
  e.christContainedOfferedReceived /\ e.churchLivesAndGrowsByEucharist /\
    e.eucharisticSacrificeSummitAndSource /\ e.eucharistSignifiesAndEffectsPeopleUnity /\
    e.eucharistBuildsBodyOfChrist /\ e.otherSacramentsAndApostolateOrderedToEucharist

def EucharisticChristActionByCanon899p1 (e : EucharisticDiscipline) : Prop :=
  e.celebrationChristActionThroughPriest /\ e.christOffersHimselfToFather /\
    e.faithfulUnitedWithOffering /\ e.christGivesSpiritualFood

def ValidlyOrdainedEucharisticMinisterByCanon900p1 (e : EucharisticDiscipline) : Prop :=
  e.validlyOrdainedPriestMinister

def PriestEucharisticPreparationByCanon909 (e : EucharisticDiscipline) : Prop :=
  e.priestPreparesByPrayer /\ e.priestGivesThanksAfterCelebration

def EucharisticAssemblyByCanon899p2 (e : EucharisticDiscipline) : Prop :=
  e.peopleOfGodGatheredForEucharisticSynaxis /\
    (e.assemblyLedByBishop \/
      (e.assemblyLedByPresbyter /\ e.presbyterPresidesUnderBishopAuthority)) /\
    e.presidingMinisterActsInPersonaChristi /\ e.allPresentFaithfulParticipate /\
    e.participationFollowsOrdersAndLiturgicalFunctions

def EucharisticFruitByCanon899p3 (e : EucharisticDiscipline) : Prop :=
  e.celebrationOrderedForFruitfulParticipation

def PriestCelebrationLiceityByCanon900p2 (e : EucharisticDiscipline) : Prop :=
  e.priestNotCanonicallyImpeded /\ e.priestObservesApplicableCelebrationNorms

def MassApplicationByCanon901 (e : EucharisticDiscipline) : Prop :=
  e.priestMayApplyMassForLivingOrDead

def IndividualCelebrationLimitByCanon902 (e : EucharisticDiscipline) : Prop :=
  e.individualCelebrationConcurrentWithConcelebrationInSameChurchOrOratory -> False

def ConcelebrationByCanon902 (e : EucharisticDiscipline) : Prop :=
  (e.concelebrationPermitted <->
    Not e.faithfulWelfareRequiresOrAdvisesOtherwiseForConcelebration) /\
    e.individualCelebrationFreedomPreserved /\
    IndividualCelebrationLimitByCanon902 e

def UnfamiliarCelebrantAdmissionByCanon903 (e : EucharisticDiscipline) : Prop :=
  Not e.celebrantUnknownToChurchRector \/ e.celebrantHasRecentCommendatoryLetter \/
    e.celebrantKnownReliableByRector

def FrequentCelebrationByCanon904 (e : EucharisticDiscipline) : Prop :=
  e.priestCelebratesFrequently /\ e.dailyCelebrationCommended

def MultipleMassLimitByCanon905p1 (e : EucharisticDiscipline) : Prop :=
  e.priestCelebratesMoreThanOnceToday -> e.multipleCelebrationPermittedByLaw

def MultipleMassExceptionByCanon905p2 (e : EucharisticDiscipline) : Prop :=
  (e.localOrdinaryGrantsSecondOrThirdMass /\ e.priestShortage /\ e.justCauseForSecondMass) \/
    (e.localOrdinaryGrantsSecondOrThirdMass /\ e.priestShortage /\
      e.pastoralNecessityForThirdMassOnSundayOrHolyDay)

def EucharistWithFaithfulByCanon906 (e : EucharisticDiscipline) : Prop :=
  e.atLeastOneFaithfulParticipates \/ e.justAndReasonableCauseWithoutFaithful

def ReservedPriestlyActionsByCanon907 (e : EucharisticDiscipline) : Prop :=
  e.deaconOrLayperson -> Not e.actReservedToCelebratingPriest

def EucharisticConcelebrationBoundaryByCanon908 (e : EucharisticDiscipline) : Prop :=
  Not e.catholicConcelebrationWithNonCatholicMinister

def CommunionMinisterByCanon910p1 (e : EucharisticDiscipline) : Prop :=
  e.ministerIsBishopPresbyterOrDeacon

def ExtraordinaryCommunionMinisterByCanon910p2 (e : EucharisticDiscipline) : Prop :=
  e.extraordinaryMinisterDulyDeputized

def ViaticumOrdinaryMinisterByCanon911p1 (e : EucharisticDiscipline) : Prop :=
  e.viaticumMinisterHasPastorVicarChaplainOrSuperiorOffice /\ e.viaticumMinisterHasDutyAndRight

def ViaticumNecessityByCanon911p2 (e : EucharisticDiscipline) : Prop :=
  e.necessityOrPresumedPermission /\ e.laterNoticeToResponsiblePastorOrSuperior

def CommunionRecipientByCanon912 (e : EucharisticDiscipline) : Prop :=
  e.recipientBaptized /\ e.recipientNotProhibitedByLaw

def ChildCommunionByCanon913p1 (e : EucharisticDiscipline) : Prop :=
  e.childHasSufficientKnowledge /\ e.childCarefullyPrepared /\
    e.childDistinguishesEucharistFromCommonFood /\ e.childReceivesReverently

def ChildDangerCommunionByCanon913p2 (e : EucharisticDiscipline) : Prop :=
  e.childInDangerOfDeath -> (e.childDistinguishesEucharistFromCommonFood /\ e.childReceivesReverently)

def FirstCommunionFormationByCanon914 (e : EucharisticDiscipline) : Prop :=
  e.parentsAndPastorEnsurePreparation /\ e.confessionPrecedesFirstCommunion

def CommunionExclusionByCanon915 (e : EucharisticDiscipline) : Prop :=
  Not e.recipientExcommunicatedOrInterdictedAfterPenalty /\
    Not e.recipientObstinatelyPersistsInManifestGraveSin

def GraveSinCommunionByCanon916 (e : EucharisticDiscipline) : Prop :=
  e.graveSinConscience -> (e.priorSacramentalConfession \/
    (e.graveReasonForCommunionWithoutConfession /\ e.noOpportunityForConfession /\
      e.recipientMakesActOfPerfectContrition))

def SecondCommunionByCanon917 (e : EucharisticDiscipline) : Prop :=
  e.recipientAlreadyCommunicatedToday -> (e.secondReceptionWithinMassParticipated \/ e.viaticumExceptionApplies)

def CommunionOutsideMassByCanon918 (e : EucharisticDiscipline) : Prop :=
  e.justCauseForCommunionOutsideMass -> e.liturgicalRiteObservedOutsideMass

def CommunionFastByCanon919p1 (e : EucharisticDiscipline) : Prop :=
  e.communionFastObservedForHour \/ e.waterOrMedicineOnlyDuringFast

def CelebrantFastExceptionByCanon919p2 (e : EucharisticDiscipline) : Prop :=
  e.priestCelebratesTwiceOrThreeTimesToday -> e.foodBeforeLaterCelebration

def HealthFastExceptionByCanon919p3 (e : EucharisticDiscipline) : Prop :=
  (e.elderlyOrIllOrCaregiver /\ e.foodTakenWithinHour) -> e.recipientMayReceiveDespiteFast

def AnnualCommunionByCanon920p1 (e : EucharisticDiscipline) : Prop :=
  e.faithfulCommunicatesAtLeastAnnually

def PaschalCommunionTimeByCanon920p2 (e : EucharisticDiscipline) : Prop :=
  e.paschalTimeObserved \/ e.justCauseForAnnualCommunionOutsidePaschalTime

def ViaticumReceptionByCanon921p1 (e : EucharisticDiscipline) : Prop :=
  e.recipientInDangerOfDeath -> e.recipientReceivesViaticum

def RepeatedViaticumByCanon921p2p3 (e : EucharisticDiscipline) : Prop :=
  (e.viaticumCommunionReceivedToday -> e.renewedViaticumCommunionRecommended) /\
    (e.dangerPersists -> e.viaticumOnDistinctDaysRecommended)

def TimelyViaticumByCanon922 (e : EucharisticDiscipline) : Prop :=
  e.viaticumNotUndulyDelayed /\ e.pastoralCaregiverEnsuresFullConsciousnessWhenPossible

def CommunionRiteByCanon923 (e : EucharisticDiscipline) : Prop :=
  e.recipientMayCommunicateInAnyCatholicRite /\ e.canon844RestrictionObserved

def CommunionSpeciesByCanon925 (e : EucharisticDiscipline) : Prop :=
  e.communionUnderBreadSpecies \/ e.communionUnderBothSpeciesAllowedByLiturgicalLaw \/
    e.necessityCommunionUnderWineSpecies

def EucharisticMatterByCanon924p1 (e : EucharisticDiscipline) : Prop :=
  e.breadAndWineUsed /\ e.waterMixedWithWine

def EucharisticBreadByCanon924p2 (e : EucharisticDiscipline) : Prop :=
  e.breadIsWheat /\ e.breadIsFresh /\ e.breadUncorrupted

def EucharisticWineByCanon924p3 (e : EucharisticDiscipline) : Prop :=
  e.wineIsNaturalGrape /\ e.wineUncorrupted

def EucharisticConsecrationBoundaryByCanon927 (e : EucharisticDiscipline) : Prop :=
  e.matterConsecratedTogetherWithinEucharisticCelebration

def UnleavenedBreadByCanon926 (e : EucharisticDiscipline) : Prop :=
  e.latinRiteUsesUnleavenedBread

def ApprovedLanguageByCanon928 (e : EucharisticDiscipline) : Prop :=
  e.approvedLiturgicalTextUsed /\ e.languagePermittedForCelebration

def RubricalVestmentByCanon929 (e : EucharisticDiscipline) : Prop :=
  e.clericWearsRubricalVestments

def IllPriestCelebrationByCanon930p1 (e : EucharisticDiscipline) : Prop :=
  e.priestCannotStand -> (e.priestCelebratesSeated /\
    (Not e.celebrationBeforePeople \/ e.ordinaryPermitsPublicSeatedCelebration))

def IllPriestTextByCanon930p2 (e : EucharisticDiscipline) : Prop :=
  e.priestHasVisualOrOtherIllness -> (e.approvedMissalTextUsed /\ e.assistantPresentWhenNeeded)

def EucharisticTimeByCanon931 (e : EucharisticDiscipline) : Prop :=
  e.celebrationAtPermittedDayAndHour

def EucharisticPlaceByCanon932p1 (e : EucharisticDiscipline) : Prop :=
  e.celebrationAtSacredPlace \/
    (e.particularNecessityOutsideSacredPlace /\ e.outsidePlaceIsHonest)

def EucharisticAltarByCanon932p2 (e : EucharisticDiscipline) : Prop :=
  e.altarDedicatedOrBlessed \/
    (e.particularNecessityOutsideSacredPlace /\ e.suitableTableOutsideSacredPlace /\
      e.altarClothAndCorporalUsed)

def EucharisticPlaceAndAltarByCanon932 (e : EucharisticDiscipline) : Prop :=
  EucharisticPlaceByCanon932p1 e /\ EucharisticAltarByCanon932p2 e

def NonCatholicChurchVenueByCanon933 (e : EucharisticDiscipline) : Prop :=
  e.nonCatholicChurchCelebrationCause ->
    (e.localOrdinaryExpressLicense /\ e.scandalRemoved)

def ReservationLocationByCanon934p1 (e : EucharisticDiscipline) : Prop :=
  e.reservationRequiredAtCathedralParishOrReligiousChurch \/
    (e.reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace /\ e.ordinaryGrantsReservationPermission)

def RequiredReservationByCanon934p1i1 (e : EucharisticDiscipline) : Prop :=
  e.reservationRequiredAtCathedralParishOrReligiousChurch

def PermittedReservationByCanon934p1i2 (e : EucharisticDiscipline) : Prop :=
  e.reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace /\ e.ordinaryGrantsReservationPermission

def ReservationCareByCanon934p2 (e : EucharisticDiscipline) : Prop :=
  e.responsiblePersonAlwaysPresentWhenReserved /\ e.priestCelebratesThereTwiceMonthlyWhenPossible

def PrivateEucharistRetentionByCanon935 (e : EucharisticDiscipline) : Prop :=
  e.personRetainsEucharistPrivatelyOrCarriesInTravel ->
    (e.pastoralNecessityForPrivateCarrying /\ e.diocesanBishopNormsObserved)

def ReligiousHouseReservationByCanon936 (e : EucharisticDiscipline) : Prop :=
  e.religiousHouseUsesChurchOrPrincipalOratory \/ e.ordinaryPermitsSecondaryOratory

def DailyChurchAccessByCanon937 (e : EucharisticDiscipline) : Prop :=
  (e.reservedChurchOpenSeveralHoursDaily /\ e.reservedChurchOpenToFaithful /\
    e.faithfulCanPrayBeforeReservedSacrament) \/ e.graveReasonPreventsDailyOpening

def TabernacleLocationAndSecurityByCanon938 (e : EucharisticDiscipline) : Prop :=
  e.oneTabernacleUsedHabitually /\ e.tabernacleProminentVisibleOrnateAndPrayerSuitable /\
  e.tabernacleIsInmovable /\ e.tabernacleMaterialSolidAndOpaque /\
  e.tabernacleLockedAgainstDesecration /\ e.caretakerSafeguardsTabernacleKey

def SingleTabernacleByCanon938p1 (e : EucharisticDiscipline) : Prop := e.oneTabernacleUsedHabitually

def SuitableTabernacleLocationByCanon938p2 (e : EucharisticDiscipline) : Prop :=
  e.tabernacleProminentVisibleOrnateAndPrayerSuitable

def SecureTabernacleByCanon938p3 (e : EucharisticDiscipline) : Prop :=
  e.tabernacleIsInmovable /\ e.tabernacleMaterialSolidAndOpaque /\ e.tabernacleLockedAgainstDesecration

def TabernacleKeyCustodyByCanon938p5 (e : EucharisticDiscipline) : Prop :=
  e.caretakerSafeguardsTabernacleKey

def SafeNightStorageByCanon938p4 (e : EucharisticDiscipline) : Prop :=
  e.graveCauseForSaferNightStorage -> e.alternateStoragePlaceIsSafeAndDecorous

def HostsAndLampByCanon939p940 (e : EucharisticDiscipline) : Prop :=
  e.hostsMeetFaithfulNeeds /\ e.hostsRenewedFrequentlyAndOldOnesConsumed /\
    e.perpetualLampBurnsBeforeTabernacle

def EucharisticExpositionByCanon941 (e : EucharisticDiscipline) : Prop :=
  e.expositionAllowedByLiturgicalNorms /\ Not e.expositionDuringMassInSameNave

def SolemnExpositionByCanon942 (e : EucharisticDiscipline) : Prop :=
  e.annualSolemnExpositionRecommended

def ExpositionMinisterByCanon943 (e : EucharisticDiscipline) : Prop :=
  e.expositionMinisterIsPriestOrDeacon \/ e.specialMinisterExposesAndReposesWithoutBenediction

def EucharisticProcessionByCanon944 (e : EucharisticDiscipline) : Prop :=
  e.diocesanBishopJudgesPublicProcessionFeasible ->
    (e.publicEucharisticProcessionHeld /\ e.diocesanBishopRegulatesProcession)

def MassStipendByCanon945 (e : EucharisticDiscipline) : Prop :=
  e.priestReceivesStipendForMassIntention /\ e.priestCelebratesForNeedyWithoutStipendRecommended

def StipendAcceptanceByCanon945p1 (e : EucharisticDiscipline) : Prop :=
  e.priestMayReceiveOfferedStipendForSpecificIntention

def UnstipendedMassByCanon945p2 (e : EucharisticDiscipline) : Prop :=
  e.unstipendedMassForNeedyCommended

def StipendEcclesialPurposeByCanon946 (e : EucharisticDiscipline) : Prop :=
  e.faithfulStipendSupportsChurchAndMinisters

def NoStipendCommerceByCanon947 (e : EucharisticDiscipline) : Prop :=
  Not e.commercialExchangeForMassStipend

def OneMassPerIntentionByCanon948 (e : EucharisticDiscipline) : Prop :=
  e.separateStipendsAcceptedForSeparateIntentions

def LostStipendObligationByCanon949 (e : EucharisticDiscipline) : Prop :=
  e.MassObligationUnfulfilled -> e.receivedStipendLostWithoutPriestFault

def UnspecifiedStipendCountByCanon950 (e : EucharisticDiscipline) : Prop :=
  e.numberOfMassesNotSpecified ->
    (e.unspecifiedStipendMassCountDeterminedByLocalRate \/ e.contraryDonorIntentionLegitimatelyPresumed)

def MultipleStipendMassesByCanon951 (e : EucharisticDiscipline) : Prop :=
  (e.priestCelebratesMultipleStipendedMassesToday ->
    (e.priestKeepsOnlyOneStipendExceptNativity \/ e.nativityExceptionApplies)) /\
  (e.secondConcelebratedMassSameDay -> Not e.stipendReceivedForSecondConcelebration)

def MultipleMassStipendApplicationAndDestinationByCanon951p1
    (e : EucharisticDiscipline) : Prop :=
  e.priestCelebratesMultipleStipendedMassesToday ->
    And e.priestMayApplyEachMassToItsOfferedIntention
      (And (Or e.nativityExceptionApplies
        (And e.priestKeepsOnlyOneStipendExceptNativity
          e.remainingStipendsEntrustedToOrdinaryPrescribedEnds))
        e.extrinsicTitleRemunerationMayBeReceived)

def StipendRateByCanon952 (e : EucharisticDiscipline) : Prop :=
  (e.provincialBishopsSetStipendByDecree -> Not e.priestDemandsMoreThanSetAmount) /\
    (Not e.provincialBishopsSetStipendByDecree -> e.diocesanCustomRateApplies) /\
    e.religiousMemberObservesDecreeOrCustom

def AnnualCapacityByCanon953 (e : EucharisticDiscipline) : Prop :=
  Not e.priestAcceptsMassesBeyondAnnualCapacity

def OvercapacityCelebrationByCanon954 (e : EucharisticDiscipline) : Prop :=
  e.overloadedMassesCelebratedElsewhere -> Not e.donorObjectsToCelebrationElsewhere

def DelegatedMassStipendByCanon955p1 (e : EucharisticDiscipline) : Prop :=
  e.entrustedPriestIsSuitable /\ e.fullStipendTransferred

def MassFulfillmentPeriodByCanon955p2 (e : EucharisticDiscipline) : Prop :=
  e.dateReceivedStartsFulfillmentPeriod

def MassRegistersByCanon955p3p4 (e : EucharisticDiscipline) : Prop :=
  e.delegationAndReceiptRecorded /\ e.celebrantRecordsAcceptedAndFulfilledMasses

def OutstandingMassObligationsByCanon956 (e : EucharisticDiscipline) : Prop :=
  e.unpaidMassObligationsTransferredToOrdinary

def MassObligationOversightByCanon957 (e : EucharisticDiscipline) : Prop :=
  e.ordinaryOrSuperiorOverseesMassObligations

def StipendLedgerByCanon958 (e : EucharisticDiscipline) : Prop :=
  e.stipendRegisterRecordsNumberIntentionAmountAndCelebration /\ e.ordinaryReviewsStipendBooksAnnually

theorem canon898_honor_includes_participation_reception_and_adoration
    (e : EucharisticDiscipline) (h : EucharisticHonorByCanon898 e) :
    e.faithfulHonorEucharist /\ e.faithfulParticipateActively /\
      e.faithfulReceiveFrequentlyAndDevoutly /\ e.faithfulAdoreEucharist := h.1

theorem canon898_pastors_diligently_teach_the_faithful_this_obligation
    (e : EucharisticDiscipline) (h : EucharisticHonorByCanon898 e) :
    e.pastorsDiligentlyTeachEucharistObligation := h.2

theorem canon899p2_assembly_has_presiding_minister_and_ordered_participation
    (e : EucharisticDiscipline) (h : EucharisticAssemblyByCanon899p2 e) :
    e.peopleOfGodGatheredForEucharisticSynaxis /\
      (e.assemblyLedByBishop \/
        (e.assemblyLedByPresbyter /\ e.presbyterPresidesUnderBishopAuthority)) /\
      e.presidingMinisterActsInPersonaChristi /\ e.allPresentFaithfulParticipate /\
      e.participationFollowsOrdersAndLiturgicalFunctions := h

theorem canon899p3_celebration_is_ordered_to_its_intended_fruit
    (e : EucharisticDiscipline) (h : EucharisticFruitByCanon899p3 e) :
    e.celebrationOrderedForFruitfulParticipation := h

theorem canon900p2_liceity_is_distinct_from_validity
    (e : EucharisticDiscipline) (h : PriestCelebrationLiceityByCanon900p2 e) :
    e.priestNotCanonicallyImpeded /\ e.priestObservesApplicableCelebrationNorms := h

theorem canon901_priest_may_apply_mass_for_living_or_dead
    (e : EucharisticDiscipline) (h : MassApplicationByCanon901 e) :
    e.priestMayApplyMassForLivingOrDead := h

theorem canon902_concelebration_preserves_individual_freedom
    (e : EucharisticDiscipline) (h : ConcelebrationByCanon902 e) :
    (e.concelebrationPermitted <->
      Not e.faithfulWelfareRequiresOrAdvisesOtherwiseForConcelebration) /\
      e.individualCelebrationFreedomPreserved /\
      IndividualCelebrationLimitByCanon902 e := h

theorem canon902_individual_celebration_is_not_concurrent_in_same_place
    (e : EucharisticDiscipline) (h : IndividualCelebrationLimitByCanon902 e)
    (concurrent : e.individualCelebrationConcurrentWithConcelebrationInSameChurchOrOratory) :
    False := h concurrent

theorem canon903_unfamiliar_priest_requires_credentials_or_reliable_knowledge
    (e : EucharisticDiscipline) (h : UnfamiliarCelebrantAdmissionByCanon903 e) :
    Not e.celebrantUnknownToChurchRector \/ e.celebrantHasRecentCommendatoryLetter \/
      e.celebrantKnownReliableByRector := h

theorem canon904_priest_celebrates_frequently_and_daily_celebration_is_commended
    (e : EucharisticDiscipline) (h : FrequentCelebrationByCanon904 e) :
    e.priestCelebratesFrequently /\ e.dailyCelebrationCommended := h

theorem canon905p1_daily_mass_limit_is_conditioned_by_lawful_exception
    (e : EucharisticDiscipline) (h : MultipleMassLimitByCanon905p1 e)
    (twice : e.priestCelebratesMoreThanOnceToday) : e.multipleCelebrationPermittedByLaw := h twice

theorem canon906_mass_without_faithful_requires_just_reasonable_cause
    (e : EucharisticDiscipline) (h : EucharistWithFaithfulByCanon906 e) :
    e.atLeastOneFaithfulParticipates \/ e.justAndReasonableCauseWithoutFaithful := h

theorem canon907_reserved_priestly_actions_are_not_assigned_to_laity_or_deacons
    (e : EucharisticDiscipline) (h : ReservedPriestlyActionsByCanon907 e)
    (actor : e.deaconOrLayperson) : Not e.actReservedToCelebratingPriest := h actor

theorem canon910p1_ordinary_communion_ministers_are_three_orders
    (e : EucharisticDiscipline) (h : CommunionMinisterByCanon910p1 e) :
    e.ministerIsBishopPresbyterOrDeacon := h

theorem canon910p2_extraordinary_ministry_requires_deputation
    (e : EucharisticDiscipline) (h : ExtraordinaryCommunionMinisterByCanon910p2 e) :
    e.extraordinaryMinisterDulyDeputized := h

theorem canon911p2_necessity_minister_reports_after_viaticum
    (e : EucharisticDiscipline) (h : ViaticumNecessityByCanon911p2 e) :
    e.necessityOrPresumedPermission /\ e.laterNoticeToResponsiblePastorOrSuperior := h

theorem canon912_baptized_nonprohibited_faithful_is_admissible
    (e : EucharisticDiscipline) (h : CommunionRecipientByCanon912 e) :
    e.recipientBaptized /\ e.recipientNotProhibitedByLaw := h

theorem canon913p1_child_communion_requires_understanding_preparation_and_reverence
    (e : EucharisticDiscipline) (h : ChildCommunionByCanon913p1 e) :
    e.childHasSufficientKnowledge /\ e.childCarefullyPrepared /\
      e.childDistinguishesEucharistFromCommonFood /\ e.childReceivesReverently := h

theorem canon913p2_danger_exception_retains_minimum_recognition_and_reverence
    (e : EucharisticDiscipline) (h : ChildDangerCommunionByCanon913p2 e)
    (danger : e.childInDangerOfDeath) :
    e.childDistinguishesEucharistFromCommonFood /\ e.childReceivesReverently := h danger

theorem canon914_first_communion_preparation_precedes_confession_and_reception
    (e : EucharisticDiscipline) (h : FirstCommunionFormationByCanon914 e) :
    e.parentsAndPastorEnsurePreparation /\ e.confessionPrecedesFirstCommunion := h

theorem canon917_second_reception_requires_participated_mass_or_viaticum
    (e : EucharisticDiscipline) (h : SecondCommunionByCanon917 e)
    (already : e.recipientAlreadyCommunicatedToday) :
    e.secondReceptionWithinMassParticipated \/ e.viaticumExceptionApplies := h already

theorem canon918_communion_outside_mass_observes_liturgical_rite
    (e : EucharisticDiscipline) (h : CommunionOutsideMassByCanon918 e)
    (cause : e.justCauseForCommunionOutsideMass) : e.liturgicalRiteObservedOutsideMass := h cause

theorem canon920p1_faithful_has_annual_communion_obligation
    (e : EucharisticDiscipline) (h : AnnualCommunionByCanon920p1 e) :
    e.faithfulCommunicatesAtLeastAnnually := h

theorem canon920p2_paschal_time_is_default_with_just_cause_exception
    (e : EucharisticDiscipline) (h : PaschalCommunionTimeByCanon920p2 e) :
    e.paschalTimeObserved \/ e.justCauseForAnnualCommunionOutsidePaschalTime := h

theorem canon921p1_danger_of_death_calls_for_viaticum
    (e : EucharisticDiscipline) (h : ViaticumReceptionByCanon921p1 e)
    (danger : e.recipientInDangerOfDeath) : e.recipientReceivesViaticum := h danger

theorem canon921p2p3_repeated_viaticum_is_recommended_under_distinct_conditions
    (e : EucharisticDiscipline) (h : RepeatedViaticumByCanon921p2p3 e) :
    (e.viaticumCommunionReceivedToday -> e.renewedViaticumCommunionRecommended) /\
      (e.dangerPersists -> e.viaticumOnDistinctDaysRecommended) := h

theorem canon922_viaticum_is_not_unduly_delayed_and_consciousness_is_attended
    (e : EucharisticDiscipline) (h : TimelyViaticumByCanon922 e) :
    e.viaticumNotUndulyDelayed /\ e.pastoralCaregiverEnsuresFullConsciousnessWhenPossible := h

theorem canon923_rite_choice_remains_subject_to_canon844
    (e : EucharisticDiscipline) (h : CommunionRiteByCanon923 e) :
    e.recipientMayCommunicateInAnyCatholicRite /\ e.canon844RestrictionObserved := h

theorem canon925_species_follow_liturgical_law_or_necessity
    (e : EucharisticDiscipline) (h : CommunionSpeciesByCanon925 e) :
    e.communionUnderBreadSpecies \/ e.communionUnderBothSpeciesAllowedByLiturgicalLaw \/
      e.necessityCommunionUnderWineSpecies := h

theorem canon926_latin_rite_uses_unleavened_bread
    (e : EucharisticDiscipline) (h : UnleavenedBreadByCanon926 e) : e.latinRiteUsesUnleavenedBread := h

theorem canon928_language_requires_legitimately_approved_text
    (e : EucharisticDiscipline) (h : ApprovedLanguageByCanon928 e) :
    e.approvedLiturgicalTextUsed /\ e.languagePermittedForCelebration := h

theorem canon929_clerical_ministers_wear_rubrical_vestments
    (e : EucharisticDiscipline) (h : RubricalVestmentByCanon929 e) : e.clericWearsRubricalVestments := h

theorem canon930p1_seated_celebration_for_infirm_priest_is_conditioned
    (e : EucharisticDiscipline) (h : IllPriestCelebrationByCanon930p1 e)
    (cannotStand : e.priestCannotStand) :
    e.priestCelebratesSeated /\
      (Not e.celebrationBeforePeople \/ e.ordinaryPermitsPublicSeatedCelebration) := h cannotStand

theorem canon930p2_infirm_priest_uses_approved_text_and_assistance_when_needed
    (e : EucharisticDiscipline) (h : IllPriestTextByCanon930p2 e)
    (ill : e.priestHasVisualOrOtherIllness) : e.approvedMissalTextUsed /\ e.assistantPresentWhenNeeded := h ill

theorem canon931_time_observes_liturgical_norms
    (e : EucharisticDiscipline) (h : EucharisticTimeByCanon931 e) : e.celebrationAtPermittedDayAndHour := h

theorem canon932_place_and_altar_have_exceptional_routes
    (e : EucharisticDiscipline) (h : EucharisticPlaceAndAltarByCanon932 e) :
    EucharisticPlaceByCanon932p1 e /\ EucharisticAltarByCanon932p2 e := h

theorem canon932p1_eucharistic_celebration_uses_sacred_place_or_its_exception
    (e : EucharisticDiscipline) (h : EucharisticPlaceByCanon932p1 e) :
    e.celebrationAtSacredPlace \/
      (e.particularNecessityOutsideSacredPlace /\ e.outsidePlaceIsHonest) := h

theorem canon932p2_eucharistic_altar_is_dedicated_or_uses_exceptional_table
    (e : EucharisticDiscipline) (h : EucharisticAltarByCanon932p2 e) :
    e.altarDedicatedOrBlessed \/
      (e.particularNecessityOutsideSacredPlace /\ e.suitableTableOutsideSacredPlace /\
        e.altarClothAndCorporalUsed) := h

theorem canon937_faithful_have_daily_prayer_access_unless_grave_reason
    (e : EucharisticDiscipline) (h : DailyChurchAccessByCanon937 e)
    (noGraveReason : Not e.graveReasonPreventsDailyOpening) :
    e.reservedChurchOpenSeveralHoursDaily /\ e.reservedChurchOpenToFaithful /\
      e.faithfulCanPrayBeforeReservedSacrament := by
  rcases h with access | graveReason
  · exact access
  · exact False.elim (noGraveReason graveReason)

theorem canon933_non_catholic_venue_requires_license_and_removal_of_scandal
    (e : EucharisticDiscipline) (h : NonCatholicChurchVenueByCanon933 e)
    (venue : e.nonCatholicChurchCelebrationCause) :
    e.localOrdinaryExpressLicense /\ e.scandalRemoved := h venue

theorem canon934p1_reservation_uses_required_or_permitted_sacred_places
    (e : EucharisticDiscipline) (h : ReservationLocationByCanon934p1 e) :
    e.reservationRequiredAtCathedralParishOrReligiousChurch \/
      (e.reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace /\ e.ordinaryGrantsReservationPermission) := h

theorem canon934p1i1_reservation_is_required_in_named_churches
    (e : EucharisticDiscipline) (h : RequiredReservationByCanon934p1i1 e) :
    e.reservationRequiredAtCathedralParishOrReligiousChurch := h

theorem canon934p1i2_other_reservation_place_requires_ordinary_license
    (e : EucharisticDiscipline) (h : PermittedReservationByCanon934p1i2 e) :
    e.reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace /\ e.ordinaryGrantsReservationPermission := h

theorem canon934p2_reservation_has_custody_and_regular_mass_care
    (e : EucharisticDiscipline) (h : ReservationCareByCanon934p2 e) :
    e.responsiblePersonAlwaysPresentWhenReserved /\ e.priestCelebratesThereTwiceMonthlyWhenPossible := h

theorem canon935_private_retention_requires_pastoral_necessity_and_bishop_norms
    (e : EucharisticDiscipline) (h : PrivateEucharistRetentionByCanon935 e)
    (retains : e.personRetainsEucharistPrivatelyOrCarriesInTravel) :
    e.pastoralNecessityForPrivateCarrying /\ e.diocesanBishopNormsObserved := h retains

theorem canon936_religious_house_reservation_uses_principal_place_or_permission
    (e : EucharisticDiscipline) (h : ReligiousHouseReservationByCanon936 e) :
    e.religiousHouseUsesChurchOrPrincipalOratory \/ e.ordinaryPermitsSecondaryOratory := h

theorem canon937_reservation_church_access_default_has_grave_reason_exception
    (e : EucharisticDiscipline) (h : DailyChurchAccessByCanon937 e) :
    (e.reservedChurchOpenSeveralHoursDaily ∧ e.reservedChurchOpenToFaithful ∧
      e.faithfulCanPrayBeforeReservedSacrament) \/ e.graveReasonPreventsDailyOpening := h

theorem canon938_tabernacle_has_location_security_and_key_custody
    (e : EucharisticDiscipline) (h : TabernacleLocationAndSecurityByCanon938 e) :
    e.oneTabernacleUsedHabitually /\ e.tabernacleProminentVisibleOrnateAndPrayerSuitable /\
    e.tabernacleIsInmovable /\ e.tabernacleMaterialSolidAndOpaque /\
    e.tabernacleLockedAgainstDesecration /\ e.caretakerSafeguardsTabernacleKey := h

theorem canon938p1_one_habitual_tabernacle
    (e : EucharisticDiscipline) (h : SingleTabernacleByCanon938p1 e) :
    e.oneTabernacleUsedHabitually := h

theorem canon938p2_tabernacle_has_prominent_prayer_suitable_location
    (e : EucharisticDiscipline) (h : SuitableTabernacleLocationByCanon938p2 e) :
    e.tabernacleProminentVisibleOrnateAndPrayerSuitable := h

theorem canon938p3_tabernacle_is_immovable_opaque_and_secured
    (e : EucharisticDiscipline) (h : SecureTabernacleByCanon938p3 e) :
    e.tabernacleIsInmovable /\ e.tabernacleMaterialSolidAndOpaque /\
      e.tabernacleLockedAgainstDesecration := h

theorem canon938p5_tabernacle_key_is_carefully_guarded
    (e : EucharisticDiscipline) (h : TabernacleKeyCustodyByCanon938p5 e) :
    e.caretakerSafeguardsTabernacleKey := h

theorem canon938p4_grave_cause_routes_host_to_safe_decorous_place
    (e : EucharisticDiscipline) (h : SafeNightStorageByCanon938p4 e)
    (grave : e.graveCauseForSaferNightStorage) : e.alternateStoragePlaceIsSafeAndDecorous := h grave

theorem canon939and940_hosts_are_sufficient_renewed_and_presence_is_signaled
    (e : EucharisticDiscipline) (h : HostsAndLampByCanon939p940 e) :
    e.hostsMeetFaithfulNeeds /\ e.hostsRenewedFrequentlyAndOldOnesConsumed /\
      e.perpetualLampBurnsBeforeTabernacle := h

theorem canon941_exposition_observes_rite_and_not_during_mass
    (e : EucharisticDiscipline) (h : EucharisticExpositionByCanon941 e) :
    e.expositionAllowedByLiturgicalNorms /\ Not e.expositionDuringMassInSameNave := h

theorem canon942_annual_solemn_exposition_is_recommended
    (e : EucharisticDiscipline) (h : SolemnExpositionByCanon942 e) :
    e.annualSolemnExpositionRecommended := h

theorem canon943_exposition_ministry_distinguishes_benediction
    (e : EucharisticDiscipline) (h : ExpositionMinisterByCanon943 e) :
    e.expositionMinisterIsPriestOrDeacon \/ e.specialMinisterExposesAndReposesWithoutBenediction := h

theorem canon944_procession_depends_on_bishop_judgment_and_regulation
    (e : EucharisticDiscipline) (h : EucharisticProcessionByCanon944 e)
    (feasible : e.diocesanBishopJudgesPublicProcessionFeasible) :
    e.publicEucharisticProcessionHeld /\ e.diocesanBishopRegulatesProcession := h feasible

theorem canon945_mass_stipend_is_allowed_and_unstipended_needy_masses_commended
    (e : EucharisticDiscipline) (h : MassStipendByCanon945 e) :
    e.priestReceivesStipendForMassIntention /\ e.priestCelebratesForNeedyWithoutStipendRecommended := h

theorem canon945p1_priest_may_receive_stipend_for_mass_intention
    (e : EucharisticDiscipline) (h : StipendAcceptanceByCanon945p1 e) :
    e.priestMayReceiveOfferedStipendForSpecificIntention := h

theorem canon945p2_unstipended_mass_for_needy_faithful_is_commended
    (e : EucharisticDiscipline) (h : UnstipendedMassByCanon945p2 e) :
    e.unstipendedMassForNeedyCommended := h

theorem canon946_stipend_supports_church_and_ministerial_work
    (e : EucharisticDiscipline) (h : StipendEcclesialPurposeByCanon946 e) :
    e.faithfulStipendSupportsChurchAndMinisters := h

theorem canon947_mass_stipend_is_not_commercial_exchange
    (e : EucharisticDiscipline) (h : NoStipendCommerceByCanon947 e) :
    Not e.commercialExchangeForMassStipend := h

theorem canon948_separate_stipends_are_applied_to_separate_intentions
    (e : EucharisticDiscipline) (h : OneMassPerIntentionByCanon948 e) :
    e.separateStipendsAcceptedForSeparateIntentions := h

theorem canon950_unspecified_mass_count_uses_local_stipend_unless_intent_differs
    (e : EucharisticDiscipline) (h : UnspecifiedStipendCountByCanon950 e)
    (unspecified : e.numberOfMassesNotSpecified) :
    e.unspecifiedStipendMassCountDeterminedByLocalRate \/ e.contraryDonorIntentionLegitimatelyPresumed := h unspecified

theorem canon949_lost_stipend_without_fault_does_not_erase_mass_duty
    (e : EucharisticDiscipline) (h : LostStipendObligationByCanon949 e)
    (unfulfilled : e.MassObligationUnfulfilled) : e.receivedStipendLostWithoutPriestFault := h unfulfilled

theorem canon951_stipend_rules_distinguish_multiple_and_concelebrated_masses
    (e : EucharisticDiscipline) (h : MultipleStipendMassesByCanon951 e) :
    (e.priestCelebratesMultipleStipendedMassesToday ->
      (e.priestKeepsOnlyOneStipendExceptNativity \/ e.nativityExceptionApplies)) /\
    (e.secondConcelebratedMassSameDay -> Not e.stipendReceivedForSecondConcelebration) := h

theorem canon951p1_multiple_masses_preserve_intention_and_disposition_rules
    (e : EucharisticDiscipline)
    (h : MultipleMassStipendApplicationAndDestinationByCanon951p1 e)
    (multiple : e.priestCelebratesMultipleStipendedMassesToday) :
    And e.priestMayApplyEachMassToItsOfferedIntention
      (And (Or e.nativityExceptionApplies
        (And e.priestKeepsOnlyOneStipendExceptNativity
          e.remainingStipendsEntrustedToOrdinaryPrescribedEnds))
        e.extrinsicTitleRemunerationMayBeReceived) := h multiple

theorem canon951p1_missing_ordinary_destination_blocks_non_nativity_compliance
    (e : EucharisticDiscipline)
    (multiple : e.priestCelebratesMultipleStipendedMassesToday)
    (notNativity : Not e.nativityExceptionApplies)
    (missingDestination : Not e.remainingStipendsEntrustedToOrdinaryPrescribedEnds) :
    Not (MultipleMassStipendApplicationAndDestinationByCanon951p1 e) := by
  intro compliant
  rcases (compliant multiple).2.1 with nativity | ordinaryDay
  · exact notNativity nativity
  · exact missingDestination ordinaryDay.2

theorem canon951p2_second_concelebration_no_stipend_direct
    (e : EucharisticDiscipline) (h : MultipleStipendMassesByCanon951 e)
    (second : e.secondConcelebratedMassSameDay) :
    Not e.stipendReceivedForSecondConcelebration := h.2 second

theorem canon952_rate_decree_precedes_custom_and_binds_religious_members
    (e : EucharisticDiscipline) (h : StipendRateByCanon952 e) :
    (e.provincialBishopsSetStipendByDecree -> Not e.priestDemandsMoreThanSetAmount) /\
    (Not e.provincialBishopsSetStipendByDecree -> e.diocesanCustomRateApplies) /\
    e.religiousMemberObservesDecreeOrCustom := h

theorem canon953_priest_does_not_accept_unfulfillable_mass_burden
    (e : EucharisticDiscipline) (h : AnnualCapacityByCanon953 e) :
    Not e.priestAcceptsMassesBeyondAnnualCapacity := h

theorem canon954_overcapacity_mass_may_be_celebrated_elsewhere_unless_donor_objects
    (e : EucharisticDiscipline) (h : OvercapacityCelebrationByCanon954 e)
    (elsewhere : e.overloadedMassesCelebratedElsewhere) :
    Not e.donorObjectsToCelebrationElsewhere := h elsewhere

theorem canon955p1_delegated_mass_uses_suitable_priest_and_transfers_stipend
    (e : EucharisticDiscipline) (h : DelegatedMassStipendByCanon955p1 e) :
    e.entrustedPriestIsSuitable /\ e.fullStipendTransferred := h

theorem canon955p2_fulfillment_period_begins_when_received
    (e : EucharisticDiscipline) (h : MassFulfillmentPeriodByCanon955p2 e) :
    e.dateReceivedStartsFulfillmentPeriod := h

theorem canon955p3p4_mass_acceptance_and_fulfillment_are_recorded
    (e : EucharisticDiscipline) (h : MassRegistersByCanon955p3p4 e) :
    e.delegationAndReceiptRecorded /\ e.celebrantRecordsAcceptedAndFulfilledMasses := h

theorem canon956_unfulfilled_mass_burdens_are_transferred_to_ordinary
    (e : EucharisticDiscipline) (h : OutstandingMassObligationsByCanon956 e) :
    e.unpaidMassObligationsTransferredToOrdinary := h

theorem canon957_ordinary_or_superior_oversees_mass_obligations
    (e : EucharisticDiscipline) (h : MassObligationOversightByCanon957 e) :
    e.ordinaryOrSuperiorOverseesMassObligations := h

theorem canon958_stipend_book_records_obligations_and_is_annually_reviewed
    (e : EucharisticDiscipline) (h : StipendLedgerByCanon958 e) :
    e.stipendRegisterRecordsNumberIntentionAmountAndCelebration /\ e.ordinaryReviewsStipendBooksAnnually := h

end CanonLaw.Stage4.Eucharist
