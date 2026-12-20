import CanonLaw.Stage4.KinshipEffects

/-! Book IV cc.1055-1165. This module reuses validated kinship and existing
dispensation foundations. Doctrinal claims about consent, validity, nullity,
and impediment resolution are marked as review-dependent rather than inferred. -/
namespace CanonLaw.Stage4.Matrimony

open CanonLaw.Ontology
open CanonLaw.Ontology.FoundationAdapters

structure MarriagePreparation where
  spousesAreManAndWoman : Prop
  lifePartnershipDirectedToSpousesGood : Prop
  lifePartnershipDirectedToProcreationAndEducation : Prop
  marriageRaisedToSacramentalDignityByChrist : Prop
  bothPartiesBaptized : Prop
  validMarriageIsSacrament : Prop
  unityAndIndissolubilityProtected : Prop
  partiesLegallyCapable : Prop
  consentLegitimatelyManifested : Prop
  consentNotSuppliedByHumanAuthority : Prop
  consentIsMutualIrrevocableSelfGift : Prop
  partiesNotProhibitedByLaw : Prop
  catholicMarriageGovernedByDivineAndCanonicalLaw : Prop
  civilEffectsRemainWithinCivilAuthority : Prop
  favorOfLawApplied : Prop
  contraryEvidenceProvesInvalidity : Prop
  ratifiedButUnconsummated : Prop
  ratifiedAndConsummated : Prop
  spousesCohabitedAfterMarriage : Prop
  consummationPresumedUntilDisproved : Prop
  onePartyActedInGoodFaithAtInvalidMarriage : Prop
  bothPartiesCertainOfNullity : Prop
  sponsaliaGovernedByParticularLaw : Prop
  conferenceSetsSponsaliaNorms : Prop
  marriagePerformanceActionAvailable : Prop
  damagesActionAvailableWhereDue : Prop
  communityProvidesMarriagePastoralCare : Prop
  catechesisAdaptedByAgeAndCommunicationMeans : Prop
  personalPreparationForMarriage : Prop
  fruitfulLiturgicalPreparation : Prop
  postmaritalSupportForSpouses : Prop
  localOrdinaryOrganizesMarriageAssistance : Prop
  expertsConsultedWhenUseful : Prop
  catholicPartyHasNotReceivedConfirmation : Prop
  confirmationReceivedBeforeMarriage : Prop
  confirmationPossibleWithoutGraveInconvenience : Prop
  penitentialAndEucharisticPreparationRecommended : Prop
  investigationFindsNoKnownObstacle : Prop
  investigationUsesConferenceProcedure : Prop
  deathDanger : Prop
  otherProofUnavailable : Prop
  partiesAffirmBaptismAndNoImpediment : Prop
  contraryIndicationExists : Prop
  faithfulKnowsImpediment : Prop
  faithfulReportsImpedimentBeforeMarriage : Prop
  investigatorIsNotAssistingPastor : Prop
  authenticInvestigationNoticeSentToPastor : Prop
  ordinaryLicenseForAssistance : Prop
  necessityForAssistance : Prop
  partiesAreVagrants : Prop
  civilLawBarsOrDoesNotRecognizeMarriage : Prop
  naturalObligationsToPriorPartnerOrChildren : Prop
  partyNotoriouslyAbandonedCatholicFaith : Prop
  partyBoundByCensure : Prop
  minorChildOfFamily : Prop
  parentsUnawareOrReasonablyOpposed : Prop
  marriageByProxy : Prop
  proxyRequirementsOfCanon1105Met : Prop
  normsOfCanon1125Observed : Prop
  ordinaryPermitsMarriageOfPublicApostate : Prop
  partyUnderUsualLocalMarriageAge : Prop
  pastorDiscouragesPrematureMarriage : Prop
  properDispensationGranted : Prop
  canonicalKinshipValidated : Prop
  affinityDerivedOnlyFromValidMarriage : Prop
  impedimentCanBeProvedInExternalForum : Prop
  supremeAuthorityAuthenticallyDeclaresDivineMarriageProhibition : Prop
  supremeAuthorityEstablishesAdditionalBaptizedImpediments : Prop
  customIntroducesNewImpediment : Prop
  customContradictsExistingImpediment : Prop
  customImpedimentRejected : Prop
  ordinaryHasTerritorialOrPersonalSubject : Prop
  graveCauseForTemporaryMarriageProhibition : Prop
  prohibitionLimitedToCauseDuration : Prop
  supremeAuthorityAddsDirimentClauseToProhibition : Prop
  localOrdinaryDispensesEcclesiasticalImpediment : Prop
  impedimentReservedToApostolicSee : Prop
  impedimentFromSacredOrderOrPontificalPerpetualVow : Prop
  impedimentOfCrimeCanon1090 : Prop
  consanguinityDirectLine : Prop
  consanguinityCollateralSecondDegree : Prop
  dispensationFromConsanguinityGranted : Prop
  urgentDangerOfDeath : Prop
  localOrdinaryCannotBeReached : Prop
  ecclesiasticalImpedimentPublicOrOccult : Prop
  emergencyMinisterHasDispensationFaculty : Prop
  confessorDispensesOccultImpedimentForInternalForum : Prop
  communicationOnlyByTelegraphOrTelephone : Prop
  marriageFullyPreparedForCelebration : Prop
  delayRisksProbableGraveEvil : Prop
  competentAuthorityCannotBeReachedInTime : Prop
  emergencyDispensationGranted : Prop
  dispensationReportedToLocalOrdinary : Prop
  dispensationEnteredInMarriageRegister : Prop
  internalForumOccultDispensation : Prop
  internalDispensationEnteredInSecretCurialRegister : Prop
  malePartyAge : Nat
  femalePartyAge : Nat
  conferenceSetsHigherLicitnessMarriageAge : Prop
  partiesMeetHigherConferenceAge : Prop
  sufficientUseOfReason : Prop
  graveDefectOfDiscretionOfJudgment : Prop
  cannotAssumeEssentialMarriageObligations : Prop
  knowsMarriageIsPermanentPartnership : Prop
  knowsMarriageIsOrderedToProcreation : Prop
  ignoranceOfMarriageNature : Prop
  afterPuberty : Prop
  errorAboutPerson : Prop
  errorAboutQuality : Prop
  qualityDirectlyAndPrincipallyIntended : Prop
  deceivedByDolusToObtainConsent : Prop
  otherPartyQualityGravelyPerturbsConjugalLife : Prop
  errorAboutUnityIndissolubilityOrSacramentalDignity : Prop
  errorDeterminesWill : Prop
  knowledgeOrOpinionOfNullity : Prop
  consentExcludedByNullityKnowledge : Prop
  wordsOrSignsUsedAtCelebration : Prop
  internalConsentConformsToWordsOrSigns : Prop
  positivelyExcludesMarriage : Prop
  positivelyExcludesEssentialElement : Prop
  positivelyExcludesEssentialProperty : Prop
  consentVitiated : Prop
  futureConditionAttached : Prop
  pastOrPresentConditionAttached : Prop
  conditionSubjectExists : Prop
  writtenOrdinaryPermissionForCondition : Prop
  marriageValid : Prop
  marriageInvalid : Prop
  externalForceOrGraveFear : Prop
  compelledToChooseMarriageToEscape : Prop
  antecedentPerpetualImpotence : Prop
  impotenceAbsoluteOrRelative : Prop
  impotenceDoubtful : Prop
  marriageImpeded : Prop
  marriageNullityDeclared : Prop
  sterility : Prop
  marriageProhibited : Prop
  priorMarriageBond : Prop
  priorMarriageNullityOrDissolutionCertain : Prop
  onePartyCatholicOrReceived : Prop
  otherPartyUnbaptized : Prop
  disparityDispensationConditionsFulfilled : Prop
  disparityDispensationGranted : Prop
  baptismCommonlyHeldOrDoubtful : Prop
  certainOneBaptizedOtherNot : Prop
  sacredOrderMarriageImpediment : Prop
  publicPerpetualVowChastityImpediment : Prop
  womanAbductedOrDetainedForMarriage : Prop
  womanChoosesFreelyAfterSafeSeparation : Prop
  causedSpouseDeathToMarrySpecificPerson : Prop
  mutuallyCooperatedInSpouseDeath : Prop
  consentGiven : Prop
  consentRevoked : Prop
  impedimentOrFormDefect : Prop
  consentPresumedPersistent : Prop
  apostolicOrOrdinaryRecourseUnavailable : Prop
  emergencyConvalidationDispensationGranted : Prop

/-! Kinship degrees are consumed from `KinshipEffects.BloodRelatedAtDegree`,
whose lineage inputs must already satisfy the Book I `ValidatedLine` checks. -/
structure MarriageKinshipAssessment where
  genealogy : CanonLaw.Stage4.KinshipEffects.Genealogy
  firstParty : CanonLaw.Ontology.PhysicalPersonId
  secondParty : CanonLaw.Ontology.PhysicalPersonId
  consanguinityCausesNotMultiplied : Prop
  doubtDirectBloodRelation : Prop
  doubtSecondDegreeCollateralRelation : Prop
  affinityInDirectLine : Prop
  validMarriageProducesAffinity : Prop
  publicHonestyFromInvalidMarriageAndCommonLife : Prop
  publicOrNotoriousConcubinage : Prop
  publicHonestyFirstDegreeDirectRelation : Prop
  legalAdoptionDirectOrSecondCollateralRelation : Prop
  repeatedSameConsanguinityCause : Prop
  consanguinityImpedimentNotMultiplied : Prop
  marriagePermittedDespiteConsanguinityDoubt : Prop

structure MarriageFormDiscipline where
  interpreterUsedAtMarriage : Prop
  pastorKnowsInterpreterTrustworthy : Prop
  marriageAssistantPresent : Prop
  assistantElicitsConsent : Prop
  assistantReceivesConsentInNameOfChurch : Prop
  personalOrdinaryOrPastorWithinTerritory : Prop
  atLeastOneSpouseSubjectWithinTerritory : Prop
  delegatingOrdinaryOrPastorValidlyInOffice : Prop
  delegateIsPriestOrDeacon : Prop
  delegationWithinTerritory : Prop
  namedDelegateExpresslyIdentified : Prop
  specialDelegationForSpecificMarriage : Prop
  generalDelegationInWriting : Prop
  noPriestOrDeaconAvailableForLayDelegation : Prop
  conferenceHasFavorableVoteForLayDelegation : Prop
  holySeeLicenseForLayDelegation : Prop
  layDelegateSuitableAndAbleToInstruct : Prop
  layDelegateCanCelebrateLiturgyProperly : Prop
  specialDelegateHasCheckedFreedomOfState : Prop
  assistantHasVerifiedFreeState : Prop
  generalDelegateHasPastorLicenseIfPossible : Prop
  partyHasDomicileOrQuasiDomicileOrMonthResidence : Prop
  vagusPartyActuallyResidesInParish : Prop
  properOrdinaryOrPastorPermissionForOtherParish : Prop
  graveInconvenienceForCompetentAssistant : Prop
  priestOrDeaconAvailableToAttendEmergencyMarriage : Prop
  priestOrDeaconCalledToWitnessEmergencyMarriage : Prop
  marriageHasCatholicBaptizedOrReceivedParty : Prop
  canonicalFormRequirementAppliesInArchiveVersion : Prop
  canonicalFormRequirementAppliesInRegisteredAmendedVersion : Prop
  partiesPresentTogetherInPersonOrByProxy : Prop
  consentExpressedInWords : Prop
  cannotSpeak : Prop
  consentExpressedByEquivalentSigns : Prop
  specialMandateForSpecificPerson : Prop
  proxyDesignatedByMandator : Prop
  proxyActsPersonally : Prop
  mandateSignedByMandator : Prop
  mandateSignedByPastorOrdinaryOrDelegatedPriest : Prop
  twoWitnessesSignMandate : Prop
  mandateIsCivillyAuthentic : Prop
  mandatorCannotWrite : Prop
  incapacityNotedInMandate : Prop
  additionalWitnessSignsMandate : Prop
  mandateRevokedBeforeProxyContract : Prop
  mandatorBecameAmentBeforeProxyContract : Prop
  marriageInvalid : Prop
  assistantIsCompetentUnderCanon1108 : Prop
  assistantAssistsMarriage : Prop
  twoWitnessesPresent : Prop
  assistantNotRestrictedByCanon1109 : Prop
  assistantActsByOfficeWithinTerritory : Prop
  atLeastOnePartyLatinRite : Prop
  competentAssistantCannotBePresentOrApproached : Prop
  trueMarriageIntended : Prop
  dangerOfDeath : Prop
  foreseeableContinuationForOneMonth : Prop
  onlyPriestAssistsEasternOrMixedEasternMarriage : Prop
  ordinaryGrantsPriestFacultyForEasternMarriage : Prop
  easternChurchWithoutFullCommunionRequestsMarriage : Prop
  noValidityOrLiceityObstacle : Prop
  priestNotifiesNonCatholicAuthorityIfPrudent : Prop

structure MarriageFollowupDiscipline where
  bothPartiesCatholicOrOneCatholicAndOtherBaptized : Prop
  catholicAndUnbaptizedPair : Prop
  celebrationInParishChurch : Prop
  celebrationElsewhereInChurchOrOratory : Prop
  ordinaryLicensedChurchOrOratory : Prop
  ordinaryPermittedSuitableOtherPlace : Prop
  suitableOtherPlace : Prop
  celebrationUsesApprovedLiturgicalRiteOrLegitimateCustom : Prop
  conferenceMarriageRiteRecognizedByHolySee : Prop
  conferenceRiteAdaptedToChristianizedLocalCustom : Prop
  assistantReceivesConsentAccordingToCanonicalForm : Prop
  marriageRegisterRecordsSpousesAssistantWitnessesPlaceDate : Prop
  emergencyPriestOrDeaconReportsMarriage : Prop
  emergencyWitnessesReportMarriage : Prop
  marriageReportedPromptlyToPastorOrOrdinary : Prop
  canonicalFormDispensationGranted : Prop
  dispensationAndCelebrationEnteredInMarriageRegister : Prop
  marriageEnteredInBaptismalRegisters : Prop
  marriageNoticeSentToBaptismParish : Prop
  marriageConvalidatedForExternalForum : Prop
  marriageDeclaredNull : Prop
  marriageDissolvedLegitimatelyOtherThanByDeath : Prop
  subsequentStatusChangeEnteredInMarriageRegister : Prop
  onePartyCatholicAndOtherBaptizedNonCatholic : Prop
  justAndReasonableCauseForMixedMarriagePermission : Prop
  localOrdinaryGrantsMixedMarriageLicense : Prop
  catholicPartyPromisesAvoidFaithLossAndCatholicUpbringing : Prop
  nonCatholicPartyInformedOfCatholicPromise : Prop
  bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded : Prop
  conferenceSetsPromiseAndDeclarationMethod : Prop
  marriageFormDifficultyIsGrave : Prop
  localOrdinaryDispensesCanonicalFormCaseByCase : Prop
  otherOrdinaryConsultedForFormDispensation : Prop
  mixedMarriageUsesCanon1108Form : Prop
  easternRiteNonCatholicParty : Prop
  canonicalFormObservedForLiceity : Prop
  sacredMinisterPresentForValidity : Prop
  otherLegalRequirementsObserved : Prop
  twoBaptizedPersons : Prop
  onePartyCatholicOrReceived : Prop
  otherPartyNonFullCommunion : Prop
  expressPermissionFromCompetentAuthority : Prop
  secondReligiousConsentCeremonyOccurs : Prop
  secondCeremonyIsForbidden : Prop
  spiritualAidProvidedToCatholicSpouseAndChildren : Prop
  mixedSpousesSupportedInFamilyLife : Prop
  graveAndUrgentCauseForSecretMarriage : Prop
  ordinaryPermitsSecretMarriage : Prop
  investigationDoneSecretly : Prop
  secretMaintainedByOrdinaryAssistantWitnessesAndSpouses : Prop
  graveScandalOrInjuryThreatensMarriageSanctity : Prop
  secretDutyCeasesByLawfulNotification : Prop
  secretMarriageEnteredInSecretCurialRegister : Prop
  validMarriageCreatesPerpetualExclusiveBond : Prop
  christianMarriageStrengthensSpousesForStateDuties : Prop
  spousesHaveEqualRightsAndDutiesInLifePartnership : Prop
  parentsProvidePhysicalSocialCulturalMoralReligiousEducation : Prop

structure MarriageDissolutionDiscipline where
  ratifiedAndConsummated : Prop
  deathOccurred : Prop
  humanPowerDissolution : Prop
  otherCauseDissolution : Prop
  nonConsummatedBaptizedOrMixed : Prop
  justCauseForPontiffDissolution : Prop
  petitionByOneOrBothParties : Prop
  pontiffDissolutionGranted : Prop
  bothPartiesNonBaptized : Prop
  convertedPartyReceivedBaptism : Prop
  newMarriageContracted : Prop
  nonBaptizedPartyDeparts : Prop
  paulinePrivilegeDissolvesMarriage : Prop
  doesNotWishBaptism : Prop
  doesNotWishPeacefulCohabitation : Prop
  convertedPartyCausedJustDeparture : Prop
  interrogationDone : Prop
  questionedAboutBaptism : Prop
  questionedAboutPeacefulCohabitation : Prop
  otherPartyWishesBaptism : Prop
  otherPartyWishesPeacefulCohabitation : Prop
  interrogationAfterBaptism : Prop
  graveCauseForPreBaptismException : Prop
  interrogationBeforeBaptism : Prop
  ordinaryPermitsPreBaptismInterrogation : Prop
  ordinaryDispensesInterrogation : Prop
  dispensationBeforeBaptism : Prop
  dispensationAfterBaptism : Prop
  processShowsInterrogationImpossibleOrUseless : Prop
  ordinaryOfConvertedPartyActs : Prop
  responsePeriodGrantedIfRequested : Prop
  silenceWarnedAsNegative : Prop
  prescribedFormCannotBeObserved : Prop
  privateInterrogationDone : Prop
  externalForumRecordsInterrogationAndOutcome : Prop
  rightToNewMarriage : Prop
  newPartnerIsCatholic : Prop
  interrogationNegativeOrLegitimateOmission : Prop
  initialPeacefulCohabitation : Prop
  laterDepartureWithoutJustCause : Prop
  graveCauseForNonCatholicPartner : Prop
  ordinaryAllowsNonCatholicPartner : Prop
  mixedMarriageNormsObserved : Prop
  multipleNonBaptizedSpouses : Prop
  baptizedInCatholicChurch : Prop
  hardToRemainWithFirstSpouse : Prop
  oneSpouseRetainedOthersDismissed : Prop
  postBaptismMarriageUsesLegitimateForm : Prop
  otherLawAndMixedMarriageNormsObserved : Prop
  dismissedSpousesSupported : Prop
  captivityOrPersecution : Prop
  cannotRestoreCohabitation : Prop
  otherPartyMayHaveReceivedBaptism : Prop
  newMarriageAfterCaptivity : Prop
  prescriptOfCanon1141Preserved : Prop
  doubtfulFaithCase : Prop
  favorOfFaithLawApplied : Prop
  commonLifePreserved : Prop
  legitimateCauseExcusesSeparation : Prop
  adulteryOccurred : Prop
  innocentSpouseDidNotCondone : Prop
  innocentSpouseConsentedCausedOrAlsoCommittedAdultery : Prop
  rightToSeverConjugalLife : Prop
  certaintyOfAdultery : Prop
  maritalRelationsAfterCertainty : Prop
  sixMonthsCohabitationWithoutRecourse : Prop
  tacitCondonationEstablished : Prop
  voluntarySeparation : Prop
  separationCauseIntroducedWithinSixMonths : Prop
  competentAuthorityInvestigatedAndCounseled : Prop
  graveMentalOrPhysicalDanger : Prop
  commonLifeTooDifficult : Prop
  separationByOrdinaryDecree : Prop
  dangerInDelay : Prop
  separationBySpouseAuthority : Prop
  causeOfSeparationCeased : Prop
  commonLifeRestored : Prop
  authorityEstablishedContinuedSeparation : Prop

structure MarriageConvalidationDiscipline where
  dirimentImpedimentExists : Prop
  impedimentCeasedOrDispensed : Prop
  consciousPartyRenewsConsent : Prop
  initialConsentGiven : Prop
  initialConsentNotRevoked : Prop
  renewalRequiredForValidity : Prop
  renewalIsNewActOfWill : Prop
  renewingPartyKnowsOrThinksMarriageNull : Prop
  publicImpediment : Prop
  bothPartiesRenewInCanonicalForm : Prop
  bothPartiesRenewConsent : Prop
  impedimentCannotBeProven : Prop
  consciousPartyRenewsPrivatelyAndSecretly : Prop
  otherPartyPerseveresInConsent : Prop
  bothPartiesKnowImpediment : Prop
  defectOfConsentExists : Prop
  nonConsentingPartyNowConsents : Prop
  otherConsentPerseveres : Prop
  consentDefectCannotBeProven : Prop
  consentDefectCanBeProven : Prop
  canonicalFormUsedForRenewal : Prop
  formDefectExists : Prop
  marriageContractedAnewInCanonicalForm : Prop
  competentAuthorityGrantsSanation : Prop
  sanationWithoutRenewalOfConsent : Prop
  impedimentDispensedForSanation : Prop
  canonicalFormDispensedForSanation : Prop
  canonicalEffectsRetroactive : Prop
  sanationGrantedAtMomentOfFavor : Prop
  otherProvisionExcludesRetroactivity : Prop
  partiesProbablyWishToPersevere : Prop
  consentLackingFromBeginning : Prop
  consentRevokedAfterBeginning : Prop
  consentGivenAfterBeginning : Prop
  sanationFromLaterConsentMoment : Prop
  bothConsentsPersevere : Prop
  naturalOrDivineImpediment : Prop
  naturalOrDivineImpedimentCeased : Prop
  partiesKnowSanation : Prop
  graveCauseForSanation : Prop
  apostolicSeeCanGrantSanation : Prop
  diocesanBishopCanGrantSanation : Prop
  individualCase : Prop
  mixedMarriageConditionsFulfilled : Prop
  dispensationReservedToApostolicSee : Prop

def MarriageConsentAndNatureByCanon1055 (m : MarriagePreparation) : Prop :=
  m.spousesAreManAndWoman /\ m.lifePartnershipDirectedToSpousesGood /\
    m.lifePartnershipDirectedToProcreationAndEducation /\ m.marriageRaisedToSacramentalDignityByChrist

def SacramentalMarriageByCanon1055p2 (m : MarriagePreparation) : Prop :=
  (m.bothPartiesBaptized /\ m.validMarriageIsSacrament)

def MarriagePropertiesByCanon1056 (m : MarriagePreparation) : Prop :=
  m.unityAndIndissolubilityProtected

def MarriageConsentByCanon1057 (m : MarriagePreparation) : Prop :=
  m.partiesLegallyCapable /\ m.consentLegitimatelyManifested /\ m.consentNotSuppliedByHumanAuthority /\
    m.consentIsMutualIrrevocableSelfGift

def RightToMarryByCanon1058 (m : MarriagePreparation) : Prop :=
  m.partiesNotProhibitedByLaw

def CatholicMarriageJurisdictionByCanon1059 (m : MarriagePreparation) : Prop :=
  m.catholicMarriageGovernedByDivineAndCanonicalLaw /\ m.civilEffectsRemainWithinCivilAuthority

def FavorOfMarriageByCanon1060 (m : MarriagePreparation) : Prop :=
  m.favorOfLawApplied /\ (m.contraryEvidenceProvesInvalidity -> Not m.favorOfLawApplied)

def RatificationAndConsummationByCanon1061p1 (m : MarriagePreparation) : Prop :=
  m.ratifiedButUnconsummated \/ m.ratifiedAndConsummated

def CohabitationPresumptionByCanon1061p2 (m : MarriagePreparation) : Prop :=
  m.spousesCohabitedAfterMarriage -> m.consummationPresumedUntilDisproved

def PutativeMarriageByCanon1061p3 (m : MarriagePreparation) : Prop :=
  m.onePartyActedInGoodFaithAtInvalidMarriage /\ Not m.bothPartiesCertainOfNullity

def SponsaliaLawByCanon1062p1 (m : MarriagePreparation) : Prop :=
  m.sponsaliaGovernedByParticularLaw /\ m.conferenceSetsSponsaliaNorms

def SponsaliaRemedyByCanon1062p2 (m : MarriagePreparation) : Prop :=
  Not m.marriagePerformanceActionAvailable /\ m.damagesActionAvailableWhereDue

def MarriagePastoralCareByCanon1063 (m : MarriagePreparation) : Prop :=
  m.communityProvidesMarriagePastoralCare /\ m.catechesisAdaptedByAgeAndCommunicationMeans /\
    m.personalPreparationForMarriage /\ m.fruitfulLiturgicalPreparation /\ m.postmaritalSupportForSpouses

def MarriageCatechesisByCanon1063maini1 (m : MarriagePreparation) : Prop :=
  m.catechesisAdaptedByAgeAndCommunicationMeans

def PersonalMarriagePreparationByCanon1063maini2 (m : MarriagePreparation) : Prop :=
  m.personalPreparationForMarriage

def LiturgicalMarriagePreparationByCanon1063maini3 (m : MarriagePreparation) : Prop :=
  m.fruitfulLiturgicalPreparation

def SpousalPastoralSupportByCanon1063maini4 (m : MarriagePreparation) : Prop :=
  m.postmaritalSupportForSpouses

def OrganizedMarriageAssistanceByCanon1064 (m : MarriagePreparation) : Prop :=
  m.localOrdinaryOrganizesMarriageAssistance /\ m.expertsConsultedWhenUseful

def ConfirmationBeforeMarriageByCanon1065p1 (m : MarriagePreparation) : Prop :=
  m.catholicPartyHasNotReceivedConfirmation ->
    (m.confirmationReceivedBeforeMarriage \/ Not m.confirmationPossibleWithoutGraveInconvenience)

def MarriagePreparationSacramentsByCanon1065p2 (m : MarriagePreparation) : Prop :=
  m.penitentialAndEucharisticPreparationRecommended

def PreMarriageInvestigationByCanon1066 (m : MarriagePreparation) : Prop :=
  m.investigationFindsNoKnownObstacle

def InvestigationProcedureByCanon1067 (m : MarriagePreparation) : Prop :=
  m.investigationUsesConferenceProcedure

def DeathDangerMarriageProofByCanon1068 (m : MarriagePreparation) : Prop :=
  (m.deathDanger /\ m.otherProofUnavailable /\ Not m.contraryIndicationExists) ->
    m.partiesAffirmBaptismAndNoImpediment

def ImpedimentReportingByCanon1069 (m : MarriagePreparation) : Prop :=
  m.faithfulKnowsImpediment -> m.faithfulReportsImpedimentBeforeMarriage

def InvestigationNoticeByCanon1070 (m : MarriagePreparation) : Prop :=
  m.investigatorIsNotAssistingPastor -> m.authenticInvestigationNoticeSentToPastor

def MarriageAssistanceLicenseByCanon1071 (m : MarriagePreparation) : Prop :=
  (m.partiesAreVagrants \/ m.civilLawBarsOrDoesNotRecognizeMarriage \/
   m.naturalObligationsToPriorPartnerOrChildren \/ m.partyNotoriouslyAbandonedCatholicFaith \/
   m.partyBoundByCensure \/ (m.minorChildOfFamily /\ m.parentsUnawareOrReasonablyOpposed) \/
   m.marriageByProxy) -> (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def VagrantMarriageByCanon1071p1i1 (m : MarriagePreparation) : Prop :=
  m.partiesAreVagrants -> (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def CivillyBarredMarriageByCanon1071p1i2 (m : MarriagePreparation) : Prop :=
  m.civilLawBarsOrDoesNotRecognizeMarriage -> (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def PriorNaturalObligationsByCanon1071p1i3 (m : MarriagePreparation) : Prop :=
  m.naturalObligationsToPriorPartnerOrChildren -> (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def PublicApostateMarriageByCanon1071p1i4 (m : MarriagePreparation) : Prop :=
  m.partyNotoriouslyAbandonedCatholicFaith -> (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def CensuredPartyMarriageByCanon1071p1i5 (m : MarriagePreparation) : Prop :=
  m.partyBoundByCensure -> (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def MinorMarriageByCanon1071p1i6 (m : MarriagePreparation) : Prop :=
  (m.minorChildOfFamily /\ m.parentsUnawareOrReasonablyOpposed) ->
    (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance)

def ProxyMarriageByCanon1071p1i7 (m : MarriagePreparation) : Prop :=
  m.marriageByProxy -> (m.proxyRequirementsOfCanon1105Met /\
    (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance))

def MarriageOfApostateLicenseByCanon1071p2 (m : MarriagePreparation) : Prop :=
  m.partyNotoriouslyAbandonedCatholicFaith ->
    (m.ordinaryPermitsMarriageOfPublicApostate /\ m.normsOfCanon1125Observed)

def PrematureMarriagePastoralCounselByCanon1072 (m : MarriagePreparation) : Prop :=
  m.partyUnderUsualLocalMarriageAge -> m.pastorDiscouragesPrematureMarriage

def AffinityRequiresValidatedKinshipByCanon109 (m : MarriagePreparation) : Prop :=
  m.canonicalKinshipValidated /\ m.affinityDerivedOnlyFromValidMarriage

def PublicImpedimentByCanon1074 (m : MarriagePreparation) : Prop :=
  m.impedimentCanBeProvedInExternalForum

def SupremeImpedimentAuthorityByCanon1075 (m : MarriagePreparation) : Prop :=
  m.supremeAuthorityAuthenticallyDeclaresDivineMarriageProhibition /\
    m.supremeAuthorityEstablishesAdditionalBaptizedImpediments

def DivineProhibitionDeclarationByCanon1075p1 (m : MarriagePreparation) : Prop :=
  m.supremeAuthorityAuthenticallyDeclaresDivineMarriageProhibition

def NewBaptizedImpedimentByCanon1075p2 (m : MarriagePreparation) : Prop :=
  m.supremeAuthorityEstablishesAdditionalBaptizedImpediments

def CustomCannotCreateImpedimentByCanon1076 (m : MarriagePreparation) : Prop :=
  (m.customIntroducesNewImpediment \/ m.customContradictsExistingImpediment) -> m.customImpedimentRejected

def TemporaryMarriageProhibitionByCanon1077p1 (m : MarriagePreparation) : Prop :=
  m.ordinaryHasTerritorialOrPersonalSubject /\ m.graveCauseForTemporaryMarriageProhibition /\
    m.prohibitionLimitedToCauseDuration

def DirimentClauseAuthorityByCanon1077p2 (m : MarriagePreparation) : Prop :=
  m.supremeAuthorityAddsDirimentClauseToProhibition

def OrdinaryDispensationScopeByCanon1078p1 (m : MarriagePreparation) : Prop :=
  m.localOrdinaryDispensesEcclesiasticalImpediment -> Not m.impedimentReservedToApostolicSee

def ReservedMarriageImpedimentsByCanon1078p2 (m : MarriagePreparation) : Prop :=
  m.impedimentFromSacredOrderOrPontificalPerpetualVow \/ m.impedimentOfCrimeCanon1090

def ReservedImpedimentByCanon1078p2i1 (m : MarriagePreparation) : Prop :=
  m.impedimentFromSacredOrderOrPontificalPerpetualVow

def ReservedImpedimentByCanon1078p2i2 (m : MarriagePreparation) : Prop :=
  m.impedimentOfCrimeCanon1090

def NonDispensableConsanguinityByCanon1078p3 (m : MarriagePreparation) : Prop :=
  (m.consanguinityDirectLine \/ m.consanguinityCollateralSecondDegree) ->
    Not m.dispensationFromConsanguinityGranted

/- These c.1079 routes encode faculties, not a duty to grant a dispensation.
   They keep danger, personal/territorial scope, impediment class, actor,
   forum, and communication conditions explicit. -/
structure EmergencyMarriageDispensationCase where
  urgentDangerOfDeath : Prop
  partyIsLocalOrdinarySubject : Prop
  partyActuallyPresentInOrdinaryTerritory : Prop
  localOrdinaryHasCanon1079p1FormFaculty : Prop
  localOrdinaryHasCanon1079p1ImpedimentFaculty : Prop
  impedimentIsEcclesiasticalPublicOrOccult : Prop
  impedimentArisesFromPresbyterate : Prop
  localOrdinaryCannotBeReached : Prop
  ministerIsParishPastor : Prop
  ministerIsProperlyDelegatedSacredMinister : Prop
  ministerIsPriestOrDeaconAssistingUnderCanon1116p2 : Prop
  ministerHasCanon1079p2FormFaculty : Prop
  ministerHasCanon1079p2ImpedimentFaculty : Prop
  confessor : Prop
  occultImpediment : Prop
  confessorHasCanon1079p3InternalFacultyWithinConfession : Prop
  confessorHasCanon1079p3InternalFacultyOutsideConfession : Prop
  communicationOnlyByTelegraphOrTelephone : Prop

def EmergencyDispensationByCanon1079p1 (m : EmergencyMarriageDispensationCase) : Prop :=
  (m.localOrdinaryHasCanon1079p1FormFaculty ↔
    (m.urgentDangerOfDeath ∧
      (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory))) ∧
  (m.localOrdinaryHasCanon1079p1ImpedimentFaculty ↔
    (m.urgentDangerOfDeath ∧
      (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
      m.impedimentIsEcclesiasticalPublicOrOccult ∧
      ¬ m.impedimentArisesFromPresbyterate))

def EmergencyDispensationByCanon1079p2 (m : EmergencyMarriageDispensationCase) : Prop :=
  (m.ministerHasCanon1079p2FormFaculty ↔
    (m.urgentDangerOfDeath ∧ m.localOrdinaryCannotBeReached ∧
      (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
      (m.ministerIsParishPastor ∨ m.ministerIsProperlyDelegatedSacredMinister ∨
        m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2))) ∧
  (m.ministerHasCanon1079p2ImpedimentFaculty ↔
    (m.urgentDangerOfDeath ∧ m.localOrdinaryCannotBeReached ∧
      (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
      (m.ministerIsParishPastor ∨ m.ministerIsProperlyDelegatedSacredMinister ∨
        m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2) ∧
      m.impedimentIsEcclesiasticalPublicOrOccult ∧
      ¬ m.impedimentArisesFromPresbyterate))

def ConfessorEmergencyDispensationByCanon1079p3 (m : EmergencyMarriageDispensationCase) : Prop :=
  (m.confessorHasCanon1079p3InternalFacultyWithinConfession ↔
    (m.urgentDangerOfDeath ∧ m.confessor ∧ m.occultImpediment)) ∧
  (m.confessorHasCanon1079p3InternalFacultyOutsideConfession ↔
    (m.urgentDangerOfDeath ∧ m.confessor ∧ m.occultImpediment))

def OrdinaryReachabilityByCanon1079p4 (m : EmergencyMarriageDispensationCase) : Prop :=
  (m.urgentDangerOfDeath ∧
    (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
    m.communicationOnlyByTelegraphOrTelephone) →
      m.localOrdinaryCannotBeReached

theorem canon1079p1_faculty_scope_includes_form_and_nonpresbyterate_impediments
    (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p1 m) :
    (m.localOrdinaryHasCanon1079p1FormFaculty ↔
      (m.urgentDangerOfDeath ∧
        (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory))) ∧
    (m.localOrdinaryHasCanon1079p1ImpedimentFaculty ↔
      (m.urgentDangerOfDeath ∧
        (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
        m.impedimentIsEcclesiasticalPublicOrOccult ∧
        ¬ m.impedimentArisesFromPresbyterate)) := h

theorem canon1079p2_pastor_delegated_minister_or_c1116_assistant_has_scoped_faculty
    (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p2 m) :
    (m.ministerHasCanon1079p2FormFaculty ↔
      (m.urgentDangerOfDeath ∧ m.localOrdinaryCannotBeReached ∧
        (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
        (m.ministerIsParishPastor ∨ m.ministerIsProperlyDelegatedSacredMinister ∨
          m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2))) ∧
    (m.ministerHasCanon1079p2ImpedimentFaculty ↔
      (m.urgentDangerOfDeath ∧ m.localOrdinaryCannotBeReached ∧
        (m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory) ∧
        (m.ministerIsParishPastor ∨ m.ministerIsProperlyDelegatedSacredMinister ∨
          m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2) ∧
        m.impedimentIsEcclesiasticalPublicOrOccult ∧
        ¬ m.impedimentArisesFromPresbyterate)) := h

theorem canon1079p3_confessor_faculty_is_internal_forum_for_occult_impediment
    (m : EmergencyMarriageDispensationCase) (h : ConfessorEmergencyDispensationByCanon1079p3 m) :
    (m.confessorHasCanon1079p3InternalFacultyWithinConfession ↔
      (m.urgentDangerOfDeath ∧ m.confessor ∧ m.occultImpediment)) ∧
    (m.confessorHasCanon1079p3InternalFacultyOutsideConfession ↔
      (m.urgentDangerOfDeath ∧ m.confessor ∧ m.occultImpediment)) := h

theorem canon1079p4_telegraph_rule_derives_unreachability_in_case_scope
    (m : EmergencyMarriageDispensationCase) (h : OrdinaryReachabilityByCanon1079p4 m)
    (danger : m.urgentDangerOfDeath)
    (scope : m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory)
    (communication : m.communicationOnlyByTelegraphOrTelephone) :
    m.localOrdinaryCannotBeReached := h ⟨danger, scope, communication⟩

def ImmediateMarriageDispensationByCanon1080 (m : MarriagePreparation) : Prop :=
  (m.marriageFullyPreparedForCelebration /\ m.delayRisksProbableGraveEvil /\
    m.competentAuthorityCannotBeReachedInTime) -> m.emergencyDispensationGranted

def DispensationRecordByCanon1081 (m : MarriagePreparation) : Prop :=
  m.dispensationReportedToLocalOrdinary /\ m.dispensationEnteredInMarriageRegister

def InternalForumDispensationRecordByCanon1082 (m : MarriagePreparation) : Prop :=
  m.internalForumOccultDispensation -> m.internalDispensationEnteredInSecretCurialRegister

def MarriageAgeByCanon1083p1 (m : MarriagePreparation) : Prop :=
  m.malePartyAge >= 16 /\ m.femalePartyAge >= 14

def HigherMarriageAgeByCanon1083p2 (m : MarriagePreparation) : Prop :=
  m.conferenceSetsHigherLicitnessMarriageAge -> m.partiesMeetHigherConferenceAge

def DirectConsanguinityByCanon1091p1 (k : MarriageKinshipAssessment) : Prop :=
  ∃ degree : Nat,
    CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
      k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree

def CollateralConsanguinityByCanon1091p2 (k : MarriageKinshipAssessment) : Prop :=
  ∃ degree : Nat,
    CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
      k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree /\ degree ≤ 4

def ConsanguinityCountByCanon1091p3 (k : MarriageKinshipAssessment) : Prop :=
  k.repeatedSameConsanguinityCause -> k.consanguinityImpedimentNotMultiplied

def ConsanguinityDoubtByCanon1091p4 (k : MarriageKinshipAssessment) : Prop :=
  (k.doubtDirectBloodRelation \/ k.doubtSecondDegreeCollateralRelation) ->
    Not k.marriagePermittedDespiteConsanguinityDoubt

def DirectAffinityByCanon1092 (k : MarriageKinshipAssessment) : Prop :=
  k.affinityInDirectLine /\ k.validMarriageProducesAffinity

def PublicHonestyByCanon1093 (k : MarriageKinshipAssessment) : Prop :=
  (k.publicHonestyFromInvalidMarriageAndCommonLife \/ k.publicOrNotoriousConcubinage) /\
    k.publicHonestyFirstDegreeDirectRelation

def AdoptionKinshipByCanon1094 (k : MarriageKinshipAssessment) : Prop :=
  k.legalAdoptionDirectOrSecondCollateralRelation

def ImmediateMarriageDispensationByCanon1080p1 (m : MarriagePreparation) : Prop :=
  (m.marriageFullyPreparedForCelebration /\ m.delayRisksProbableGraveEvil /\
    m.competentAuthorityCannotBeReachedInTime) ->
    (Not m.impedimentFromSacredOrderOrPontificalPerpetualVow /\
      m.emergencyDispensationGranted)

def MarriageConvalidationDispensationByCanon1080p2 (m : MarriagePreparation) : Prop :=
  (m.delayRisksProbableGraveEvil /\ m.apostolicOrOrdinaryRecourseUnavailable) ->
    m.emergencyConvalidationDispensationGranted

def ImpotenceByCanon1084p1 (m : MarriagePreparation) : Prop :=
  (m.antecedentPerpetualImpotence /\ m.impotenceAbsoluteOrRelative) ->
    m.marriageInvalid

def DoubtfulImpotenceByCanon1084p2 (m : MarriagePreparation) : Prop :=
  m.impotenceDoubtful -> (Not m.marriageImpeded /\ Not m.marriageNullityDeclared)

def SterilityByCanon1084p3 (m : MarriagePreparation) : Prop :=
  m.sterility -> (Not m.marriageProhibited /\ Not m.marriageInvalid)

def PriorBondByCanon1085p1 (m : MarriagePreparation) : Prop :=
  m.priorMarriageBond -> m.marriageInvalid

def UnestablishedPriorBondByCanon1085p2 (m : MarriagePreparation) : Prop :=
  Not m.priorMarriageNullityOrDissolutionCertain -> Not m.marriageValid

def DisparityOfCultByCanon1086p1 (m : MarriagePreparation) : Prop :=
  (m.onePartyCatholicOrReceived /\ m.otherPartyUnbaptized) -> m.marriageInvalid

def DisparityOfCultDispensationByCanon1086p2 (m : MarriagePreparation) : Prop :=
  m.disparityDispensationGranted -> m.disparityDispensationConditionsFulfilled

def DisparityOfCultDoubtByCanon1086p3 (m : MarriagePreparation) : Prop :=
  m.baptismCommonlyHeldOrDoubtful -> Not m.certainOneBaptizedOtherNot

def SacredOrderMarriageAttemptByCanon1087 (m : MarriagePreparation) : Prop :=
  m.sacredOrderMarriageImpediment -> m.marriageInvalid

def PerpetualVowMarriageAttemptByCanon1088 (m : MarriagePreparation) : Prop :=
  m.publicPerpetualVowChastityImpediment -> m.marriageInvalid

def AbductionMarriageByCanon1089 (m : MarriagePreparation) : Prop :=
  m.womanAbductedOrDetainedForMarriage -> m.womanChoosesFreelyAfterSafeSeparation

def SpouseKillingMarriageByCanon1090p1 (m : MarriagePreparation) : Prop :=
  m.causedSpouseDeathToMarrySpecificPerson -> m.marriageInvalid

def MutualSpouseKillingMarriageByCanon1090p2 (m : MarriagePreparation) : Prop :=
  m.mutuallyCooperatedInSpouseDeath -> m.marriageInvalid

def ConsentPersistenceByCanon1107 (m : MarriagePreparation) : Prop :=
  (m.consentGiven /\ m.impedimentOrFormDefect) ->
    (Not m.consentRevoked -> m.consentPresumedPersistent)

def IncapacityByCanon1095 (m : MarriagePreparation) : Prop :=
  Not m.sufficientUseOfReason \/ m.graveDefectOfDiscretionOfJudgment \/
    m.cannotAssumeEssentialMarriageObligations

def MarriageCapacityByCanon1095 (m : MarriagePreparation) : Prop :=
  Not (IncapacityByCanon1095 m)

def MinimumMarriageKnowledgeByCanon1096p1 (m : MarriagePreparation) : Prop :=
  m.knowsMarriageIsPermanentPartnership /\ m.knowsMarriageIsOrderedToProcreation

def IgnoranceAfterPubertyByCanon1096p2 (m : MarriagePreparation) : Prop :=
  m.afterPuberty -> Not m.ignoranceOfMarriageNature

def ErrorAboutPersonByCanon1097p1 (m : MarriagePreparation) : Prop :=
  m.errorAboutPerson -> m.marriageInvalid

def ErrorAboutQualityByCanon1097p2 (m : MarriagePreparation) : Prop :=
  (m.errorAboutQuality /\ Not m.qualityDirectlyAndPrincipallyIntended) ->
    Not m.marriageInvalid

def DolusByCanon1098 (m : MarriagePreparation) : Prop :=
  (m.deceivedByDolusToObtainConsent /\
    m.otherPartyQualityGravelyPerturbsConjugalLife) -> m.marriageInvalid

def EssentialPropertyErrorByCanon1099 (m : MarriagePreparation) : Prop :=
  (m.errorAboutUnityIndissolubilityOrSacramentalDignity /\
    Not m.errorDeterminesWill) -> Not m.consentVitiated

def NullityKnowledgeByCanon1100 (m : MarriagePreparation) : Prop :=
  m.knowledgeOrOpinionOfNullity -> Not m.consentExcludedByNullityKnowledge

def InternalConsentPresumptionByCanon1101p1 (m : MarriagePreparation) : Prop :=
  m.wordsOrSignsUsedAtCelebration -> m.internalConsentConformsToWordsOrSigns

def PositiveExclusionByCanon1101p2 (m : MarriagePreparation) : Prop :=
  (m.positivelyExcludesMarriage \/ m.positivelyExcludesEssentialElement \/
    m.positivelyExcludesEssentialProperty) -> m.marriageInvalid

def FutureConditionByCanon1102p1 (m : MarriagePreparation) : Prop :=
  m.futureConditionAttached -> m.marriageInvalid

def PastOrPresentConditionByCanon1102p2 (m : MarriagePreparation) : Prop :=
  m.pastOrPresentConditionAttached ->
    ((m.conditionSubjectExists -> m.marriageValid) /\
      (Not m.conditionSubjectExists -> Not m.marriageValid))

def ConditionLiceityByCanon1102p3 (m : MarriagePreparation) : Prop :=
  m.pastOrPresentConditionAttached -> m.writtenOrdinaryPermissionForCondition

def ForceOrFearByCanon1103 (m : MarriagePreparation) : Prop :=
  (m.externalForceOrGraveFear /\ m.compelledToChooseMarriageToEscape) ->
    m.marriageInvalid

def PresenceByCanon1104p1 (f : MarriageFormDiscipline) : Prop :=
  f.partiesPresentTogetherInPersonOrByProxy

def ConsentExpressionByCanon1104p2 (f : MarriageFormDiscipline) : Prop :=
  (Not f.cannotSpeak -> f.consentExpressedInWords) /\
    (f.cannotSpeak -> f.consentExpressedByEquivalentSigns)

def ProxyMandateByCanon1105p1 (f : MarriageFormDiscipline) : Prop :=
  f.specialMandateForSpecificPerson /\ f.proxyDesignatedByMandator /\
    f.proxyActsPersonally

def ProxyMandateFormByCanon1105p2 (f : MarriageFormDiscipline) : Prop :=
  f.mandateSignedByMandator /\
    (f.mandateSignedByPastorOrdinaryOrDelegatedPriest \/
      f.twoWitnessesSignMandate \/ f.mandateIsCivillyAuthentic)

def ProxyMandateWritingIncapacityByCanon1105p3 (f : MarriageFormDiscipline) : Prop :=
  f.mandatorCannotWrite ->
    (f.incapacityNotedInMandate /\ f.additionalWitnessSignsMandate)

def ProxyMandateRevocationByCanon1105p4 (f : MarriageFormDiscipline) : Prop :=
  (f.mandateRevokedBeforeProxyContract \/ f.mandatorBecameAmentBeforeProxyContract) ->
    f.marriageInvalid

def OrdinaryMarriageFormByCanon1108p1 (f : MarriageFormDiscipline) : Prop :=
  f.assistantIsCompetentUnderCanon1108 /\ f.assistantAssistsMarriage /\ f.twoWitnessesPresent

def LocalOrdinaryOrPastorAssistanceByCanon1109 (f : MarriageFormDiscipline) : Prop :=
  f.assistantNotRestrictedByCanon1109 /\ f.assistantActsByOfficeWithinTerritory /\
    f.atLeastOnePartyLatinRite

def EasternMarriagePriestOnlyByCanon1108p3 (f : MarriageFormDiscipline) : Prop :=
  f.onlyPriestAssistsEasternOrMixedEasternMarriage

def MarriageInterpreterByCanon1106 (f : MarriageFormDiscipline) : Prop :=
  f.interpreterUsedAtMarriage -> f.pastorKnowsInterpreterTrustworthy

def AssistantMeaningByCanon1108p2 (f : MarriageFormDiscipline) : Prop :=
  f.marriageAssistantPresent /\ f.assistantElicitsConsent /\ f.assistantReceivesConsentInNameOfChurch

def PersonalAssistantTerritoryByCanon1110 (f : MarriageFormDiscipline) : Prop :=
  f.personalOrdinaryOrPastorWithinTerritory /\ f.atLeastOneSpouseSubjectWithinTerritory

def DelegatedAssistantByCanon1111p1 (f : MarriageFormDiscipline) : Prop :=
  f.delegatingOrdinaryOrPastorValidlyInOffice /\ f.delegateIsPriestOrDeacon /\ f.delegationWithinTerritory

def DelegationFormByCanon1111p2 (f : MarriageFormDiscipline) : Prop :=
  f.namedDelegateExpresslyIdentified /\
    (f.specialDelegationForSpecificMarriage \/ f.generalDelegationInWriting)

def LayAssistantDelegationByCanon1112p1 (f : MarriageFormDiscipline) : Prop :=
  f.noPriestOrDeaconAvailableForLayDelegation /\ f.conferenceHasFavorableVoteForLayDelegation /\
    f.holySeeLicenseForLayDelegation

def LayAssistantQualificationByCanon1112p2 (f : MarriageFormDiscipline) : Prop :=
  f.layDelegateSuitableAndAbleToInstruct /\ f.layDelegateCanCelebrateLiturgyProperly

def SpecialDelegationInvestigationByCanon1113 (f : MarriageFormDiscipline) : Prop :=
  f.specialDelegateHasCheckedFreedomOfState

def AssistantLiceityByCanon1114 (f : MarriageFormDiscipline) : Prop :=
  f.assistantHasVerifiedFreeState /\ f.generalDelegateHasPastorLicenseIfPossible

def MarriagePlaceByCanon1115 (f : MarriageFormDiscipline) : Prop :=
  (f.partyHasDomicileOrQuasiDomicileOrMonthResidence \/ f.vagusPartyActuallyResidesInParish) \/
    f.properOrdinaryOrPastorPermissionForOtherParish

def EmergencyMarriageAssistanceByCanon1116p2 (f : MarriageFormDiscipline) : Prop :=
  f.priestOrDeaconAvailableToAttendEmergencyMarriage -> f.priestOrDeaconCalledToWitnessEmergencyMarriage

def WitnessOnlyMarriageByCanon1116p1 (f : MarriageFormDiscipline) : Prop :=
  f.competentAssistantCannotBePresentOrApproached /\ f.trueMarriageIntended /\
    f.twoWitnessesPresent /\ (f.dangerOfDeath \/ f.foreseeableContinuationForOneMonth)

def EasternMarriageFacultyByCanon1116p3 (f : MarriageFormDiscipline) : Prop :=
  (f.ordinaryGrantsPriestFacultyForEasternMarriage /\
    f.easternChurchWithoutFullCommunionRequestsMarriage /\ f.noValidityOrLiceityObstacle) /\
    f.priestNotifiesNonCatholicAuthorityIfPrudent

def CanonicalFormByCanon1117Archive (f : MarriageFormDiscipline) : Prop :=
  f.marriageHasCatholicBaptizedOrReceivedParty -> f.canonicalFormRequirementAppliesInArchiveVersion

def CanonicalFormByCanon1117RegisteredVersion (f : MarriageFormDiscipline) : Prop :=
  f.marriageHasCatholicBaptizedOrReceivedParty -> f.canonicalFormRequirementAppliesInRegisteredAmendedVersion

def MarriagePlaceByCanon1118 (f : MarriageFollowupDiscipline) : Prop :=
  (f.bothPartiesCatholicOrOneCatholicAndOtherBaptized ->
    (f.celebrationInParishChurch \/ (f.celebrationElsewhereInChurchOrOratory /\ f.ordinaryLicensedChurchOrOratory))) /\
    (f.catholicAndUnbaptizedPair -> f.ordinaryPermittedSuitableOtherPlace)

def CatholicOrMixedBaptizedMarriagePlaceByCanon1118p1 (f : MarriageFollowupDiscipline) : Prop :=
  f.bothPartiesCatholicOrOneCatholicAndOtherBaptized ->
    (f.celebrationInParishChurch \/ (f.celebrationElsewhereInChurchOrOratory /\ f.ordinaryLicensedChurchOrOratory))

def OtherSuitableMarriagePlaceByCanon1118p2 (f : MarriageFollowupDiscipline) : Prop :=
  f.ordinaryPermittedSuitableOtherPlace /\ f.suitableOtherPlace

def DisparityOfCultMarriagePlaceByCanon1118p3 (f : MarriageFollowupDiscipline) : Prop :=
  f.catholicAndUnbaptizedPair ->
    (f.celebrationInParishChurch \/ f.celebrationElsewhereInChurchOrOratory \/ f.suitableOtherPlace)

def MarriageRiteByCanon1119 (f : MarriageFollowupDiscipline) : Prop :=
  f.celebrationUsesApprovedLiturgicalRiteOrLegitimateCustom

def AdaptedMarriageRiteByCanon1120 (f : MarriageFollowupDiscipline) : Prop :=
  f.conferenceMarriageRiteRecognizedByHolySee /\ f.conferenceRiteAdaptedToChristianizedLocalCustom /\
    f.assistantReceivesConsentAccordingToCanonicalForm

def MarriageRegisterByCanon1121p1 (f : MarriageFollowupDiscipline) : Prop :=
  f.marriageRegisterRecordsSpousesAssistantWitnessesPlaceDate

def EmergencyMarriageNoticeByCanon1121p2 (f : MarriageFollowupDiscipline) : Prop :=
  (f.emergencyPriestOrDeaconReportsMarriage \/ f.emergencyWitnessesReportMarriage) /\
    f.marriageReportedPromptlyToPastorOrOrdinary

def FormDispensationRegisterByCanon1121p3 (f : MarriageFollowupDiscipline) : Prop :=
  f.canonicalFormDispensationGranted -> f.dispensationAndCelebrationEnteredInMarriageRegister

def BaptismRegisterByCanon1122 (f : MarriageFollowupDiscipline) : Prop :=
  f.marriageEnteredInBaptismalRegisters /\ f.marriageNoticeSentToBaptismParish

def MarriageStatusUpdateByCanon1123 (f : MarriageFollowupDiscipline) : Prop :=
  (f.marriageConvalidatedForExternalForum \/ f.marriageDeclaredNull \/
    f.marriageDissolvedLegitimatelyOtherThanByDeath) -> f.subsequentStatusChangeEnteredInMarriageRegister

def MixedMarriageLicenseByCanon1125 (f : MarriageFollowupDiscipline) : Prop :=
  (f.onePartyCatholicAndOtherBaptizedNonCatholic /\ f.justAndReasonableCauseForMixedMarriagePermission) ->
    (f.localOrdinaryGrantsMixedMarriageLicense /\ f.catholicPartyPromisesAvoidFaithLossAndCatholicUpbringing /\
      f.nonCatholicPartyInformedOfCatholicPromise /\
      f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded)

def MixedMarriagePermissionByCanon1124 (f : MarriageFollowupDiscipline) : Prop :=
  (f.twoBaptizedPersons /\ f.onePartyCatholicOrReceived /\ f.otherPartyNonFullCommunion) ->
    f.expressPermissionFromCompetentAuthority

def MixedMarriageCauseByCanon1125main (f : MarriageFollowupDiscipline) : Prop :=
  f.onePartyCatholicAndOtherBaptizedNonCatholic -> f.justAndReasonableCauseForMixedMarriagePermission

def CatholicPromiseByCanon1125maini1 (f : MarriageFollowupDiscipline) : Prop :=
  f.catholicPartyPromisesAvoidFaithLossAndCatholicUpbringing

def NoticeOfPromiseByCanon1125maini2 (f : MarriageFollowupDiscipline) : Prop :=
  f.nonCatholicPartyInformedOfCatholicPromise

def InstructionByCanon1125maini3 (f : MarriageFollowupDiscipline) : Prop :=
  f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded

def MixedPromiseProcedureByCanon1126 (f : MarriageFollowupDiscipline) : Prop :=
  f.conferenceSetsPromiseAndDeclarationMethod

def MixedFormDispensationByCanon1127p2 (f : MarriageFollowupDiscipline) : Prop :=
  f.marriageFormDifficultyIsGrave ->
    (f.localOrdinaryDispensesCanonicalFormCaseByCase /\ f.otherOrdinaryConsultedForFormDispensation)

def MixedMarriageFormByCanon1127p1 (f : MarriageFollowupDiscipline) : Prop :=
  f.mixedMarriageUsesCanon1108Form /\
    (f.easternRiteNonCatholicParty ->
      (f.canonicalFormObservedForLiceity /\ f.sacredMinisterPresentForValidity /\
        f.otherLegalRequirementsObserved))

def DoubleReligiousCeremonyByCanon1127p3 (f : MarriageFollowupDiscipline) : Prop :=
  f.secondReligiousConsentCeremonyOccurs -> f.secondCeremonyIsForbidden

def MixedMarriagePastoralCareByCanon1128 (f : MarriageFollowupDiscipline) : Prop :=
  f.spiritualAidProvidedToCatholicSpouseAndChildren /\ f.mixedSpousesSupportedInFamilyLife

def DisparityWorshipPastoralCareByCanon1129 (f : MarriageFollowupDiscipline) : Prop :=
  f.spiritualAidProvidedToCatholicSpouseAndChildren /\ f.mixedSpousesSupportedInFamilyLife

def SecretMarriageByCanon1130 (f : MarriageFollowupDiscipline) : Prop :=
  f.graveAndUrgentCauseForSecretMarriage -> f.ordinaryPermitsSecretMarriage

def SecretMarriageProcessByCanon1131 (f : MarriageFollowupDiscipline) : Prop :=
  f.investigationDoneSecretly /\ f.secretMaintainedByOrdinaryAssistantWitnessesAndSpouses

def SecretMarriageInvestigationByCanon1131maini1 (f : MarriageFollowupDiscipline) : Prop :=
  f.investigationDoneSecretly

def SecretMarriageSecrecyByCanon1131maini2 (f : MarriageFollowupDiscipline) : Prop :=
  f.secretMaintainedByOrdinaryAssistantWitnessesAndSpouses

def SecretDutyExceptionByCanon1132 (f : MarriageFollowupDiscipline) : Prop :=
  f.graveScandalOrInjuryThreatensMarriageSanctity -> f.secretDutyCeasesByLawfulNotification

def SecretMarriageRegisterByCanon1133 (f : MarriageFollowupDiscipline) : Prop :=
  f.secretMarriageEnteredInSecretCurialRegister

def SpousalBondByCanon1134 (f : MarriageFollowupDiscipline) : Prop :=
  f.validMarriageCreatesPerpetualExclusiveBond /\ f.christianMarriageStrengthensSpousesForStateDuties

def EqualSpousalRightsByCanon1135 (f : MarriageFollowupDiscipline) : Prop :=
  f.spousesHaveEqualRightsAndDutiesInLifePartnership

def ParentalEducationDutyByCanon1136 (f : MarriageFollowupDiscipline) : Prop :=
  f.parentsProvidePhysicalSocialCulturalMoralReligiousEducation

def RatumConsummatumByCanon1141 (d : MarriageDissolutionDiscipline) : Prop :=
  d.ratifiedAndConsummated ->
    (d.deathOccurred \/ (Not d.humanPowerDissolution /\ Not d.otherCauseDissolution))

def PontificalDissolutionByCanon1142 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.nonConsummatedBaptizedOrMixed /\ d.justCauseForPontiffDissolution /\
    d.petitionByOneOrBothParties) -> d.pontiffDissolutionGranted

def PaulinePrivilegeByCanon1143p1 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.bothPartiesNonBaptized /\ d.convertedPartyReceivedBaptism /\ d.newMarriageContracted /\
    d.nonBaptizedPartyDeparts) -> d.paulinePrivilegeDissolvesMarriage

def PaulineDepartureByCanon1143p2 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.doesNotWishBaptism \/ d.doesNotWishPeacefulCohabitation) /\
    Not d.convertedPartyCausedJustDeparture

def PaulineInterrogationByCanon1144p1 (d : MarriageDissolutionDiscipline) : Prop :=
  d.interrogationDone -> (d.questionedAboutBaptism /\ d.questionedAboutPeacefulCohabitation)

def PaulineInterrogationExceptionByCanon1144p2 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.interrogationDone ->
    (d.interrogationAfterBaptism \/
      (d.interrogationBeforeBaptism /\ d.graveCauseForPreBaptismException /\
        d.ordinaryPermitsPreBaptismInterrogation))) /\
    (d.ordinaryDispensesInterrogation ->
      (d.graveCauseForPreBaptismException /\ d.processShowsInterrogationImpossibleOrUseless /\
        (d.dispensationBeforeBaptism \/ d.dispensationAfterBaptism)))

def PaulineInterrogationAuthorityByCanon1145p1 (d : MarriageDissolutionDiscipline) : Prop :=
  d.ordinaryOfConvertedPartyActs ->
    (d.responsePeriodGrantedIfRequested /\ d.silenceWarnedAsNegative)

def PrivatePaulineInterrogationByCanon1145p2 (d : MarriageDissolutionDiscipline) : Prop :=
  d.prescribedFormCannotBeObserved -> d.privateInterrogationDone

def ExternalPaulineRecordByCanon1145p3 (d : MarriageDissolutionDiscipline) : Prop :=
  d.interrogationDone -> d.externalForumRecordsInterrogationAndOutcome

def PaulineNewMarriageRightByCanon1146 (d : MarriageDissolutionDiscipline) : Prop :=
  d.rightToNewMarriage /\ d.newPartnerIsCatholic

def PaulineNewMarriageByCanon1146maini1 (d : MarriageDissolutionDiscipline) : Prop :=
  d.interrogationNegativeOrLegitimateOmission -> d.rightToNewMarriage

def PaulineNewMarriageByCanon1146maini2 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.initialPeacefulCohabitation /\ d.laterDepartureWithoutJustCause) -> d.rightToNewMarriage

def PaulineNonCatholicMarriageByCanon1147 (d : MarriageDissolutionDiscipline) : Prop :=
  d.graveCauseForNonCatholicPartner ->
    (d.ordinaryAllowsNonCatholicPartner /\ d.mixedMarriageNormsObserved)

def MultipleSpouseBaptismByCanon1148p1 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.multipleNonBaptizedSpouses /\ d.baptizedInCatholicChurch /\
    d.hardToRemainWithFirstSpouse) -> d.oneSpouseRetainedOthersDismissed

def MultipleSpouseFormByCanon1148p2 (d : MarriageDissolutionDiscipline) : Prop :=
  d.oneSpouseRetainedOthersDismissed ->
    (d.postBaptismMarriageUsesLegitimateForm /\ d.otherLawAndMixedMarriageNormsObserved)

def DismissedSpouseSupportByCanon1148p3 (d : MarriageDissolutionDiscipline) : Prop :=
  d.oneSpouseRetainedOthersDismissed -> d.dismissedSpousesSupported

def CaptivityMarriageByCanon1149 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.captivityOrPersecution /\ d.cannotRestoreCohabitation /\
    d.otherPartyMayHaveReceivedBaptism) ->
      (d.newMarriageAfterCaptivity /\ d.prescriptOfCanon1141Preserved)

def FavorOfFaithByCanon1150 (d : MarriageDissolutionDiscipline) : Prop :=
  d.doubtfulFaithCase -> d.favorOfFaithLawApplied

def CommonLifeDutyByCanon1151 (d : MarriageDissolutionDiscipline) : Prop :=
  d.commonLifePreserved \/ d.legitimateCauseExcusesSeparation

def AdulterySeparationByCanon1152p1 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.adulteryOccurred /\ d.innocentSpouseDidNotCondone /\
    Not d.innocentSpouseConsentedCausedOrAlsoCommittedAdultery) ->
      d.rightToSeverConjugalLife

def TacitCondonationByCanon1152p2 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.maritalRelationsAfterCertainty \/ d.sixMonthsCohabitationWithoutRecourse) ->
    d.tacitCondonationEstablished

def SeparationCauseByCanon1152p3 (d : MarriageDissolutionDiscipline) : Prop :=
  d.voluntarySeparation ->
    (d.separationCauseIntroducedWithinSixMonths /\ d.competentAuthorityInvestigatedAndCounseled)

def GraveDangerSeparationByCanon1153p1 (d : MarriageDissolutionDiscipline) : Prop :=
  (d.graveMentalOrPhysicalDanger \/ d.commonLifeTooDifficult) ->
    (d.separationByOrdinaryDecree \/ (d.dangerInDelay /\ d.separationBySpouseAuthority))

def RestoredCommonLifeByCanon1153p2 (d : MarriageDissolutionDiscipline) : Prop :=
  d.causeOfSeparationCeased -> (d.commonLifeRestored \/ d.authorityEstablishedContinuedSeparation)

def DirimentConvalidationByCanon1156p1 (c : MarriageConvalidationDiscipline) : Prop :=
  c.dirimentImpedimentExists -> (c.impedimentCeasedOrDispensed /\ c.consciousPartyRenewsConsent)

def ConvalidationRenewalDutyByCanon1156p2 (c : MarriageConvalidationDiscipline) : Prop :=
  (c.initialConsentGiven /\ c.initialConsentNotRevoked) -> c.renewalRequiredForValidity

def NewConsentActByCanon1157 (c : MarriageConvalidationDiscipline) : Prop :=
  c.renewalIsNewActOfWill /\ c.renewingPartyKnowsOrThinksMarriageNull

def PublicImpedimentConvalidationByCanon1158p1 (c : MarriageConvalidationDiscipline) : Prop :=
  c.publicImpediment -> c.bothPartiesRenewInCanonicalForm

def UnprovableImpedimentConvalidationByCanon1158p2 (c : MarriageConvalidationDiscipline) : Prop :=
  (c.impedimentCannotBeProven ->
    (c.consciousPartyRenewsPrivatelyAndSecretly /\ c.otherPartyPerseveresInConsent)) /\
    (c.bothPartiesKnowImpediment -> c.bothPartiesRenewConsent)

def ConsentDefectConvalidationByCanon1159p1 (c : MarriageConvalidationDiscipline) : Prop :=
  c.defectOfConsentExists -> (c.nonConsentingPartyNowConsents /\ c.otherConsentPerseveres)

def UnprovableConsentDefectByCanon1159p2 (c : MarriageConvalidationDiscipline) : Prop :=
  c.consentDefectCannotBeProven -> c.consciousPartyRenewsPrivatelyAndSecretly

def ProvableConsentDefectByCanon1159p3 (c : MarriageConvalidationDiscipline) : Prop :=
  c.consentDefectCanBeProven -> c.canonicalFormUsedForRenewal

def FormDefectConvalidationByCanon1160 (c : MarriageConvalidationDiscipline) : Prop :=
  c.formDefectExists -> c.marriageContractedAnewInCanonicalForm

def RadicalSanationByCanon1161p1 (c : MarriageConvalidationDiscipline) : Prop :=
  c.competentAuthorityGrantsSanation /\ c.sanationWithoutRenewalOfConsent /\
    (c.dirimentImpedimentExists -> c.impedimentDispensedForSanation) /\
    (c.formDefectExists -> c.canonicalFormDispensedForSanation) /\ c.canonicalEffectsRetroactive

def RadicalSanationTimingByCanon1161p2 (c : MarriageConvalidationDiscipline) : Prop :=
  c.sanationGrantedAtMomentOfFavor /\
    (Not c.otherProvisionExcludesRetroactivity -> c.canonicalEffectsRetroactive)

def RadicalSanationPerseveranceByCanon1161p3 (c : MarriageConvalidationDiscipline) : Prop :=
  c.competentAuthorityGrantsSanation -> c.partiesProbablyWishToPersevere

def SanationConsentBarByCanon1162p1 (c : MarriageConvalidationDiscipline) : Prop :=
  (c.consentLackingFromBeginning \/ c.consentRevokedAfterBeginning) ->
    Not c.competentAuthorityGrantsSanation

def LaterConsentSanationByCanon1162p2 (c : MarriageConvalidationDiscipline) : Prop :=
  (c.consentLackingFromBeginning /\ c.consentGivenAfterBeginning) -> c.sanationFromLaterConsentMoment

def SanationPerseveringConsentByCanon1163p1 (c : MarriageConvalidationDiscipline) : Prop :=
  (c.dirimentImpedimentExists \/ c.formDefectExists) -> c.bothConsentsPersevere

def NaturalDivineSanationByCanon1163p2 (c : MarriageConvalidationDiscipline) : Prop :=
  c.naturalOrDivineImpediment -> c.naturalOrDivineImpedimentCeased

def GraveCauseSanationByCanon1164 (c : MarriageConvalidationDiscipline) : Prop :=
  c.competentAuthorityGrantsSanation -> c.graveCauseForSanation

def ApostolicSanationByCanon1165p1 (c : MarriageConvalidationDiscipline) : Prop :=
  c.apostolicSeeCanGrantSanation

def DiocesanSanationByCanon1165p2 (c : MarriageConvalidationDiscipline) : Prop :=
  c.diocesanBishopCanGrantSanation ->
    (c.individualCase /\ c.mixedMarriageConditionsFulfilled /\
      Not c.dispensationReservedToApostolicSee /\
      (Not c.naturalOrDivineImpediment \/ c.naturalOrDivineImpedimentCeased))

theorem canon1074_public_impediment_is_provable_externally
    (m : MarriagePreparation) (h : PublicImpedimentByCanon1074 m) :
    m.impedimentCanBeProvedInExternalForum := h

theorem canon1075_supreme_authority_has_distinct_divine_and_ecclesiastical_roles
    (m : MarriagePreparation) (h : SupremeImpedimentAuthorityByCanon1075 m) :
    m.supremeAuthorityAuthenticallyDeclaresDivineMarriageProhibition /\
      m.supremeAuthorityEstablishesAdditionalBaptizedImpediments := h

theorem canon1075p1_divine_marriage_prohibitions_are_authentically_declared_by_supreme_authority
    (m : MarriagePreparation) (h : DivineProhibitionDeclarationByCanon1075p1 m) :
    m.supremeAuthorityAuthenticallyDeclaresDivineMarriageProhibition := h

theorem canon1075p2_only_supreme_authority_establishes_other_baptized_impediments
    (m : MarriagePreparation) (h : NewBaptizedImpedimentByCanon1075p2 m) :
    m.supremeAuthorityEstablishesAdditionalBaptizedImpediments := h

theorem canon1076_custom_cannot_introduce_or_contradict_impediment
    (m : MarriagePreparation) (h : CustomCannotCreateImpedimentByCanon1076 m)
    (custom : m.customIntroducesNewImpediment \/ m.customContradictsExistingImpediment) :
    m.customImpedimentRejected := h custom

theorem canon1077p1_ordinary_prohibition_is_temporary_and_grave_cause_limited
    (m : MarriagePreparation) (h : TemporaryMarriageProhibitionByCanon1077p1 m) :
    m.ordinaryHasTerritorialOrPersonalSubject /\ m.graveCauseForTemporaryMarriageProhibition /\
      m.prohibitionLimitedToCauseDuration := h

theorem canon1077p2_only_supreme_authority_adds_diriment_clause
    (m : MarriagePreparation) (h : DirimentClauseAuthorityByCanon1077p2 m) :
    m.supremeAuthorityAddsDirimentClauseToProhibition := h

theorem canon1078p1_ordinary_dispensing_power_excludes_reserved_impediments
    (m : MarriagePreparation) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (dispenses : m.localOrdinaryDispensesEcclesiasticalImpediment) :
    Not m.impedimentReservedToApostolicSee := h dispenses

theorem canon1078p2i1_orders_and_pontifical_vows_are_reserved
    (m : MarriagePreparation) (h : ReservedImpedimentByCanon1078p2i1 m) :
    m.impedimentFromSacredOrderOrPontificalPerpetualVow := h

theorem canon1078p2i2_crime_impediment_is_reserved
    (m : MarriagePreparation) (h : ReservedImpedimentByCanon1078p2i2 m) :
    m.impedimentOfCrimeCanon1090 := h

theorem canon1078p3_direct_and_second_degree_consanguinity_are_not_dispensed
    (m : MarriagePreparation) (h : NonDispensableConsanguinityByCanon1078p3 m)
    (kinship : m.consanguinityDirectLine \/ m.consanguinityCollateralSecondDegree) :
    Not m.dispensationFromConsanguinityGranted := h kinship

theorem canon1081_external_dispensation_is_reported_and_registered
    (m : MarriagePreparation) (h : DispensationRecordByCanon1081 m) :
    m.dispensationReportedToLocalOrdinary /\ m.dispensationEnteredInMarriageRegister := h

theorem canon1082_internal_forum_occult_dispensation_uses_secret_register
    (m : MarriagePreparation) (h : InternalForumDispensationRecordByCanon1082 m)
    (internal : m.internalForumOccultDispensation) : m.internalDispensationEnteredInSecretCurialRegister := h internal

theorem canon1083p1_minimum_age_thresholds_are_separate_by_sex
    (m : MarriagePreparation) (h : MarriageAgeByCanon1083p1 m) :
    m.malePartyAge >= 16 /\ m.femalePartyAge >= 14 := h

theorem canon1083p2_conference_higher_age_is_a_liceity_rule
    (m : MarriagePreparation) (h : HigherMarriageAgeByCanon1083p2 m)
    (higher : m.conferenceSetsHigherLicitnessMarriageAge) : m.partiesMeetHigherConferenceAge := h higher

theorem canon1091p1_direct_blood_kinship_uses_validated_genealogy
    (k : MarriageKinshipAssessment) (h : DirectConsanguinityByCanon1091p1 k) :
    ∃ degree : Nat,
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree := h

theorem canon1091p2_collateral_blood_kinship_is_explicitly_classified
    (k : MarriageKinshipAssessment) (h : CollateralConsanguinityByCanon1091p2 k) :
    ∃ degree : Nat,
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree /\ degree ≤ 4 := h

theorem canon1091p3_repeated_cause_does_not_multiply_consanguinity
    (k : MarriageKinshipAssessment) (h : ConsanguinityCountByCanon1091p3 k) :
    k.repeatedSameConsanguinityCause -> k.consanguinityImpedimentNotMultiplied := h

theorem canon1091p4_direct_or_second_degree_doubt_blocks_permission
    (k : MarriageKinshipAssessment) (h : ConsanguinityDoubtByCanon1091p4 k) :
    (k.doubtDirectBloodRelation \/ k.doubtSecondDegreeCollateralRelation) ->
      Not k.marriagePermittedDespiteConsanguinityDoubt := h

theorem canon1092_affinity_is_derived_from_marriage_and_direct_line
    (k : MarriageKinshipAssessment) (h : DirectAffinityByCanon1092 k) :
    k.affinityInDirectLine /\ k.validMarriageProducesAffinity := h

theorem canon1093_public_honesty_has_two_sources_and_direct_line_scope
    (k : MarriageKinshipAssessment) (h : PublicHonestyByCanon1093 k) :
    (k.publicHonestyFromInvalidMarriageAndCommonLife \/ k.publicOrNotoriousConcubinage) /\
      k.publicHonestyFirstDegreeDirectRelation := h

theorem canon1094_legal_adoption_relation_has_direct_or_second_collateral_scope
    (k : MarriageKinshipAssessment) (h : AdoptionKinshipByCanon1094 k) :
    k.legalAdoptionDirectOrSecondCollateralRelation := h

theorem canon1106_marriage_interpreter_must_be_trustworthy_to_assisting_pastor
    (f : MarriageFormDiscipline) (h : MarriageInterpreterByCanon1106 f)
    (usesInterpreter : f.interpreterUsedAtMarriage) : f.pastorKnowsInterpreterTrustworthy := h usesInterpreter

theorem canon1108p2_assistant_elicits_and_receives_consent_in_name_of_church
    (f : MarriageFormDiscipline) (h : AssistantMeaningByCanon1108p2 f) :
    f.marriageAssistantPresent /\ f.assistantElicitsConsent /\ f.assistantReceivesConsentInNameOfChurch := h

theorem canon1110_personal_ordinary_or_pastor_needs_subject_within_territory
    (f : MarriageFormDiscipline) (h : PersonalAssistantTerritoryByCanon1110 f) :
    f.personalOrdinaryOrPastorWithinTerritory /\ f.atLeastOneSpouseSubjectWithinTerritory := h

theorem canon1111p1_office_holder_delegates_priest_or_deacon_within_territory
    (f : MarriageFormDiscipline) (h : DelegatedAssistantByCanon1111p1 f) :
    f.delegatingOrdinaryOrPastorValidlyInOffice /\ f.delegateIsPriestOrDeacon /\ f.delegationWithinTerritory := h

theorem canon1111p2_delegation_is_personal_and_special_or_written_general
    (f : MarriageFormDiscipline) (h : DelegationFormByCanon1111p2 f) :
    f.namedDelegateExpresslyIdentified /\
      (f.specialDelegationForSpecificMarriage \/ f.generalDelegationInWriting) := h

theorem canon1112p1_lay_assistant_requires_clerical_scarcity_votes_and_holy_see_license
    (f : MarriageFormDiscipline) (h : LayAssistantDelegationByCanon1112p1 f) :
    f.noPriestOrDeaconAvailableForLayDelegation /\ f.conferenceHasFavorableVoteForLayDelegation /\
      f.holySeeLicenseForLayDelegation := h

theorem canon1112p2_lay_assistant_is_suitable_and_able_to_instruct_and_celebrate
    (f : MarriageFormDiscipline) (h : LayAssistantQualificationByCanon1112p2 f) :
    f.layDelegateSuitableAndAbleToInstruct /\ f.layDelegateCanCelebrateLiturgyProperly := h

theorem canon1113_special_delegation_follows_free_state_investigation
    (f : MarriageFormDiscipline) (h : SpecialDelegationInvestigationByCanon1113 f) :
    f.specialDelegateHasCheckedFreedomOfState := h

theorem canon1114_assistant_checks_free_state_and_general_delegation_license
    (f : MarriageFormDiscipline) (h : AssistantLiceityByCanon1114 f) :
    f.assistantHasVerifiedFreeState /\ f.generalDelegateHasPastorLicenseIfPossible := h

theorem canon1115_marriage_uses_residential_parish_or_proper_permission
    (f : MarriageFormDiscipline) (h : MarriagePlaceByCanon1115 f) :
    (f.partyHasDomicileOrQuasiDomicileOrMonthResidence \/ f.vagusPartyActuallyResidesInParish) \/
      f.properOrdinaryOrPastorPermissionForOtherParish := h

theorem canon1116p2_available_cleric_is_called_to_emergency_witness_marriage
    (f : MarriageFormDiscipline) (h : EmergencyMarriageAssistanceByCanon1116p2 f)
    (available : f.priestOrDeaconAvailableToAttendEmergencyMarriage) :
    f.priestOrDeaconCalledToWitnessEmergencyMarriage := h available

theorem canon1118_place_of_marriage_tracks_baptism_and_authorized_venue
    (f : MarriageFollowupDiscipline) (h : MarriagePlaceByCanon1118 f) :
    (f.bothPartiesCatholicOrOneCatholicAndOtherBaptized ->
      (f.celebrationInParishChurch \/ (f.celebrationElsewhereInChurchOrOratory /\ f.ordinaryLicensedChurchOrOratory))) /\
    (f.catholicAndUnbaptizedPair -> f.ordinaryPermittedSuitableOtherPlace) := h

theorem canon1118p1_catholic_or_baptized_mixed_marriage_uses_parish_or_licensed_church
    (f : MarriageFollowupDiscipline) (h : CatholicOrMixedBaptizedMarriagePlaceByCanon1118p1 f)
    (parties : f.bothPartiesCatholicOrOneCatholicAndOtherBaptized) :
    f.celebrationInParishChurch \/ (f.celebrationElsewhereInChurchOrOratory /\ f.ordinaryLicensedChurchOrOratory) := h parties

theorem canon1118p2_ordinary_may_permit_other_suitable_place
    (f : MarriageFollowupDiscipline) (h : OtherSuitableMarriagePlaceByCanon1118p2 f) :
    f.ordinaryPermittedSuitableOtherPlace /\ f.suitableOtherPlace := h

theorem canon1118p3_disparity_marriage_may_use_church_or_suitable_place
    (f : MarriageFollowupDiscipline) (h : DisparityOfCultMarriagePlaceByCanon1118p3 f)
    (disparity : f.catholicAndUnbaptizedPair) :
    f.celebrationInParishChurch \/ f.celebrationElsewhereInChurchOrOratory \/ f.suitableOtherPlace := h disparity

theorem canon1119_approved_rite_or_legitimate_custom_is_observed
    (f : MarriageFollowupDiscipline) (h : MarriageRiteByCanon1119 f) :
    f.celebrationUsesApprovedLiturgicalRiteOrLegitimateCustom := h

theorem canon1120_conference_rite_requires_holy_see_recognition_and_preserves_form
    (f : MarriageFollowupDiscipline) (h : AdaptedMarriageRiteByCanon1120 f) :
    f.conferenceMarriageRiteRecognizedByHolySee /\ f.conferenceRiteAdaptedToChristianizedLocalCustom /\
      f.assistantReceivesConsentAccordingToCanonicalForm := h

theorem canon1121p1_marriage_register_records_parties_minister_witnesses_place_and_date
    (f : MarriageFollowupDiscipline) (h : MarriageRegisterByCanon1121p1 f) :
    f.marriageRegisterRecordsSpousesAssistantWitnessesPlaceDate := h

theorem canon1121p2_emergency_marriage_is_promptly_reported_by_cleric_or_witnesses
    (f : MarriageFollowupDiscipline) (h : EmergencyMarriageNoticeByCanon1121p2 f) :
    (f.emergencyPriestOrDeaconReportsMarriage \/ f.emergencyWitnessesReportMarriage) /\
      f.marriageReportedPromptlyToPastorOrOrdinary := h

theorem canon1121p3_form_dispensation_and_celebration_are_registered
    (f : MarriageFollowupDiscipline) (h : FormDispensationRegisterByCanon1121p3 f)
    (dispensed : f.canonicalFormDispensationGranted) : f.dispensationAndCelebrationEnteredInMarriageRegister := h dispensed

theorem canon1122_marriage_is_entered_or_notified_in_baptism_records
    (f : MarriageFollowupDiscipline) (h : BaptismRegisterByCanon1122 f) :
    f.marriageEnteredInBaptismalRegisters /\ f.marriageNoticeSentToBaptismParish := h

theorem canon1123_external_status_change_is_noted_in_marriage_register
    (f : MarriageFollowupDiscipline) (h : MarriageStatusUpdateByCanon1123 f)
    (change : f.marriageConvalidatedForExternalForum \/ f.marriageDeclaredNull \/
      f.marriageDissolvedLegitimatelyOtherThanByDeath) : f.subsequentStatusChangeEnteredInMarriageRegister := h change

theorem canon1125_mixed_marriage_license_has_cause_and_three_promissory_conditions
    (f : MarriageFollowupDiscipline) (h : MixedMarriageLicenseByCanon1125 f)
    (condition : f.onePartyCatholicAndOtherBaptizedNonCatholic /\ f.justAndReasonableCauseForMixedMarriagePermission) :
    f.localOrdinaryGrantsMixedMarriageLicense /\ f.catholicPartyPromisesAvoidFaithLossAndCatholicUpbringing /\
    f.nonCatholicPartyInformedOfCatholicPromise /\
      f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded := h condition

theorem canon1125main_mixed_marriage_license_requires_just_reasonable_cause
    (f : MarriageFollowupDiscipline) (h : MixedMarriageCauseByCanon1125main f)
    (mixed : f.onePartyCatholicAndOtherBaptizedNonCatholic) :
    f.justAndReasonableCauseForMixedMarriagePermission := h mixed

theorem canon1125maini1_catholic_party_promises_fidelity_and_catholic_upbringing
    (f : MarriageFollowupDiscipline) (h : CatholicPromiseByCanon1125maini1 f) :
    f.catholicPartyPromisesAvoidFaithLossAndCatholicUpbringing := h

theorem canon1125maini2_other_party_is_informed_of_catholic_promises
    (f : MarriageFollowupDiscipline) (h : NoticeOfPromiseByCanon1125maini2 f) :
    f.nonCatholicPartyInformedOfCatholicPromise := h

theorem canon1125maini3_both_parties_are_instructed_about_ends_and_essential_properties_not_to_be_excluded
    (f : MarriageFollowupDiscipline) (h : InstructionByCanon1125maini3 f) :
    f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded := h

theorem canon1126_conference_sets_method_and_proof_for_mixed_marriage_promises
    (f : MarriageFollowupDiscipline) (h : MixedPromiseProcedureByCanon1126 f) :
    f.conferenceSetsPromiseAndDeclarationMethod := h

theorem canon1127p2_grave_form_difficulty_uses_case_specific_dispensation_and_consultation
    (f : MarriageFollowupDiscipline) (h : MixedFormDispensationByCanon1127p2 f)
    (difficulty : f.marriageFormDifficultyIsGrave) :
    f.localOrdinaryDispensesCanonicalFormCaseByCase /\ f.otherOrdinaryConsultedForFormDispensation := h difficulty

theorem canon1127p3_duplicate_religious_consent_ceremony_is_forbidden
    (f : MarriageFollowupDiscipline) (h : DoubleReligiousCeremonyByCanon1127p3 f)
    (second : f.secondReligiousConsentCeremonyOccurs) : f.secondCeremonyIsForbidden := h second

theorem canon1128_mixed_spouses_receive_spiritual_aid_for_obligations_and_family_life
    (f : MarriageFollowupDiscipline) (h : MixedMarriagePastoralCareByCanon1128 f) :
    f.spiritualAidProvidedToCatholicSpouseAndChildren /\ f.mixedSpousesSupportedInFamilyLife := h

theorem canon1129_disparity_of_cult_also_receives_mixed_marriage_pastoral_aid
    (f : MarriageFollowupDiscipline) (h : DisparityWorshipPastoralCareByCanon1129 f) :
    f.spiritualAidProvidedToCatholicSpouseAndChildren /\ f.mixedSpousesSupportedInFamilyLife := h

theorem canon1130_secret_marriage_requires_grave_and_urgent_cause
    (f : MarriageFollowupDiscipline) (h : SecretMarriageByCanon1130 f)
    (cause : f.graveAndUrgentCauseForSecretMarriage) : f.ordinaryPermitsSecretMarriage := h cause

theorem canon1131_secret_marriage_requires_confidential_investigation_and_observance
    (f : MarriageFollowupDiscipline) (h : SecretMarriageProcessByCanon1131 f) :
    f.investigationDoneSecretly /\ f.secretMaintainedByOrdinaryAssistantWitnessesAndSpouses := h

theorem canon1132_grave_scandal_or_injury_ends_ordinarys_secrecy_duty
    (f : MarriageFollowupDiscipline) (h : SecretDutyExceptionByCanon1132 f)
    (danger : f.graveScandalOrInjuryThreatensMarriageSanctity) : f.secretDutyCeasesByLawfulNotification := h danger

theorem canon1133_secret_marriage_uses_secret_curial_register
    (f : MarriageFollowupDiscipline) (h : SecretMarriageRegisterByCanon1133 f) :
    f.secretMarriageEnteredInSecretCurialRegister := h

theorem canon1134_valid_marriage_creates_exclusive_bond_and_christian_dignity
    (f : MarriageFollowupDiscipline) (h : SpousalBondByCanon1134 f) :
    f.validMarriageCreatesPerpetualExclusiveBond /\ f.christianMarriageStrengthensSpousesForStateDuties := h

theorem canon1135_spouses_have_equal_rights_and_duties_in_marital_life
    (f : MarriageFollowupDiscipline) (h : EqualSpousalRightsByCanon1135 f) :
    f.spousesHaveEqualRightsAndDutiesInLifePartnership := h

theorem canon1136_parents_have_primary_duty_for_comprehensive_child_education
    (f : MarriageFollowupDiscipline) (h : ParentalEducationDutyByCanon1136 f) :
    f.parentsProvidePhysicalSocialCulturalMoralReligiousEducation := h

theorem canon1055_marriage_nature_has_spousal_and_procreative_orientation
    (m : MarriagePreparation) (h : MarriageConsentAndNatureByCanon1055 m) :
    m.spousesAreManAndWoman /\ m.lifePartnershipDirectedToSpousesGood /\
      m.lifePartnershipDirectedToProcreationAndEducation /\ m.marriageRaisedToSacramentalDignityByChrist := h

theorem canon1056_unity_and_indissolubility_are_essential_properties
    (m : MarriagePreparation) (h : MarriagePropertiesByCanon1056 m) :
    m.unityAndIndissolubilityProtected := h

theorem canon1057_consent_is_free_manifest_and_not_humanly_substitutable
    (m : MarriagePreparation) (h : MarriageConsentByCanon1057 m) :
    m.partiesLegallyCapable /\ m.consentLegitimatelyManifested /\
      m.consentNotSuppliedByHumanAuthority /\ m.consentIsMutualIrrevocableSelfGift := h

theorem canon1058_right_to_marry_is_limited_by_canonical_prohibition
    (m : MarriagePreparation) (h : RightToMarryByCanon1058 m) : m.partiesNotProhibitedByLaw := h

theorem canon1059_catholic_marriage_has_canonical_and_civil_jurisdictional_domains
    (m : MarriagePreparation) (h : CatholicMarriageJurisdictionByCanon1059 m) :
    m.catholicMarriageGovernedByDivineAndCanonicalLaw /\ m.civilEffectsRemainWithinCivilAuthority := h

theorem canon1062p1_sponsalia_are_governed_by_particular_law
    (m : MarriagePreparation) (h : SponsaliaLawByCanon1062p1 m) :
    m.sponsaliaGovernedByParticularLaw /\ m.conferenceSetsSponsaliaNorms := h

theorem canon1062p2_no_action_compels_wedding_but_damages_may_be_available
    (m : MarriagePreparation) (h : SponsaliaRemedyByCanon1062p2 m) :
    Not m.marriagePerformanceActionAvailable /\ m.damagesActionAvailableWhereDue := h

theorem canon1063_marriage_care_spans_catechesis_preparation_liturgy_and_support
    (m : MarriagePreparation) (h : MarriagePastoralCareByCanon1063 m) :
    m.communityProvidesMarriagePastoralCare /\ m.catechesisAdaptedByAgeAndCommunicationMeans /\
      m.personalPreparationForMarriage /\ m.fruitfulLiturgicalPreparation /\ m.postmaritalSupportForSpouses := h

theorem canon1063maini1_marriage_catechesis_is_adapted_to_audience_and_means
    (m : MarriagePreparation) (h : MarriageCatechesisByCanon1063maini1 m) :
    m.catechesisAdaptedByAgeAndCommunicationMeans := h

theorem canon1063maini2_personal_preparation_addresses_marital_state_and_duties
    (m : MarriagePreparation) (h : PersonalMarriagePreparationByCanon1063maini2 m) :
    m.personalPreparationForMarriage := h

theorem canon1063maini3_liturgy_expresses_marriage_mystery
    (m : MarriagePreparation) (h : LiturgicalMarriagePreparationByCanon1063maini3 m) :
    m.fruitfulLiturgicalPreparation := h

theorem canon1063maini4_pastoral_care_supports_spousal_fidelity_and_family_life
    (m : MarriagePreparation) (h : SpousalPastoralSupportByCanon1063maini4 m) :
    m.postmaritalSupportForSpouses := h

theorem canon1064_ordinary_organizes_assistance_and_consults_expertise_when_useful
    (m : MarriagePreparation) (h : OrganizedMarriageAssistanceByCanon1064 m) :
    m.localOrdinaryOrganizesMarriageAssistance /\ m.expertsConsultedWhenUseful := h

theorem canon1065p1_confirmation_precedes_marriage_when_possible_without_grave_inconvenience
    (m : MarriagePreparation) (h : ConfirmationBeforeMarriageByCanon1065p1 m)
    (unconfirmed : m.catholicPartyHasNotReceivedConfirmation) :
    m.confirmationReceivedBeforeMarriage \/ Not m.confirmationPossibleWithoutGraveInconvenience := h unconfirmed

theorem canon1065p2_penitential_and_eucharistic_preparation_is_commended
    (m : MarriagePreparation) (h : MarriagePreparationSacramentsByCanon1065p2 m) :
    m.penitentialAndEucharisticPreparationRecommended := h

theorem canon1066_investigation_establishes_no_known_obstacle_before_celebration
    (m : MarriagePreparation) (h : PreMarriageInvestigationByCanon1066 m) :
    m.investigationFindsNoKnownObstacle := h

theorem canon1067_conference_sets_marriage_investigation_procedure
    (m : MarriagePreparation) (h : InvestigationProcedureByCanon1067 m) :
    m.investigationUsesConferenceProcedure := h

theorem canon1068_death_danger_uses_party_affirmation_when_other_proof_absent
    (m : MarriagePreparation) (h : DeathDangerMarriageProofByCanon1068 m)
    (conditions : m.deathDanger /\ m.otherProofUnavailable /\ Not m.contraryIndicationExists) :
    m.partiesAffirmBaptismAndNoImpediment := h conditions

theorem canon1069_known_impediment_is_reported_before_marriage
    (m : MarriagePreparation) (h : ImpedimentReportingByCanon1069 m)
    (known : m.faithfulKnowsImpediment) : m.faithfulReportsImpedimentBeforeMarriage := h known

theorem canon1070_investigation_is_authentically_reported_to_assisting_pastor
    (m : MarriagePreparation) (h : InvestigationNoticeByCanon1070 m)
    (otherInvestigator : m.investigatorIsNotAssistingPastor) :
    m.authenticInvestigationNoticeSentToPastor := h otherInvestigator

theorem canon1071_restricted_marriage_cases_require_ordinary_license_or_necessity
    (m : MarriagePreparation) (h : MarriageAssistanceLicenseByCanon1071 m)
    (restricted : m.partiesAreVagrants \/ m.civilLawBarsOrDoesNotRecognizeMarriage \/
      m.naturalObligationsToPriorPartnerOrChildren \/ m.partyNotoriouslyAbandonedCatholicFaith \/
      m.partyBoundByCensure \/ (m.minorChildOfFamily /\ m.parentsUnawareOrReasonablyOpposed) \/
      m.marriageByProxy) : m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h restricted

theorem canon1071p1i1_vagrant_marriage_requires_license_or_necessity
    (m : MarriagePreparation) (h : VagrantMarriageByCanon1071p1i1 m)
    (vagrant : m.partiesAreVagrants) : m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h vagrant

theorem canon1071p1i2_civilly_unrecognized_marriage_requires_license_or_necessity
    (m : MarriagePreparation) (h : CivillyBarredMarriageByCanon1071p1i2 m)
    (barred : m.civilLawBarsOrDoesNotRecognizeMarriage) : m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h barred

theorem canon1071p1i3_prior_natural_obligations_require_license_or_necessity
    (m : MarriagePreparation) (h : PriorNaturalObligationsByCanon1071p1i3 m)
    (prior : m.naturalObligationsToPriorPartnerOrChildren) : m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h prior

theorem canon1071p1i4_public_apostate_marriage_requires_license_or_necessity
    (m : MarriagePreparation) (h : PublicApostateMarriageByCanon1071p1i4 m)
    (apostate : m.partyNotoriouslyAbandonedCatholicFaith) : m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h apostate

theorem canon1071p1i5_censured_party_marriage_requires_license_or_necessity
    (m : MarriagePreparation) (h : CensuredPartyMarriageByCanon1071p1i5 m)
    (censured : m.partyBoundByCensure) : m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h censured

theorem canon1071p1i6_minor_marriage_requires_license_or_necessity
    (m : MarriagePreparation) (h : MinorMarriageByCanon1071p1i6 m)
    (condition : m.minorChildOfFamily /\ m.parentsUnawareOrReasonablyOpposed) :
    m.ordinaryLicenseForAssistance \/ m.necessityForAssistance := h condition

theorem canon1071p1i7_proxy_marriage_observes_proxy_form_and_assistance_license
    (m : MarriagePreparation) (h : ProxyMarriageByCanon1071p1i7 m)
    (proxy : m.marriageByProxy) :
    m.proxyRequirementsOfCanon1105Met /\ (m.ordinaryLicenseForAssistance \/ m.necessityForAssistance) := h proxy

theorem canon1071p2_public_apostate_marriage_requires_ordinary_license_and_c1125_norms
    (m : MarriagePreparation) (h : MarriageOfApostateLicenseByCanon1071p2 m)
    (apostate : m.partyNotoriouslyAbandonedCatholicFaith) :
    m.ordinaryPermitsMarriageOfPublicApostate /\ m.normsOfCanon1125Observed := h apostate

theorem canon1072_pastors_discourage_marriage_before_customary_local_age
    (m : MarriagePreparation) (h : PrematureMarriagePastoralCounselByCanon1072 m)
    (young : m.partyUnderUsualLocalMarriageAge) : m.pastorDiscouragesPrematureMarriage := h young

structure ParticularMarriageProhibition where
  ordinaryImposesProhibition : Prop
  partyIsOrdinarySubject : Prop
  partyActuallyResidesInOrdinaryTerritory : Prop

def ProhibitionScopeByCanon1073 (p : ParticularMarriageProhibition) : Prop :=
  p.ordinaryImposesProhibition ->
    (p.partyIsOrdinarySubject \/ p.partyActuallyResidesInOrdinaryTerritory)

theorem canon1073_prohibition_scope_is_subject_or_actual_resident
    (p : ParticularMarriageProhibition) (h : ProhibitionScopeByCanon1073 p)
    (imposed : p.ordinaryImposesProhibition) :
    p.partyIsOrdinarySubject \/ p.partyActuallyResidesInOrdinaryTerritory := h imposed

theorem canon1073_no_prohibition_over_unrelated_nonresident
    (p : ParticularMarriageProhibition) (h : ProhibitionScopeByCanon1073 p)
    (unrelated : Not p.partyIsOrdinarySubject)
    (nonresident : Not p.partyActuallyResidesInOrdinaryTerritory) :
    Not p.ordinaryImposesProhibition := by
  intro imposed
  exact (h imposed).elim unrelated nonresident

example (p : ParticularMarriageProhibition) (h : ProhibitionScopeByCanon1073 p)
    (unrelated : Not p.partyIsOrdinarySubject)
    (nonresident : Not p.partyActuallyResidesInOrdinaryTerritory) :
    Not p.ordinaryImposesProhibition := canon1073_no_prohibition_over_unrelated_nonresident p h unrelated nonresident

/-! Separation is modeled apart from validity, nullity, and dissolution. -/
structure SeparationDiscipline where
  legitimateCauseExcusesCommonLife : Prop
  spousesHaveRightAndDutyToCommonLife : Prop
  separationEstablished : Prop
  childrenSupportAndEducationSafeguarded : Prop
  innocentSpouseReadmitsOtherToCommonLife : Prop
  separationRightRenounced : Prop

def CommonLifeByCanon1151 (s : SeparationDiscipline) : Prop :=
  s.spousesHaveRightAndDutyToCommonLife /\
    (Not s.legitimateCauseExcusesCommonLife -> s.spousesHaveRightAndDutyToCommonLife)

def ChildSafeguardingByCanon1154 (s : SeparationDiscipline) : Prop :=
  s.separationEstablished -> s.childrenSupportAndEducationSafeguarded

def ReadmissionByCanon1155 (s : SeparationDiscipline) : Prop :=
  s.innocentSpouseReadmitsOtherToCommonLife -> s.separationRightRenounced

theorem canon1151_common_life_right_and_duty
    (s : SeparationDiscipline) (h : CommonLifeByCanon1151 s) :
    s.spousesHaveRightAndDutyToCommonLife := h.1

theorem canon1154_separation_preserves_children_safeguards
    (s : SeparationDiscipline) (h : ChildSafeguardingByCanon1154 s)
    (separated : s.separationEstablished) :
    s.childrenSupportAndEducationSafeguarded := h separated

theorem canon1155_readmission_relinquishes_separation_right
    (s : SeparationDiscipline) (h : ReadmissionByCanon1155 s)
    (readmitted : s.innocentSpouseReadmitsOtherToCommonLife) :
    s.separationRightRenounced := h readmitted

example (s : SeparationDiscipline) (h : ChildSafeguardingByCanon1154 s)
    (separated : s.separationEstablished) :
    s.childrenSupportAndEducationSafeguarded := h separated

/-! Legitimacy norms are represented as rebuttable status rules.  They do not
decide disputed parentage or the validity/putative character of a marriage. -/
structure MarriageChildStatus where
  conceivedOrBornFromValidOrPutativeMarriage : Prop
  legitimateStatus : Prop
  justMarriageIndicatesFatherhood : Prop
  evidentContraryProof : Prop
  fatherhoodPresumed : Prop
  bornAtLeast180DaysAfterCelebration : Prop
  bornWithin300DaysAfterCommonLifeEnded : Prop
  legitimateStatusPresumed : Prop
  childPreviouslyIllegitimate : Prop
  subsequentValidOrPutativeParentalMarriage : Prop
  holySeeLegitimationRescript : Prop
  legitimateStatusConferred : Prop
  canonicallyEqualToLegitimateChildren : Prop
  expressLawException : Prop

def LegitimacyByCanon1137 (c : MarriageChildStatus) : Prop :=
  c.conceivedOrBornFromValidOrPutativeMarriage -> c.legitimateStatus

def PaternityPresumptionByCanon1138p1 (c : MarriageChildStatus) : Prop :=
  c.justMarriageIndicatesFatherhood -> c.evidentContraryProof \/ c.fatherhoodPresumed

def LegitimacyPresumptionByCanon1138p2 (c : MarriageChildStatus) : Prop :=
  (c.bornAtLeast180DaysAfterCelebration \/ c.bornWithin300DaysAfterCommonLifeEnded) ->
    c.legitimateStatusPresumed

def LegitimationByCanon1139 (c : MarriageChildStatus) : Prop :=
  c.childPreviouslyIllegitimate ->
    (c.subsequentValidOrPutativeParentalMarriage \/ c.holySeeLegitimationRescript) ->
      c.legitimateStatusConferred

def CanonicalEffectsByCanon1140 (c : MarriageChildStatus) : Prop :=
  Not c.expressLawException -> c.canonicallyEqualToLegitimateChildren

theorem canon1137_marriage_origin_confers_legitimate_status
    (c : MarriageChildStatus) (h : LegitimacyByCanon1137 c)
    (origin : c.conceivedOrBornFromValidOrPutativeMarriage) : c.legitimateStatus := h origin

theorem canon1138p1_marriage_fatherhood_presumption_is_rebuttable
    (c : MarriageChildStatus) (h : PaternityPresumptionByCanon1138p1 c)
    (marriage : c.justMarriageIndicatesFatherhood) : c.evidentContraryProof \/ c.fatherhoodPresumed :=
  h marriage

theorem canon1138p2_timing_supports_legitimacy_presumption
    (c : MarriageChildStatus) (h : LegitimacyPresumptionByCanon1138p2 c)
    (timing : c.bornAtLeast180DaysAfterCelebration \/ c.bornWithin300DaysAfterCommonLifeEnded) :
    c.legitimateStatusPresumed := h timing

theorem canon1139_subsequent_marriage_or_rescript_legitimates
    (c : MarriageChildStatus) (h : LegitimationByCanon1139 c)
    (prior : c.childPreviouslyIllegitimate)
    (route : c.subsequentValidOrPutativeParentalMarriage \/ c.holySeeLegitimationRescript) :
    c.legitimateStatusConferred := h prior route

theorem canon1140_legitimated_children_share_canonical_effects
    (c : MarriageChildStatus) (h : CanonicalEffectsByCanon1140 c)
    (noException : Not c.expressLawException) : c.canonicallyEqualToLegitimateChildren := h noException

end CanonLaw.Stage4.Matrimony
