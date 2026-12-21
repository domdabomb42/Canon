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

/-- The care required of the local ordinary concerns the pastoral assistance
described in c.1063, whether or not it has yet been provided. -/
structure MarriageAssistanceOrganizationCase where
  assistance : MarriagePreparation
  actorIsLocalOrdinary : Prop
  actorResponsibleForTheSameCanon1063Assistance : MarriagePreparation → Prop
  owesCareForDueOrganization : MarriagePreparation → Prop
  consultationSeemsOpportune : MarriagePreparation → Prop
  owesHearingExperiencedAndExpertMen : MarriagePreparation → Prop
  owesHearingExperiencedAndExpertWomen : MarriagePreparation → Prop

def OrganizedMarriageAssistanceByCanon1064 (m : MarriageAssistanceOrganizationCase) : Prop :=
  m.actorIsLocalOrdinary ∧ m.actorResponsibleForTheSameCanon1063Assistance m.assistance →
    m.owesCareForDueOrganization m.assistance ∧
    (m.consultationSeemsOpportune m.assistance →
      m.owesHearingExperiencedAndExpertMen m.assistance ∧
      m.owesHearingExperiencedAndExpertWomen m.assistance)

structure ConfirmationBeforeMarriageCase where
  catholicPartyHasNotReceivedConfirmation : Prop
  confirmationPossibleWithoutGraveInconvenience : Prop
  owesReceiptOfConfirmationBeforeAdmissionToMarriage : Prop
  confirmationActuallyReceivedBeforeAdmissionToMarriage : Prop

def ConfirmationBeforeMarriageByCanon1065p1 (m : ConfirmationBeforeMarriageCase) : Prop :=
  m.catholicPartyHasNotReceivedConfirmation ∧ m.confirmationPossibleWithoutGraveInconvenience →
    m.owesReceiptOfConfirmationBeforeAdmissionToMarriage

structure MarriageSacramentsRecommendationCase where
  earnestRecommendationToApproachPenance : Prop
  earnestRecommendationToApproachMostHolyEucharist : Prop
  recommendationDirectedToFruitfulReceptionOfMarriageSacrament : Prop
  actualReceptionOfPenanceAndEucharist : Prop

def MarriagePreparationSacramentsByCanon1065p2 (m : MarriageSacramentsRecommendationCase) : Prop :=
  m.earnestRecommendationToApproachPenance ∧ m.earnestRecommendationToApproachMostHolyEucharist ∧
    m.recommendationDirectedToFruitfulReceptionOfMarriageSacrament

structure PreMarriageInvestigationCase where
  noObstacleToValidCelebrationEstablishedBeforeCelebration : Prop
  noObstacleToLicitCelebrationEstablishedBeforeCelebration : Prop
  noObstacleCurrentlyKnown : Prop
  mayProceedUnderCanon1066 : Prop

/-- Prior evidentiary establishment is necessary for proceeding under this
rule; lack of known obstacles alone does not establish the requirement. -/
def PreMarriageInvestigationByCanon1066 (m : PreMarriageInvestigationCase) : Prop :=
  m.mayProceedUnderCanon1066 →
    m.noObstacleToValidCelebrationEstablishedBeforeCelebration ∧
      m.noObstacleToLicitCelebrationEstablishedBeforeCelebration

structure MarriageInvestigationProcedureCase where
  conferenceOwesNormsOnExaminationOfFutureSpouses : Prop
  conferenceOwesNormsOnBannsOrOtherSuitableInvestigationMeans : Prop
  normsIssuedByCompetentEpiscopalConferenceApplyToThisInvestigation : Prop
  applicableInvestigationNormsDiligentlyObserved : Prop
  pastorMayProceedToAssistUnderCanon1067 : Prop

def InvestigationProcedureByCanon1067 (m : MarriageInvestigationProcedureCase) : Prop :=
  m.conferenceOwesNormsOnExaminationOfFutureSpouses ∧
    m.conferenceOwesNormsOnBannsOrOtherSuitableInvestigationMeans ∧
    (m.normsIssuedByCompetentEpiscopalConferenceApplyToThisInvestigation ∧
      m.applicableInvestigationNormsDiligentlyObserved → m.pastorMayProceedToAssistUnderCanon1067)

structure DeathDangerMarriageProofCase where
  deathDanger : Prop
  otherProofsCannotBeObtained : Prop
  contraryIndicationsExist : Prop
  contractingPartiesAffirmTheyAreBaptized : Prop
  contractingPartiesAffirmTheyAreFreeOfImpediment : Prop
  circumstancesWarrantSwornAffirmation : Prop
  affirmationSworn : Prop
  affirmationSufficesAsEvidenceUnderCanon1068 : Prop

def QualifiedMarriageAffirmationByCanon1068 (m : DeathDangerMarriageProofCase) : Prop :=
  m.deathDanger ∧ m.otherProofsCannotBeObtained ∧ Not m.contraryIndicationsExist ∧
    m.contractingPartiesAffirmTheyAreBaptized ∧ m.contractingPartiesAffirmTheyAreFreeOfImpediment ∧
    (m.circumstancesWarrantSwornAffirmation → m.affirmationSworn)

/-- The qualifying affirmation suffices as evidence; the conditions do
not require the parties to make the affirmation. -/
def DeathDangerMarriageProofByCanon1068 (m : DeathDangerMarriageProofCase) : Prop :=
  m.affirmationSufficesAsEvidenceUnderCanon1068 ↔ QualifiedMarriageAffirmationByCanon1068 m

inductive ImpedimentDisclosureRecipient where
  | pastor
  | localOrdinary
  | other
  deriving DecidableEq, Repr

def EligibleDisclosureRecipientByCanon1069 : ImpedimentDisclosureRecipient → Prop
  | .pastor | .localOrdinary => True
  | .other => False

structure MarriageImpedimentReportingCase where
  actorIsFaithful : Prop
  actorKnowsImpedimentToThisMarriage : Prop
  owesDisclosureBeforeCelebration : Prop
  disclosureToRecipientSatisfiesRecipientCondition : ImpedimentDisclosureRecipient → Prop
  revelationActuallyPerformed : Prop

/-- The obligation is to disclose before celebration to either recipient,
not to both separately, and the rule does not guarantee factual disclosure. -/
def ImpedimentReportingByCanon1069 (m : MarriageImpedimentReportingCase) : Prop :=
  m.actorIsFaithful ∧ m.actorKnowsImpedimentToThisMarriage →
    m.owesDisclosureBeforeCelebration ∧
    (∀ recipient, m.disclosureToRecipientSatisfiesRecipientCondition recipient ↔
      EligibleDisclosureRecipientByCanon1069 recipient)

structure MarriageInvestigationNoticeCase where
  investigationsCompletedByOtherThanAssistingPastor : Prop
  owesNoticeToSameAssistingPastor : Prop
  owesNoticeConveyingInvestigationResults : Prop
  owesNoticeThroughAuthenticDocument : Prop
  owesNoticeAsSoonAsPossible : Prop
  noticeActuallySent : Prop

def InvestigationNoticeByCanon1070 (m : MarriageInvestigationNoticeCase) : Prop :=
  m.investigationsCompletedByOtherThanAssistingPastor →
    m.owesNoticeToSameAssistingPastor ∧ m.owesNoticeConveyingInvestigationResults ∧
      m.owesNoticeThroughAuthenticDocument ∧ m.owesNoticeAsSoonAsPossible

structure RestrictedMarriageAssistanceCase where
  assistanceLicitUnderCanon1071 : Prop
  localOrdinaryGrantedLicenseForThisAssistance : Prop
  necessityForThisAssistance : Prop
  partiesAreVagrants : Prop
  civilLawBarsOrDoesNotRecognizeMarriage : Prop
  naturalObligationsToPriorPartnerOrChildren : Prop
  partyNotoriouslyAbandonedCatholicFaith : Prop
  partyBoundByCensure : Prop
  minorChildOfFamily : Prop
  parentsUnawareOrReasonablyOpposed : Prop
  marriageByProxyDescribedByCanon1105 : Prop
  applicableCanon1125NormsObservedWithNecessaryAdaptations : Prop

def RestrictedMarriageCaseByCanon1071 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.partiesAreVagrants ∨ m.civilLawBarsOrDoesNotRecognizeMarriage ∨
    m.naturalObligationsToPriorPartnerOrChildren ∨ m.partyNotoriouslyAbandonedCatholicFaith ∨
    m.partyBoundByCensure ∨ (m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed) ∨
    m.marriageByProxyDescribedByCanon1105

def AssistanceLicenseConditionByCanon1071 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.localOrdinaryGrantedLicenseForThisAssistance ∨ m.necessityForThisAssistance

/-- A restriction on assistance, not an obligation to obtain permission
when no assistance under this route is contemplated. -/
def MarriageAssistanceLicenseByCanon1071 (m : RestrictedMarriageAssistanceCase) : Prop :=
  RestrictedMarriageCaseByCanon1071 m ∧ m.assistanceLicitUnderCanon1071 →
    AssistanceLicenseConditionByCanon1071 m

def VagrantMarriageByCanon1071p1i1 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.partiesAreVagrants ∧ m.assistanceLicitUnderCanon1071 → AssistanceLicenseConditionByCanon1071 m

def CivillyBarredMarriageByCanon1071p1i2 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.civilLawBarsOrDoesNotRecognizeMarriage ∧ m.assistanceLicitUnderCanon1071 →
    AssistanceLicenseConditionByCanon1071 m

def PriorNaturalObligationsByCanon1071p1i3 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.naturalObligationsToPriorPartnerOrChildren ∧ m.assistanceLicitUnderCanon1071 →
    AssistanceLicenseConditionByCanon1071 m

def PublicApostateMarriageByCanon1071p1i4 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.partyNotoriouslyAbandonedCatholicFaith ∧ m.assistanceLicitUnderCanon1071 →
    AssistanceLicenseConditionByCanon1071 m

def CensuredPartyMarriageByCanon1071p1i5 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.partyBoundByCensure ∧ m.assistanceLicitUnderCanon1071 → AssistanceLicenseConditionByCanon1071 m

def MinorMarriageByCanon1071p1i6 (m : RestrictedMarriageAssistanceCase) : Prop :=
  (m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed) ∧ m.assistanceLicitUnderCanon1071 →
    AssistanceLicenseConditionByCanon1071 m

def ProxyMarriageByCanon1071p1i7 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.marriageByProxyDescribedByCanon1105 ∧ m.assistanceLicitUnderCanon1071 →
    AssistanceLicenseConditionByCanon1071 m

def MarriageOfApostateLicenseByCanon1071p2 (m : RestrictedMarriageAssistanceCase) : Prop :=
  m.partyNotoriouslyAbandonedCatholicFaith ∧ m.localOrdinaryGrantedLicenseForThisAssistance →
    m.applicableCanon1125NormsObservedWithNecessaryAdaptations

structure PrematureMarriagePastoralCounselCase where
  actorIsPastorOfSouls : Prop
  youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom : Prop
  owesCareToDissuadeYouthFromCelebratingMarriage : Prop
  youthActuallyDissuaded : Prop

def PrematureMarriagePastoralCounselByCanon1072 (m : PrematureMarriagePastoralCounselCase) : Prop :=
  m.actorIsPastorOfSouls ∧ m.youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom →
    m.owesCareToDissuadeYouthFromCelebratingMarriage

structure DirimentMarriageImpedimentCase where
  thisPartyHasDirimentImpediment : Prop
  thisPartyIncapableOfContractingMarriageValidly : Prop

def DirimentEffectByCanon1073 (m : DirimentMarriageImpedimentCase) : Prop :=
  m.thisPartyHasDirimentImpediment → m.thisPartyIncapableOfContractingMarriageValidly

theorem canon1073_diriment_impediment_renders_party_incapable_of_valid_contracting
    (m : DirimentMarriageImpedimentCase) (rule : DirimentEffectByCanon1073 m)
    (impediment : m.thisPartyHasDirimentImpediment) :
    m.thisPartyIncapableOfContractingMarriageValidly := rule impediment

def AffinityRequiresValidatedKinshipByCanon109 (m : MarriagePreparation) : Prop :=
  m.canonicalKinshipValidated /\ m.affinityDerivedOnlyFromValidMarriage

def PublicImpedimentByCanon1074 (m : MarriagePreparation) : Prop :=
  m.impedimentCanBeProvedInExternalForum

def OccultImpedimentByCanon1074 (m : MarriagePreparation) : Prop :=
  Not m.impedimentCanBeProvedInExternalForum

theorem canon1074_impediment_not_provable_externally_is_occult
    (m : MarriagePreparation) (notProvable : Not m.impedimentCanBeProvedInExternalForum) :
    OccultImpedimentByCanon1074 m := notProvable

structure MarriageImpedimentAuthorityCase where
  authority : Type
  isSupremeEcclesiasticalAuthority : authority → Prop
  canAuthenticallyDeclareWhenDivineLawProhibitsMarriage : authority → Prop
  canAuthenticallyDeclareWhenDivineLawDirimentsMarriage : authority → Prop
  canEstablishAdditionalImpedimentsForBaptized : authority → Prop
  canAddDirimentClauseToMarriageProhibition : authority → Prop

def DivineProhibitionDeclarationByCanon1075p1 (m : MarriageImpedimentAuthorityCase) : Prop :=
  ∀ actor,
    (m.canAuthenticallyDeclareWhenDivineLawProhibitsMarriage actor ↔ m.isSupremeEcclesiasticalAuthority actor) ∧
      (m.canAuthenticallyDeclareWhenDivineLawDirimentsMarriage actor ↔ m.isSupremeEcclesiasticalAuthority actor)

def NewBaptizedImpedimentByCanon1075p2 (m : MarriageImpedimentAuthorityCase) : Prop :=
  ∀ actor, m.canEstablishAdditionalImpedimentsForBaptized actor ↔ m.isSupremeEcclesiasticalAuthority actor

def SupremeImpedimentAuthorityByCanon1075 (m : MarriageImpedimentAuthorityCase) : Prop :=
  DivineProhibitionDeclarationByCanon1075p1 m ∧ NewBaptizedImpedimentByCanon1075p2 m

def CustomCannotCreateImpedimentByCanon1076 (m : MarriagePreparation) : Prop :=
  (m.customIntroducesNewImpediment ∨ m.customContradictsExistingImpediment) → m.customImpedimentRejected

structure TemporaryMarriageProhibitionCase where
  actorIsLocalOrdinary : Prop
  partyIsOwnSubjectWhereverResiding : Prop
  partyActuallyPresentInOwnTerritory : Prop
  particularMarriageCase : Prop
  graveCause : Prop
  graveCausePersists : Prop
  prohibitionLimitedInTimeToDurationOfCause : Prop
  ordinaryMayProhibitThisMarriageUnderCanon1077p1 : Prop
  prohibitionActuallyIssued : Prop

def TemporaryMarriageProhibitionByCanon1077p1 (m : TemporaryMarriageProhibitionCase) : Prop :=
  m.ordinaryMayProhibitThisMarriageUnderCanon1077p1 ↔
    m.actorIsLocalOrdinary ∧ (m.partyIsOwnSubjectWhereverResiding ∨ m.partyActuallyPresentInOwnTerritory) ∧
      m.particularMarriageCase ∧ m.graveCause ∧ m.graveCausePersists ∧
      m.prohibitionLimitedInTimeToDurationOfCause

def DirimentClauseAuthorityByCanon1077p2 (m : MarriageImpedimentAuthorityCase) : Prop :=
  ∀ actor, m.canAddDirimentClauseToMarriageProhibition actor ↔ m.isSupremeEcclesiasticalAuthority actor

structure MarriageImpedimentDispensationCase where
  actorIsLocalOrdinary : Prop
  partyIsOwnSubjectWhereverResiding : Prop
  partyActuallyPresentInOwnTerritory : Prop
  impedimentOfEcclesiasticalLaw : Prop
  impedimentArisesFromSacredOrders : Prop
  impedimentArisesFromPublicPerpetualVowOfChastity : Prop
  vowMadeInReligiousInstituteOfPontificalRight : Prop
  crimeFactsForThisMarriage : MarriagePreparation
  impedimentIsCrimeImpedimentForThoseSameFacts : Prop
  consanguinityDirectLine : Prop
  consanguinityCollateralSecondDegree : Prop
  ordinaryHasDispensingFacultyUnderCanon1078p1 : Prop
  actorMayLawfullyGrantDispensationFromThisImpediment : Prop
  dispensationActuallyGranted : Prop

def ReservedImpedimentByCanon1078p2i1 (m : MarriageImpedimentDispensationCase) : Prop :=
  m.impedimentArisesFromSacredOrders ∨
    (m.impedimentArisesFromPublicPerpetualVowOfChastity ∧ m.vowMadeInReligiousInstituteOfPontificalRight)

/-- The source cross-reference concerns the same alleged crime impediment
under c.1090; the actual legal classification and facts require review. -/
def ReservedImpedimentByCanon1078p2i2 (m : MarriageImpedimentDispensationCase) : Prop :=
  m.impedimentIsCrimeImpedimentForThoseSameFacts ∧
    (m.crimeFactsForThisMarriage.causedSpouseDeathToMarrySpecificPerson ∨
      m.crimeFactsForThisMarriage.mutuallyCooperatedInSpouseDeath)

def ReservedMarriageImpedimentsByCanon1078p2 (m : MarriageImpedimentDispensationCase) : Prop :=
  ReservedImpedimentByCanon1078p2i1 m ∨ ReservedImpedimentByCanon1078p2i2 m

def ConsanguinityExcludedFromDispensationByCanon1078p3 (m : MarriageImpedimentDispensationCase) : Prop :=
  m.consanguinityDirectLine ∨ m.consanguinityCollateralSecondDegree

/-- Canon 1078 section 1 identifies the ordinary's dispensation faculty for
this subject and impediment. Liceity, validity and actual exercise of an
individual grant have other applicable requirements, including canon 90. -/
def OrdinaryDispensationScopeByCanon1078p1 (m : MarriageImpedimentDispensationCase) : Prop :=
  m.ordinaryHasDispensingFacultyUnderCanon1078p1 ↔
    m.actorIsLocalOrdinary ∧ (m.partyIsOwnSubjectWhereverResiding ∨ m.partyActuallyPresentInOwnTerritory) ∧
      m.impedimentOfEcclesiasticalLaw ∧ Not (ReservedMarriageImpedimentsByCanon1078p2 m) ∧
      Not (ConsanguinityExcludedFromDispensationByCanon1078p3 m)

theorem canon1078p1_faculty_scope_independent_of_actual_or_lawful_grant
    (m : MarriageImpedimentDispensationCase) (lawful actual : Prop) :
    OrdinaryDispensationScopeByCanon1078p1
      { m with
        actorMayLawfullyGrantDispensationFromThisImpediment := lawful
        dispensationActuallyGranted := actual } ↔ OrdinaryDispensationScopeByCanon1078p1 m := Iff.rfl

theorem canon1078p2_reserved_impediment_is_one_of_the_listed_classes
    (m : MarriageImpedimentDispensationCase) (reserved : ReservedMarriageImpedimentsByCanon1078p2 m) :
    ReservedImpedimentByCanon1078p2i1 m ∨ ReservedImpedimentByCanon1078p2i2 m := reserved

def NonDispensableConsanguinityByCanon1078p3 (m : MarriageImpedimentDispensationCase) : Prop :=
  ConsanguinityExcludedFromDispensationByCanon1078p3 m →
    Not m.actorMayLawfullyGrantDispensationFromThisImpediment

/- These c.1079 routes encode faculties, not a duty to grant a dispensation.
   They keep danger, personal/territorial scope, impediment class, actor,
   forum, and communication conditions explicit. -/
structure EmergencyMarriageDispensationCase where
  urgentDangerOfDeath : Prop
  dangerOfDeath : Prop
  urgentDangerImpliesDanger : urgentDangerOfDeath → dangerOfDeath
  partyIsLocalOrdinarySubject : Prop
  partyActuallyPresentInOrdinaryTerritory : Prop
  localOrdinaryHasCanon1079p1FormFaculty : Prop
  localOrdinaryHasCanon1079p1ImpedimentFaculty : Prop
  impedimentIsEcclesiasticalPublicOrOccult : Prop
  impedimentArisesFromPresbyterate : Prop
  impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity : Prop
  localOrdinaryCannotBeReached : Prop
  ministerIsParishPastor : Prop
  ministerIsProperlyDelegatedSacredMinister : Prop
  ministerIsPriestOrDeaconAssistingUnderCanon1116p2 : Prop
  ministerHasCanon1079p2FormFaculty : Prop
  ministerHasCanon1079p2ImpedimentFaculty : Prop
  confessor : Prop
  impedimentCanBeProvedInExternalForum : Prop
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
      ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity ∧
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
      ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity ∧
      ¬ m.impedimentArisesFromPresbyterate))

def EmergencyMarriageDispensationCase.occultImpediment (m : EmergencyMarriageDispensationCase) : Prop :=
  Not m.impedimentCanBeProvedInExternalForum

def ConfessorEmergencyDispensationByCanon1079p3 (m : EmergencyMarriageDispensationCase) : Prop :=
  (m.confessorHasCanon1079p3InternalFacultyWithinConfession ↔
    (m.dangerOfDeath ∧ m.confessor ∧ m.occultImpediment ∧
      m.impedimentIsEcclesiasticalPublicOrOccult ∧
      ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity)) ∧
  (m.confessorHasCanon1079p3InternalFacultyOutsideConfession ↔
    (m.dangerOfDeath ∧ m.confessor ∧ m.occultImpediment ∧
      m.impedimentIsEcclesiasticalPublicOrOccult ∧
      ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity))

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
        ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity ∧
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
        ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity ∧
        ¬ m.impedimentArisesFromPresbyterate)) := h

theorem canon1079p3_confessor_faculty_is_internal_forum_for_occult_impediment
    (m : EmergencyMarriageDispensationCase) (h : ConfessorEmergencyDispensationByCanon1079p3 m) :
    (m.confessorHasCanon1079p3InternalFacultyWithinConfession ↔
      (m.dangerOfDeath ∧ m.confessor ∧ m.occultImpediment ∧
      m.impedimentIsEcclesiasticalPublicOrOccult ∧
      ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity)) ∧
    (m.confessorHasCanon1079p3InternalFacultyOutsideConfession ↔
      (m.dangerOfDeath ∧ m.confessor ∧ m.occultImpediment ∧
      m.impedimentIsEcclesiasticalPublicOrOccult ∧
      ¬ m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity)) := h

theorem canon1079p4_telegraph_rule_derives_unreachability_in_case_scope
    (m : EmergencyMarriageDispensationCase) (h : OrdinaryReachabilityByCanon1079p4 m)
    (danger : m.urgentDangerOfDeath)
    (scope : m.partyIsLocalOrdinarySubject ∨ m.partyActuallyPresentInOrdinaryTerritory)
    (communication : m.communicationOnlyByTelegraphOrTelephone) :
    m.localOrdinaryCannotBeReached := h ⟨danger, scope, communication⟩

structure ImmediateMarriageDispensationCase where
  impediment : MarriageImpedimentDispensationCase
  impedimentDiscoveredWhenAllPreparedForWedding : Prop
  delayRisksProbableGraveEvil : Prop
  cannotObtainDispensationFromCompetentAuthorityInTime : Prop
  isOccultCase : Prop
  actorIsParishPastor : Prop
  actorIsProperlyDelegatedSacredMinister : Prop
  actorIsPriestOrDeaconAssistingUnderCanon1116p2 : Prop
  actorIsConfessor : Prop
  prescribedCanon1079p2ConditionsForThisActorInCanon1080CaseObserved : Prop
  prescribedCanon1079p3ConditionsForThisConfessorInCanon1080CaseObserved : Prop
  noTimeForRecourseToApostolicSee : Prop
  localOrdinaryCompetentToDispenseThisImpediment : Prop
  noTimeForRecourseToLocalOrdinary : Prop
  immediateMarriageDispensationFacultyUnderCanon1080p1 : Prop
  convalidationDispensationFacultyUnderCanon1080p2 : Prop
  dispensationActuallyGranted : Prop

/-- Each alternative is a qualified legal actor in the same case.
The special conditions referenced from c.1079 require independent review
in the circumstances of c.1080; no general extension of their faculties
is inferred. -/
def CompetentActorByCanon1080 (m : ImmediateMarriageDispensationCase) : Prop :=
  (m.impediment.actorIsLocalOrdinary ∧
    (m.impediment.partyIsOwnSubjectWhereverResiding ∨ m.impediment.partyActuallyPresentInOwnTerritory)) ∨
  (m.isOccultCase ∧
    (((m.actorIsParishPastor ∨ m.actorIsProperlyDelegatedSacredMinister ∨
       m.actorIsPriestOrDeaconAssistingUnderCanon1116p2) ∧
      m.prescribedCanon1079p2ConditionsForThisActorInCanon1080CaseObserved) ∨
     (m.actorIsConfessor ∧ m.prescribedCanon1079p3ConditionsForThisConfessorInCanon1080CaseObserved)))

/-- C.1080 expressly excludes the item n.1 of c.1078 p2; the ordinary
ecclesiastical-law scope and absolute non-dispensability in p3 are preserved. -/
def DispensableImpedimentByCanon1080 (m : ImmediateMarriageDispensationCase) : Prop :=
  m.impediment.impedimentOfEcclesiasticalLaw ∧
    Not (ReservedImpedimentByCanon1078p2i1 m.impediment) ∧
    Not (ConsanguinityExcludedFromDispensationByCanon1078p3 m.impediment)

def ImmediateMarriageDispensationByCanon1080p1 (m : ImmediateMarriageDispensationCase) : Prop :=
  m.immediateMarriageDispensationFacultyUnderCanon1080p1 ↔
    m.impedimentDiscoveredWhenAllPreparedForWedding ∧ m.delayRisksProbableGraveEvil ∧
      m.cannotObtainDispensationFromCompetentAuthorityInTime ∧
      CompetentActorByCanon1080 m ∧ DispensableImpedimentByCanon1080 m

/-- A timely recourse opportunity to a local Ordinary who lacks competence
for the identified impediment does not supply a competent alternative. -/
def NoTimelyCompetentRecourseByCanon1080p2 (m : ImmediateMarriageDispensationCase) : Prop :=
  m.noTimeForRecourseToApostolicSee ∧
    (m.localOrdinaryCompetentToDispenseThisImpediment → m.noTimeForRecourseToLocalOrdinary)

def MarriageConvalidationDispensationByCanon1080p2 (m : ImmediateMarriageDispensationCase) : Prop :=
  m.convalidationDispensationFacultyUnderCanon1080p2 ↔
    m.delayRisksProbableGraveEvil ∧ NoTimelyCompetentRecourseByCanon1080p2 m ∧
      CompetentActorByCanon1080 m ∧ DispensableImpedimentByCanon1080 m

theorem canon1080p2_qualified_convalidation_case_has_same_dispensation_faculty
    (m : ImmediateMarriageDispensationCase) (rule : MarriageConvalidationDispensationByCanon1080p2 m)
    (qualified : m.delayRisksProbableGraveEvil ∧ NoTimelyCompetentRecourseByCanon1080p2 m ∧
      CompetentActorByCanon1080 m ∧ DispensableImpedimentByCanon1080 m) :
    m.convalidationDispensationFacultyUnderCanon1080p2 := rule.mpr qualified

def ImmediateMarriageDispensationByCanon1080 (m : ImmediateMarriageDispensationCase) : Prop :=
  ImmediateMarriageDispensationByCanon1080p1 m ∧ MarriageConvalidationDispensationByCanon1080p2 m

structure ExternalMarriageDispensationRecordCase where
  actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2 : Prop
  externalForumDispensationActuallyGrantedByActor : Prop
  owesImmediateNotificationToLocalOrdinaryOfDispensation : Prop
  dispensationMustBeEnteredInMarriageRegister : Prop
  reportActuallySent : Prop
  recordActuallyMade : Prop

def DispensationRecordByCanon1081 (m : ExternalMarriageDispensationRecordCase) : Prop :=
  m.actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2 ∧
    m.externalForumDispensationActuallyGrantedByActor →
      m.owesImmediateNotificationToLocalOrdinaryOfDispensation ∧
      m.dispensationMustBeEnteredInMarriageRegister

structure InternalMarriageDispensationRecordCase where
  dispensationActuallyGrantedFromOccultImpediment : Prop
  forumIsNonsacramentalInternalForum : Prop
  penitentiaryRescriptOverridesSecretRegisterRequirement : Prop
  penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect : Prop
  dispensationMustBeRecordedInBookKeptInSecretCuriaArchive : Prop
  formerlyOccultImpedimentLaterBecomesPublic : Prop
  furtherExternalForumDispensationNeededForThatSameImpediment : Prop

/-- An applicable Penitentiary rescript can provide otherwise to its reviewed
scope. A rescript overriding one default effect does not erase the other. -/
def InternalForumDispensationRecordByCanon1082 (m : InternalMarriageDispensationRecordCase) : Prop :=
  m.dispensationActuallyGrantedFromOccultImpediment ∧ m.forumIsNonsacramentalInternalForum →
    (Not m.penitentiaryRescriptOverridesSecretRegisterRequirement →
      m.dispensationMustBeRecordedInBookKeptInSecretCuriaArchive) ∧
    (Not m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect ∧
      m.formerlyOccultImpedimentLaterBecomesPublic →
      Not m.furtherExternalForumDispensationNeededForThatSameImpediment)

structure MarriageAgeRuleCase where
  malePartyCompletedAge : Nat
  femalePartyCompletedAge : Nat
  lawfulApplicableDispensationFromMalePartyAgeImpediment : Prop
  lawfulApplicableDispensationFromFemalePartyAgeImpediment : Prop
  ageRuleAllowsValidContracting : Prop

def MarriageAgeThresholdMetByCanon1083p1 (m : MarriageAgeRuleCase) : Prop :=
  m.malePartyCompletedAge >= 16 ∧ m.femalePartyCompletedAge >= 14

/-- The threshold is necessary for valid contracting as far as this
impediment is concerned, subject to an independently established applicable
dispensation. No sufficient condition for marriage validity is asserted. -/
def MarriageAgeByCanon1083p1 (m : MarriageAgeRuleCase) : Prop :=
  m.ageRuleAllowsValidContracting →
    (m.malePartyCompletedAge >= 16 ∨ m.lawfulApplicableDispensationFromMalePartyAgeImpediment) ∧
    (m.femalePartyCompletedAge >= 14 ∨ m.lawfulApplicableDispensationFromFemalePartyAgeImpediment)

structure ConferenceMarriageAgeRuleCase where
  authorityIsCompetentEpiscopalConference : Prop
  conferenceMayEstablishHigherAgeForLicitCelebration : Prop
  applicableHigherAgeEstablishedByConference : Prop
  partiesMeetApplicableHigherAge : Prop
  lawfulExceptionToHigherAgeRuleApplies : Prop
  ageRuleAllowsLicitCelebration : Prop

def HigherMarriageAgeByCanon1083p2 (m : ConferenceMarriageAgeRuleCase) : Prop :=
  (m.conferenceMayEstablishHigherAgeForLicitCelebration ↔ m.authorityIsCompetentEpiscopalConference) ∧
  (m.applicableHigherAgeEstablishedByConference ∧ m.ageRuleAllowsLicitCelebration →
    m.partiesMeetApplicableHigherAge ∨ m.lawfulExceptionToHigherAgeRuleApplies)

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

structure MarriageImpotenceCase where
  affectedPersonIsEitherParty : Prop
  impotenceToHaveIntercourse : Prop
  impotenceAntecedentToMarriage : Prop
  impotencePerpetual : Prop
  impotenceAbsolute : Prop
  impotenceRelative : Prop
  marriageInvalidDueToThisImpotence : Prop
  impotenceImpedimentDoubtOfLaw : Prop
  impotenceImpedimentDoubtOfFact : Prop
  suchDoubtStillPersists : Prop
  marriageMayBeImpededOnGroundOfThisDoubtAlone : Prop
  marriageMayBeDeclaredNullOnGroundOfThisDoubtAlone : Prop
  marriageNullityDeclaredForOtherProvenGround : Prop

def QualifiedDirimentImpotenceByCanon1084p1 (m : MarriageImpotenceCase) : Prop :=
  m.affectedPersonIsEitherParty ∧ m.impotenceToHaveIntercourse ∧ m.impotenceAntecedentToMarriage ∧
    m.impotencePerpetual ∧ (m.impotenceAbsolute ∨ m.impotenceRelative)

def ImpotenceByCanon1084p1 (m : MarriageImpotenceCase) : Prop :=
  QualifiedDirimentImpotenceByCanon1084p1 m → m.marriageInvalidDueToThisImpotence

def DoubtfulImpotenceByCanon1084p2 (m : MarriageImpotenceCase) : Prop :=
  (m.impotenceImpedimentDoubtOfLaw ∨ m.impotenceImpedimentDoubtOfFact) ∧ m.suchDoubtStillPersists →
    Not m.marriageMayBeImpededOnGroundOfThisDoubtAlone ∧
      Not m.marriageMayBeDeclaredNullOnGroundOfThisDoubtAlone

structure MarriageSterilityCase where
  sterility : Prop
  sterilityInItselfProhibitsMarriage : Prop
  sterilityInItselfInvalidatesMarriage : Prop
  marriageFactsForIndependentLegalGrounds : MarriagePreparation

/-- Sterility itself has neither effect. Other independent grounds,
including c.1098 deception, are preserved as distinct matters. -/
def SterilityByCanon1084p3 (m : MarriageSterilityCase) : Prop :=
  m.sterility → Not m.sterilityInItselfProhibitsMarriage ∧ Not m.sterilityInItselfInvalidatesMarriage

theorem canon1084p1_qualified_antecedent_perpetual_impotence_diriments_marriage
    (m : MarriageImpotenceCase) (rule : ImpotenceByCanon1084p1 m)
    (qualified : QualifiedDirimentImpotenceByCanon1084p1 m) :
    m.marriageInvalidDueToThisImpotence := rule qualified

theorem canon1084p2_persisting_legal_or_factual_impotence_doubt_blocks_action_on_that_ground
    (m : MarriageImpotenceCase) (rule : DoubtfulImpotenceByCanon1084p2 m)
    (doubt : (m.impotenceImpedimentDoubtOfLaw ∨ m.impotenceImpedimentDoubtOfFact) ∧ m.suchDoubtStillPersists) :
    Not m.marriageMayBeImpededOnGroundOfThisDoubtAlone ∧
      Not m.marriageMayBeDeclaredNullOnGroundOfThisDoubtAlone := rule doubt

theorem canon1084p3_sterility_itself_neither_prohibits_nor_invalidates
    (m : MarriageSterilityCase) (rule : SterilityByCanon1084p3 m) (sterile : m.sterility) :
    Not m.sterilityInItselfProhibitsMarriage ∧ Not m.sterilityInItselfInvalidatesMarriage := rule sterile

def PriorBondByCanon1085p1 (m : MarriagePreparation) : Prop :=
  m.priorMarriageBond -> m.marriageInvalid

theorem canon1085p1_prior_bond_precludes_valid_marriage_attempt
    (m : MarriagePreparation) (rule : PriorBondByCanon1085p1 m) (bond : m.priorMarriageBond) :
    m.marriageInvalid := rule bond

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

theorem canon1084p3_preserves_independent_canon1098_invalidity_ground
    (m : MarriageSterilityCase) (rule : SterilityByCanon1084p3 m) (sterile : m.sterility)
    (dolus : DolusByCanon1098 m.marriageFactsForIndependentLegalGrounds)
    (deception : m.marriageFactsForIndependentLegalGrounds.deceivedByDolusToObtainConsent ∧
      m.marriageFactsForIndependentLegalGrounds.otherPartyQualityGravelyPerturbsConjugalLife) :
    Not m.sterilityInItselfInvalidatesMarriage ∧ m.marriageFactsForIndependentLegalGrounds.marriageInvalid :=
  ⟨(rule sterile).2, dolus deception⟩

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
    (m : MarriageImpedimentAuthorityCase) (h : SupremeImpedimentAuthorityByCanon1075 m) :
    DivineProhibitionDeclarationByCanon1075p1 m ∧ NewBaptizedImpedimentByCanon1075p2 m := h

theorem canon1075p1_supreme_authority_alone_can_declare_divine_prohibition_or_diriment
    (m : MarriageImpedimentAuthorityCase) (h : DivineProhibitionDeclarationByCanon1075p1 m)
    (actor : m.authority) :
    (m.canAuthenticallyDeclareWhenDivineLawProhibitsMarriage actor ↔ m.isSupremeEcclesiasticalAuthority actor) ∧
      (m.canAuthenticallyDeclareWhenDivineLawDirimentsMarriage actor ↔ m.isSupremeEcclesiasticalAuthority actor) :=
  h actor

theorem canon1075p2_only_supreme_authority_can_establish_other_baptized_impediments
    (m : MarriageImpedimentAuthorityCase) (h : NewBaptizedImpedimentByCanon1075p2 m)
    (actor : m.authority) :
    m.canEstablishAdditionalImpedimentsForBaptized actor ↔ m.isSupremeEcclesiasticalAuthority actor := h actor

theorem canon1076_custom_cannot_introduce_or_contradict_impediment
    (m : MarriagePreparation) (h : CustomCannotCreateImpedimentByCanon1076 m)
    (custom : m.customIntroducesNewImpediment ∨ m.customContradictsExistingImpediment) :
    m.customImpedimentRejected := h custom

theorem canon1077p1_ordinary_prohibition_is_temporary_and_grave_cause_limited
    (m : TemporaryMarriageProhibitionCase) (h : TemporaryMarriageProhibitionByCanon1077p1 m)
    (faculty : m.ordinaryMayProhibitThisMarriageUnderCanon1077p1) :
    m.actorIsLocalOrdinary ∧ (m.partyIsOwnSubjectWhereverResiding ∨ m.partyActuallyPresentInOwnTerritory) ∧
      m.particularMarriageCase ∧ m.graveCause ∧ m.graveCausePersists ∧
      m.prohibitionLimitedInTimeToDurationOfCause := h.mp faculty

theorem canon1077p2_only_supreme_authority_can_add_diriment_clause
    (m : MarriageImpedimentAuthorityCase) (h : DirimentClauseAuthorityByCanon1077p2 m)
    (actor : m.authority) :
    m.canAddDirimentClauseToMarriageProhibition actor ↔ m.isSupremeEcclesiasticalAuthority actor := h actor

theorem canon1078p1_ordinary_dispensing_power_excludes_reserved_impediments
    (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (faculty : m.ordinaryHasDispensingFacultyUnderCanon1078p1) :
    Not (ReservedMarriageImpedimentsByCanon1078p2 m) := ((h.mp faculty).2.2.2).1

theorem canon1078p2i1_orders_and_pontifical_vows_are_reserved
    (m : MarriageImpedimentDispensationCase) (h : ReservedImpedimentByCanon1078p2i1 m) :
    ReservedMarriageImpedimentsByCanon1078p2 m := Or.inl h

theorem canon1078p2i2_crime_impediment_is_reserved
    (m : MarriageImpedimentDispensationCase) (h : ReservedImpedimentByCanon1078p2i2 m) :
    ReservedMarriageImpedimentsByCanon1078p2 m := Or.inr h

theorem canon1078p3_direct_and_second_degree_consanguinity_cannot_be_dispensed
    (m : MarriageImpedimentDispensationCase) (h : NonDispensableConsanguinityByCanon1078p3 m)
    (kinship : ConsanguinityExcludedFromDispensationByCanon1078p3 m) :
    Not m.actorMayLawfullyGrantDispensationFromThisImpediment := h kinship

theorem canon1081_owes_immediate_external_dispensation_report_and_registration
    (m : ExternalMarriageDispensationRecordCase) (h : DispensationRecordByCanon1081 m)
    (actor : m.actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2)
    (grant : m.externalForumDispensationActuallyGrantedByActor) :
    m.owesImmediateNotificationToLocalOrdinaryOfDispensation ∧
      m.dispensationMustBeEnteredInMarriageRegister := h ⟨actor, grant⟩

theorem canon1082_nonsacramental_internal_dispensation_requires_secret_register
    (m : InternalMarriageDispensationRecordCase) (h : InternalForumDispensationRecordByCanon1082 m)
    (dispensation : m.dispensationActuallyGrantedFromOccultImpediment)
    (forum : m.forumIsNonsacramentalInternalForum)
    (noRegisterOverride : Not m.penitentiaryRescriptOverridesSecretRegisterRequirement) :
    m.dispensationMustBeRecordedInBookKeptInSecretCuriaArchive :=
  (h (And.intro dispensation forum)).1 noRegisterOverride

theorem canon1082_later_publicity_needs_no_additional_external_grant_absent_applicable_override
    (m : InternalMarriageDispensationRecordCase) (h : InternalForumDispensationRecordByCanon1082 m)
    (dispensation : m.dispensationActuallyGrantedFromOccultImpediment)
    (forum : m.forumIsNonsacramentalInternalForum)
    (noExternalOverride : Not m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect)
    (publicLater : m.formerlyOccultImpedimentLaterBecomesPublic) :
    Not m.furtherExternalForumDispensationNeededForThatSameImpediment :=
  (h (And.intro dispensation forum)).2 (And.intro noExternalOverride publicLater)

theorem canon1083p1_minimum_age_thresholds_are_separate_by_sex
    (m : MarriageAgeRuleCase) (h : MarriageAgeByCanon1083p1 m)
    (allowed : m.ageRuleAllowsValidContracting)
    (noMaleDispensation : Not m.lawfulApplicableDispensationFromMalePartyAgeImpediment)
    (noFemaleDispensation : Not m.lawfulApplicableDispensationFromFemalePartyAgeImpediment) :
    MarriageAgeThresholdMetByCanon1083p1 m :=
  And.intro ((h allowed).1.elim id (fun dispensation => False.elim (noMaleDispensation dispensation)))
    ((h allowed).2.elim id (fun dispensation => False.elim (noFemaleDispensation dispensation)))

theorem canon1083p2_conference_higher_age_is_a_liceity_rule
    (m : ConferenceMarriageAgeRuleCase) (h : HigherMarriageAgeByCanon1083p2 m) :
    (m.conferenceMayEstablishHigherAgeForLicitCelebration ↔ m.authorityIsCompetentEpiscopalConference) ∧
      (m.applicableHigherAgeEstablishedByConference ∧ m.ageRuleAllowsLicitCelebration →
        m.partiesMeetApplicableHigherAge ∨ m.lawfulExceptionToHigherAgeRuleApplies) := h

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

theorem canon1064_ordinary_owes_due_organization_and_opportune_expert_hearing
    (m : MarriageAssistanceOrganizationCase) (h : OrganizedMarriageAssistanceByCanon1064 m)
    (scope : m.actorIsLocalOrdinary ∧ m.actorResponsibleForTheSameCanon1063Assistance m.assistance) :
    m.owesCareForDueOrganization m.assistance ∧
      (m.consultationSeemsOpportune m.assistance → m.owesHearingExperiencedAndExpertMen m.assistance ∧
        m.owesHearingExperiencedAndExpertWomen m.assistance) := h scope

theorem canon1065p1_owes_confirmation_before_admission_if_possible
    (m : ConfirmationBeforeMarriageCase) (h : ConfirmationBeforeMarriageByCanon1065p1 m)
    (unconfirmed : m.catholicPartyHasNotReceivedConfirmation)
    (possible : m.confirmationPossibleWithoutGraveInconvenience) :
    m.owesReceiptOfConfirmationBeforeAdmissionToMarriage := h ⟨unconfirmed, possible⟩

theorem canon1065p2_penitential_and_eucharistic_preparation_is_commended
    (m : MarriageSacramentsRecommendationCase) (h : MarriagePreparationSacramentsByCanon1065p2 m) :
    m.earnestRecommendationToApproachPenance ∧ m.earnestRecommendationToApproachMostHolyEucharist ∧
      m.recommendationDirectedToFruitfulReceptionOfMarriageSacrament := h

theorem canon1066_proceeding_requires_established_validity_and_liceity_clearance
    (m : PreMarriageInvestigationCase) (h : PreMarriageInvestigationByCanon1066 m)
    (proceed : m.mayProceedUnderCanon1066) :
    m.noObstacleToValidCelebrationEstablishedBeforeCelebration ∧
      m.noObstacleToLicitCelebrationEstablishedBeforeCelebration := h proceed

theorem canon1067_conference_sets_marriage_investigation_procedure
    (m : MarriageInvestigationProcedureCase) (h : InvestigationProcedureByCanon1067 m)
    (applicable : m.normsIssuedByCompetentEpiscopalConferenceApplyToThisInvestigation)
    (observed : m.applicableInvestigationNormsDiligentlyObserved) :
    m.pastorMayProceedToAssistUnderCanon1067 := h.2.2 ⟨applicable, observed⟩

theorem canon1068_death_danger_uses_party_affirmation_when_other_proof_absent
    (m : DeathDangerMarriageProofCase) (h : DeathDangerMarriageProofByCanon1068 m)
    (qualified : QualifiedMarriageAffirmationByCanon1068 m) :
    m.affirmationSufficesAsEvidenceUnderCanon1068 := h.mpr qualified

theorem canon1069_faithful_owes_known_impediment_disclosure
    (m : MarriageImpedimentReportingCase) (h : ImpedimentReportingByCanon1069 m)
    (faithful : m.actorIsFaithful) (known : m.actorKnowsImpedimentToThisMarriage) :
    m.owesDisclosureBeforeCelebration ∧
      (∀ recipient, m.disclosureToRecipientSatisfiesRecipientCondition recipient ↔
        EligibleDisclosureRecipientByCanon1069 recipient) := h ⟨faithful, known⟩

theorem canon1070_investigator_owes_prompt_authentic_result_notice
    (m : MarriageInvestigationNoticeCase) (h : InvestigationNoticeByCanon1070 m)
    (otherInvestigator : m.investigationsCompletedByOtherThanAssistingPastor) :
    m.owesNoticeToSameAssistingPastor ∧ m.owesNoticeConveyingInvestigationResults ∧
      m.owesNoticeThroughAuthenticDocument ∧ m.owesNoticeAsSoonAsPossible := h otherInvestigator

theorem canon1071_restricted_marriage_cases_require_ordinary_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : MarriageAssistanceLicenseByCanon1071 m)
    (restricted : RestrictedMarriageCaseByCanon1071 m) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i1_vagrant_marriage_requires_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : VagrantMarriageByCanon1071p1i1 m)
    (restricted : m.partiesAreVagrants) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i2_civilly_unrecognized_marriage_requires_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : CivillyBarredMarriageByCanon1071p1i2 m)
    (restricted : m.civilLawBarsOrDoesNotRecognizeMarriage) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i3_prior_natural_obligations_require_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : PriorNaturalObligationsByCanon1071p1i3 m)
    (restricted : m.naturalObligationsToPriorPartnerOrChildren) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i4_public_apostate_marriage_requires_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : PublicApostateMarriageByCanon1071p1i4 m)
    (restricted : m.partyNotoriouslyAbandonedCatholicFaith) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i5_censured_party_marriage_requires_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : CensuredPartyMarriageByCanon1071p1i5 m)
    (restricted : m.partyBoundByCensure) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i6_minor_marriage_requires_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : MinorMarriageByCanon1071p1i6 m)
    (restricted : m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p1i7_proxy_marriage_assistance_needs_license_or_necessity
    (m : RestrictedMarriageAssistanceCase) (h : ProxyMarriageByCanon1071p1i7 m)
    (restricted : m.marriageByProxyDescribedByCanon1105) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

theorem canon1071p2_apostate_marriage_license_requires_adapted_canon1125_norms
    (m : RestrictedMarriageAssistanceCase) (h : MarriageOfApostateLicenseByCanon1071p2 m)
    (apostate : m.partyNotoriouslyAbandonedCatholicFaith)
    (license : m.localOrdinaryGrantedLicenseForThisAssistance) :
    m.applicableCanon1125NormsObservedWithNecessaryAdaptations := h ⟨apostate, license⟩

theorem canon1072_pastors_owe_care_to_dissuade_underage_youth
    (m : PrematureMarriagePastoralCounselCase) (h : PrematureMarriagePastoralCounselByCanon1072 m)
    (pastor : m.actorIsPastorOfSouls)
    (young : m.youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom) :
    m.owesCareToDissuadeYouthFromCelebratingMarriage := h ⟨pastor, young⟩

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
