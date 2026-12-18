import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.BaptismAndConfirmation

/-! Book IV cc.959-1007. This model covers discipline, pastoral access,
confidentiality, penance, indulgence eligibility, and non-validity conditions
for anointing. Doctrinal and validity determinations remain separate. -/
namespace CanonLaw.Stage4.PenanceAndAnointing

structure PenanceDiscipline where
  confessionIndividualAndIntegral : Prop
  graveSinConsciouslyRecalled : Prop
  graveSinsConfessedInKindAndNumber : Prop
  graveSinsAfterBaptismUnremittedAndUnaccused : Prop
  venialConfessionCommended : Prop
  confessionMinisterIsPriest : Prop
  graveSinsRecalledAfterDiligentExamination : Prop
  penitentContriteAndResolvesAmendment : Prop
  ordinaryReconciliationUsesIndividualConfession : Prop
  physicalOrMoralImpossibility : Prop
  generalAbsolutionExceptional : Prop
  dangerOfDeathAndInsufficientTime : Prop
  graveNecessityFromPenitentAndConfessorShortage : Prop
  graveNecessityWouldOtherwiseDeprivePenitentsOfGraceOrCommunionWithoutTheirFault : Prop
  bishopAssessesPenitentCountAndConfessorAvailability : Prop
  diocesanBishopDeterminesGraveNecessity : Prop
  conferenceCriteriaObserved : Prop
  penitentDisposedForGeneralAbsolution : Prop
  penitentIntendsIndividualLaterConfession : Prop
  laterIndividualConfessionBeforeAnotherGeneralAbsolution : Prop
  justCausePreventsIndividualConfessionAfterGeneralAbsolution : Prop
  faithfulInstructedAboutGeneralAbsolutionRequirements : Prop
  individualConfessionPrecedesGeneralAbsolutionWhenTimeAllows : Prop
  confessionLocationChurchOrOratory : Prop
  conferenceConfessionalNormsObserved : Prop
  confessionalIsVisibleAndGrilleProtectsFreedom : Prop
  causeJustForConfessionOutsideConfessional : Prop
  confessionalLocationNormsSetByConference : Prop
  confessionOutsideConfessionalOnlyForJustCause : Prop
  priestHasConfessionalFaculty : Prop
  confessorSuitableByExamOrOtherEvidence : Prop
  confessorExercisesFacultyWithinScope : Prop
  interpreterUsePermitted : Prop
  interpreterUseAvoidsAbuseAndScandal : Prop
  alternateRiteConfessionAllowed : Prop
  confessorUsesPrudentDiscreetQuestions : Prop
  confessorAttendsToPenitentConditionAndAge : Prop
  confessorDoesNotSeekAccompliceName : Prop
  priestHasNoDoubtOfDisposition : Prop
  penitentRequestsAbsolution : Prop
  absolutionNotDeniedOrDelayed : Prop
  satisfactionProportionateToSinsAndPenitent : Prop
  penitentFulfillsImposedSatisfaction : Prop
  sacramentalSealKeptInviolable : Prop
  interpreterAndOtherRecipientsKeepSecret : Prop
  confessorNeverRevealsPenitentByAnyMeansOrForAnyReason : Prop
  confessorDoesNotUseConfessionalKnowledgeToPenitentHarm : Prop
  authorityDoesNotUseConfessionalKnowledgeInGovernance : Prop
  formationDirectorDoesNotHearHouseholdStudentConfessions : Prop
  studentFreelyRequestsParticularException : Prop
  pastoralMinisterProvidesRequestedConfession : Prop
  pastoralMinisterProvidesConfessionOpportunity : Prop
  urgentNeed : Prop
  anyConfessorHearsFaithful : Prop
  dangerOfDeathForConfession : Prop
  anyPriestHearsConfessionInDanger : Prop
  penitentRejectsSinAndResolvesAmendment : Prop
  faithfulReachedAgeOfDiscretion : Prop
  annualGraveConfessionDutyFulfilled : Prop
  baptizedFaithful : Prop
  faithfulNotExcommunicated : Prop
  stateOfGraceAtEndOfIndulgencedWork : Prop
  intentionToGainIndulgence : Prop
  prescribedWorkFulfilledInTimeAndManner : Prop
  indulgenceGrantedByCompetentAuthority : Prop
  indulgenceAuthorityRecognizedByLawOrGrantedByPope : Prop
  subdelegationExpresslyAllowedByHolySee : Prop
  lowerAuthoritySubdelegatesIndulgenceGrant : Prop
  particularIndulgenceLawObserved : Prop
  faithfulCanApplyIndulgenceToSelfOrDeceased : Prop
  anointingPastoralCareProvidedTimely : Prop
  groupAnointingRecipientsPreparedAndDisposed : Prop
  diocesanBishopSetsGroupAnointingNorms : Prop
  anointingMinisterIsPriest : Prop
  ministerHasPastoralCareOfRecipient : Prop
  ministerHasReasonableCauseToAnointOther : Prop
  otherPriestHasConsentOrPresumedConsentOfPastor : Prop
  priestCarriesBlessedOilForNecessity : Prop
  bishopEquivalentMayBlessAnointingOil : Prop
  emergencyPresbyterBlessesOilDuringSacrament : Prop
  presbyterEquivalentToDiocesanBishopBlessesOil : Prop
  presbyterInNecessityBlessesOilDuringAnointing : Prop
  recipientHasUseOfReason : Prop
  recipientBeginsDangerFromIllnessOrOldAge : Prop
  recipientRecoveredThenSeriouslyIllAgain : Prop
  sameIllnessHasBecomeMoreGrave : Prop
  recipientMayBeAtDangerOfDeath : Prop
  recipientMayBeDead : Prop
  recipientAskedAtLeastImplicitlyWhileComposMentis : Prop
  recipientObstinatelyPersistsInManifestGraveSin : Prop
  confessionMinisterIsLegitimate : Prop
  absolutionImpartedBySameMinister : Prop
  forgivenessForPostBaptismSins : Prop
  reconciliationWithChurch : Prop
  graveSinsCurrentlyCannotBeConfessed : Prop
  facultyGivenByLawOrCompetentAuthority : Prop
  facultyGrantConformsToCanon969 : Prop
  cardinalOrBishopHasWorldwideFacultyByLaw : Prop
  diocesanBishopHasNotDeniedFaculty : Prop
  habitualFacultyByOfficeOrOrdinaryGrant : Prop
  habitualFacultyWorldwideNotDenied : Prop
  instituteOfficeOrSuperiorGrantProvidesFaculty : Prop
  majorSuperiorHasNotDeniedFacultyToSubjects : Prop
  localOrdinaryOrPenitentiaryOrPastorHasOfficeFaculty : Prop
  officeFacultyWithinJurisdiction : Prop
  clericalPontificalInstituteSuperior : Prop
  superiorHasExecutiveGovernancePower : Prop
  houseSubjectsAndResidentsWithinScope : Prop
  canon630BoundaryObserved : Prop
  localOrdinaryGrantsAnyFaithfulFaculty : Prop
  religiousPresbyterHasSuperiorPermission : Prop
  religiousSuperiorGrantsHouseFaculty : Prop
  properOrdinaryHeardBeforeGrant : Prop
  habitualFacultyGranted : Prop
  facultyGrantedForIndefinitePeriod : Prop
  facultyGrantedForDefinitePeriod : Prop
  habitualFacultyGrantedInWriting : Prop
  facultyRevokedByGrantingOrdinary : Prop
  graveCauseForFacultyRevocation : Prop
  facultyRevokedByOtherOrdinary : Prop
  facultyLostEverywhereAfterGrantingOrdinaryRevocation : Prop
  facultyLostInRevokingTerritory : Prop
  revokingOrdinaryNotifiesProperOrdinaryOrSuperior : Prop
  facultyRevokedByProperMajorSuperior : Prop
  facultyLostForInstituteSubjectsEverywhere : Prop
  facultyRevokedByOtherCompetentSuperior : Prop
  facultyLostForThatSuperiorsSubjects : Prop
  facultyCeasesByLossOfOffice : Prop
  facultyCeasesByExcardination : Prop
  facultyCeasesByLossOfDomicile : Prop
  priestInDangerOfDeath : Prop
  priestWithoutFacultyCanAbsolveInDanger : Prop
  accompliceAbsolutionInSixthCommandment : Prop
  accompliceAbsolutionIsInvalid : Prop
  dangerOfDeathExceptionForAccomplice : Prop
  confessorActsAsJudgeAndPhysician : Prop
  confessorMinistersJusticeAndMercyForHonorAndSalvation : Prop
  confessorFollowsMagisteriumDoctrine : Prop
  confessorFollowsCompetentAuthorityNorms : Prop
  falseDenunciationOfInnocentConfessor : Prop
  falseDenunciationFormallyRetracted : Prop
  readyToRepairDenunciationDamages : Prop
  indulgenceTemporalPunishmentRemitted : Prop
  sinsGuiltAlreadyForgiven : Prop
  indulgenceRecipientProperlyDisposed : Prop
  indulgenceDefinedConditionsObserved : Prop
  churchDispensesTreasuryAuthoritatively : Prop
  indulgenceIsPartialOrPlenary : Prop
  partialTemporalPunishmentRemission : Prop
  plenaryTemporalPunishmentRemission : Prop
  dangerouslyIllFaithful : Prop
  churchCommendsIllToSufferingAndGlorifiedLord : Prop
  anointingUsesOil : Prop
  anointingUsesPrescribedWords : Prop
  anointingFollowsPrescribedOrderAndManner : Prop
  anointingNecessity : Prop
  singleAnointingPerformed : Prop
  anointingUsesForeheadOrOtherPart : Prop
  entireAnointingFormulaProffered : Prop
  ministerUsesOwnHand : Prop
  graveReasonForInstrument : Prop

def IndividualConfessionByCanon960 (p : PenanceDiscipline) : Prop :=
  p.confessionIndividualAndIntegral /\ p.ordinaryReconciliationUsesIndividualConfession

def SacramentalReconciliationByCanon959 (p : PenanceDiscipline) : Prop :=
  p.confessionMinisterIsLegitimate /\ p.penitentContriteAndResolvesAmendment /\
    p.absolutionImpartedBySameMinister /\ p.forgivenessForPostBaptismSins /\
    p.reconciliationWithChurch

def PenanceMinisterByCanon965 (p : PenanceDiscipline) : Prop :=
  p.confessionMinisterIsPriest

def GraveSinConfessionByCanon988p1 (p : PenanceDiscipline) : Prop :=
  p.graveSinsRecalledAfterDiligentExamination /\ p.graveSinsAfterBaptismUnremittedAndUnaccused /\
    p.graveSinsConfessedInKindAndNumber

def VenialConfessionByCanon988p2 (p : PenanceDiscipline) : Prop :=
  p.venialConfessionCommended

def GeneralAbsolutionExceptionByCanon961p1 (p : PenanceDiscipline) : Prop :=
  (p.dangerOfDeathAndInsufficientTime \/ p.graveNecessityFromPenitentAndConfessorShortage) /\
    p.diocesanBishopDeterminesGraveNecessity /\ p.conferenceCriteriaObserved

def GeneralAbsolutionDangerByCanon961p1i1 (p : PenanceDiscipline) : Prop :=
  p.dangerOfDeathAndInsufficientTime

def GeneralAbsolutionGraveNecessityByCanon961p1i2 (p : PenanceDiscipline) : Prop :=
  p.graveNecessityFromPenitentAndConfessorShortage /\
    p.graveNecessityWouldOtherwiseDeprivePenitentsOfGraceOrCommunionWithoutTheirFault

def BishopNecessityJudgmentByCanon961p2 (p : PenanceDiscipline) : Prop :=
  p.bishopAssessesPenitentCountAndConfessorAvailability /\ p.diocesanBishopDeterminesGraveNecessity /\
    p.conferenceCriteriaObserved

def GeneralAbsolutionDispositionByCanon962 (p : PenanceDiscipline) : Prop :=
  p.penitentDisposedForGeneralAbsolution /\ p.penitentIntendsIndividualLaterConfession

def GeneralAbsolutionValidityByCanon962p1 (p : PenanceDiscipline) : Prop :=
  p.penitentDisposedForGeneralAbsolution /\ p.penitentIntendsIndividualLaterConfession /\
    p.graveSinsCurrentlyCannotBeConfessed

def LaterConfessionByCanon963 (p : PenanceDiscipline) : Prop :=
  p.laterIndividualConfessionBeforeAnotherGeneralAbsolution \/
    p.justCausePreventsIndividualConfessionAfterGeneralAbsolution

def InstructionForGeneralAbsolutionByCanon962p2 (p : PenanceDiscipline) : Prop :=
  p.faithfulInstructedAboutGeneralAbsolutionRequirements /\
    p.individualConfessionPrecedesGeneralAbsolutionWhenTimeAllows

def ConfessionPlaceByCanon964 (p : PenanceDiscipline) : Prop :=
  (p.confessionLocationChurchOrOratory /\ p.conferenceConfessionalNormsObserved /\
    p.confessionalIsVisibleAndGrilleProtectsFreedom) \/ p.causeJustForConfessionOutsideConfessional

def ConfessionPlaceDefaultByCanon964p1 (p : PenanceDiscipline) : Prop :=
  p.confessionLocationChurchOrOratory

def ConfessionalNormByCanon964p2 (p : PenanceDiscipline) : Prop :=
  p.confessionalLocationNormsSetByConference /\ p.confessionalIsVisibleAndGrilleProtectsFreedom

def ConfessionOutsideConfessionalByCanon964p3 (p : PenanceDiscipline) : Prop :=
  p.confessionOutsideConfessionalOnlyForJustCause

def ConfessorFacultyByCanon966 (p : PenanceDiscipline) : Prop :=
  p.confessionMinisterIsPriest /\ p.priestHasConfessionalFaculty /\ p.confessorExercisesFacultyWithinScope

def FacultyGrantByCanon966p2 (p : PenanceDiscipline) : Prop :=
  p.facultyGivenByLawOrCompetentAuthority /\ p.facultyGrantConformsToCanon969

def CardinalOrBishopFacultyByCanon967p1 (p : PenanceDiscipline) : Prop :=
  p.cardinalOrBishopHasWorldwideFacultyByLaw /\ p.diocesanBishopHasNotDeniedFaculty

def HabitualConfessorWorldwideFacultyByCanon967p2 (p : PenanceDiscipline) : Prop :=
  p.habitualFacultyByOfficeOrOrdinaryGrant /\ p.habitualFacultyWorldwideNotDenied

def InstituteHouseConfessorFacultyByCanon967p3 (p : PenanceDiscipline) : Prop :=
  p.instituteOfficeOrSuperiorGrantProvidesFaculty /\ p.majorSuperiorHasNotDeniedFacultyToSubjects

def OfficeConfessorFacultyByCanon968p1 (p : PenanceDiscipline) : Prop :=
  p.localOrdinaryOrPenitentiaryOrPastorHasOfficeFaculty /\ p.officeFacultyWithinJurisdiction

def ReligiousSuperiorConfessorFacultyByCanon968p2 (p : PenanceDiscipline) : Prop :=
  p.clericalPontificalInstituteSuperior /\ p.superiorHasExecutiveGovernancePower /\
    p.houseSubjectsAndResidentsWithinScope /\ p.canon630BoundaryObserved

def OrdinaryConfessorGrantByCanon969p1 (p : PenanceDiscipline) : Prop :=
  p.localOrdinaryGrantsAnyFaithfulFaculty /\ p.religiousPresbyterHasSuperiorPermission

def ReligiousSuperiorGrantByCanon969p2 (p : PenanceDiscipline) : Prop :=
  p.religiousSuperiorGrantsHouseFaculty

def PriorOrdinaryConsultationByCanon971 (p : PenanceDiscipline) : Prop :=
  p.habitualFacultyGranted -> p.properOrdinaryHeardBeforeGrant

def FacultyDurationByCanon972 (p : PenanceDiscipline) : Prop :=
  p.facultyGrantedForIndefinitePeriod \/ p.facultyGrantedForDefinitePeriod

def WrittenHabitualFacultyByCanon973 (p : PenanceDiscipline) : Prop :=
  p.habitualFacultyGranted -> p.habitualFacultyGrantedInWriting

def FacultyRevocationByCanon974p1 (p : PenanceDiscipline) : Prop :=
  p.facultyRevokedByGrantingOrdinary -> p.graveCauseForFacultyRevocation

def FacultyTerritorialEffectByCanon974p2 (p : PenanceDiscipline) : Prop :=
  (p.facultyRevokedByGrantingOrdinary -> p.facultyLostEverywhereAfterGrantingOrdinaryRevocation) /\
    (p.facultyRevokedByOtherOrdinary -> p.facultyLostInRevokingTerritory)

def RevocationNotificationByCanon974p3 (p : PenanceDiscipline) : Prop :=
  p.revokingOrdinaryNotifiesProperOrdinaryOrSuperior

def SuperiorRevocationByCanon974p4 (p : PenanceDiscipline) : Prop :=
  (p.facultyRevokedByProperMajorSuperior -> p.facultyLostForInstituteSubjectsEverywhere) /\
    (p.facultyRevokedByOtherCompetentSuperior -> p.facultyLostForThatSuperiorsSubjects)

def FacultyCessationByCanon975 (p : PenanceDiscipline) : Prop :=
  p.facultyCeasesByLossOfOffice \/ p.facultyCeasesByExcardination \/ p.facultyCeasesByLossOfDomicile

def DangerAbsolutionByCanon976 (p : PenanceDiscipline) : Prop :=
  p.priestInDangerOfDeath -> p.priestWithoutFacultyCanAbsolveInDanger

def AccompliceAbsolutionBoundaryByCanon977 (p : PenanceDiscipline) : Prop :=
  p.accompliceAbsolutionInSixthCommandment ->
    (p.accompliceAbsolutionIsInvalid \/ p.dangerOfDeathExceptionForAccomplice)

def ConfessorRoleByCanon978p1 (p : PenanceDiscipline) : Prop :=
  p.confessorActsAsJudgeAndPhysician /\
    p.confessorMinistersJusticeAndMercyForHonorAndSalvation

def ConfessorNormsByCanon978p2 (p : PenanceDiscipline) : Prop :=
  p.confessorFollowsMagisteriumDoctrine /\ p.confessorFollowsCompetentAuthorityNorms

def FalseDenunciationByCanon982 (p : PenanceDiscipline) : Prop :=
  p.falseDenunciationOfInnocentConfessor ->
    (p.falseDenunciationFormallyRetracted /\ p.readyToRepairDenunciationDamages)

def ConfessionalKnowledgeProtectionByCanon984p1 (p : PenanceDiscipline) : Prop :=
  p.confessorDoesNotUseConfessionalKnowledgeToPenitentHarm

def ConfessionalGovernanceBoundaryByCanon984p2 (p : PenanceDiscipline) : Prop :=
  p.authorityDoesNotUseConfessionalKnowledgeInGovernance

def IndulgenceDefinitionByCanon992 (p : PenanceDiscipline) : Prop :=
  p.indulgenceTemporalPunishmentRemitted /\ p.sinsGuiltAlreadyForgiven /\
    p.indulgenceRecipientProperlyDisposed /\ p.indulgenceDefinedConditionsObserved /\
    p.churchDispensesTreasuryAuthoritatively

def IndulgenceDegreeByCanon993 (p : PenanceDiscipline) : Prop :=
  p.indulgenceIsPartialOrPlenary /\
    (p.partialTemporalPunishmentRemission \/ p.plenaryTemporalPunishmentRemission)

def AnointingSacramentByCanon998 (p : PenanceDiscipline) : Prop :=
  p.dangerouslyIllFaithful /\ p.churchCommendsIllToSufferingAndGlorifiedLord /\
    p.anointingUsesOil /\ p.anointingUsesPrescribedWords

def AnointingOilBlessingByCanon999 (p : PenanceDiscipline) : Prop :=
  p.presbyterEquivalentToDiocesanBishopBlessesOil \/ p.presbyterInNecessityBlessesOilDuringAnointing

def AnointingOilBlessingHeadingByCanon999 (p : PenanceDiscipline) : Prop :=
  AnointingOilBlessingByCanon999 p

def AnointingFormByCanon1000p1 (p : PenanceDiscipline) : Prop :=
  (p.anointingFollowsPrescribedOrderAndManner /\ p.anointingUsesPrescribedWords) \/
    (p.anointingNecessity /\ p.singleAnointingPerformed /\
      p.anointingUsesForeheadOrOtherPart /\ p.entireAnointingFormulaProffered)

def AnointingMinisterHandByCanon1000p2 (p : PenanceDiscipline) : Prop :=
  p.ministerUsesOwnHand \/ p.graveReasonForInstrument

def AnointingMinisterValidityByCanon1003p1 (p : PenanceDiscipline) : Prop :=
  p.anointingMinisterIsPriest

def AnointingExclusionByCanon1007 (p : PenanceDiscipline) : Prop :=
  Not p.recipientObstinatelyPersistsInManifestGraveSin

def SuitableConfessorByCanon970 (p : PenanceDiscipline) : Prop :=
  p.confessorSuitableByExamOrOtherEvidence

def ConfessorPastoralConductByCanon979 (p : PenanceDiscipline) : Prop :=
  p.confessorUsesPrudentDiscreetQuestions /\ p.confessorAttendsToPenitentConditionAndAge /\
    p.confessorDoesNotSeekAccompliceName

def RequestedAbsolutionByCanon980 (p : PenanceDiscipline) : Prop :=
  (p.priestHasNoDoubtOfDisposition /\ p.penitentRequestsAbsolution) -> p.absolutionNotDeniedOrDelayed

def PenitentialSatisfactionByCanon981 (p : PenanceDiscipline) : Prop :=
  p.satisfactionProportionateToSinsAndPenitent /\ p.penitentFulfillsImposedSatisfaction

def ConfessionalSealByCanon983p1 (p : PenanceDiscipline) : Prop :=
  p.sacramentalSealKeptInviolable /\ p.confessorNeverRevealsPenitentByAnyMeansOrForAnyReason

def ConfessionalSealByCanon983p2 (p : PenanceDiscipline) : Prop :=
  p.interpreterAndOtherRecipientsKeepSecret

def ConfessionalKnowledgeByCanon984 (p : PenanceDiscipline) : Prop :=
  p.confessorDoesNotUseConfessionalKnowledgeToPenitentHarm /\
    p.authorityDoesNotUseConfessionalKnowledgeInGovernance

def StudentConfessionBoundaryByCanon985 (p : PenanceDiscipline) : Prop :=
  p.formationDirectorDoesNotHearHouseholdStudentConfessions \/ p.studentFreelyRequestsParticularException

def ConfessionProvisionByCanon986p1 (p : PenanceDiscipline) : Prop :=
  p.pastoralMinisterProvidesRequestedConfession /\ p.pastoralMinisterProvidesConfessionOpportunity

def EmergencyConfessionByCanon986p2 (p : PenanceDiscipline) : Prop :=
  (p.urgentNeed -> p.anyConfessorHearsFaithful) /\
    (p.dangerOfDeathForConfession -> p.anyPriestHearsConfessionInDanger)

def PenitentDispositionByCanon987 (p : PenanceDiscipline) : Prop :=
  p.penitentRejectsSinAndResolvesAmendment

def AnnualGraveConfessionByCanon989 (p : PenanceDiscipline) : Prop :=
  p.faithfulReachedAgeOfDiscretion -> p.annualGraveConfessionDutyFulfilled

def IndulgenceApplicationByCanon994 (p : PenanceDiscipline) : Prop :=
  p.faithfulCanApplyIndulgenceToSelfOrDeceased

def OilBlessingByCanon999maini1 (p : PenanceDiscipline) : Prop :=
  p.presbyterEquivalentToDiocesanBishopBlessesOil

def OilBlessingByCanon999maini2 (p : PenanceDiscipline) : Prop :=
  p.presbyterInNecessityBlessesOilDuringAnointing

def ConfessionByInterpreterByCanon990 (p : PenanceDiscipline) : Prop :=
  p.interpreterUsePermitted /\ p.interpreterUseAvoidsAbuseAndScandal /\ p.interpreterAndOtherRecipientsKeepSecret

def AlternateRiteConfessorByCanon991 (p : PenanceDiscipline) : Prop :=
  p.alternateRiteConfessionAllowed /\ p.confessorExercisesFacultyWithinScope

def IndulgenceGrantAuthorityByCanon995 (p : PenanceDiscipline) : Prop :=
  p.indulgenceGrantedByCompetentAuthority /\ p.indulgenceAuthorityRecognizedByLawOrGrantedByPope /\
    (p.lowerAuthoritySubdelegatesIndulgenceGrant -> p.subdelegationExpresslyAllowedByHolySee)

def IndulgenceGrantByCanon995p1 (p : PenanceDiscipline) : Prop :=
  p.indulgenceAuthorityRecognizedByLawOrGrantedByPope

def IndulgenceSubdelegationByCanon995p2 (p : PenanceDiscipline) : Prop :=
  p.lowerAuthoritySubdelegatesIndulgenceGrant -> p.subdelegationExpresslyAllowedByHolySee

def IndulgenceCapacityByCanon996p1 (p : PenanceDiscipline) : Prop :=
  p.baptizedFaithful /\ p.faithfulNotExcommunicated /\ p.stateOfGraceAtEndOfIndulgencedWork

def IndulgenceAcquisitionByCanon996p2 (p : PenanceDiscipline) : Prop :=
  p.intentionToGainIndulgence /\ p.prescribedWorkFulfilledInTimeAndManner

def IndulgenceParticularLawByCanon997 (p : PenanceDiscipline) : Prop :=
  p.particularIndulgenceLawObserved

def TimelyAnointingByCanon1001 (p : PenanceDiscipline) : Prop :=
  p.anointingPastoralCareProvidedTimely

def GroupAnointingByCanon1002 (p : PenanceDiscipline) : Prop :=
  p.groupAnointingRecipientsPreparedAndDisposed /\ p.diocesanBishopSetsGroupAnointingNorms

def AnointingPastoralMinisterByCanon1003p2 (p : PenanceDiscipline) : Prop :=
  p.anointingMinisterIsPriest /\
    (p.ministerHasPastoralCareOfRecipient \/
      (p.ministerHasReasonableCauseToAnointOther /\ p.otherPriestHasConsentOrPresumedConsentOfPastor))

def CarryOilByCanon1003p3 (p : PenanceDiscipline) : Prop :=
  p.priestCarriesBlessedOilForNecessity

def AnointingRecipientByCanon1004p1 (p : PenanceDiscipline) : Prop :=
  p.recipientHasUseOfReason /\ p.recipientBeginsDangerFromIllnessOrOldAge

def RepeatAnointingByCanon1004p2 (p : PenanceDiscipline) : Prop :=
  p.recipientRecoveredThenSeriouslyIllAgain \/ p.sameIllnessHasBecomeMoreGrave

def DoubtfulAnointingByCanon1005 (p : PenanceDiscipline) : Prop :=
  p.recipientMayBeAtDangerOfDeath \/ p.recipientMayBeDead

def ImplicitAnointingRequestByCanon1006 (p : PenanceDiscipline) : Prop :=
  p.recipientAskedAtLeastImplicitlyWhileComposMentis

theorem canon960_individual_integral_confession_is_ordinary_route
    (p : PenanceDiscipline) (h : IndividualConfessionByCanon960 p) :
    p.confessionIndividualAndIntegral /\ p.ordinaryReconciliationUsesIndividualConfession := h

theorem canon988p1_grave_sins_are_confessed_after_examination_in_kind_and_number
    (p : PenanceDiscipline) (h : GraveSinConfessionByCanon988p1 p) :
    p.graveSinsRecalledAfterDiligentExamination /\ p.graveSinsAfterBaptismUnremittedAndUnaccused /\
      p.graveSinsConfessedInKindAndNumber := h

theorem canon988p2_venial_confession_is_commended
    (p : PenanceDiscipline) (h : VenialConfessionByCanon988p2 p) : p.venialConfessionCommended := h

theorem canon961p1_general_absolution_requires_exception_and_episcopal_judgment
    (p : PenanceDiscipline) (h : GeneralAbsolutionExceptionByCanon961p1 p) :
    (p.dangerOfDeathAndInsufficientTime \/ p.graveNecessityFromPenitentAndConfessorShortage) /\
    p.diocesanBishopDeterminesGraveNecessity /\ p.conferenceCriteriaObserved := h

theorem canon961p1i1_danger_of_death_requires_insufficient_confession_time
    (p : PenanceDiscipline) (h : GeneralAbsolutionDangerByCanon961p1i1 p) :
    p.dangerOfDeathAndInsufficientTime := h

theorem canon961p1i2_grave_necessity_requires_penitent_risk_without_fault
    (p : PenanceDiscipline) (h : GeneralAbsolutionGraveNecessityByCanon961p1i2 p) :
    p.graveNecessityFromPenitentAndConfessorShortage /\
      p.graveNecessityWouldOtherwiseDeprivePenitentsOfGraceOrCommunionWithoutTheirFault := h

theorem canon961p2_bishop_judges_necessity_under_conference_criteria
    (p : PenanceDiscipline) (h : BishopNecessityJudgmentByCanon961p2 p) :
    p.bishopAssessesPenitentCountAndConfessorAvailability /\ p.diocesanBishopDeterminesGraveNecessity /\
      p.conferenceCriteriaObserved := h

theorem canon962_general_absolution_recipient_intends_later_individual_confession
    (p : PenanceDiscipline) (h : GeneralAbsolutionDispositionByCanon962 p) :
    p.penitentDisposedForGeneralAbsolution /\ p.penitentIntendsIndividualLaterConfession := h

theorem canon962p2_general_absolution_is_explained_and_individual_confession_precedes_when_possible
    (p : PenanceDiscipline) (h : InstructionForGeneralAbsolutionByCanon962p2 p) :
    p.faithfulInstructedAboutGeneralAbsolutionRequirements /\
      p.individualConfessionPrecedesGeneralAbsolutionWhenTimeAllows := h

theorem canon963_individual_confession_precedes_another_general_absolution
    (p : PenanceDiscipline) (h : LaterConfessionByCanon963 p) :
    p.laterIndividualConfessionBeforeAnotherGeneralAbsolution \/
      p.justCausePreventsIndividualConfessionAfterGeneralAbsolution := h

theorem canon964_confessional_place_and_privacy_follow_norms_or_just_cause
    (p : PenanceDiscipline) (h : ConfessionPlaceByCanon964 p) :
    (p.confessionLocationChurchOrOratory /\ p.conferenceConfessionalNormsObserved /\
      p.confessionalIsVisibleAndGrilleProtectsFreedom) \/ p.causeJustForConfessionOutsideConfessional := h

theorem canon964p1_church_or_oratory_is_proper_confession_place
    (p : PenanceDiscipline) (h : ConfessionPlaceDefaultByCanon964p1 p) :
    p.confessionLocationChurchOrOratory := h

theorem canon964p2_confessional_norms_preserve_visibility_and_privacy
    (p : PenanceDiscipline) (h : ConfessionalNormByCanon964p2 p) :
    p.confessionalLocationNormsSetByConference /\ p.confessionalIsVisibleAndGrilleProtectsFreedom := h

theorem canon964p3_confession_outside_confessional_requires_just_cause
    (p : PenanceDiscipline) (h : ConfessionOutsideConfessionalByCanon964p3 p) :
    p.confessionOutsideConfessionalOnlyForJustCause := h

theorem canon970_confessional_faculty_requires_suitability
    (p : PenanceDiscipline) (h : SuitableConfessorByCanon970 p) :
    p.confessorSuitableByExamOrOtherEvidence := h

theorem canon979_questions_are_prudent_and_do_not_seek_accomplice_identity
    (p : PenanceDiscipline) (h : ConfessorPastoralConductByCanon979 p) :
    p.confessorUsesPrudentDiscreetQuestions /\ p.confessorAttendsToPenitentConditionAndAge /\
      p.confessorDoesNotSeekAccompliceName := h

theorem canon980_requested_absolution_is_not_delayed_when_disposition_is_clear
    (p : PenanceDiscipline) (h : RequestedAbsolutionByCanon980 p)
    (clear : p.priestHasNoDoubtOfDisposition /\ p.penitentRequestsAbsolution) :
    p.absolutionNotDeniedOrDelayed := h clear

theorem canon981_satisfaction_is_fitted_and_penitent_fulfills_it
    (p : PenanceDiscipline) (h : PenitentialSatisfactionByCanon981 p) :
    p.satisfactionProportionateToSinsAndPenitent /\ p.penitentFulfillsImposedSatisfaction := h

theorem canon983p1_seal_forbids_revelation_by_any_means_or_reason
    (p : PenanceDiscipline) (h : ConfessionalSealByCanon983p1 p) :
    p.sacramentalSealKeptInviolable /\ p.confessorNeverRevealsPenitentByAnyMeansOrForAnyReason := h

theorem canon983p2_interpreters_and_others_keep_confession_secret
    (p : PenanceDiscipline) (h : ConfessionalSealByCanon983p2 p) :
    p.interpreterAndOtherRecipientsKeepSecret := h

theorem canon984_confessional_knowledge_is_barred_from_harm_and_governance
    (p : PenanceDiscipline) (h : ConfessionalKnowledgeByCanon984 p) :
    p.confessorDoesNotUseConfessionalKnowledgeToPenitentHarm /\
      p.authorityDoesNotUseConfessionalKnowledgeInGovernance := h

theorem canon985_household_confession_bar_has_narrow_free_request_exception
    (p : PenanceDiscipline) (h : StudentConfessionBoundaryByCanon985 p) :
    p.formationDirectorDoesNotHearHouseholdStudentConfessions \/ p.studentFreelyRequestsParticularException := h

theorem canon986p1_pastoral_care_provides_requested_confession_and_opportunity
    (p : PenanceDiscipline) (h : ConfessionProvisionByCanon986p1 p) :
    p.pastoralMinisterProvidesRequestedConfession /\ p.pastoralMinisterProvidesConfessionOpportunity := h

theorem canon986p2_emergency_and_danger_expand_confession_duty
    (p : PenanceDiscipline) (h : EmergencyConfessionByCanon986p2 p) :
    (p.urgentNeed -> p.anyConfessorHearsFaithful) /\
      (p.dangerOfDeathForConfession -> p.anyPriestHearsConfessionInDanger) := h

theorem canon987_penitent_rejects_sin_and_resolves_amendment
    (p : PenanceDiscipline) (h : PenitentDispositionByCanon987 p) :
    p.penitentRejectsSinAndResolvesAmendment := h

theorem canon989_grave_sins_are_confessed_at_least_annually
    (p : PenanceDiscipline) (h : AnnualGraveConfessionByCanon989 p) :
    p.faithfulReachedAgeOfDiscretion -> p.annualGraveConfessionDutyFulfilled := h

theorem canon990_interpreter_assists_confession_under_secrecy_and_without_abuse
    (p : PenanceDiscipline) (h : ConfessionByInterpreterByCanon990 p) :
    p.interpreterUsePermitted /\ p.interpreterUseAvoidsAbuseAndScandal /\
      p.interpreterAndOtherRecipientsKeepSecret := h

theorem canon991_faithful_may_choose_an_approved_confessor_of_another_rite
    (p : PenanceDiscipline) (h : AlternateRiteConfessorByCanon991 p) :
    p.alternateRiteConfessionAllowed /\ p.confessorExercisesFacultyWithinScope := h

theorem canon995_indulgence_grant_and_subdelegation_require_competence
    (p : PenanceDiscipline) (h : IndulgenceGrantAuthorityByCanon995 p) :
    p.indulgenceGrantedByCompetentAuthority /\ p.indulgenceAuthorityRecognizedByLawOrGrantedByPope /\
      (p.lowerAuthoritySubdelegatesIndulgenceGrant -> p.subdelegationExpresslyAllowedByHolySee) := h

theorem canon995p1_indulgence_grant_is_reserved_to_authorized_persons
    (p : PenanceDiscipline) (h : IndulgenceGrantByCanon995p1 p) :
    p.indulgenceAuthorityRecognizedByLawOrGrantedByPope := h

theorem canon995p2_subdelegation_requires_express_apostolic_indult
    (p : PenanceDiscipline) (h : IndulgenceSubdelegationByCanon995p2 p)
    (delegates : p.lowerAuthoritySubdelegatesIndulgenceGrant) :
    p.subdelegationExpresslyAllowedByHolySee := h delegates

theorem canon996p1_indulgence_capacity_has_baptism_censure_and_grace_conditions
    (p : PenanceDiscipline) (h : IndulgenceCapacityByCanon996p1 p) :
    p.baptizedFaithful /\ p.faithfulNotExcommunicated /\ p.stateOfGraceAtEndOfIndulgencedWork := h

theorem canon996p2_indulgence_requires_intention_and_prescribed_work
    (p : PenanceDiscipline) (h : IndulgenceAcquisitionByCanon996p2 p) :
    p.intentionToGainIndulgence /\ p.prescribedWorkFulfilledInTimeAndManner := h

theorem canon997_indulgences_follow_particular_law
    (p : PenanceDiscipline) (h : IndulgenceParticularLawByCanon997 p) :
    p.particularIndulgenceLawObserved := h

theorem canon994_faithful_may_gain_indulgence_for_self_or_apply_to_deceased
    (p : PenanceDiscipline) (h : IndulgenceApplicationByCanon994 p) :
    p.faithfulCanApplyIndulgenceToSelfOrDeceased := h

theorem canon999_oil_blessing_has_ordinary_and_necessity_routes
    (p : PenanceDiscipline) (h : AnointingOilBlessingByCanon999 p) :
    p.presbyterEquivalentToDiocesanBishopBlessesOil \/ p.presbyterInNecessityBlessesOilDuringAnointing := h

theorem canon999maini1_equivalent_authority_blesses_anointing_oil
    (p : PenanceDiscipline) (h : OilBlessingByCanon999maini1 p) :
    p.presbyterEquivalentToDiocesanBishopBlessesOil := h

theorem canon999maini2_presbyter_blesses_oil_only_in_necessity_during_rite
    (p : PenanceDiscipline) (h : OilBlessingByCanon999maini2 p) :
    p.presbyterInNecessityBlessesOilDuringAnointing := h

theorem canon1001_anointing_is_provided_at_opportune_time
    (p : PenanceDiscipline) (h : TimelyAnointingByCanon1001 p) :
    p.anointingPastoralCareProvidedTimely := h

theorem canon1002_common_anointing_requires_prepared_recipients_and_bishop_norms
    (p : PenanceDiscipline) (h : GroupAnointingByCanon1002 p) :
    p.groupAnointingRecipientsPreparedAndDisposed /\ p.diocesanBishopSetsGroupAnointingNorms := h

theorem canon1003p2_priest_ministers_by_pastoral_assignment_or_reasonable_cause
    (p : PenanceDiscipline) (h : AnointingPastoralMinisterByCanon1003p2 p) :
    p.anointingMinisterIsPriest /\
      (p.ministerHasPastoralCareOfRecipient \/
        (p.ministerHasReasonableCauseToAnointOther /\ p.otherPriestHasConsentOrPresumedConsentOfPastor)) := h

theorem canon1003p3_priest_may_carry_blessed_oil_for_need
    (p : PenanceDiscipline) (h : CarryOilByCanon1003p3 p) : p.priestCarriesBlessedOilForNecessity := h

theorem canon1004p1_anointing_recipient_has_reason_and_danger_from_illness_or_age
    (p : PenanceDiscipline) (h : AnointingRecipientByCanon1004p1 p) :
    p.recipientHasUseOfReason /\ p.recipientBeginsDangerFromIllnessOrOldAge := h

theorem canon1004p2_serious_recurrence_or_worsening_allows_repeat_anointing
    (p : PenanceDiscipline) (h : RepeatAnointingByCanon1004p2 p) :
    p.recipientRecoveredThenSeriouslyIllAgain \/ p.sameIllnessHasBecomeMoreGrave := h

theorem canon1005_doubt_about_condition_does_not_preclude_anointing
    (p : PenanceDiscipline) (h : DoubtfulAnointingByCanon1005 p) :
    p.recipientMayBeAtDangerOfDeath \/ p.recipientMayBeDead := h

theorem canon1006_implicit_request_while_compos_mentis_is_sufficient
    (p : PenanceDiscipline) (h : ImplicitAnointingRequestByCanon1006 p) :
    p.recipientAskedAtLeastImplicitlyWhileComposMentis := h

end CanonLaw.Stage4.PenanceAndAnointing
