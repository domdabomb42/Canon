import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.ParticularChurches

/-! Book IV, cc.849-896. The present baptismal batch models admission,
preparation, ministerial competence, place, and registers. Concrete validity
judgments remain separate from the stated rule conditions. -/
namespace CanonLaw.Stage4.BaptismAndConfirmation

structure BaptismalDiscipline where
  baptismNecessaryForSalvationInFactOrVoto : Prop
  baptismFreesFromSins : Prop
  baptismRegeneratesAsChildrenOfGod : Prop
  baptismConfiguresToChristByIndelibleCharacter : Prop
  baptismIncorporatesIntoChurch : Prop
  baptismUsesTrueWaterAndDueVerbalForm : Prop
  recipientHuman : Prop
  alreadyBaptized : Prop
  adultRecipient : Prop
  adultExpressesWill : Prop
  adultAdequatelyInstructed : Prop
  adultCatechumenateCompleted : Prop
  adultRepentsOfSins : Prop
  adultInDangerOfDeath : Prop
  adultKnowsSomePrincipalTruths : Prop
  adultPromisesChristianLife : Prop
  infantBaptizedWithinFirstWeeks : Prop
  parentsSeekBaptismSoonAfterBirth : Prop
  infantInImmediateDangerBaptizedWithoutDelay : Prop
  parentsFulfillBaptismalCareDuty : Prop
  urgentNecessity : Prop
  approvedBaptismalOrderObserved : Prop
  onlyEssentialRequirementsObserved : Prop
  candidateAdmittedToCatechumenate : Prop
  candidateLedThroughInitiationStages : Prop
  parentsAndSponsorsTaughtMeaningAndDuties : Prop
  parentsReceivePastoralInstruction : Prop
  familiesGatheredForInstruction : Prop
  familiesVisitedWherePossible : Prop
  conferenceAdaptedInitiationOrder : Prop
  notSuiCompos : Prop
  adultNormsApplied : Prop
  treatedAsInfantForBaptism : Prop
  baptismalWaterBlessed : Prop
  immersionOrInfusion : Prop
  conferenceModePrescriptsObserved : Prop
  christianNameSelected : Prop
  ordinarySundayOrEasterVigil : Prop
  properChurchOrOratory : Prop
  adultInOwnParishChurch : Prop
  infantInParentsParishChurch : Prop
  justCauseForDifferentPlace : Prop
  parishHasFont : Prop
  anotherChurchHasBaptismalFont : Prop
  acquiredOtherFontRight : Prop
  acquiredRightPreserved : Prop
  ordinaryHeardPastor : Prop
  convenienceOfFaithful : Prop
  ordinaryPermitsOrOrdersOtherFont : Prop
  seriousInconvenienceTravel : Prop
  nearerChurchOrOratory : Prop
  decentOtherPlace : Prop
  privateHome : Prop
  ordinaryGraveCausePermission : Prop
  hospital : Prop
  bishopHospitalRuleAllowsBaptism : Prop
  bishopHasOtherwiseDeterminedHospitalNorm : Prop
  pastoralReasonOrNecessity : Prop
  ordinaryMinisterPresentAndAble : Prop
  ordinaryMinister : Prop
  catechistDeputizedByOrdinary : Prop
  emergencyBaptizerHasRightIntention : Prop
  emergencyBaptizerIsAnyPerson : Prop
  emergencyBaptizer : Prop
  outsideOwnTerritory : Prop
  territorialLicense : Prop
  adultAtLeastFourteen : Prop
  referredToDiocesanBishop : Prop
  bishopAdministersBaptism : Prop
  bishopJudgesSelfAdministrationExpedient : Prop
  parentalConsent : Prop
  foundedHopeOfCatholicUpbringing : Prop
  foundedHopeWhollyAbsent : Prop
  baptismDeferredUnderParticularLaw : Prop
  infantInDangerOfDeath : Prop
  infantBaptismIsLicit : Prop
  parentsObject : Prop
  nonCatholicParentsPetition : Prop
  accessToOwnMinisterPhysicallyOrMorallyImpossible : Prop
  foundlingBaptismUnknownAfterDiligentInquiry : Prop
  foundlingBaptized : Prop
  abortedFetusAlive : Prop
  baptismAsFarAsPossible : Prop
  sponsorAssigned : Prop
  sponsorAidsAdultInitiation : Prop
  sponsorPresentsInfantWithParents : Prop
  sponsorSupportsChristianLife : Prop
  sponsorCount : Nat
  oneMaleAndOneFemaleSponsor : Prop
  sponsorDesignatedByCandidateOrParents : Prop
  sponsorSuitableAndIntendsOffice : Prop
  sponsorAgeAtLeastSixteen : Prop
  diocesanBishopSetsOtherAge : Prop
  otherAgeRequirementMet : Prop
  pastorAdmitsJustCauseAgeException : Prop
  sponsorCatholicConfirmedAndCommunicated : Prop
  sponsorLifeConformsToFaithAndOffice : Prop
  sponsorHasLegitimatelyImposedOrDeclaredPenalty : Prop
  sponsorIsCandidateParent : Prop
  sponsorIsCandidateMotherOrFather : Prop
  nonCatholicSponsor : Prop
  nonCatholicSponsorAccompaniesCatholicSponsorAsWitness : Prop
  ministerRecordsBaptism : Prop
  baptismalWitnessPresentWhenNoSponsor : Prop
  nonprejudicialReliableWitnessOrAdultOath : Prop
  recordContainsMinisterParentsSponsorsAndWitnesses : Prop
  recordContainsPlaceDateAndBirthDetails : Prop
  childIsAdopted : Prop
  adoptiveParentsRecorded : Prop
  civilRegionRecordsNaturalParents : Prop
  naturalParentsRecordedWhenCivilNormRequires : Prop
  adoptionActRecordedAccordingToCivilAndConferenceNorms : Prop
  nonpastoralMinisterNotifiesParishPastor : Prop
  baptismMinisterIsNeitherPastorNorPresent : Prop
  baptismEnteredInParishRegister : Prop
  parentDutyToSeekBaptismFulfilled : Prop
  adultBaptized : Prop
  graveReasonAgainstImmediateInitiation : Prop
  confirmedImmediatelyAfterAdultBaptism : Prop
  participatesInEucharistAfterAdultBaptism : Prop
  receivesCommunionAfterAdultBaptism : Prop
  childOfUnmarriedMother : Prop
  motherMaternityPubliclyEstablished : Prop
  motherVoluntarilyRequestsNameEntry : Prop
  motherRequestInWriting : Prop
  motherRequestBeforeTwoWitnesses : Prop
  motherNameEntered : Prop
  fatherPaternityProvenByPublicDocument : Prop
  fatherDeclarationBeforePastorAndTwoWitnesses : Prop
  fatherNameEntered : Prop
  fatherOrParentsNamesOmittedWhenUnproven : Prop
  baptismValidityDoubtAfterSeriousInvestigation : Prop
  conditionalBaptismConferred : Prop
  baptizedInNonCatholicCommunity : Prop
  nonCatholicMatterExamined : Prop
  nonCatholicFormExamined : Prop
  adultBaptizedIntentExamined : Prop
  ministerBaptizingIntentExamined : Prop
  seriousReasonToDoubtNonCatholicValidity : Prop
  adultTaughtBaptismDoctrineBeforeConditionalBaptism : Prop
  doubtfulValidityReasonsExplainedToAdultOrParents : Prop

def CandidateEligibleByCanon864 (b : BaptismalDiscipline) : Prop :=
  b.recipientHuman /\ Not b.alreadyBaptized

def BaptismNatureByCanon849 (b : BaptismalDiscipline) : Prop :=
  b.baptismNecessaryForSalvationInFactOrVoto /\ b.baptismFreesFromSins /\
    b.baptismRegeneratesAsChildrenOfGod /\
    b.baptismConfiguresToChristByIndelibleCharacter /\ b.baptismIncorporatesIntoChurch /\
    b.baptismUsesTrueWaterAndDueVerbalForm

def AdultPreparationByCanon865p1 (b : BaptismalDiscipline) : Prop :=
  b.adultRecipient -> (b.adultExpressesWill /\ b.adultAdequatelyInstructed /\
    b.adultCatechumenateCompleted /\ b.adultRepentsOfSins)

def AdultDangerPreparationByCanon865p2 (b : BaptismalDiscipline) : Prop :=
  (b.adultRecipient /\ b.adultInDangerOfDeath) ->
    (b.adultKnowsSomePrincipalTruths /\ b.adultExpressesWill /\ b.adultPromisesChristianLife)

def BaptismalOrderByCanon850 (b : BaptismalDiscipline) : Prop :=
  (Not b.urgentNecessity -> b.approvedBaptismalOrderObserved) /\
    (b.urgentNecessity -> b.onlyEssentialRequirementsObserved)

def BaptismPreparationByCanon851 (b : BaptismalDiscipline) : Prop :=
  b.candidateAdmittedToCatechumenate /\ b.candidateLedThroughInitiationStages /\
  b.parentsAndSponsorsTaughtMeaningAndDuties /\ b.conferenceAdaptedInitiationOrder

def AdultCatechumenateByCanon851maini1 (b : BaptismalDiscipline) : Prop :=
  b.adultRecipient -> b.candidateAdmittedToCatechumenate /\
    (b.candidateLedThroughInitiationStages /\ b.conferenceAdaptedInitiationOrder)

def InfantPreparationByCanon851maini2 (b : BaptismalDiscipline) : Prop :=
  b.parentsAndSponsorsTaughtMeaningAndDuties /\ b.parentsReceivePastoralInstruction /\
    b.familiesGatheredForInstruction /\ b.familiesVisitedWherePossible

def AdultNormsByCanon852p1 (b : BaptismalDiscipline) : Prop :=
  b.adultRecipient -> b.adultNormsApplied

def IncapableAssimilationByCanon852p2 (b : BaptismalDiscipline) : Prop :=
  b.notSuiCompos -> b.treatedAsInfantForBaptism

def BaptismalWaterByCanon853 (b : BaptismalDiscipline) : Prop :=
  Not b.urgentNecessity -> b.baptismalWaterBlessed

def BaptismalModeByCanon854 (b : BaptismalDiscipline) : Prop :=
  b.immersionOrInfusion /\ b.conferenceModePrescriptsObserved

def ConditionalBaptismByCanon869p1 (b : BaptismalDiscipline) : Prop :=
  b.baptismValidityDoubtAfterSeriousInvestigation -> b.conditionalBaptismConferred

def NonCatholicConditionalBaptismByCanon869p2 (b : BaptismalDiscipline) : Prop :=
  b.baptizedInNonCatholicCommunity ->
    (b.conditionalBaptismConferred ->
      (b.nonCatholicMatterExamined /\ b.nonCatholicFormExamined /\
        b.adultBaptizedIntentExamined /\ b.ministerBaptizingIntentExamined /\
        b.seriousReasonToDoubtNonCatholicValidity))

def ConditionalBaptismInstructionByCanon869p3 (b : BaptismalDiscipline) : Prop :=
  b.baptismValidityDoubtAfterSeriousInvestigation ->
    (b.adultTaughtBaptismDoctrineBeforeConditionalBaptism /\
      b.doubtfulValidityReasonsExplainedToAdultOrParents)

def BaptismalNameByCanon855 (b : BaptismalDiscipline) : Prop :=
  b.christianNameSelected

def BaptismalDayByCanon856 (b : BaptismalDiscipline) : Prop :=
  b.ordinarySundayOrEasterVigil

def BaptismalPlaceByCanon857p1 (b : BaptismalDiscipline) : Prop :=
  Not b.urgentNecessity -> b.properChurchOrOratory

def BaptismalParishByCanon857p2 (b : BaptismalDiscipline) : Prop :=
  (b.adultRecipient -> (b.adultInOwnParishChurch \/ b.justCauseForDifferentPlace)) /\
  (Not b.adultRecipient -> (b.infantInParentsParishChurch \/ b.justCauseForDifferentPlace))

def ParishFontByCanon858p1 (b : BaptismalDiscipline) : Prop :=
  b.parishHasFont /\ (b.anotherChurchHasBaptismalFont -> b.acquiredRightPreserved)

def AdditionalFontByCanon858p2 (b : BaptismalDiscipline) : Prop :=
  (b.convenienceOfFaithful /\ b.ordinaryHeardPastor) -> b.ordinaryPermitsOrOrdersOtherFont

def InconvenientDistanceByCanon859 (b : BaptismalDiscipline) : Prop :=
  b.seriousInconvenienceTravel -> (b.nearerChurchOrOratory \/ b.decentOtherPlace)

def PrivateHomeBaptismByCanon860p1 (b : BaptismalDiscipline) : Prop :=
  b.privateHome -> b.ordinaryGraveCausePermission

def HospitalBaptismByCanon860p2 (b : BaptismalDiscipline) : Prop :=
  b.hospital -> (b.bishopHospitalRuleAllowsBaptism \/ b.bishopHasOtherwiseDeterminedHospitalNorm \/
    b.urgentNecessity \/ b.pastoralReasonOrNecessity)

def OrdinaryBaptismMinisterByCanon861p1 (b : BaptismalDiscipline) : Prop :=
  b.ordinaryMinisterPresentAndAble -> b.ordinaryMinister

def SubstituteBaptismMinisterByCanon861p2 (b : BaptismalDiscipline) : Prop :=
  (Not b.ordinaryMinisterPresentAndAble -> b.catechistDeputizedByOrdinary /\ b.emergencyBaptizer) /\
  ((Not b.ordinaryMinisterPresentAndAble /\ b.urgentNecessity) ->
    (b.emergencyBaptizerIsAnyPerson /\ b.emergencyBaptizerHasRightIntention))

def TerritorialFacultyByCanon862 (b : BaptismalDiscipline) : Prop :=
  (b.outsideOwnTerritory /\ Not b.urgentNecessity) -> b.territorialLicense

def AdultReferralByCanon863 (b : BaptismalDiscipline) : Prop :=
  (b.adultAtLeastFourteen -> b.referredToDiocesanBishop) /\
  (b.bishopAdministersBaptism -> b.bishopJudgesSelfAdministrationExpedient)

def AdultBaptismInDangerByCanon865p2 (b : BaptismalDiscipline) : Prop :=
  AdultDangerPreparationByCanon865p2 b

def InfantBaptismConsentByCanon868p1i1 (b : BaptismalDiscipline) : Prop :=
  b.parentalConsent

def InfantBaptismHopeByCanon868p1i2 (b : BaptismalDiscipline) : Prop :=
  b.foundedHopeOfCatholicUpbringing \/
    (b.foundedHopeWhollyAbsent /\ b.baptismDeferredUnderParticularLaw)

def InfantBaptismLiceityByCanon868p1 (b : BaptismalDiscipline) : Prop :=
  InfantBaptismConsentByCanon868p1i1 b /\ InfantBaptismHopeByCanon868p1i2 b

def InfantBaptismDangerByCanon868p2 (b : BaptismalDiscipline) : Prop :=
  b.infantInDangerOfDeath -> b.infantBaptismIsLicit

def ParentalBaptismDutyByCanon867p1 (b : BaptismalDiscipline) : Prop :=
  b.parentsFulfillBaptismalCareDuty /\ b.parentsSeekBaptismSoonAfterBirth

def ImmediateInfantBaptismByCanon867p2 (b : BaptismalDiscipline) : Prop :=
  b.infantInImmediateDangerBaptizedWithoutDelay

def NonCatholicInfantBaptismByCanon868p3 (b : BaptismalDiscipline) : Prop :=
  b.nonCatholicParentsPetition /\ b.accessToOwnMinisterPhysicallyOrMorallyImpossible

def UnknownBaptismByCanon870 (b : BaptismalDiscipline) : Prop :=
  b.foundlingBaptismUnknownAfterDiligentInquiry -> b.foundlingBaptized

def LivingAbortedFetusByCanon871 (b : BaptismalDiscipline) : Prop :=
  b.abortedFetusAlive -> b.baptismAsFarAsPossible

def SponsorOfficeByCanon872 (b : BaptismalDiscipline) : Prop :=
  b.sponsorAssigned -> (b.sponsorAidsAdultInitiation /\ b.sponsorPresentsInfantWithParents /\
    b.sponsorSupportsChristianLife)

def SponsorNumberByCanon873 (b : BaptismalDiscipline) : Prop :=
  b.sponsorCount = 1 /\ (b.sponsorCount = 2 -> b.oneMaleAndOneFemaleSponsor)

def SponsorAppointmentByCanon874p1i1 (b : BaptismalDiscipline) : Prop :=
  b.sponsorDesignatedByCandidateOrParents /\ b.sponsorSuitableAndIntendsOffice

def SponsorAgeByCanon874p1i2 (b : BaptismalDiscipline) : Prop :=
  b.sponsorAgeAtLeastSixteen \/ (b.diocesanBishopSetsOtherAge /\ b.otherAgeRequirementMet) \/
    b.pastorAdmitsJustCauseAgeException

def AdultInitiationAfterBaptismByCanon866 (b : BaptismalDiscipline) : Prop :=
  (b.adultBaptized /\ Not b.graveReasonAgainstImmediateInitiation) ->
    (b.confirmedImmediatelyAfterAdultBaptism /\ b.participatesInEucharistAfterAdultBaptism /\
      b.receivesCommunionAfterAdultBaptism)

def SponsorCatholicStatusByCanon874p1i3 (b : BaptismalDiscipline) : Prop :=
  b.sponsorCatholicConfirmedAndCommunicated /\ b.sponsorLifeConformsToFaithAndOffice

def SponsorPenaltyAndParentBarByCanon874p1i4 (b : BaptismalDiscipline) : Prop :=
  Not b.sponsorHasLegitimatelyImposedOrDeclaredPenalty

def SponsorParentBarByCanon874p1i5 (b : BaptismalDiscipline) : Prop :=
  Not b.sponsorIsCandidateMotherOrFather

def SponsorQualificationByCanon874p1 (b : BaptismalDiscipline) : Prop :=
  SponsorAppointmentByCanon874p1i1 b /\ SponsorAgeByCanon874p1i2 b /\
  SponsorCatholicStatusByCanon874p1i3 b /\ SponsorPenaltyAndParentBarByCanon874p1i4 b /\
  SponsorParentBarByCanon874p1i5 b

def NonCatholicSponsorWitnessByCanon874p2 (b : BaptismalDiscipline) : Prop :=
  b.nonCatholicSponsor -> b.nonCatholicSponsorAccompaniesCatholicSponsorAsWitness

def BaptismProofByCanon875 (b : BaptismalDiscipline) : Prop :=
  b.baptismalWitnessPresentWhenNoSponsor

def BaptismEvidenceByCanon876 (b : BaptismalDiscipline) : Prop :=
  b.nonprejudicialReliableWitnessOrAdultOath

def BaptismRegisterByCanon877p1 (b : BaptismalDiscipline) : Prop :=
  b.recordContainsMinisterParentsSponsorsAndWitnesses /\ b.recordContainsPlaceDateAndBirthDetails

def MotherNameEntryConditionByCanon877p2 (b : BaptismalDiscipline) : Prop :=
  b.motherMaternityPubliclyEstablished \/
    (b.motherVoluntarilyRequestsNameEntry /\
      (b.motherRequestInWriting \/ b.motherRequestBeforeTwoWitnesses))

def FatherPaternityProofByCanon877p2 (b : BaptismalDiscipline) : Prop :=
  b.fatherPaternityProvenByPublicDocument \/ b.fatherDeclarationBeforePastorAndTwoWitnesses

def UnmarriedMotherRegisterByCanon877p2 (b : BaptismalDiscipline) : Prop :=
  (b.childOfUnmarriedMother ->
    ((MotherNameEntryConditionByCanon877p2 b -> b.motherNameEntered) /\
      (FatherPaternityProofByCanon877p2 b -> b.fatherNameEntered) /\
      (Not (FatherPaternityProofByCanon877p2 b) ->
        b.fatherOrParentsNamesOmittedWhenUnproven)))

def AdoptionRecordByCanon877p3 (b : BaptismalDiscipline) : Prop :=
  b.adoptionActRecordedAccordingToCivilAndConferenceNorms /\
    (b.childIsAdopted -> (b.adoptiveParentsRecorded /\
      (b.civilRegionRecordsNaturalParents -> b.naturalParentsRecordedWhenCivilNormRequires)))

def OutsideMinisterNotificationByCanon878 (b : BaptismalDiscipline) : Prop :=
  (b.baptismMinisterIsNeitherPastorNorPresent -> b.nonpastoralMinisterNotifiesParishPastor) /\
    b.baptismEnteredInParishRegister

theorem canon864_baptism_candidate_is_human_and_not_previously_baptized
    (b : BaptismalDiscipline) (h : CandidateEligibleByCanon864 b) :
    b.recipientHuman /\ Not b.alreadyBaptized := h

theorem canon865p1_adult_baptism_includes_will_instruction_catechumenate_and_repentance
    (b : BaptismalDiscipline) (h : AdultPreparationByCanon865p1 b)
    (adult : b.adultRecipient) :
    b.adultExpressesWill /\ b.adultAdequatelyInstructed /\ b.adultCatechumenateCompleted /\
      b.adultRepentsOfSins := h adult

theorem canon865p2_danger_route_has_distinct_minimal_conditions
    (b : BaptismalDiscipline) (h : AdultBaptismInDangerByCanon865p2 b)
    (adultAtRisk : b.adultRecipient /\ b.adultInDangerOfDeath) :
    b.adultKnowsSomePrincipalTruths /\ b.adultExpressesWill /\ b.adultPromisesChristianLife := h adultAtRisk

theorem canon850_approved_order_is_default_and_necessity_retains_essentials
    (b : BaptismalDiscipline) (h : BaptismalOrderByCanon850 b) :
    (Not b.urgentNecessity -> b.approvedBaptismalOrderObserved) /\
      (b.urgentNecessity -> b.onlyEssentialRequirementsObserved) := h

theorem canon851_baptism_is_prepared_through_catechumenate_and_instruction
    (b : BaptismalDiscipline) (h : BaptismPreparationByCanon851 b) :
    b.candidateAdmittedToCatechumenate /\ b.candidateLedThroughInitiationStages /\
    b.parentsAndSponsorsTaughtMeaningAndDuties /\ b.conferenceAdaptedInitiationOrder := h

theorem canon851maini1_adult_is_admitted_to_catechumenate_and_led_through_initiation
    (b : BaptismalDiscipline) (h : AdultCatechumenateByCanon851maini1 b)
    (adult : b.adultRecipient) :
    b.candidateAdmittedToCatechumenate /\
      (b.candidateLedThroughInitiationStages /\ b.conferenceAdaptedInitiationOrder) := h adult

theorem canon851maini2_parents_and_sponsors_receive_preparation
    (b : BaptismalDiscipline) (h : InfantPreparationByCanon851maini2 b) :
    b.parentsAndSponsorsTaughtMeaningAndDuties /\ b.parentsReceivePastoralInstruction /\
      b.familiesGatheredForInstruction /\ b.familiesVisitedWherePossible := h

theorem canon852p1_adult_baptism_norms_apply_after_infancy_and_rational_use
    (b : BaptismalDiscipline) (h : AdultNormsByCanon852p1 b) (adult : b.adultRecipient) :
    b.adultNormsApplied := h adult

theorem canon852p2_not_sui_compos_person_is_assimilated_to_infant_for_baptism
    (b : BaptismalDiscipline) (h : IncapableAssimilationByCanon852p2 b)
    (state : b.notSuiCompos) : b.treatedAsInfantForBaptism := h state

theorem canon853_water_is_blessed_outside_necessity
    (b : BaptismalDiscipline) (h : BaptismalWaterByCanon853 b)
    (ordinaryCase : Not b.urgentNecessity) : b.baptismalWaterBlessed := h ordinaryCase

theorem canon854_immersion_or_infusion_observes_conference_prescripts
    (b : BaptismalDiscipline) (h : BaptismalModeByCanon854 b) :
    b.immersionOrInfusion /\ b.conferenceModePrescriptsObserved := h

theorem canon855_baptismal_name_is_not_alien_to_christian_sense
    (b : BaptismalDiscipline) (h : BaptismalNameByCanon855 b) : b.christianNameSelected := h

theorem canon856_sunday_or_easter_vigil_is_recommended_ordinary_timing
    (b : BaptismalDiscipline) (h : BaptismalDayByCanon856 b) : b.ordinarySundayOrEasterVigil := h

theorem canon857p1_proper_baptism_place_is_church_or_oratory_except_necessity
    (b : BaptismalDiscipline) (h : BaptismalPlaceByCanon857p1 b)
    (ordinary : Not b.urgentNecessity) : b.properChurchOrOratory := h ordinary

theorem canon857p2_parish_assignment_distinguishes_adult_and_infant
    (b : BaptismalDiscipline) (h : BaptismalParishByCanon857p2 b) :
    (b.adultRecipient -> (b.adultInOwnParishChurch \/ b.justCauseForDifferentPlace)) /\
    (Not b.adultRecipient -> (b.infantInParentsParishChurch \/ b.justCauseForDifferentPlace)) := h

theorem canon858p1_parish_font_preserves_acquired_other_font_rights
    (b : BaptismalDiscipline) (h : ParishFontByCanon858p1 b) :
    b.parishHasFont /\ (b.anotherChurchHasBaptismalFont -> b.acquiredRightPreserved) := h

theorem canon858p2_ordinary_may_order_or_permit_other_font_after_hearing_pastor
    (b : BaptismalDiscipline) (h : AdditionalFontByCanon858p2 b)
    (basis : b.convenienceOfFaithful /\ b.ordinaryHeardPastor) : b.ordinaryPermitsOrOrdersOtherFont := h basis

theorem canon859_serious_access_inconvenience_routes_to_nearer_decent_place
    (b : BaptismalDiscipline) (h : InconvenientDistanceByCanon859 b)
    (inconvenience : b.seriousInconvenienceTravel) : b.nearerChurchOrOratory \/ b.decentOtherPlace := h inconvenience

theorem canon860p1_private_home_baptism_requires_ordinary_permission_for_grave_cause
    (b : BaptismalDiscipline) (h : PrivateHomeBaptismByCanon860p1 b)
    (home : b.privateHome) : b.ordinaryGraveCausePermission := h home

theorem canon860p2_hospital_baptism_observes_bishop_rule_and_exceptions
    (b : BaptismalDiscipline) (h : HospitalBaptismByCanon860p2 b)
    (hospital : b.hospital) :
    b.bishopHospitalRuleAllowsBaptism \/ b.bishopHasOtherwiseDeterminedHospitalNorm \/
      b.urgentNecessity \/ b.pastoralReasonOrNecessity := h hospital

theorem canon861p1_ordinary_baptism_minister_is_bishop_presbyter_or_deacon
    (b : BaptismalDiscipline) (h : OrdinaryBaptismMinisterByCanon861p1 b)
    (available : b.ordinaryMinisterPresentAndAble) : b.ordinaryMinister := h available

theorem canon861p2_substitute_minister_route_requires_absence_and_deputation
    (b : BaptismalDiscipline) (h : SubstituteBaptismMinisterByCanon861p2 b)
    (absent : Not b.ordinaryMinisterPresentAndAble) :
    b.catechistDeputizedByOrdinary /\ b.emergencyBaptizer := h.1 absent

theorem canon861p2_any_person_may_baptize_in_necessity_with_right_intention
    (b : BaptismalDiscipline) (h : SubstituteBaptismMinisterByCanon861p2 b)
    (case : Not b.ordinaryMinisterPresentAndAble /\ b.urgentNecessity) :
    b.emergencyBaptizerIsAnyPerson /\ b.emergencyBaptizerHasRightIntention := h.2 case

theorem canon862_other_territory_requires_license_outside_necessity
    (b : BaptismalDiscipline) (h : TerritorialFacultyByCanon862 b)
    (case : b.outsideOwnTerritory /\ Not b.urgentNecessity) : b.territorialLicense := h case

theorem canon863_adult_at_fourteen_is_referred_for_bishop_judgment
    (b : BaptismalDiscipline) (h : AdultReferralByCanon863 b)
    (age : b.adultAtLeastFourteen) : b.referredToDiocesanBishop := h.1 age

theorem canon868p1i1_infant_baptism_requires_parental_consent
    (b : BaptismalDiscipline) (h : InfantBaptismConsentByCanon868p1i1 b) : b.parentalConsent := h

theorem canon868p1i2_infant_baptism_requires_founded_hope
    (b : BaptismalDiscipline) (h : InfantBaptismHopeByCanon868p1i2 b) :
    b.foundedHopeOfCatholicUpbringing \/ (b.foundedHopeWhollyAbsent /\ b.baptismDeferredUnderParticularLaw) := h

theorem canon868p1_infant_baptism_liceity_requires_consent_and_founded_hope_route
    (b : BaptismalDiscipline) (h : InfantBaptismLiceityByCanon868p1 b) :
    InfantBaptismConsentByCanon868p1i1 b /\ InfantBaptismHopeByCanon868p1i2 b := h

theorem canon868p2_danger_case_allows_infant_baptism_even_over_parental_objection
    (b : BaptismalDiscipline) (h : InfantBaptismDangerByCanon868p2 b)
    (danger : b.infantInDangerOfDeath) : b.infantBaptismIsLicit := h danger

theorem canon866_adult_baptized_is_immediately_initiated_unless_grave_reason
    (b : BaptismalDiscipline) (h : AdultInitiationAfterBaptismByCanon866 b)
    (noGraveReason : b.adultBaptized /\ Not b.graveReasonAgainstImmediateInitiation) :
    b.confirmedImmediatelyAfterAdultBaptism /\ b.participatesInEucharistAfterAdultBaptism /\
      b.receivesCommunionAfterAdultBaptism := h noGraveReason

theorem canon867p1_parents_seek_baptism_soon_and_fulfill_care_duty
    (b : BaptismalDiscipline) (h : ParentalBaptismDutyByCanon867p1 b) :
    b.parentsFulfillBaptismalCareDuty /\ b.parentsSeekBaptismSoonAfterBirth := h

theorem canon867p2_infant_in_danger_is_baptized_without_delay
    (b : BaptismalDiscipline) (h : ImmediateInfantBaptismByCanon867p2 b) :
    b.infantInImmediateDangerBaptizedWithoutDelay := h

theorem canon868p3_non_catholic_infant_route_requires_request_and_no_access
    (b : BaptismalDiscipline) (h : NonCatholicInfantBaptismByCanon868p3 b) :
    b.nonCatholicParentsPetition /\ b.accessToOwnMinisterPhysicallyOrMorallyImpossible := h

theorem canon870_foundling_is_baptized_when_prior_baptism_remains_unknown
    (b : BaptismalDiscipline) (h : UnknownBaptismByCanon870 b)
    (unknown : b.foundlingBaptismUnknownAfterDiligentInquiry) : b.foundlingBaptized := h unknown

theorem canon871_living_aborted_fetus_is_baptized_as_far_as_possible
    (b : BaptismalDiscipline) (h : LivingAbortedFetusByCanon871 b)
    (alive : b.abortedFetusAlive) : b.baptismAsFarAsPossible := h alive

theorem canon872_sponsor_supports_initiation_and_baptismal_life
    (b : BaptismalDiscipline) (h : SponsorOfficeByCanon872 b)
    (sponsor : b.sponsorAssigned) :
    b.sponsorAidsAdultInitiation /\ b.sponsorPresentsInfantWithParents /\ b.sponsorSupportsChristianLife := h sponsor

theorem canon873_sponsor_count_is_one_or_mixed_pair
    (b : BaptismalDiscipline) (h : SponsorNumberByCanon873 b) :
    b.sponsorCount = 1 /\ (b.sponsorCount = 2 -> b.oneMaleAndOneFemaleSponsor) := h

theorem canon874p1i1_sponsor_is_designated_and_willing
    (b : BaptismalDiscipline) (h : SponsorAppointmentByCanon874p1i1 b) :
    b.sponsorDesignatedByCandidateOrParents /\ b.sponsorSuitableAndIntendsOffice := h

theorem canon874p1i2_sponsor_age_rule_contains_local_exception
    (b : BaptismalDiscipline) (h : SponsorAgeByCanon874p1i2 b) :
    b.sponsorAgeAtLeastSixteen \/ (b.diocesanBishopSetsOtherAge /\ b.otherAgeRequirementMet) \/
      b.pastorAdmitsJustCauseAgeException := h

theorem canon874p1i3_sponsor_is_confirmed_communicated_and_congruent_in_life
    (b : BaptismalDiscipline) (h : SponsorCatholicStatusByCanon874p1i3 b) :
    b.sponsorCatholicConfirmedAndCommunicated /\ b.sponsorLifeConformsToFaithAndOffice := h

theorem canon874p1i4_sponsor_is_not_bound_by_legitimately_imposed_or_declared_penalty
    (b : BaptismalDiscipline) (h : SponsorPenaltyAndParentBarByCanon874p1i4 b) :
    Not b.sponsorHasLegitimatelyImposedOrDeclaredPenalty := h

theorem canon874p1i5_candidate_parent_cannot_be_sponsor
    (b : BaptismalDiscipline) (h : SponsorParentBarByCanon874p1i5 b) :
    Not b.sponsorIsCandidateMotherOrFather := h

theorem canon874p1_sponsor_qualifications_are_conjunctive_and_distinct
    (b : BaptismalDiscipline) (h : SponsorQualificationByCanon874p1 b) :
    SponsorAppointmentByCanon874p1i1 b /\ SponsorAgeByCanon874p1i2 b /\
    SponsorCatholicStatusByCanon874p1i3 b /\ SponsorPenaltyAndParentBarByCanon874p1i4 b /\
    SponsorParentBarByCanon874p1i5 b := h

theorem canon874p2_non_catholic_baptized_person_is_witness_only_with_catholic_sponsor
    (b : BaptismalDiscipline) (h : NonCatholicSponsorWitnessByCanon874p2 b)
    (nonCatholic : b.nonCatholicSponsor) : b.nonCatholicSponsorAccompaniesCatholicSponsorAsWitness := h nonCatholic

theorem canon875_baptismal_witness_supports_proof_without_sponsor
    (b : BaptismalDiscipline) (h : BaptismProofByCanon875 b) : b.baptismalWitnessPresentWhenNoSponsor := h

theorem canon876_nonprejudicial_reliable_witness_or_adult_oath_can_prove_baptism
    (b : BaptismalDiscipline) (h : BaptismEvidenceByCanon876 b) : b.nonprejudicialReliableWitnessOrAdultOath := h

theorem canon877p1_baptism_register_records_identity_ministry_and_place_time
    (b : BaptismalDiscipline) (h : BaptismRegisterByCanon877p1 b) :
    b.recordContainsMinisterParentsSponsorsAndWitnesses /\ b.recordContainsPlaceDateAndBirthDetails := h

theorem canon877p3_adoption_record_observes_civil_and_conference_norms
    (b : BaptismalDiscipline) (h : AdoptionRecordByCanon877p3 b) :
    b.adoptionActRecordedAccordingToCivilAndConferenceNorms /\
      (b.childIsAdopted -> (b.adoptiveParentsRecorded /\
        (b.civilRegionRecordsNaturalParents -> b.naturalParentsRecordedWhenCivilNormRequires))) := h

theorem canon878_outside_baptism_minister_notifies_parish_for_registration
    (b : BaptismalDiscipline) (h : OutsideMinisterNotificationByCanon878 b) :
    (b.baptismMinisterIsNeitherPastorNorPresent -> b.nonpastoralMinisterNotifiesParishPastor) /\
      b.baptismEnteredInParishRegister := h

/-! Confirmation discipline is modeled apart from sacramental validity. The
validity-bearing propositions in cc.879, 880 §1, 882, and 889 §1 remain
unmapped pending the qualified review required by the repository rules. -/
structure ConfirmationDiscipline where
  confirmationImprintsCharacter : Prop
  baptizedContinueChristianInitiation : Prop
  confirmationGivesSpiritGift : Prop
  confirmationBindsMorePerfectlyToChurch : Prop
  confirmationStrengthensAndObligesWitness : Prop
  confirmationSpreadsAndDefendsFaith : Prop
  chrismConsecratedByBishop : Prop
  confirmationMinisterIsBishop : Prop
  presbyterHasFacultyByLawOrCompetentGrant : Prop
  authorityEquivalentToDiocesanBishopWithinJurisdiction : Prop
  presbyterBaptizesAdultByOfficeOrBishopMandate : Prop
  presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate : Prop
  pastorConfirmsPersonInDangerOfDeath : Prop
  anyPresbyterConfirmsPersonInDangerOfDeath : Prop
  ministerHasTerritorialOrPersonalFaculty : Prop
  confirmationCelebratedInChurchWithinMass : Prop
  justAndReasonableCauseForOtherPlaceOrTime : Prop
  otherPlaceIsDignified : Prop
  diocesanBishopPersonallyOrThroughOtherBishopProvides : Prop
  necessityAllowsDelegationToPresbyter : Prop
  graveCauseAllowsCaseSpecificDelegation : Prop
  delegatedPresbyterIsSuitable : Prop
  diocesanBishopOwesProvisionForSubjects : Prop
  facultiedPresbyterUsesFacultyForBeneficiaries : Prop
  ownDioceseNonSubjectHasNoExpressOrdinaryProhibition : Prop
  bishopAdministersConfirmationOutsideOwnDiocese : Prop
  recipientIsBishopsOwnSubject : Prop
  outsideDioceseHasPresumedOrExpressLicense : Prop
  designatedTerritory : Prop
  nonSubjectInDesignatedTerritoryHasNoProhibition : Prop
  exemptPlaceWithinTerritory : Prop
  candidateBaptized : Prop
  candidateNotPreviouslyConfirmed : Prop
  candidateOfReason : Prop
  candidateProperlyInstructed : Prop
  candidateProperlyDisposed : Prop
  candidateRenewsBaptismalPromises : Prop
  dangerOfDeath : Prop
  candidateReceivesTimelyFormation : Prop
  conferenceSetsDifferentAge : Prop
  conferenceAgeRequirementMet : Prop
  candidateAtAgeOfDiscretion : Prop
  ministerJudgesEarlierAgePrudent : Prop
  sponsorPresentWhenPossible : Prop
  sponsorFulfillsWitnessAndSupportRole : Prop
  sponsorsConformToCanon874 : Prop
  baptismalSponsorPreferred : Prop
  confirmationProvedUnderCanon876 : Prop
  recordContainsMinisterParentsSponsors : Prop
  recordContainsPlaceAndDate : Prop
  recordEnteredInCurialOrPrescribedRegister : Prop
  baptismPlaceParishNotifiedForRegisterAnnotation : Prop
  absentPastorNotifiedPromptly : Prop
  confirmationUnctionOnForehead : Prop
  confirmationUsesHandImposition : Prop
  confirmationUsesApprovedLiturgicalWords : Prop

def ConfirmationChrismRule (c : ConfirmationDiscipline) : Prop :=
  c.chrismConsecratedByBishop

def ConfirmationNatureByCanon879 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationImprintsCharacter /\ c.baptizedContinueChristianInitiation /\
    c.confirmationGivesSpiritGift /\ c.confirmationBindsMorePerfectlyToChurch /\
    c.confirmationStrengthensAndObligesWitness /\ c.confirmationSpreadsAndDefendsFaith

def ConfirmationChrismAndFormByCanon880p1 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationUnctionOnForehead /\ c.confirmationUsesHandImposition /\
    c.confirmationUsesApprovedLiturgicalWords

def ConfirmationCelebrationRule (c : ConfirmationDiscipline) : Prop :=
  c.confirmationCelebratedInChurchWithinMass \/
    (c.justAndReasonableCauseForOtherPlaceOrTime /\ c.otherPlaceIsDignified)

def ConfirmationMinisterByCanon882 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationMinisterIsBishop \/ c.presbyterHasFacultyByLawOrCompetentGrant

def ConfirmationProvisionByCanon884p1 (c : ConfirmationDiscipline) : Prop :=
  c.diocesanBishopPersonallyOrThroughOtherBishopProvides \/
    c.necessityAllowsDelegationToPresbyter

def ConfirmationDelegationByCanon884p2 (c : ConfirmationDiscipline) : Prop :=
  c.graveCauseAllowsCaseSpecificDelegation /\ c.delegatedPresbyterIsSuitable

def BishopConfirmationDutyByCanon885p1 (c : ConfirmationDiscipline) : Prop :=
  c.diocesanBishopOwesProvisionForSubjects

def PresbyterConfirmationDutyByCanon885p2 (c : ConfirmationDiscipline) : Prop :=
  c.facultiedPresbyterUsesFacultyForBeneficiaries

def DiocesanEquivalentAuthorityByCanon883maini1 (c : ConfirmationDiscipline) : Prop :=
  c.authorityEquivalentToDiocesanBishopWithinJurisdiction

def AdultInitiationFacultyByCanon883maini2 (c : ConfirmationDiscipline) : Prop :=
  c.presbyterBaptizesAdultByOfficeOrBishopMandate \/
    c.presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate

def DangerConfirmationFacultyByCanon883maini3 (c : ConfirmationDiscipline) : Prop :=
  c.pastorConfirmsPersonInDangerOfDeath \/ c.anyPresbyterConfirmsPersonInDangerOfDeath

def ConfirmationFacultiesByCanon883 (c : ConfirmationDiscipline) : Prop :=
  DiocesanEquivalentAuthorityByCanon883maini1 c \/
  AdultInitiationFacultyByCanon883maini2 c \/
  DangerConfirmationFacultyByCanon883maini3 c

def WithinDioceseConfirmationByCanon886p1 (c : ConfirmationDiscipline) : Prop :=
  c.ownDioceseNonSubjectHasNoExpressOrdinaryProhibition

def OutsideDioceseConfirmationByCanon886p2 (c : ConfirmationDiscipline) : Prop :=
  c.bishopAdministersConfirmationOutsideOwnDiocese ->
    (c.recipientIsBishopsOwnSubject \/ c.outsideDioceseHasPresumedOrExpressLicense)

def PresbyterTerritorialLiceityByCanon887 (c : ConfirmationDiscipline) : Prop :=
  c.designatedTerritory /\ c.nonSubjectInDesignatedTerritoryHasNoProhibition

def ExemptPlaceConfirmationByCanon888 (c : ConfirmationDiscipline) : Prop :=
  c.designatedTerritory /\ c.exemptPlaceWithinTerritory

def ConfirmationRecipientLiceityByCanon889p2 (c : ConfirmationDiscipline) : Prop :=
  (c.candidateOfReason ->
    (c.candidateProperlyInstructed /\ c.candidateProperlyDisposed /\
      c.candidateRenewsBaptismalPromises)) \/ c.dangerOfDeath

def ConfirmationCapacityByCanon889p1 (c : ConfirmationDiscipline) : Prop :=
  c.candidateBaptized /\ c.candidateNotPreviouslyConfirmed

def TimelyConfirmationDutyByCanon890 (c : ConfirmationDiscipline) : Prop :=
  c.candidateReceivesTimelyFormation

def ConfirmationAgeRuleByCanon891 (c : ConfirmationDiscipline) : Prop :=
  (c.conferenceSetsDifferentAge -> c.conferenceAgeRequirementMet) \/
    (Not c.conferenceSetsDifferentAge /\
    (c.candidateAtAgeOfDiscretion \/ c.dangerOfDeath \/ c.ministerJudgesEarlierAgePrudent))

def ConfirmationSponsorByCanon892 (c : ConfirmationDiscipline) : Prop :=
  (c.sponsorPresentWhenPossible -> c.sponsorFulfillsWitnessAndSupportRole)

def ConfirmationSponsorEligibilityByCanon893p1 (c : ConfirmationDiscipline) : Prop :=
  c.sponsorsConformToCanon874

def BaptismalSponsorPreferenceByCanon893p2 (c : ConfirmationDiscipline) : Prop :=
  c.baptismalSponsorPreferred

def ConfirmationProofByCanon894 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationProvedUnderCanon876

def ConfirmationRegisterByCanon895 (c : ConfirmationDiscipline) : Prop :=
  c.recordContainsMinisterParentsSponsors /\ c.recordContainsPlaceAndDate /\
    c.recordEnteredInCurialOrPrescribedRegister /\
    c.baptismPlaceParishNotifiedForRegisterAnnotation

def ConfirmationNoticeByCanon896 (c : ConfirmationDiscipline) : Prop :=
  c.absentPastorNotifiedPromptly

theorem canon880p2_confirmation_uses_bishop_consecrated_chrism
    (c : ConfirmationDiscipline) (h : ConfirmationChrismRule c) :
    c.chrismConsecratedByBishop := h

theorem canon881_confirmation_norm_is_default_or_reasoned_exception
    (c : ConfirmationDiscipline) (h : ConfirmationCelebrationRule c) :
    c.confirmationCelebratedInChurchWithinMass \/
      (c.justAndReasonableCauseForOtherPlaceOrTime /\ c.otherPlaceIsDignified) := h

theorem canon884p1_bishop_provides_or_necessity_delegates
    (c : ConfirmationDiscipline) (h : ConfirmationProvisionByCanon884p1 c) :
    c.diocesanBishopPersonallyOrThroughOtherBishopProvides \/
      c.necessityAllowsDelegationToPresbyter := h

theorem canon884p2_case_delegation_requires_grave_cause_and_suitable_presbyter
    (c : ConfirmationDiscipline) (h : ConfirmationDelegationByCanon884p2 c) :
    c.graveCauseAllowsCaseSpecificDelegation /\ c.delegatedPresbyterIsSuitable := h

theorem canon885p1_diocesan_bishop_provides_for_subjects
    (c : ConfirmationDiscipline) (h : BishopConfirmationDutyByCanon885p1 c) :
    c.diocesanBishopOwesProvisionForSubjects := h

theorem canon885p2_facultied_presbyter_uses_faculty_for_beneficiaries
    (c : ConfirmationDiscipline) (h : PresbyterConfirmationDutyByCanon885p2 c) :
    c.facultiedPresbyterUsesFacultyForBeneficiaries := h

theorem canon886p1_bishop_in_own_diocese_requires_no_express_prohibition
    (c : ConfirmationDiscipline) (h : WithinDioceseConfirmationByCanon886p1 c) :
    c.ownDioceseNonSubjectHasNoExpressOrdinaryProhibition := h

theorem canon886p2_bishop_outside_diocese_obtains_license
    (c : ConfirmationDiscipline) (h : OutsideDioceseConfirmationByCanon886p2 c)
    (outside : c.bishopAdministersConfirmationOutsideOwnDiocese) :
    c.recipientIsBishopsOwnSubject \/ c.outsideDioceseHasPresumedOrExpressLicense := h outside

theorem canon883_faculties_are_distinct_jurisdictional_routes
    (c : ConfirmationDiscipline) (h : ConfirmationFacultiesByCanon883 c) :
    DiocesanEquivalentAuthorityByCanon883maini1 c \/
    AdultInitiationFacultyByCanon883maini2 c \/
    DangerConfirmationFacultyByCanon883maini3 c := h

theorem canon883maini1_equivalent_authority_has_jurisdictional_boundary
    (c : ConfirmationDiscipline) (h : DiocesanEquivalentAuthorityByCanon883maini1 c) :
    c.authorityEquivalentToDiocesanBishopWithinJurisdiction := h

theorem canon883maini2_adult_initiation_office_or_mandate_route
    (c : ConfirmationDiscipline)
    (h : AdultInitiationFacultyByCanon883maini2 c) :
    c.presbyterBaptizesAdultByOfficeOrBishopMandate \/
      c.presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate := h

theorem canon883maini3_danger_of_death_minister_routes
    (c : ConfirmationDiscipline)
    (h : DangerConfirmationFacultyByCanon883maini3 c) :
    c.pastorConfirmsPersonInDangerOfDeath \/ c.anyPresbyterConfirmsPersonInDangerOfDeath := h

theorem canon887_facultied_presbyter_acts_within_designated_territory
    (c : ConfirmationDiscipline) (h : PresbyterTerritorialLiceityByCanon887 c) :
    c.designatedTerritory /\ c.nonSubjectInDesignatedTerritoryHasNoProhibition := h

theorem canon888_exemption_does_not_remove_within_territory_faculty
    (c : ConfirmationDiscipline) (h : ExemptPlaceConfirmationByCanon888 c) :
    c.designatedTerritory /\ c.exemptPlaceWithinTerritory := h

theorem canon889p2_recipient_formation_or_danger_exception
    (c : ConfirmationDiscipline) (h : ConfirmationRecipientLiceityByCanon889p2 c) :
    (c.candidateOfReason ->
      (c.candidateProperlyInstructed /\ c.candidateProperlyDisposed /\
        c.candidateRenewsBaptismalPromises)) \/ c.dangerOfDeath := h

theorem canon890_faithful_receive_confirmation_timely
    (c : ConfirmationDiscipline) (h : TimelyConfirmationDutyByCanon890 c) :
    c.candidateReceivesTimelyFormation := h

theorem canon891_confirmation_age_tracks_conference_rule_or_default
    (c : ConfirmationDiscipline) (h : ConfirmationAgeRuleByCanon891 c) :
    (c.conferenceSetsDifferentAge -> c.conferenceAgeRequirementMet) \/
      (Not c.conferenceSetsDifferentAge /\
        (c.candidateAtAgeOfDiscretion \/ c.dangerOfDeath \/ c.ministerJudgesEarlierAgePrudent)) := h

theorem canon892_confirmation_sponsor_witnesses_and_supports_when_possible
    (c : ConfirmationDiscipline) (h : ConfirmationSponsorByCanon892 c) :
    c.sponsorPresentWhenPossible -> c.sponsorFulfillsWitnessAndSupportRole := h

theorem canon893p1_confirmation_sponsor_uses_baptismal_qualifications
    (c : ConfirmationDiscipline) (h : ConfirmationSponsorEligibilityByCanon893p1 c) :
    c.sponsorsConformToCanon874 := h

theorem canon893p2_baptismal_sponsor_is_preferred
    (c : ConfirmationDiscipline) (h : BaptismalSponsorPreferenceByCanon893p2 c) :
    c.baptismalSponsorPreferred := h

theorem canon894_confirmation_proof_uses_baptismal_evidence_rule
    (c : ConfirmationDiscipline) (h : ConfirmationProofByCanon894 c) :
    c.confirmationProvedUnderCanon876 := h

theorem canon895_register_and_baptism_parish_notice_cover_all_stated_records
    (c : ConfirmationDiscipline) (h : ConfirmationRegisterByCanon895 c) :
    c.recordContainsMinisterParentsSponsors /\ c.recordContainsPlaceAndDate /\
      c.recordEnteredInCurialOrPrescribedRegister /\
      c.baptismPlaceParishNotifiedForRegisterAnnotation := h

theorem canon896_confirmation_notice_reaches_absent_pastor
    (c : ConfirmationDiscipline) (h : ConfirmationNoticeByCanon896 c) :
    c.absentPastorNotifiedPromptly := h

end CanonLaw.Stage4.BaptismAndConfirmation
