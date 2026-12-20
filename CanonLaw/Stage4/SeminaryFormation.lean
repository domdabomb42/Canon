import CanonLaw.Stage4.ClericalIncardination
import CanonLaw.Stage4.CanonicalOfficeProvision

/-! Book II, cc.232-245. Formation obligations and institutional acts are
modeled with competence, exceptions, and duration conditions explicit. -/
namespace CanonLaw.Stage4.SeminaryFormation

open CanonLaw.Ontology

structure SacredMinisterFormationRight where
  church : Prop
  designatedForSacredMinistry : Prop
  churchHasFormationDuty : Prop
  churchHasProperRight : Prop
  rightIsExclusive : Prop

def FormationRightByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  c.designatedForSacredMinistry →
    (c.churchHasFormationDuty ∧ c.churchHasProperRight ∧ c.rightIsExclusive)

theorem church_formation_right_is_proper_and_exclusive
    (c : SacredMinisterFormationRight) (h : FormationRightByCanon232 c)
    (designated : c.designatedForSacredMinistry) :
    c.churchHasProperRight ∧ c.rightIsExclusive := (h designated).2

structure VocationPromotion where
  christianCommunity : Prop
  familyEducatorsAndPriests : Prop
  diocesanBishop : Prop
  teachesMinistryNeed : Prop
  supportsVocationWorks : Prop
  matureCandidate : Prop
  prudentAssistance : Prop
  preparedForMinistry : Prop

def CommunityVocationDutyByCanon233p1 (c : VocationPromotion) : Prop :=
  c.christianCommunity → (c.teachesMinistryNeed ∧ c.supportsVocationWorks)

theorem christian_community_fosters_sacred_vocations
    (c : VocationPromotion) (h : CommunityVocationDutyByCanon233p1 c)
    (community : c.christianCommunity) :
    c.teachesMinistryNeed ∧ c.supportsVocationWorks := h community

def MatureCandidateCareByCanon233p2 (c : VocationPromotion) : Prop :=
  (c.matureCandidate ∧ c.diocesanBishop) →
    (c.prudentAssistance ∧ c.preparedForMinistry)

theorem mature_candidate_is_prudently_assisted_and_prepared
    (c : VocationPromotion) (h : MatureCandidateCareByCanon233p2 c)
    (candidate : c.matureCandidate) (bishop : c.diocesanBishop) :
    c.prudentAssistance ∧ c.preparedForMinistry := h ⟨candidate, bishop⟩

structure MinorSeminaryCase where
  institutionExists : Prop
  preserved : Prop
  fostered : Prop
  religiousFormation : Prop
  humanitiesAndScienceInstruction : Prop
  bishopJudgesExpedient : Prop
  bishopErectsInstitution : Prop
  youngManDisposedToPriesthood : Prop
  localYouthPreparedForHigherStudies : Prop
  circumstanceIndicatesException : Prop

def ExistingMinorSeminaryByCanon234p1 (c : MinorSeminaryCase) : Prop :=
  c.institutionExists → (c.preserved ∧ c.fostered ∧
    c.religiousFormation ∧ c.humanitiesAndScienceInstruction)

theorem existing_minor_seminary_is_preserved_and_fostered
    (c : MinorSeminaryCase) (h : ExistingMinorSeminaryByCanon234p1 c)
    (institution : c.institutionExists) : c.preserved ∧ c.fostered :=
  ⟨(h institution).1, (h institution).2.1⟩

def ErectionByCanon234p1 (c : MinorSeminaryCase) : Prop :=
  (c.bishopJudgesExpedient ∧ c.bishopErectsInstitution) → c.institutionExists

theorem bishop_erects_minor_seminary_when_judged_expedient
    (c : MinorSeminaryCase) (h : ErectionByCanon234p1 c)
    (expedient : c.bishopJudgesExpedient) (erects : c.bishopErectsInstitution) :
    c.institutionExists := h ⟨expedient, erects⟩

def PreparatoryStudiesByCanon234p2 (c : MinorSeminaryCase) : Prop :=
  (c.youngManDisposedToPriesthood ∧ ¬ c.circumstanceIndicatesException) →
    (c.humanitiesAndScienceInstruction ∧ c.localYouthPreparedForHigherStudies)

theorem canon234p2_preparation_includes_humanities_sciences_and_regional_higher_studies
    (c : MinorSeminaryCase) (h : PreparatoryStudiesByCanon234p2 c)
    (disposed : c.youngManDisposedToPriesthood)
    (noException : ¬ c.circumstanceIndicatesException) :
    c.humanitiesAndScienceInstruction ∧ c.localYouthPreparedForHigherStudies :=
  h ⟨disposed, noException⟩

theorem exception_does_not_trigger_universal_local_curriculum_rule
    (c : MinorSeminaryCase) (exception : c.circumstanceIndicatesException) :
    ¬ (c.youngManDisposedToPriesthood ∧ ¬ c.circumstanceIndicatesException) := by
  intro h
  exact h.2 exception

structure MajorSeminaryFormation where
  intendsPriesthood : Prop
  suitableSpiritualFormation : Prop
  preparedForProperDuties : Prop
  formedThroughoutCourse : Prop
  bishopJudgesCircumstancesDemand : Prop
  formedAtLeastFourYears : Prop
  legitimatelyOutsideSeminary : Prop
  entrustedToSuitablePriest : Prop
  supervisedSpiritualLifeAndDiscipline : Prop

def MajorSeminaryDurationByCanon235p1 (c : MajorSeminaryFormation) : Prop :=
  c.intendsPriesthood →
    (c.suitableSpiritualFormation ∧ c.preparedForProperDuties ∧
      (c.formedThroughoutCourse ∨
        (c.bishopJudgesCircumstancesDemand ∧ c.formedAtLeastFourYears)))

def OutsideSeminaryFormationByCanon235p2 (c : MajorSeminaryFormation) : Prop :=
  c.legitimatelyOutsideSeminary →
    (c.entrustedToSuitablePriest ∧ c.supervisedSpiritualLifeAndDiscipline)

theorem priest_supervises_legitimately_external_candidate
    (c : MajorSeminaryFormation) (h : OutsideSeminaryFormationByCanon235p2 c)
    (outside : c.legitimatelyOutsideSeminary) :
    c.entrustedToSuitablePriest ∧ c.supervisedSpiritualLifeAndDiscipline := h outside

theorem shorter_major_formation_route_never_falls_below_four_years
    (c : MajorSeminaryFormation) (h : MajorSeminaryDurationByCanon235p1 c)
    (intends : c.intendsPriesthood) (notWholeCourse : ¬ c.formedThroughoutCourse)
    : c.bishopJudgesCircumstancesDemand ∧ c.formedAtLeastFourYears := by
  rcases (h intends).2.2 with whole | shortened
  · exact False.elim (notWholeCourse whole)
  · exact shortened

structure PermanentDeaconFormation where
  conferenceNorms : Prop
  candidate : Prop
  spiritualLifeNourished : Prop
  properDutiesInstruction : Prop
  youngMan : Prop
  livesInSpecialHouseThreeYears : Prop
  bishopEstablishesOtherwiseForGraveReasons : Prop
  matureMan : Prop
  celibateOrMarried : Prop
  threeYearConferenceProgram : Prop

def PermanentDeaconGeneralFormationByCanon236 (c : PermanentDeaconFormation) : Prop :=
  c.conferenceNorms ∧ c.candidate ∧ c.spiritualLifeNourished ∧ c.properDutiesInstruction

theorem permanent_deacon_formation_is_governed_by_conference_norms
    (c : PermanentDeaconFormation) (h : PermanentDeaconGeneralFormationByCanon236 c) :
    c.conferenceNorms ∧ c.spiritualLifeNourished ∧ c.properDutiesInstruction :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

def YoungDeaconFormationByCanon236i1 (c : PermanentDeaconFormation) : Prop :=
  (c.conferenceNorms ∧ c.youngMan ∧ ¬ c.bishopEstablishesOtherwiseForGraveReasons) →
    c.livesInSpecialHouseThreeYears

theorem young_deacon_candidate_has_three_year_house_formation_unless_excepted
    (c : PermanentDeaconFormation) (h : YoungDeaconFormationByCanon236i1 c)
    (norms : c.conferenceNorms) (young : c.youngMan)
    (noException : ¬ c.bishopEstablishesOtherwiseForGraveReasons) :
    c.livesInSpecialHouseThreeYears := h ⟨norms, young, noException⟩

def MatureDeaconFormationByCanon236i2 (c : PermanentDeaconFormation) : Prop :=
  (c.conferenceNorms ∧ c.matureMan ∧ c.celibateOrMarried) →
    c.threeYearConferenceProgram

theorem mature_deacon_candidate_follows_conference_program
    (c : PermanentDeaconFormation) (h : MatureDeaconFormationByCanon236i2 c)
    (norms : c.conferenceNorms) (mature : c.matureMan)
    (state : c.celibateOrMarried) : c.threeYearConferenceProgram :=
  h ⟨norms, mature, state⟩

theorem grave_reason_exception_is_reserved_to_bishop
    (c : PermanentDeaconFormation)
    (graveReasonException : c.bishopEstablishesOtherwiseForGraveReasons) :
    ¬ (c.conferenceNorms ∧ c.youngMan ∧ ¬ c.bishopEstablishesOtherwiseForGraveReasons) := by
  intro applicable
  exact applicable.2.2 graveReasonException

structure SeminaryProvision where
  possibleAndExpedient : Prop
  diocesanMajorSeminaryExists : Prop
  alternativeSeminaryEntrusted : Prop
  interdiocesanSeminaryErected : Prop
  priorApostolicSeeApproval : Prop
  statutesApproved : Prop
  priorApostolicSeeConfirmation : Prop
  statutesConfirmed : Prop
  territoryIsConferenceTerritory : Prop
  conferenceObtainsApproval : Prop
  involvedBishopsObtainApproval : Prop
  conferenceObtainsConfirmation : Prop
  involvedBishopsObtainConfirmation : Prop

def DiocesanSeminaryProvisionByCanon237p1 (c : SeminaryProvision) : Prop :=
  c.possibleAndExpedient →
    (c.diocesanMajorSeminaryExists ∨ c.alternativeSeminaryEntrusted ∨
      c.interdiocesanSeminaryErected)

theorem seminary_provision_observes_feasibility_and_expediency
    (c : SeminaryProvision) (h : DiocesanSeminaryProvisionByCanon237p1 c)
    (possible : c.possibleAndExpedient) :
    c.diocesanMajorSeminaryExists ∨ c.alternativeSeminaryEntrusted ∨
      c.interdiocesanSeminaryErected := h possible

def InterdiocesanErectionByCanon237p2Archive (c : SeminaryProvision) : Prop :=
  c.interdiocesanSeminaryErected →
    (c.priorApostolicSeeApproval ∧ c.statutesApproved ∧
      (c.territoryIsConferenceTerritory → c.conferenceObtainsApproval) ∧
      (¬ c.territoryIsConferenceTerritory → c.involvedBishopsObtainApproval))

def InterdiocesanErectionByCanon237p2Revised2022 (c : SeminaryProvision) : Prop :=
  c.interdiocesanSeminaryErected →
    (c.priorApostolicSeeConfirmation ∧ c.statutesConfirmed ∧
      (c.territoryIsConferenceTerritory → c.conferenceObtainsConfirmation) ∧
      (¬ c.territoryIsConferenceTerritory → c.involvedBishopsObtainConfirmation))

theorem archived_interdiocesan_seminary_needs_prior_approval_and_statutes
    (c : SeminaryProvision) (h : InterdiocesanErectionByCanon237p2Archive c)
    (erected : c.interdiocesanSeminaryErected) :
    c.priorApostolicSeeApproval ∧ c.statutesApproved :=
  ⟨(h erected).1, (h erected).2.1⟩

theorem revised_interdiocesan_seminary_needs_confirmation_and_statutes
    (c : SeminaryProvision) (h : InterdiocesanErectionByCanon237p2Revised2022 c)
    (erected : c.interdiocesanSeminaryErected) :
    c.priorApostolicSeeConfirmation ∧ c.statutesConfirmed :=
  ⟨(h erected).1, (h erected).2.1⟩

structure SeminaryJuridicPersonCase where
  identity : JuridicPersonId
  legitimatelyErected : Prop
  juridicPersonByLaw : Prop
  rector : Prop
  competentAuthorityExceptionForAffair : Prop
  rectorRepresentsSeminary : Prop

def SeminaryPersonalityByCanon238p1 (c : SeminaryJuridicPersonCase) : Prop :=
  c.legitimatelyErected → c.juridicPersonByLaw

def RectorRepresentationByCanon238p2 (c : SeminaryJuridicPersonCase) : Prop :=
  (c.rector ∧ ¬ c.competentAuthorityExceptionForAffair) → c.rectorRepresentsSeminary

theorem legitimate_erection_confers_seminary_personality_by_law
    (c : SeminaryJuridicPersonCase) (h : SeminaryPersonalityByCanon238p1 c)
    (erected : c.legitimatelyErected) : c.juridicPersonByLaw := h erected

theorem rector_represents_seminary_unless_competent_exception
    (c : SeminaryJuridicPersonCase) (h : RectorRepresentationByCanon238p2 c)
    (rector : c.rector) (noException : ¬ c.competentAuthorityExceptionForAffair) :
    c.rectorRepresentsSeminary := h ⟨rector, noException⟩

structure SeminaryStaffing where
  rector : Prop
  viceRectorNeeded : Prop
  viceRectorProvided : Prop
  financeOfficer : Prop
  teachersNeededInHouse : Prop
  teachersProvidedAndCoordinated : Prop
  spiritualDirector : Prop
  bishopDesignatedOtherPriest : Prop
  studentFreeToApproachOtherPriest : Prop
  otherModeratorsParticipate : Prop
  teachersParticipate : Prop
  studentsParticipate : Prop
  participationEspeciallyIncludesDiscipline : Prop

def SeminaryStaffingByCanon239p1 (c : SeminaryStaffing) : Prop :=
  c.rector ∧ c.financeOfficer ∧ (c.viceRectorNeeded → c.viceRectorProvided) ∧
    (c.teachersNeededInHouse → c.teachersProvidedAndCoordinated)

theorem seminary_required_staff_is_provided
    (c : SeminaryStaffing) (h : SeminaryStaffingByCanon239p1 c) :
    c.rector ∧ c.financeOfficer := ⟨h.1, h.2.1⟩

def SeminarySpiritualDirectionByCanon239p2 (c : SeminaryStaffing) : Prop :=
  c.spiritualDirector ∧
    (c.bishopDesignatedOtherPriest → c.studentFreeToApproachOtherPriest)

def SeminaryParticipationByCanon239p3 (c : SeminaryStaffing) : Prop :=
  c.otherModeratorsParticipate ∧ c.teachersParticipate ∧
    c.studentsParticipate ∧ c.participationEspeciallyIncludesDiscipline

theorem seminary_statutes_provide_participation_routes
    (c : SeminaryStaffing) (h : SeminaryParticipationByCanon239p3 c) :
    c.otherModeratorsParticipate ∧ c.teachersParticipate ∧ c.studentsParticipate :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem student_may_approach_bishop_designated_other_priest
    (c : SeminaryStaffing) (h : SeminarySpiritualDirectionByCanon239p2 c)
    (designated : c.bishopDesignatedOtherPriest) : c.studentFreeToApproachOtherPriest :=
  h.2 designated

structure SeminaryConfessionSafeguard where
  student : Prop
  ordinaryConfessorAvailable : Prop
  otherConfessorRegularlyAvailable : Prop
  freeToApproachAnyConfessor : Prop
  admissionToOrdersOrDismissalDecision : Prop
  confessorOpinionSought : Prop

def ConfessorAccessByCanon240p1 (c : SeminaryConfessionSafeguard) : Prop :=
  c.otherConfessorRegularlyAvailable ∧ c.freeToApproachAnyConfessor

theorem seminary_students_retain_confessor_choice
    (c : SeminaryConfessionSafeguard) (h : ConfessorAccessByCanon240p1 c) :
    c.freeToApproachAnyConfessor := h.2

def ConfessorNonconsultationByCanon240p2 (c : SeminaryConfessionSafeguard) : Prop :=
  c.admissionToOrdersOrDismissalDecision → ¬ c.confessorOpinionSought

theorem confessor_opinion_must_not_be_sought_for_admission_or_dismissal
    (c : SeminaryConfessionSafeguard) (h : ConfessorNonconsultationByCanon240p2 c)
    (decision : c.admissionToOrdersOrDismissalDecision) : ¬ c.confessorOpinionSought :=
  h decision

structure SeminaryAdmissionCase where
  candidate : Prop
  humanMoralSpiritualIntellectualQualities : Prop
  physicalAndPsychicHealth : Prop
  correctIntention : Prop
  judgedQualifiedForPermanentMinistry : Prop
  diocesanBishopAdmits : Prop
  baptismAndConfirmationDocuments : Prop
  programRequiredDocuments : Prop
  previouslyDismissedFromSeminaryOrInstitute : Prop
  priorSuperiorTestimony : Prop
  priorSuperiorTestimonyAddressesDismissalOrDepartureCause : Prop

def AdmissionByCanon241p1 (c : SeminaryAdmissionCase) : Prop :=
  c.diocesanBishopAdmits →
    (c.judgedQualifiedForPermanentMinistry ∧ c.humanMoralSpiritualIntellectualQualities ∧
      c.physicalAndPsychicHealth ∧ c.correctIntention)

theorem seminary_admission_considers_all_stated_qualifications
    (c : SeminaryAdmissionCase) (h : AdmissionByCanon241p1 c)
    (admits : c.diocesanBishopAdmits) :
    c.judgedQualifiedForPermanentMinistry ∧ c.humanMoralSpiritualIntellectualQualities ∧
      c.physicalAndPsychicHealth ∧ c.correctIntention := h admits

def AdmissionDocumentsByCanon241p2 (c : SeminaryAdmissionCase) : Prop :=
  c.diocesanBishopAdmits →
    (c.baptismAndConfirmationDocuments ∧ c.programRequiredDocuments)

theorem seminary_admission_requires_baptism_confirmation_and_program_documents
    (c : SeminaryAdmissionCase) (h : AdmissionDocumentsByCanon241p2 c)
    (admits : c.diocesanBishopAdmits) :
    c.baptismAndConfirmationDocuments ∧ c.programRequiredDocuments := h admits

def PriorDismissalTestimonyByCanon241p3 (c : SeminaryAdmissionCase) : Prop :=
  c.previouslyDismissedFromSeminaryOrInstitute →
    (c.priorSuperiorTestimony ∧ c.priorSuperiorTestimonyAddressesDismissalOrDepartureCause)

theorem prior_dismissal_requires_superior_testimony
    (c : SeminaryAdmissionCase) (h : PriorDismissalTestimonyByCanon241p3 c)
    (dismissed : c.previouslyDismissedFromSeminaryOrInstitute) :
    c.priorSuperiorTestimony ∧ c.priorSuperiorTestimonyAddressesDismissalOrDepartureCause := h dismissed

structure FormationProgramCase where
  establishedByConference : Prop
  observesSupremeNorms : Prop
  approvedByHolySee : Prop
  adaptationApprovedByHolySee : Prop
  confirmedByHolySee : Prop
  adaptedToNewCircumstances : Prop
  adaptationConfirmedByHolySee : Prop
  seminaryExists : Prop
  seminaryObservesProgram : Prop
  seminaryOwnRule : Prop
  ownRuleApprovedByCompetentBishops : Prop
  ownRuleAdaptsProgramLocally : Prop

def FormationProgramByCanon242p1Archive (c : FormationProgramCase) : Prop :=
  c.establishedByConference ∧ c.observesSupremeNorms ∧ c.approvedByHolySee ∧
    (c.adaptedToNewCircumstances → c.adaptationApprovedByHolySee)

def FormationProgramByCanon242p1Revised2022 (c : FormationProgramCase) : Prop :=
  c.establishedByConference ∧ c.observesSupremeNorms ∧ c.confirmedByHolySee ∧
    (c.adaptedToNewCircumstances → c.adaptationConfirmedByHolySee)

def SeminaryObservanceByCanon242p2 (c : FormationProgramCase) : Prop :=
  c.seminaryExists → c.seminaryObservesProgram

theorem every_seminary_observes_approved_formation_program
    (c : FormationProgramCase) (h : SeminaryObservanceByCanon242p2 c)
    (seminary : c.seminaryExists) : c.seminaryObservesProgram := h seminary

def SeminaryRuleByCanon243 (c : FormationProgramCase) : Prop :=
  (c.seminaryOwnRule ∧ c.ownRuleApprovedByCompetentBishops) →
    c.ownRuleAdaptsProgramLocally

theorem approved_seminary_rule_adapts_general_program
    (c : FormationProgramCase) (h : SeminaryRuleByCanon243 c)
    (ownRule : c.seminaryOwnRule) (approved : c.ownRuleApprovedByCompetentBishops) :
    c.ownRuleAdaptsProgramLocally := h ⟨ownRule, approved⟩

theorem archived_new_formation_program_circumstances_need_approval
    (c : FormationProgramCase) (h : FormationProgramByCanon242p1Archive c)
    (newCircumstances : c.adaptedToNewCircumstances) :
    c.adaptationApprovedByHolySee := h.2.2.2 newCircumstances

theorem revised_new_formation_program_circumstances_need_confirmation
    (c : FormationProgramCase) (h : FormationProgramByCanon242p1Revised2022 c)
    (newCircumstances : c.adaptedToNewCircumstances) :
    c.adaptationConfirmedByHolySee := h.2.2.2 newCircumstances

structure IntegratedFormation where
  spiritualFormation : Prop
  doctrinalInstruction : Prop
  harmoniouslyArranged : Prop
  gospelSpiritAcquired : Prop
  closeRelationshipWithChrist : Prop
  humanMaturity : Prop
  pastoralFruitfulness : Prop
  missionarySpirit : Prop
  cooperationWithPopeBishopAndBrothers : Prop
  fraternityPreparation : Prop

def IntegratedFormationByCanon244 (c : IntegratedFormation) : Prop :=
  c.spiritualFormation ∧ c.doctrinalInstruction ∧ c.harmoniouslyArranged ∧
    c.gospelSpiritAcquired ∧ c.closeRelationshipWithChrist ∧ c.humanMaturity

theorem seminary_formation_integrates_doctrine_spiritual_life_and_maturity
    (c : IntegratedFormation) (h : IntegratedFormationByCanon244 c) :
    c.spiritualFormation ∧ c.doctrinalInstruction ∧ c.humanMaturity :=
  ⟨h.1, h.2.1, h.2.2.2.2.2⟩

def MissionaryFormationByCanon245p1 (c : IntegratedFormation) : Prop :=
  c.pastoralFruitfulness ∧ c.missionarySpirit

theorem seminarian_spiritual_formation_prepares_fruitful_mission
    (c : IntegratedFormation) (h : MissionaryFormationByCanon245p1 c) :
    c.pastoralFruitfulness ∧ c.missionarySpirit := h

def EcclesialFraternityByCanon245p2 (c : IntegratedFormation) : Prop :=
  c.cooperationWithPopeBishopAndBrothers ∧ c.fraternityPreparation

theorem clerical_formation_includes_mission_and_fraternal_service
    (c : IntegratedFormation) (mission : MissionaryFormationByCanon245p1 c)
    (fraternity : EcclesialFraternityByCanon245p2 c) :
    c.missionarySpirit ∧ c.fraternityPreparation := ⟨mission.2, fraternity.2⟩

structure SeminarySpiritualRhythm where
  eucharistDailyAndCentral : Prop
  liturgyOfHoursFormed : Prop
  marianAndOtherPietyFostered : Prop
  frequentPenanceApproach : Prop
  freelyChosenSpiritualDirectorRecommended : Prop
  annualRetreat : Prop

def SeminarySpiritualRhythmByCanon246 (c : SeminarySpiritualRhythm) : Prop :=
  c.eucharistDailyAndCentral ∧ c.liturgyOfHoursFormed ∧
    c.marianAndOtherPietyFostered ∧ c.frequentPenanceApproach ∧
    c.freelyChosenSpiritualDirectorRecommended ∧ c.annualRetreat

theorem yearly_seminary_prayer_and_sacramental_rhythm_is_complete
    (c : SeminarySpiritualRhythm) (h : SeminarySpiritualRhythmByCanon246 c) :
    c.eucharistDailyAndCentral ∧ c.frequentPenanceApproach ∧ c.annualRetreat :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

structure MinisterialCelibacyFormation where
  suitableEducationForCelibacy : Prop
  celibacyHonoredAsGift : Prop
  dutiesAndBurdensExplained : Prop
  noDifficultyOmitted : Prop

def CelibacyFormationByCanon247p1 (c : MinisterialCelibacyFormation) : Prop :=
  c.suitableEducationForCelibacy ∧ c.celibacyHonoredAsGift

theorem celibacy_is_formed_as_suitable_gift
    (c : MinisterialCelibacyFormation) (h : CelibacyFormationByCanon247p1 c) :
    c.suitableEducationForCelibacy ∧ c.celibacyHonoredAsGift := h

def ClericalLifeDisclosureByCanon247p2 (c : MinisterialCelibacyFormation) : Prop :=
  c.dutiesAndBurdensExplained ∧ c.noDifficultyOmitted

theorem seminary_discloses_ministerial_duties_and_burdens
    (c : MinisterialCelibacyFormation) (h : ClericalLifeDisclosureByCanon247p2 c) :
    c.dutiesAndBurdensExplained ∧ c.noDifficultyOmitted := h

structure CurriculumAndLanguages where
  sacredLearningExtensiveAndSolid : Prop
  generalCultureFitsPlaceAndTime : Prop
  instructionSupportsEvangelization : Prop
  nativeLanguageTaught : Prop
  latinUnderstood : Prop
  usefulForeignLanguagesTaught : Prop
  philosophyYears : Nat
  theologyYears : Nat
  studyYearsTotal : Nat
  studiesMayBeSequentialOrConjoint : Prop

def CurriculumByCanon248 (c : CurriculumAndLanguages) : Prop :=
  c.sacredLearningExtensiveAndSolid ∧ c.generalCultureFitsPlaceAndTime ∧
    c.instructionSupportsEvangelization

theorem seminary_doctrine_is_solid_and_apt_for_evangelization
    (c : CurriculumAndLanguages) (h : CurriculumByCanon248 c) :
    c.sacredLearningExtensiveAndSolid ∧ c.generalCultureFitsPlaceAndTime ∧
      c.instructionSupportsEvangelization := h

def LanguageFormationByCanon249 (c : CurriculumAndLanguages) : Prop :=
  c.nativeLanguageTaught ∧ c.latinUnderstood ∧ c.usefulForeignLanguagesTaught

theorem language_curriculum_includes_native_latin_and_relevant_languages
    (c : CurriculumAndLanguages) (h : LanguageFormationByCanon249 c) :
    c.nativeLanguageTaught ∧ c.latinUnderstood ∧ c.usefulForeignLanguagesTaught := h

def StudyDurationByCanon250 (c : CurriculumAndLanguages) : Prop :=
  c.studyYearsTotal ≥ 6 ∧ c.philosophyYears ≥ 2 ∧ c.theologyYears ≥ 4 ∧
    c.studyYearsTotal = c.philosophyYears + c.theologyYears

theorem seminary_study_minimum_is_six_years_with_two_plus_four
    (c : CurriculumAndLanguages) (h : StudyDurationByCanon250 c) :
    c.studyYearsTotal ≥ 6 ∧ c.philosophyYears ≥ 2 ∧ c.theologyYears ≥ 4 :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem minimum_study_year_arithmetic_is_consistent
    (c : CurriculumAndLanguages) (h : StudyDurationByCanon250 c) :
    c.studyYearsTotal = c.philosophyYears + c.theologyYears ∧
      c.studyYearsTotal ≥ 6 := ⟨h.2.2.2, h.1⟩

structure PhilosophicalAndTheologicalInstruction where
  perennialPhilosophicalHeritage : Prop
  historicalInvestigationConsidered : Prop
  humanDevelopmentAndReasoning : Prop
  theologyUnderFaithAndMagisterium : Prop
  doctrineGroundedInRevelation : Prop
  scriptureAndTradition : Prop
  dogmaticMoralPastoralTheology : Prop
  canonLawLiturgyHistoryAndAuxiliarySciences : Prop

def PhilosophyInstructionByCanon251 (c : PhilosophicalAndTheologicalInstruction) : Prop :=
  c.perennialPhilosophicalHeritage ∧ c.historicalInvestigationConsidered ∧
    c.humanDevelopmentAndReasoning

theorem philosophy_curriculum_retains_heritage_and_historical_inquiry
    (c : PhilosophicalAndTheologicalInstruction) (h : PhilosophyInstructionByCanon251 c) :
    c.perennialPhilosophicalHeritage ∧ c.historicalInvestigationConsidered ∧
      c.humanDevelopmentAndReasoning := h

def TheologyInstructionByCanon252 (c : PhilosophicalAndTheologicalInstruction) : Prop :=
  c.theologyUnderFaithAndMagisterium ∧ c.doctrineGroundedInRevelation ∧
    c.scriptureAndTradition ∧ c.dogmaticMoralPastoralTheology ∧
    c.canonLawLiturgyHistoryAndAuxiliarySciences

theorem theological_coursework_retains_revelation_and_named_disciplines
    (c : PhilosophicalAndTheologicalInstruction) (h : TheologyInstructionByCanon252 c) :
    c.doctrineGroundedInRevelation ∧ c.scriptureAndTradition ∧
      c.dogmaticMoralPastoralTheology ∧ c.canonLawLiturgyHistoryAndAuxiliarySciences :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem theological_formation_unites_scripture_tradition_and_all_disciplines
    (c : PhilosophicalAndTheologicalInstruction) (h : TheologyInstructionByCanon252 c) :
    c.theologyUnderFaithAndMagisterium ∧ c.doctrineGroundedInRevelation ∧
      c.scriptureAndTradition ∧ c.dogmaticMoralPastoralTheology ∧
      c.canonLawLiturgyHistoryAndAuxiliarySciences := h

structure SeminaryTeacherAppointment where
  bishopAppoints : Prop
  teacherVirtue : Prop
  recognizedDoctorateOrLicentiate : Prop
  disciplinesRequireDistinctTeachers : Prop
  eachDisciplineTaughtByProperMethod : Prop
  gravelyDeficientInFunction : Prop
  competentAuthorityRemovesTeacher : Prop

def SeminaryTeacherByCanon253p1 (c : SeminaryTeacherAppointment) : Prop :=
  (c.bishopAppoints ∧ c.teacherVirtue ∧ c.recognizedDoctorateOrLicentiate)

theorem seminary_teachers_require_virtue_and_recognized_degree
    (c : SeminaryTeacherAppointment) (h : SeminaryTeacherByCanon253p1 c) :
    c.bishopAppoints ∧ c.teacherVirtue ∧ c.recognizedDoctorateOrLicentiate := h

def DisciplineTeachersByCanon253p2 (c : SeminaryTeacherAppointment) : Prop :=
  c.disciplinesRequireDistinctTeachers ∧ c.eachDisciplineTaughtByProperMethod

theorem disciplines_receive_distinct_method_suitable_teachers
    (c : SeminaryTeacherAppointment) (h : DisciplineTeachersByCanon253p2 c) :
    c.disciplinesRequireDistinctTeachers ∧ c.eachDisciplineTaughtByProperMethod := h

def TeacherRemovalByCanon253p3 (c : SeminaryTeacherAppointment) : Prop :=
  (c.gravelyDeficientInFunction ∧ c.bishopAppoints) → c.competentAuthorityRemovesTeacher

theorem grave_deficiency_triggers_competent_removal_route
    (c : SeminaryTeacherAppointment) (h : TeacherRemovalByCanon253p3 c)
    (deficiency : c.gravelyDeficientInFunction) (authority : c.bishopAppoints) :
    c.competentAuthorityRemovesTeacher := h ⟨deficiency, authority⟩

structure StudyIntegration where
  entireDoctrineFaithUnified : Prop
  curriculumDirectorAppointed : Prop
  studentResearchMethod : Prop
  supervisedIndependentAssignments : Prop

def DoctrinalUnityByCanon254p1 (c : StudyIntegration) : Prop :=
  c.entireDoctrineFaithUnified ∧ c.curriculumDirectorAppointed

def ResearchFormationByCanon254p2 (c : StudyIntegration) : Prop :=
  c.studentResearchMethod ∧ c.supervisedIndependentAssignments

theorem seminary_curriculum_has_unity_director_and_research
    (c : StudyIntegration) (unity : DoctrinalUnityByCanon254p1 c)
    (research : ResearchFormationByCanon254p2 c) :
    c.entireDoctrineFaithUnified ∧ c.curriculumDirectorAppointed ∧
      c.studentResearchMethod ∧ c.supervisedIndependentAssignments :=
  ⟨unity.1, unity.2, research.1, research.2⟩

structure PastoralCurriculum where
  placeAndTimeNeeds : Prop
  teachingSanctifyingGoverningSkills : Prop
  pastoralInstructionOrganized : Prop
  practicalCatecheticalAndHomileticTraining : Prop
  liturgicalSacramentalAndParishTraining : Prop
  universalChurchAndMissionNeeds : Prop

def PastoralCurriculumByCanon255 (c : PastoralCurriculum) : Prop :=
  c.placeAndTimeNeeds ∧ c.teachingSanctifyingGoverningSkills ∧ c.pastoralInstructionOrganized

theorem seminary_pastoral_curriculum_adapts_to_place_and_ministry
    (c : PastoralCurriculum) (h : PastoralCurriculumByCanon255 c) :
    c.placeAndTimeNeeds ∧ c.teachingSanctifyingGoverningSkills ∧
      c.pastoralInstructionOrganized := h

def MinisterialSkillsByCanon256p1 (c : PastoralCurriculum) : Prop :=
  c.practicalCatecheticalAndHomileticTraining ∧ c.liturgicalSacramentalAndParishTraining

def UniversalChurchSolicitudeByCanon256p2 (c : PastoralCurriculum) : Prop :=
  c.universalChurchAndMissionNeeds

theorem ministerial_curriculum_teaches_universal_church_needs
    (c : PastoralCurriculum) (h : UniversalChurchSolicitudeByCanon256p2 c) :
    c.universalChurchAndMissionNeeds := h

theorem pastoral_formation_covers_named_ministerial_skills
    (c : PastoralCurriculum) (h : MinisterialSkillsByCanon256p1 c) :
    c.practicalCatecheticalAndHomileticTraining ∧
      c.liturgicalSacramentalAndParishTraining := h

structure ParticularChurchPreparation where
  universalChurchSolicitude : Prop
  ownIncardinatingChurchSolicitude : Prop
  preparedToServeChurchInGraveNeed : Prop
  bishopPreparesMigratingCleric : Prop
  learnsRegionalLanguage : Prop
  understandsRegionalInstitutionsAndCustoms : Prop

def UniversalAndParticularChurchByCanon257p1 (c : ParticularChurchPreparation) : Prop :=
  c.universalChurchSolicitude ∧ c.ownIncardinatingChurchSolicitude ∧
    c.preparedToServeChurchInGraveNeed

theorem seminarian_prepared_for_particular_church_and_universal_mission
    (c : ParticularChurchPreparation) (h : UniversalAndParticularChurchByCanon257p1 c) :
    c.universalChurchSolicitude ∧ c.ownIncardinatingChurchSolicitude ∧
      c.preparedToServeChurchInGraveNeed := h

def MigrantClericPreparationByCanon257p2 (c : ParticularChurchPreparation) : Prop :=
  c.bishopPreparesMigratingCleric →
    (c.learnsRegionalLanguage ∧ c.understandsRegionalInstitutionsAndCustoms)

theorem migrating_cleric_preparation_includes_language_and_local_context
    (c : ParticularChurchPreparation) (h : MigrantClericPreparationByCanon257p2 c)
    (bishopDuty : c.bishopPreparesMigratingCleric) :
    c.learnsRegionalLanguage ∧ c.understandsRegionalInstitutionsAndCustoms := h bishopDuty

structure PastoralPractice where
  ordinaryDeterminesActivity : Prop
  suitablePastoralActivity : Prop
  studentAgeConsidered : Prop
  localConditionsConsidered : Prop
  skilledPriestDirects : Prop

def PastoralPracticeByCanon258 (c : PastoralPractice) : Prop :=
  c.ordinaryDeterminesActivity ∧ c.suitablePastoralActivity ∧
    c.studentAgeConsidered ∧ c.localConditionsConsidered ∧ c.skilledPriestDirects

theorem pastoral_practice_is_ordinary_determined_age_and_place_adapted
    (c : PastoralPractice) (h : PastoralPracticeByCanon258 c) :
    c.ordinaryDeterminesActivity ∧ c.studentAgeConsidered ∧
      c.localConditionsConsidered ∧ c.skilledPriestDirects :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

structure SeminaryGovernance where
  diocesanBishopOrBishops : Prop
  competentInGovernanceAndAdministration : Prop
  visitsFrequently : Prop
  monitorsFormationAndTeaching : Prop
  informedOfStudentProgress : Prop
  allObserveRectorDirection : Prop
  rectorAndModeratorsEnforceFormationNorms : Prop
  rectorAndStudyDirectorSuperviseTeachers : Prop

def SeminaryGovernanceByCanon259p1 (c : SeminaryGovernance) : Prop :=
  c.diocesanBishopOrBishops → c.competentInGovernanceAndAdministration

theorem bishop_or_involved_bishops_govern_seminary
    (c : SeminaryGovernance) (h : SeminaryGovernanceByCanon259p1 c)
    (bishop : c.diocesanBishopOrBishops) : c.competentInGovernanceAndAdministration := h bishop

def EpiscopalVisitByCanon259p2 (c : SeminaryGovernance) : Prop :=
  c.diocesanBishopOrBishops ∧ c.visitsFrequently ∧
    c.monitorsFormationAndTeaching ∧ c.informedOfStudentProgress

def RectorAuthorityByCanon260 (c : SeminaryGovernance) : Prop :=
  c.allObserveRectorDirection

def FormationNormImplementationByCanon261p1 (c : SeminaryGovernance) : Prop :=
  c.rectorAndModeratorsEnforceFormationNorms

def TeacherSupervisionByCanon261p2 (c : SeminaryGovernance) : Prop :=
  c.rectorAndStudyDirectorSuperviseTeachers

theorem rector_and_study_director_supervise_formation_and_teachers
    (c : SeminaryGovernance) (norms : FormationNormImplementationByCanon261p1 c)
    (teachers : TeacherSupervisionByCanon261p2 c) :
    c.rectorAndModeratorsEnforceFormationNorms ∧
      c.rectorAndStudyDirectorSuperviseTeachers := ⟨norms, teachers⟩

theorem episcopal_oversight_tracks_formation_teaching_and_student_progress
    (c : SeminaryGovernance) (h : EpiscopalVisitByCanon259p2 c) :
    c.diocesanBishopOrBishops ∧ c.visitsFrequently ∧
      c.monitorsFormationAndTeaching ∧ c.informedOfStudentProgress := h

structure SeminaryPastoralJurisdiction where
  exemptFromParochialGovernance : Prop
  rectorOrDelegateExercisesPastorOffice : Prop
  matrimonialMatter : Prop
  canon985Exception : Prop

def SeminaryPastoralJurisdictionByCanon262 (c : SeminaryPastoralJurisdiction) : Prop :=
  c.exemptFromParochialGovernance ∧
    (¬ c.matrimonialMatter ∧ ¬ c.canon985Exception → c.rectorOrDelegateExercisesPastorOffice)

theorem seminary_rectors_pastoral_office_retains_named_exceptions
    (c : SeminaryPastoralJurisdiction)
    (h : SeminaryPastoralJurisdictionByCanon262 c)
    (notMarriage : ¬ c.matrimonialMatter) (not985 : ¬ c.canon985Exception) :
    c.rectorOrDelegateExercisesPastorOffice := h.2 ⟨notMarriage, not985⟩

structure SeminaryMaintenance where
  diocesanBishopOrBishops : Prop
  establishmentAndMaintenanceProvided : Prop
  studentSupportProvided : Prop
  teacherRemunerationProvided : Prop
  otherNeedsProvided : Prop
  diocesanBishop : Prop
  seminaryNeedsFunding : Prop
  bishopMayImposeDiocesanTax : Prop
  juridicPersonInDiocese : Prop
  sustainedByAlmsAlone : Prop
  hasChurchCommonGoodCollege : Prop
  subjectToTax : Prop
  taxGeneralAndRevenueProportionate : Prop
  taxMatchesSeminaryNeeds : Prop

def SeminaryMaintenanceDutyByCanon263 (c : SeminaryMaintenance) : Prop :=
  c.diocesanBishopOrBishops →
    (c.establishmentAndMaintenanceProvided ∧ c.studentSupportProvided ∧
      c.teacherRemunerationProvided ∧ c.otherNeedsProvided)

theorem bishop_provides_for_students_teachers_and_seminary_needs
    (c : SeminaryMaintenance) (h : SeminaryMaintenanceDutyByCanon263 c)
    (bishop : c.diocesanBishopOrBishops) :
    c.establishmentAndMaintenanceProvided ∧ c.studentSupportProvided ∧
      c.teacherRemunerationProvided ∧ c.otherNeedsProvided := h bishop

def SeminaryTaxAuthorityByCanon264p1 (c : SeminaryMaintenance) : Prop :=
  (c.diocesanBishop ∧ c.seminaryNeedsFunding) → c.bishopMayImposeDiocesanTax

theorem diocesan_bishop_may_impose_tax_for_seminary_needs
    (c : SeminaryMaintenance) (h : SeminaryTaxAuthorityByCanon264p1 c)
    (bishop : c.diocesanBishop) (need : c.seminaryNeedsFunding) :
    c.bishopMayImposeDiocesanTax := h ⟨bishop, need⟩

def SeminaryTaxLiabilityByCanon264p2 (c : SeminaryMaintenance) : Prop :=
  (c.juridicPersonInDiocese ∧ ¬ c.sustainedByAlmsAlone ∧
    ¬ c.hasChurchCommonGoodCollege) →
      (c.subjectToTax ∧ c.taxGeneralAndRevenueProportionate ∧ c.taxMatchesSeminaryNeeds)

theorem taxable_juridic_person_contributes_under_general_proportionate_tax
    (c : SeminaryMaintenance) (h : SeminaryTaxLiabilityByCanon264p2 c)
    (entity : c.juridicPersonInDiocese) (notAlms : ¬ c.sustainedByAlmsAlone)
    (noCollege : ¬ c.hasChurchCommonGoodCollege) :
    c.subjectToTax ∧ c.taxGeneralAndRevenueProportionate ∧ c.taxMatchesSeminaryNeeds :=
  h ⟨entity, notAlms, noCollege⟩

end CanonLaw.Stage4.SeminaryFormation
