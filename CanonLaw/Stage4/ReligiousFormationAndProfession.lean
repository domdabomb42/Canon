import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.Governance

/-! Book II, cc.641-661. Admission, invalid impediments, novitiate validity,
formation and profession conditions are modeled as separate legal gates. -/
namespace CanonLaw.Stage4.ReligiousFormationAndProfession

structure NovitiateAdmission where
  majorSuperiorAdmits : Prop
  properLawAdmissionNormObserved : Prop
  candidateSuitable : Prop
  candidateHealthAdequate : Prop
  candidateCharacterSuitable : Prop
  candidateMatureEnough : Prop
  ageAtLeastSeventeen : Prop
  marriageContinues : Prop
  boundByOtherConsecratedBond : Prop
  incorporatedInSocietyOfApostolicLife : Prop
  transferExceptionUnderCanon684 : Prop
  forceOrGraveFearOrMalice : Prop
  materialFactConcealed : Prop
  extraProperLawImpediment : Prop
  secularCleric : Prop
  properOrdinaryConsulted : Prop
  freeAdmission : Prop
  validlyAdmitted : Prop
  baptismAndConfirmationCertificatesPresented : Prop
  freedomFromPriorBondCertified : Prop
  priorSuperiorOrOrdinaryTestimonialPresented : Prop
  priorInstitutionOrSeminaryAdmission : Prop
  properLawRequiresAdditionalSuitabilityDocumentation : Prop
  additionalSuitabilityDocumentationPresented : Prop
  superiorRequestsConfidentialInformationAsNecessary : Prop

def AdmissionAuthorityByCanon641 (c : NovitiateAdmission) : Prop :=
  c.majorSuperiorAdmits ∧ c.properLawAdmissionNormObserved

def AdmissionQualityByCanon642 (c : NovitiateAdmission) : Prop :=
  c.candidateSuitable ∧ c.candidateHealthAdequate ∧ c.candidateCharacterSuitable ∧ c.candidateMatureEnough

def InvalidAdmissionByCanon643p1 (c : NovitiateAdmission) : Prop :=
  (¬ c.ageAtLeastSeventeen ∨ c.marriageContinues ∨
    ((c.boundByOtherConsecratedBond ∨ c.incorporatedInSocietyOfApostolicLife) ∧
      ¬ c.transferExceptionUnderCanon684) ∨
    c.forceOrGraveFearOrMalice ∨ c.materialFactConcealed ∨ c.extraProperLawImpediment) →
    ¬ c.validlyAdmitted

def Canon643BondImpedimentByCanon643p1i3 (c : NovitiateAdmission) : Prop :=
  (c.boundByOtherConsecratedBond ∨ c.incorporatedInSocietyOfApostolicLife) ∧
    ¬ c.transferExceptionUnderCanon684

def ClericConsultationByCanon644 (c : NovitiateAdmission) : Prop :=
  (c.secularCleric ∧ c.majorSuperiorAdmits) → c.properOrdinaryConsulted

def ValidAdmissionConditionsByCanon645 (c : NovitiateAdmission) : Prop :=
  (c.freeAdmission ∧ c.properLawAdmissionNormObserved) → c.validlyAdmitted

def AdmissionDocumentsByCanon645p1 (c : NovitiateAdmission) : Prop :=
  c.baptismAndConfirmationCertificatesPresented ∧ c.freedomFromPriorBondCertified

def PriorAdmissionTestimonialByCanon645p2 (c : NovitiateAdmission) : Prop :=
  (c.secularCleric ∨ c.priorInstitutionOrSeminaryAdmission) → c.priorSuperiorOrOrdinaryTestimonialPresented

def AdditionalSuitabilityEvidenceByCanon645p3 (c : NovitiateAdmission) : Prop :=
  c.properLawRequiresAdditionalSuitabilityDocumentation → c.additionalSuitabilityDocumentationPresented

def ConfidentialAdmissionInformationByCanon645p4 (c : NovitiateAdmission) : Prop :=
  c.superiorRequestsConfidentialInformationAsNecessary

theorem canon645p1_candidate_presents_sacramental_and_free_status_certificates
    (c : NovitiateAdmission) (h : AdmissionDocumentsByCanon645p1 c) :
    c.baptismAndConfirmationCertificatesPresented ∧ c.freedomFromPriorBondCertified := h

theorem canon645p2_prior_admission_requires_ordinary_or_superior_testimonial
    (c : NovitiateAdmission) (h : PriorAdmissionTestimonialByCanon645p2 c)
    (priorStatus : c.secularCleric ∨ c.priorInstitutionOrSeminaryAdmission) :
    c.priorSuperiorOrOrdinaryTestimonialPresented := h priorStatus

theorem canon645p3_proper_law_may_require_additional_suitability_evidence
    (c : NovitiateAdmission) (h : AdditionalSuitabilityEvidenceByCanon645p3 c)
    (required : c.properLawRequiresAdditionalSuitabilityDocumentation) :
    c.additionalSuitabilityDocumentationPresented := h required

theorem canon645p4_superior_may_request_necessary_confidential_information
    (c : NovitiateAdmission) (h : ConfidentialAdmissionInformationByCanon645p4 c) :
    c.superiorRequestsConfidentialInformationAsNecessary := h

theorem invalid_novitiate_impediment_precludes_valid_admission
    (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (impediment : ¬ c.ageAtLeastSeventeen ∨ c.marriageContinues ∨
      ((c.boundByOtherConsecratedBond ∨ c.incorporatedInSocietyOfApostolicLife) ∧
        ¬ c.transferExceptionUnderCanon684) ∨
      c.forceOrGraveFearOrMalice ∨ c.materialFactConcealed ∨ c.extraProperLawImpediment) :
    ¬ c.validlyAdmitted := h impediment

theorem canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684
    (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (bondOrIncorporation : c.boundByOtherConsecratedBond ∨ c.incorporatedInSocietyOfApostolicLife)
    (notTransfer : ¬ c.transferExceptionUnderCanon684) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inl ⟨bondOrIncorporation, notTransfer⟩)))

theorem secular_cleric_admission_consults_proper_ordinary
    (c : NovitiateAdmission) (h : ClericConsultationByCanon644 c)
    (cleric : c.secularCleric) (majorSuperiorAdmission : c.majorSuperiorAdmits) : c.properOrdinaryConsulted :=
  h ⟨cleric, majorSuperiorAdmission⟩

structure NovitiateValidity where
  designatedHouse : Prop
  validlyErectedByWrittenDecree : Prop
  validlyDesignated : Prop
  twelveMonthsInNovitiateCommunity : Prop
  additionalFormationTime : Prop
  totalDurationAtMostTwoYears : Prop
  absenceBeyondFifteenDays : Prop
  absenceBeyondThirtyDays : Prop
  absencePermittedByMajorSuperior : Prop
  validityUnaffected : Prop
  firstProfessionAnticipated : Prop
  anticipationAtMostFifteenDays : Prop
  majorSuperiorPermitsAnticipation : Prop
  novitiateHouseErectedByWrittenDecree : Prop
  supremeModeratorActsWithCouncilConsent : Prop
  houseTransferredOrSuppressedByWrittenDecree : Prop
  moderatorDesignatesTemporaryAlternateHouse : Prop
  noviceGroupTemporarilyLivesInAlternateHouse : Prop
  apostolicPracticePeriodSetByConstitutions : Prop
  apostolicPracticeOutsideNovitiateCommunity : Prop

def HouseDesignationByCanon647p2 (n : NovitiateValidity) : Prop :=
  n.validlyDesignated → n.designatedHouse

def MinimumNovitiateByCanon648p1 (n : NovitiateValidity) : Prop :=
  n.twelveMonthsInNovitiateCommunity

def MaximumNovitiateByCanon648p3 (n : NovitiateValidity) : Prop :=
  n.totalDurationAtMostTwoYears

def NovitiateAbsenceByCanon649p1 (n : NovitiateValidity) : Prop :=
  (n.absenceBeyondFifteenDays ∧ ¬ n.absenceBeyondThirtyDays ∧ n.absencePermittedByMajorSuperior) →
    n.validityUnaffected

def AnticipatedProfessionByCanon649p2 (n : NovitiateValidity) : Prop :=
  (n.firstProfessionAnticipated ∧ n.majorSuperiorPermitsAnticipation) → n.anticipationAtMostFifteenDays

def NovitiateHouseDecreeByCanon647p1 (n : NovitiateValidity) : Prop :=
  n.supremeModeratorActsWithCouncilConsent →
    (n.novitiateHouseErectedByWrittenDecree ∧ n.houseTransferredOrSuppressedByWrittenDecree)

def TemporaryAlternateHouseByCanon647p3 (n : NovitiateValidity) : Prop :=
  n.noviceGroupTemporarilyLivesInAlternateHouse → n.moderatorDesignatesTemporaryAlternateHouse

def ApostolicPracticeByCanon648p2 (n : NovitiateValidity) : Prop :=
  n.apostolicPracticePeriodSetByConstitutions → n.apostolicPracticeOutsideNovitiateCommunity

theorem valid_novitiate_requires_properly_designated_house
    (n : NovitiateValidity) (h : HouseDesignationByCanon647p2 n)
    (valid : n.validlyDesignated) : n.designatedHouse := h valid

theorem novitiate_period_has_twelve_month_minimum
    (n : NovitiateValidity) (h : MinimumNovitiateByCanon648p1 n) :
    n.twelveMonthsInNovitiateCommunity := h

theorem novitiate_period_cannot_exceed_two_years
    (n : NovitiateValidity) (h : MaximumNovitiateByCanon648p3 n) :
    n.totalDurationAtMostTwoYears := h

theorem permitted_anticipated_first_profession_is_limited_to_fifteen_days
    (n : NovitiateValidity) (h : AnticipatedProfessionByCanon649p2 n)
    (firstProfession : n.firstProfessionAnticipated) (permission : n.majorSuperiorPermitsAnticipation) :
    n.anticipationAtMostFifteenDays := h ⟨firstProfession, permission⟩

theorem canon647p1_novitiate_house_changes_use_written_decree_and_consent
    (n : NovitiateValidity) (h : NovitiateHouseDecreeByCanon647p1 n)
    (consent : n.supremeModeratorActsWithCouncilConsent) :
    n.novitiateHouseErectedByWrittenDecree ∧ n.houseTransferredOrSuppressedByWrittenDecree := h consent

theorem canon647p3_temporary_novice_group_uses_moderator_designated_house
    (n : NovitiateValidity) (h : TemporaryAlternateHouseByCanon647p3 n)
    (group : n.noviceGroupTemporarilyLivesInAlternateHouse) : n.moderatorDesignatesTemporaryAlternateHouse := h group

theorem canon648p2_constitutions_set_apostolic_exercise_period
    (n : NovitiateValidity) (h : ApostolicPracticeByCanon648p2 n)
    (period : n.apostolicPracticePeriodSetByConstitutions) : n.apostolicPracticeOutsideNovitiateCommunity := h period

theorem permitted_absence_within_stated_limit_does_not_invalidate_novitiate
    (n : NovitiateValidity) (h : NovitiateAbsenceByCanon649p1 n)
    (overFifteen : n.absenceBeyondFifteenDays) (notOverThirty : ¬ n.absenceBeyondThirtyDays)
    (permitted : n.absencePermittedByMajorSuperior) : n.validityUnaffected :=
  h ⟨overFifteen, notOverThirty, permitted⟩

structure NoviceFormation where
  directorGuidesNovices : Prop
  formationAccordingToConstitutions : Prop
  governanceReservedToOneDirector : Prop
  directorPerpetualVows : Prop
  directorTenureAndAppointmentApproved : Prop
  vocationTestedAndDiscerned : Prop
  virtuesAndPrayerFormation : Prop
  noviceActivelyCollaborates : Prop
  novitiateUsedSolelyForFormation : Prop
  noviceFreelyLeaves : Prop
  competentAuthorityMayDismiss : Prop
  suitableAtEnd : Prop
  temporaryProfessionGranted : Prop
  novicesFormedUnderDirector : Prop
  formationMethodSetByProperLaw : Prop
  cooperatorAssistsDirector : Prop
  cooperatorSubordinateToDirector : Prop
  formationPersonnelPrepared : Prop
  formationPersonnelUnimpededByOtherDuties : Prop
  formationPersonnelStable : Prop
  noviceVirtueAndSalvationMysteryFormation : Prop
  noviceActivelyCooperatesWithDirector : Prop
  instituteMembersSupportFormationByExampleAndPrayer : Prop
  formationPeriodUsedForFormation : Prop
  distractingStudiesOrDutiesExcluded : Prop

def NoviceGovernanceByCanon650p2 (n : NoviceFormation) : Prop :=
  n.governanceReservedToOneDirector

def NoviceDirectorQualificationByCanon651p1 (n : NoviceFormation) : Prop :=
  n.directorPerpetualVows ∧ n.directorTenureAndAppointmentApproved

def NoviceFormationByCanon652p1 (n : NoviceFormation) : Prop :=
  n.vocationTestedAndDiscerned ∧ n.virtuesAndPrayerFormation

def NoviceFormationPurposeByCanon646 (n : NoviceFormation) : Prop :=
  n.vocationTestedAndDiscerned ∧ n.formationAccordingToConstitutions

def NoviceDirectionByCanon650p1 (n : NoviceFormation) : Prop :=
  n.novicesFormedUnderDirector ∧ n.formationMethodSetByProperLaw

def NoviceCooperatorsByCanon651p2 (n : NoviceFormation) : Prop :=
  n.cooperatorAssistsDirector ∧ n.cooperatorSubordinateToDirector

def NoviceFormationStaffByCanon651p3 (n : NoviceFormation) : Prop :=
  n.formationPersonnelPrepared ∧ n.formationPersonnelUnimpededByOtherDuties ∧ n.formationPersonnelStable

def NoviceVirtueFormationByCanon652p2 (n : NoviceFormation) : Prop := n.noviceVirtueAndSalvationMysteryFormation

def NoviceCollaborationByCanon652p3 (n : NoviceFormation) : Prop := n.noviceActivelyCooperatesWithDirector

def CommunityFormationSupportByCanon652p4 (n : NoviceFormation) : Prop :=
  n.instituteMembersSupportFormationByExampleAndPrayer

def FormationFocusByCanon652p5 (n : NoviceFormation) : Prop :=
  n.formationPeriodUsedForFormation ∧ n.distractingStudiesOrDutiesExcluded

def NoviceDispositionByCanon653p2 (n : NoviceFormation) : Prop :=
  n.suitableAtEnd → n.temporaryProfessionGranted

def NoviceDepartureByCanon653p1 (n : NoviceFormation) : Prop :=
  n.noviceFreelyLeaves ∧ n.competentAuthorityMayDismiss

theorem novice_governance_is_reserved_to_one_director
    (n : NoviceFormation) (h : NoviceGovernanceByCanon650p2 n) :
    n.governanceReservedToOneDirector := h

theorem canon646_novitiate_discerns_vocation_and_institute_life
    (n : NoviceFormation) (h : NoviceFormationPurposeByCanon646 n) :
    n.vocationTestedAndDiscerned ∧ n.formationAccordingToConstitutions := h

theorem canon650p1_novices_are_formed_under_director_by_proper_law
    (n : NoviceFormation) (h : NoviceDirectionByCanon650p1 n) :
    n.novicesFormedUnderDirector ∧ n.formationMethodSetByProperLaw := h

theorem canon651p2_formation_cooperator_is_subordinate_to_director
    (n : NoviceFormation) (h : NoviceCooperatorsByCanon651p2 n) :
    n.cooperatorAssistsDirector ∧ n.cooperatorSubordinateToDirector := h

theorem canon651p3_formation_staff_are_prepared_stable_and_unimpeded
    (n : NoviceFormation) (h : NoviceFormationStaffByCanon651p3 n) :
    n.formationPersonnelPrepared ∧ n.formationPersonnelUnimpededByOtherDuties ∧ n.formationPersonnelStable := h

theorem novice_director_is_perpetually_professed_and_approved
    (n : NoviceFormation) (h : NoviceDirectorQualificationByCanon651p1 n) :
    n.directorPerpetualVows ∧ n.directorTenureAndAppointmentApproved := h

theorem canon652p1_vocation_discernment_and_formation_are_directors_duty
    (n : NoviceFormation) (h : NoviceFormationByCanon652p1 n) :
    n.vocationTestedAndDiscerned ∧ n.virtuesAndPrayerFormation := h

theorem canon652p2_novice_formation_develops_virtues_and_contemplation
    (n : NoviceFormation) (h : NoviceVirtueFormationByCanon652p2 n) :
    n.noviceVirtueAndSalvationMysteryFormation := h

theorem canon652p3_novice_actively_cooperates_with_director
    (n : NoviceFormation) (h : NoviceCollaborationByCanon652p3 n) :
    n.noviceActivelyCooperatesWithDirector := h

theorem canon652p4_institute_members_support_formation_by_example_and_prayer
    (n : NoviceFormation) (h : CommunityFormationSupportByCanon652p4 n) :
    n.instituteMembersSupportFormationByExampleAndPrayer := h

theorem canon652p5_novitiate_time_is_reserved_for_formation
    (n : NoviceFormation) (h : FormationFocusByCanon652p5 n) :
    n.formationPeriodUsedForFormation ∧ n.distractingStudiesOrDutiesExcluded := h

theorem suitable_novice_is_admitted_to_temporary_profession
    (n : NoviceFormation) (h : NoviceDispositionByCanon653p2 n)
    (suitable : n.suitableAtEnd) : n.temporaryProfessionGranted := h suitable

theorem canon653p1_novice_may_depart_and_competent_authority_may_dismiss
    (n : NoviceFormation) (h : NoviceDepartureByCanon653p1 n) :
    n.noviceFreelyLeaves ∧ n.competentAuthorityMayDismiss := h

structure ReligiousProfession where
  ageAtLeastEighteen : Prop
  novitiateValidlyCompleted : Prop
  freeAdmissionByCompetentSuperior : Prop
  councilVoteObserved : Prop
  professionWithoutForceFearOrMalice : Prop
  legitimateSuperiorReceivesProfession : Prop
  temporaryProfessionValid : Prop
  temporaryPeriodAtLeastThreeYears : Prop
  properLawPeriodObserved : Prop
  temporaryProfessionExpired : Prop
  freelyPetitionsRenewal : Prop
  suitableForRenewal : Prop
  perpetualProfession : Prop
  ageAtLeastTwentyOne : Prop
  previousTemporaryProfessionAtLeastThreeYears : Prop
  renewalRequestedFreely : Prop
  suitableForRenewalAfterExpiry : Prop
  renewalOrPerpetualProfessionGranted : Prop
  professionPeriodExtendedByCompetentSuperior : Prop
  totalTemporaryProfessionYearsAtMostNine : Prop
  justCauseForAnticipatingPerpetualProfession : Prop
  perpetualProfessionAnticipatedAtMostThreeMonths : Prop
  publicVowsProfessed : Prop
  consecratedThroughChurchMinistry : Prop
  incorporatedIntoInstitute : Prop
  professionRightsAndDutiesDefinedByLaw : Prop

def TemporaryProfessionValidityByCanon656 (p : ReligiousProfession) : Prop :=
  (p.ageAtLeastEighteen ∧ p.novitiateValidlyCompleted ∧ p.freeAdmissionByCompetentSuperior ∧
    p.councilVoteObserved ∧ p.professionWithoutForceFearOrMalice ∧
    p.legitimateSuperiorReceivesProfession) → p.temporaryProfessionValid

def TemporaryProfessionDurationByCanon655 (p : ReligiousProfession) : Prop :=
  p.temporaryPeriodAtLeastThreeYears ∧ p.properLawPeriodObserved

def RenewalByCanon657p1 (p : ReligiousProfession) : Prop :=
  (p.temporaryProfessionExpired ∧ p.freelyPetitionsRenewal ∧ p.suitableForRenewal) →
    p.temporaryProfessionValid

def RenewalByCanon657p1Exact (p : ReligiousProfession) : Prop :=
  (p.temporaryProfessionExpired ∧ p.renewalRequestedFreely ∧ p.suitableForRenewalAfterExpiry) →
    p.renewalOrPerpetualProfessionGranted

def ProfessionExtensionByCanon657p2 (p : ReligiousProfession) : Prop :=
  p.professionPeriodExtendedByCompetentSuperior → p.totalTemporaryProfessionYearsAtMostNine

def AnticipatedPerpetualProfessionByCanon657p3 (p : ReligiousProfession) : Prop :=
  p.justCauseForAnticipatingPerpetualProfession → p.perpetualProfessionAnticipatedAtMostThreeMonths

def PerpetualProfessionByCanon658 (p : ReligiousProfession) : Prop :=
  (p.ageAtLeastTwentyOne ∧ p.previousTemporaryProfessionAtLeastThreeYears) → p.perpetualProfession

def ConsecrationAndIncorporationByCanon654 (p : ReligiousProfession) : Prop :=
  p.publicVowsProfessed ∧ p.consecratedThroughChurchMinistry ∧ p.incorporatedIntoInstitute ∧
    p.professionRightsAndDutiesDefinedByLaw

theorem canon641_admission_to_novitiate_belongs_to_major_superior_under_proper_law
    (c : NovitiateAdmission) (h : AdmissionAuthorityByCanon641 c) :
    And c.majorSuperiorAdmits c.properLawAdmissionNormObserved := h

theorem canon642_admission_requires_health_character_and_maturity_review
    (c : NovitiateAdmission) (h : AdmissionQualityByCanon642 c) :
    And c.candidateSuitable (And c.candidateHealthAdequate
      (And c.candidateCharacterSuitable c.candidateMatureEnough)) := h

theorem temporary_profession_validity_requires_all_statutory_conditions
    (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (age : p.ageAtLeastEighteen) (novitiate : p.novitiateValidlyCompleted)
    (admission : p.freeAdmissionByCompetentSuperior) (vote : p.councilVoteObserved)
    (free : p.professionWithoutForceFearOrMalice) (received : p.legitimateSuperiorReceivesProfession) :
    p.temporaryProfessionValid := h ⟨age, novitiate, admission, vote, free, received⟩

theorem temporary_profession_observes_three_year_minimum_and_proper_law
    (p : ReligiousProfession) (h : TemporaryProfessionDurationByCanon655 p) :
    p.temporaryPeriodAtLeastThreeYears ∧ p.properLawPeriodObserved := h

theorem canon654_profession_consecrates_and_incorporates_with_legal_effects
    (p : ReligiousProfession) (h : ConsecrationAndIncorporationByCanon654 p) :
    p.publicVowsProfessed ∧ p.consecratedThroughChurchMinistry ∧ p.incorporatedIntoInstitute ∧
      p.professionRightsAndDutiesDefinedByLaw := h

theorem perpetual_profession_requires_age_and_prior_temporary_profession
    (p : ReligiousProfession) (h : PerpetualProfessionByCanon658 p)
    (age : p.ageAtLeastTwentyOne) (prior : p.previousTemporaryProfessionAtLeastThreeYears) :
    p.perpetualProfession := h ⟨age, prior⟩

theorem canon657p1_renewal_requires_free_request_and_suitability
    (p : ReligiousProfession) (h : RenewalByCanon657p1Exact p)
    (expired : p.temporaryProfessionExpired) (requested : p.renewalRequestedFreely)
    (suitable : p.suitableForRenewalAfterExpiry) : p.renewalOrPerpetualProfessionGranted :=
  h ⟨expired, requested, suitable⟩

theorem canon657p2_extension_cannot_exceed_nine_years_of_temporary_profession
    (p : ReligiousProfession) (h : ProfessionExtensionByCanon657p2 p)
    (extended : p.professionPeriodExtendedByCompetentSuperior) : p.totalTemporaryProfessionYearsAtMostNine := h extended

theorem canon657p3_anticipated_perpetual_profession_is_limited_to_three_months
    (p : ReligiousProfession) (h : AnticipatedPerpetualProfessionByCanon657p3 p)
    (cause : p.justCauseForAnticipatingPerpetualProfession) : p.perpetualProfessionAnticipatedAtMostThreeMonths := h cause

structure ContinuingFormation where
  formationContinuesAfterFirstProfession : Prop
  properLawDefinesProgramAndDuration : Prop
  formationSystematicAndAdapted : Prop
  spiritualApostolicDoctrinalHuman : Prop
  officeWouldImpedeFormation : Prop
  officeAssignedDuringFormation : Prop
  formationForSacredOrdersFollowsUniversalAndInstituteStudyPlan : Prop
  formationContinuesThroughLife : Prop
  superiorProvidesTimeAndAssistance : Prop

def ContinuingFormationByCanon659 (f : ContinuingFormation) : Prop :=
  f.formationContinuesAfterFirstProfession ∧ f.properLawDefinesProgramAndDuration

def FormationProtectionByCanon660p2 (f : ContinuingFormation) : Prop :=
  f.officeWouldImpedeFormation → ¬ f.officeAssignedDuringFormation

def OrdersFormationByCanon659p3 (f : ContinuingFormation) : Prop :=
  f.formationForSacredOrdersFollowsUniversalAndInstituteStudyPlan

def SystematicFormationByCanon660p1 (f : ContinuingFormation) : Prop :=
  f.formationSystematicAndAdapted ∧ f.spiritualApostolicDoctrinalHuman

def LifelongFormationByCanon661 (f : ContinuingFormation) : Prop :=
  f.formationContinuesThroughLife ∧ f.superiorProvidesTimeAndAssistance

theorem religious_formation_continues_under_program_defined_by_proper_law
    (f : ContinuingFormation) (h : ContinuingFormationByCanon659 f) :
    f.formationContinuesAfterFirstProfession ∧ f.properLawDefinesProgramAndDuration := h

theorem formation_impeding_office_is_excluded_during_formation
    (f : ContinuingFormation) (h : FormationProtectionByCanon660p2 f)
    (impedes : f.officeWouldImpedeFormation) : ¬ f.officeAssignedDuringFormation := h impedes

theorem canon659p3_order_candidates_follow_universal_and_institute_study_plan
    (f : ContinuingFormation) (h : OrdersFormationByCanon659p3 f) :
    f.formationForSacredOrdersFollowsUniversalAndInstituteStudyPlan := h

theorem canon660p1_formation_is_systematic_and_integral
    (f : ContinuingFormation) (h : SystematicFormationByCanon660p1 f) :
    f.formationSystematicAndAdapted ∧ f.spiritualApostolicDoctrinalHuman := h

theorem canon661_religious_continue_formation_with_superiors_assistance
    (f : ContinuingFormation) (h : LifelongFormationByCanon661 f) :
    f.formationContinuesThroughLife ∧ f.superiorProvidesTimeAndAssistance := h

end CanonLaw.Stage4.ReligiousFormationAndProfession
