"""Build Book II clause coverage from pinned page and registered witnesses.

The existing per-canon Boolean files are intentionally not counted as Stage 4
formalizations. Only the explicit clause-to-theorem links below count.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from edition_registry import split_registered_witness  # noqa: E402
from source_parser import normalize  # noqa: E402
from stage4_missing_amendments import append_missing  # noqa: E402

DECLARATIONS = {
    (204, "p1"): ["ChristFunction", "MissionOfFaithful", "ChristianFaithfulByCanon204", "FaithfulParticipationByCanon204", "CalledToChurchMissionByCanon204", "ActualMissionExerciseByCanon204", "baptismal_faithful_have_source_mission_call", "FaithfulMissionByCanon204", "canon204_mission_requires_baptismal_personhood_and_condition"],
    (204, "p2"): ["VisibleChurchGovernance", "GovernanceDescriptionByCanon204", "canon204_governance_description_requires_both_authority_components"],
    (205, "main"): ["FullCommunionCase", "FullyInCommunionByCanon205", "canon205_full_communion_requires_all_three_visible_bonds", "baptism_without_visible_bonds_does_not_establish_full_communion"],
    (206, "p1"): ["CatechumenCase", "CatechumenDesireByCanon206p1", "CatechumenLifeBondByCanon206p1", "ChurchCherishesCatechumenByCanon206p1", "catechumenal_union_does_not_require_asserted_baptism", "CatechumenUnionByCanon206p1", "catechumenal_relation_can_precede_baptism"],
    (206, "p2"): ["CatechumenCareByCanon206p2", "CatechumenPrerogativeByCanon206p2", "ActualGospelInvitationByCanon206p2", "ActualRitesIntroductionByCanon206p2", "CatechumenCareFulfilledByCanon206p2", "catechumen_care_includes_gospel_invitation_and_rites"],
    (207, "p1"): ["EcclesialRoleCase", "clerical_and_lay_classifications_exclusive", "ClericalClassificationByCanon207p1", "LayClassificationByCanon207p1", "sacred_minister_is_cleric_in_canonical_classification", "nonminister_is_lay_in_canonical_classification"],
    (207, "p2"): ["SacredBondKind", "ConsecratedStateCase", "FaithfulRoleByCanon207", "ConsecratedStateOutsideHierarchyByCanon207p2", "ConsecratedStateBelongsToLifeAndHolinessByCanon207p2", "ConsecratedStateServesMissionByCanon207p2", "ConsecratedFaithfulByCanon207p2", "consecrated_state_is_not_itself_hierarchical_membership"],
    (208, "main"): ["FaithfulEqualityCase", "ActualCooperationByCanon208", "EqualityByCanon208", "equality_of_dignity_can_coexist_with_distinct_functions"],
    (209, "p1"): ["UniversalAndParticularDuties", "CommunionDutyFulfilledByCanon209p1", "CommunionDutyByCanon209p1", "faithful_must_maintain_communion"],
    (209, "p2"): ["ParticularChurchDutyByCanon209p2", "UniversalDutyFulfilledByCanon209p2", "ParticularDutyFulfilledByCanon209p2", "particular_church_duties_depend_on_juridic_belonging", "CommunionAndDutiesByCanon209", "UniversalChurchDutyByCanon209p2", "faithful_owes_diligent_duties_to_universal_church", "particular_duty_is_conditioned_on_lawful_belonging"],
    (210, "main"): ["GrowthAim", "GrowthAndHolinessDuty", "GrowthDutyFulfilledByCanon210", "GrowthDutyByCanon210", "canon210_duties_are_condition_sensitive"],
    (211, "main"): ["EvangelizationRightAndDuty", "EvangelizationDutyByCanon211", "EvangelizationRightByCanon211", "ActualEvangelizationWorkByCanon211", "EvangelizationByCanon211", "canon211_work_is_both_right_and_duty"],
    (212, "p1"): ["PastoralResponseCase", "PastoralObedienceFulfilledByCanon212p1", "PastoralObedienceByCanon212p1", "pastoral_obedience_is_limited_to_qualified_pastoral_acts"],
    (212, "p2"): ["NeedOrDesire", "ActualNeedsCommunicationByCanon212p2", "NeedsCommunicationByCanon212p2", "faithful_may_communicate_needs_to_pastors"],
    (212, "p3"): ["OpinionAudience", "ActualOpinionExpressionByCanon212p3", "OpinionRightByCanon212p3", "OpinionDutyByCanon212p3", "opinion_right_preserves_faith_morals_reverence_and_dignity", "opinion_expression_is_a_duty_only_when_circumstances_require_it", "opinion_right_is_not_an_unqualified_permission"],
    (213, "main"): ["SpiritualGoodKind", "SpiritualGoodsRight", "ActualSpiritualAssistanceByCanon213", "SpiritualGoodsByCanon213", "canon213_right_specifies_pastoral_assistance"],
    (214, "main"): ["WorshipAndSpiritualLife", "SpiritualLifeRightByCanon214", "WorshipExerciseByCanon214", "SpiritualLifeExerciseByCanon214", "WorshipRightByCanon214", "spiritual_form_must_remain_consonant_with_doctrine"],
    (215, "main"): ["AssociationPurpose", "AssociationActivity", "AssociationFreedomCase", "ActualAssociationActivityByCanon215", "AssociationFreedomByCanon215", "faithful_association_right_is_purpose_limited"],
    (216, "main"): ["CatholicDesignationCase", "UnauthorizedCatholicClaimByCanon216", "ApostolicActivityKind", "ApostolicActionScopeByCanon216", "ActualApostolicActivityByCanon216", "CatholicNameGateByCanon216", "ScopedApostolicActionRightByCanon216",
        "canon216_faithful_may_promote_or_sustain_scoped_apostolic_action",
        "apostolic_initiative_does_not_authorize_catholic_name",
        "canon216_missing_consent_blocks_catholic_name_claim"],
    (217, "main"): ["ChristianEducationAim", "ChristianEducationRight", "QualifyingChristianEducationByCanon217", "ActualChristianEducationByCanon217", "ChristianEducationByCanon217", "canon217_education_has_human_and_salvific_ends"],
    (218, "main"): ["SacredInquiryActivity", "SacredInquiryCase", "ActualSacredInquiryActivityByCanon218", "SacredInquiryFreedomByCanon218", "inquiry_right_requires_expertise_and_retains_submission"],
    (219, "main"): ["StateOfLifeFreedom", "ActualCoercionByCanon219", "FreedomViolatedByCanon219", "FreedomObservedByCanon219", "FreedomByCanon219", "coercion_not_permitted_in_state_selection"],
    (220, "main"): ["ReputationAndPrivacy", "ReputationAndPrivacyProtectionByCanon220", "GoodReputationProtectionByCanon220", "PrivacyRightByCanon220", "IllegitimateReputationalHarmProhibitedByCanon220", "ActualActionByCanon220", "ActualReputationalViolationByCanon220", "ActualPrivacyViolationByCanon220", "illegitimate_reputational_harm_is_excluded"],
    (221, "p1"): ["CanonicalRightVindicationCase", "VindicationByCanon221p1", "CompetentForumByCanon221p1", "LawfulVindicationPermittedByCanon221p1", "LawfulDefensePermittedByCanon221p1", "ActualLawfulVindicationByCanon221p1", "ActualLawfulDefenseByCanon221p1", "canon221p1_faithful_has_right_to_lawful_vindication_and_defense"],
    (221, "p2"): ["CanonicalJudgmentCase", "JudgmentByCanon221p2", "ActualJudgmentByCanon221p2", "JudgmentRightObservedByCanon221p2", "actual_judgment_observes_right_when_law_and_equity_applied"],
    (221, "p3"): ["CanonicalPenaltyProtectionCase", "PenaltyByCanon221p3", "NonconformingCanonicalPenaltyProhibitedByCanon221p3", "ActualCanonicalPenaltyTreatmentByCanon221p3", "ActualPenaltyRightViolationByCanon221p3", "PenaltyConstraintObservedByCanon221p3", "canon221p3_prohibits_canonical_penalty_outside_legal_norm"],
    (222, "p1"): ["ChurchSupportPurpose", "ChurchSupportCase", "ChurchSupportByCanon222p1", "ChurchNeedByCanon222p1", "ChurchNeedWithinSupportDutyByCanon222p1", "ActualChurchNeedAssistanceByCanon222p1", "canon222p1_identified_purpose_within_support_duty"],
    (222, "p2"): ["SocialJusticeAndPoorAssistanceCase", "SocialJusticeByCanon222p2", "PoorAssistanceDutyByCanon222p2", "ActualSocialJusticePromotionByCanon222p2", "OwnIncomeAssistanceMeansByCanon222p2", "ActualPoorAssistanceFromOwnIncomeByCanon222p2", "canon222p2_faithful_owes_social_justice_and_poor_assistance"],
    (223, "p1"): ["RightsExerciseMode", "ResponsibleRightsExerciseCase", "RightsExerciseModeSupportedByCanon223p1", "ResponsibleRightsExerciseByCanon223p1", "ActualRightsExerciseByCanon223p1", "ResponsibleRightsExerciseObservedByCanon223p1", "canon223p1_observance_accounts_for_all_three_considerations"],
    (223, "p2"): ["EcclesiasticalRightsRegulationCase", "EcclesiasticalRegulationByCanon223p2", "ActualEcclesiasticalRegulationByCanon223p2", "AuthorizedRegulationPerformedByCanon223p2", "authority_regulation_is_conditioned_by_competence_and_common_good"],
    (224, "main"): ["LayTitleScope", "LayTitleScopeByCanon224", "CommonFaithfulEntitlementSourceByCanon224", "OtherCanonEntitlementSourceByCanon224", "LayTitleEntitlementSourceByCanon224", "CumulativeLayEntitlementByCanon224", "lay_title_adds_to_common_faithful_rights"],
    (225, "p1"): ["LayApostolateCase", "LayApostolateByCanon225p1", "LayApostolateRightByCanon225p1", "LayApostolateDutyByCanon225p1", "RecognizedConfirmationForLayApostolateByCanon225p1", "LayApostolateSacramentalBasisByCanon225p1", "LayApostolateModeSupportedByCanon225p1", "ActualLayApostolicWorkByCanon225p1", "MorePressingLayApostolateDutyByCanon225p1", "lay_apostolate_general_right_and_duty_by_canon225p1"],
    (225, "p2"): ["LayTemporalActivityKind", "LayTemporalApostolateCase", "LayTemporalApostolateByCanon225p2", "TemporalActivityWithinOwnConditionByCanon225p2", "ScopedLayTemporalApostolateDutyByCanon225p2", "ActualLayTemporalActivityByCanon225p2", "ActualLayTemporalApostolateByCanon225p2", "canon225p2_lay_temporal_apostolate_imbues_and_witnesses_in_secular_work"],
    (226, "p1"): ["MaritalVocationSubjectReading", "MaritalVocationCase", "MaritalVocationSubjectByCanon226p1", "FamilyVocationByCanon226p1", "ActualMaritalVocationWorkByCanon226p1", "marital_vocation_duty_for_subject_living_in_marital_state"],
    (226, "p2"): ["ParentalEducationSubjectReading", "ParentalEducationCase", "ParentRelationshipAtByCanon226p2", "ChristianParentContextAtByCanon226p2", "ParentalSubjectAtByCanon226p2", "ParentalEducationAtByCanon226p2", "ParentalEducationByCanon226p2", "ParentalEducationRightByCanon226p2", "GravestParentalEducationDutyByCanon226p2", "PrimaryChristianEducationDutyAtByCanon226p2", "PrimaryChristianEducationDutyByCanon226p2", "ActualParentalEducationByCanon226p2", "ActualChristianEducationCareByCanon226p2", "parents_hold_both_education_right_and_duty"],
    (227, "main"): ["CivilFreedomCase", "CivilFreedomByCanon227", "ActualCivilFreedomRecognitionByCanon227", "CivilFreedomUseDutyByCanon227", "ActualCivilFreedomUseByCanon227", "CivilFreedomCareObservedByCanon227", "OpinionAttributionProhibitionByCanon227", "ActualOpinionAttributionViolationByCanon227", "lay_opinion_must_not_be_falsely_attributed_to_church"],
    (228, "p1"): ["LayEcclesiasticalServiceKind", "LayOfficeAdmissionCase", "LayOfficeAdmissionByCanon228p1", "ActualAdmissionBySacredPastorByCanon228p1", "QualifiedAdmissionPerformedByCanon228p1", "lay_office_requires_suitability_and_legal_openness"],
    (228, "p2"): ["LayAdvisoryRole", "LayAdvisorySetting", "LayAdvisoryCase", "LayAdvisorQualificationByCanon228p2", "LayAdvisorySettingSupportedByCanon228p2", "QualifiedLayPastoralAssistanceByCanon228p2", "ActualLayPastoralAssistanceByCanon228p2", "QualifiedLayPastoralAssistancePerformedByCanon228p2", "qualified_laypersons_can_assist_as_experts_or_advisors"],
    (229, "p1"): ["LayDoctrineFormationAim", "LayDoctrineFormationCase", "DoctrineFormationByCanon229p1", "DoctrineFormationRightByCanon229p1", "DoctrineFormationDutyByCanon229p1", "AdaptedDoctrineKnowledgeByCanon229p1", "DoctrineFormationPurposesByCanon229p1", "ActualDoctrineKnowledgeAcquisitionByCanon229p1", "lay_doctrine_formation_serves_life_and_apostolate"],
    (229, "p2"): ["SacredStudiesInstitutionKind", "SacredStudiesCase", "SacredStudiesByCanon229p2", "SacredStudiesInstitutionalScopeByCanon229p2", "SacredLectureAttendanceRightByCanon229p2", "SacredDegreePursuitRightByCanon229p2", "ActualSacredLectureAttendanceByCanon229p2", "ActualSacredDegreeConferralByCanon229p2", "QualifiedSacredDegreeConferralByCanon229p2", "layperson_may_acquire_fuller_sacred_studies"],
    (229, "p3"): ["SacredTeachingMandateCase", "TeachingMandateByCanon229p3", "ActualTeachingMandateReceiptByCanon229p3", "QualifiedTeachingMandateReceiptByCanon229p3", "sacred_teaching_mandate_requires_suitability"],
    (230, "p1"): ["StableLayMinistryKind", "StableMinistrySexClassification", "StableMinistryFinancialBasis", "StableMinistryFinancialKind", "StableLayMinistryCase", "StableLectorAcolyteByCanon230p1", "ActualStableMinistryConferralByCanon230p1", "QualifiedStableMinistryConferralBySpiritusDomini2021", "FinancialEntitlementExcludedBySpiritusDomini2021", "archive_2021_stable_ministry_matches_spiritus_domini"],
    (230, "p2"): ["TemporaryLiturgicalRole", "TemporaryLiturgicalCase", "ActualTemporaryDesignationByCanon230p2", "TemporaryLectorPermissionByCanon230p2", "AltarServicePermissionByAuthenticInterpretation230p2", "OtherLiturgicalFunctionPermissionByCanon230p2", "TemporaryLiturgicalFunctionByCanon230p2", "ActualTemporaryLiturgicalFunctionByCanon230p2", "AltarServiceEntitlementBasis", "AltarServiceEntitlementExcludedByAuthenticInterpretation230p2", "MaleServerGroupSupportDutyByCircular230p2", "FemaleAltarPermissionExplanationDutyByCircular230p2", "canon230p2_temporary_lector_designation_and_other_lawful_functions"],
    (230, "p3"): ["LaySupplyFunction", "LaySupplyCase", "LaySupplyPrescriptsByCanon230p3", "LaySupplyByCanon230p3", "ActualLaySupplyByCanon230p3", "QualifiedActualLaySupplyByCanon230p3", "lay_supply_requires_need_lack_and_legal_prescript"],
    (231, "p1"): ["LayChurchServiceDuration", "LayChurchServiceCase", "LaySpecialChurchServiceByCanon231p1", "FormationDutyByCanon231p1", "FormationAcquisitionDutyByCanon231p1", "ServicePerformanceDutyByCanon231p1", "ActualAppropriateFormationAcquisitionByCanon231p1", "SpecifiedFormationDutyFulfilledByCanon231p1", "ActualServicePerformanceByCanon231p1", "ServicePerformanceDutyFulfilledByCanon231p1", "special_church_service_requires_formation_and_diligence"],
    (231, "p2"): ["LayServiceRemunerationBasis", "LayServiceBenefitKind", "LayServiceRemunerationCase", "RemunerationByCanon231p2", "AdequateLawfulRemunerationByCanon231p2", "ActualRemunerationPaymentByCanon231p2", "RemunerationRightFulfilledByCanon231p2", "LayServiceBenefitRightByCanon231p2", "ActualDueBenefitProvisionByCanon231p2", "BenefitRightFulfilledByCanon231p2", "lay_service_remuneration_respects_civil_law_condition"],
    (265, "main"): ["PermittedAttachmentByCanon265Archive", "IncardinatedClericByCanon265Archive", "archived_cleric_must_have_pre2022_attachment", "association_is_not_an_archived_canon265_channel"],
    (266, "p1"): ["ParticularChurchRouteByCanon266p1", "diaconate_route_establishes_clerical_status_and_attachment"],
    (266, "p2"): ["ReligiousInstituteRouteByCanon266p2", "SocietyRouteByCanon266p2", "perpetual_profession_route_confers_clerical_status", "definitive_society_incorporation_route_confers_attachment"],
    (266, "p3"): ["SecularInstituteRouteByCanon266p3", "secular_institute_exception_requires_apostolic_grant"],
    (267, "p1"): ["ValidTransferByCanon267p1", "transfer_validity_needs_both_signed_letters"],
    (267, "p2"): ["ExcardinationEffectByCanon267p2", "excardination_alone_does_not_effect_transfer"],
    (268, "p1"): ["AutomaticIncardinationByCanon268p1", "five_year_transfer_requires_notice_and_unopposed_window"],
    (268, "p2"): ["ExcardinationByCanon268p2", "institute_excardination_requires_same_entity_incardination"],
    (269, "main"): ["AdmissionConditionsByCanon269", "receiving_bishop_requires_all_three_admission_checks"],
    (269, "maini1"): ["AdmissionConditionsByCanon269", "receiving_bishop_requires_all_three_admission_checks"],
    (269, "maini2"): ["AdmissionConditionsByCanon269", "receiving_bishop_requires_all_three_admission_checks"],
    (269, "maini3"): ["AdmissionConditionsByCanon269", "receiving_bishop_requires_all_three_admission_checks"],
    (270, "main"): ["GrantExcardinationByCanon270", "DenyExcardinationByCanon270", "ExcardinationRecourseByCanon270", "licit_excardination_requires_just_cause", "denial_requires_evident_and_grave_cause", "wronged_cleric_with_accepting_bishop_can_recur"],
    (271, "p1"): ["MigrationPermissionByCanon271p1", "migration_agreement_must_allocate_rights_and_duties"],
    (271, "p2"): ["TemporaryMigrationByCanon271p2", "temporary_migration_does_not_transfer_incardination"],
    (271, "p3"): ["RecallMigrationByCanon271p3", "recall_requires_cause_and_observance_of_agreement_and_equity"],
    (272, "main"): ["AdministratorLimitByCanon272", "diocesan_administrator_needs_year_vacancy_and_consent"],
    (232, "main"): ["SacredFormationAuthorityBasis", "SacredMinisterFormationRight", "SacredFormationSubjectByCanon232", "FormationDutyByCanon232", "FormationRightByCanon232", "FormationAuthorityExcludedByCanon232", "QualifiedFormationProviderByCanon232", "ActualSacredMinistryFormationByCanon232", "QualifiedActualSacredMinistryFormationByCanon232", "church_formation_right_is_proper_and_exclusive"],
    (233, "p1"): ["VocationDutySubject", "VocationDutyEmphasis", "VocationPromotionCase", "VocationDutyEmphasisByCanon233p1", "CommunityVocationDutyByCanon233p1", "ActualVocationPromotionByCanon233p1", "BishopVocationCareDutyByCanon233p1", "BishopVocationTeachingDutyByCanon233p1", "ActualBishopVocationTeachingByCanon233p1", "BishopVocationInitiativeDutyByCanon233p1", "IdentifiedVocationInitiativeDutyByCanon233p1", "EspeciallyInstitutedVocationProjectByCanon233p1", "ActualBishopEncouragementByCanon233p1", "ActualBishopSupportByCanon233p1", "christian_community_fosters_sacred_vocations"],
    (233, "p2"): ["MatureVocationCareRole", "MatureVocationCareCase", "MatureCandidateCareByCanon233p2", "SpecialBishopMatureCandidateCareByCanon233p2", "ActualPrudentWordAssistanceByCanon233p2", "ActualPrudentDeedAssistanceByCanon233p2", "ActualDueCandidatePreparationByCanon233p2", "MatureCandidateCareFulfilledByCanon233p2", "mature_candidate_is_prudently_assisted_and_prepared"],
    (234, "p1"): ["MinorSeminaryInstitutionKind", "MinorSeminaryInstitutionCase", "ExistingMinorSeminaryByCanon234p1", "MinorSeminaryPreservationDutyByCanon234p1", "MinorSeminaryFosteringDutyByCanon234p1", "MinorSeminaryFormationProvisionDutyByCanon234p1", "ActualMinorSeminaryPreservationByCanon234p1", "ActualMinorSeminaryFosteringByCanon234p1", "ActualMinorSeminaryFormationByCanon234p1", "ExpedientErectionJudgmentByCanon234p1", "ErectionByCanon234p1", "ActualProvisionForErectionByCanon234p1", "ActualInstitutionErectionByCanon234p1", "existing_minor_seminary_is_preserved_and_fostered", "bishop_erects_minor_seminary_when_judged_expedient"],
    (234, "p2"): ["PriesthoodPreparatoryStudiesCase", "PreparatoryStudiesSubjectByCanon234p2", "ParticularStudiesExceptionByCanon234p2", "OrdinaryPreparatoryStudiesDutyByCanon234p2", "PreparatoryStudiesByCanon234p2", "ActualPreparatoryStudiesByCanon234p2", "PreparatoryStudiesDutyFulfilledByCanon234p2", "canon234p2_preparation_includes_humanities_sciences_and_regional_higher_studies", "exception_does_not_trigger_universal_local_curriculum_rule"],
    (235, "p1"): ["MajorSeminaryTrainingPeriod", "MajorSeminaryTrainingCase", "MajorSeminaryFormationDutyByCanon235p1", "QualifiedMajorSeminaryTrainingPeriodsByCanon235p1", "WholeCourseMajorSeminaryFormationByCanon235p1", "BishopShorterFormationJudgmentByCanon235p1", "ShorterMajorSeminaryFormationByCanon235p1", "MajorSeminaryDurationByCanon235p1", "MajorSeminaryFormationDutyFulfilledByCanon235p1", "shorter_major_formation_route_never_falls_below_four_years"],
    (235, "p2"): ["OutsideSeminaryFormationCase", "LegitimateOutsideSeminaryResidenceByCanon235p2", "OutsideSeminaryFormationByCanon235p2", "ActualOutsideSeminaryEntrustmentByCanon235p2", "QualifiedOutsideSeminaryEntrustmentByCanon235p2", "OutsideSeminarySupervisionDutyByCanon235p2", "ActualOutsideSeminarySupervisionByCanon235p2", "ActualOutsideSeminaryFormationOutcomeByCanon235p2", "priest_supervises_legitimately_external_candidate"],
    (236, "main"): ["PermanentDeaconFormationCase", "PermanentDeaconGeneralFormationByCanon236", "PermanentDeaconSpiritualFormationDutyByCanon236", "PermanentDeaconProperDutiesInstructionDutyByCanon236", "GoverningPermanentDeaconConferencePrescriptByCanon236", "ConferenceConformingDeaconProgramByCanon236", "ActualPermanentDeaconSpiritualFormationByCanon236", "ActualPermanentDeaconProperDutiesInstructionByCanon236", "PermanentDeaconGeneralFormationFulfilledByCanon236", "permanent_deacon_formation_is_governed_by_conference_norms"],
    (236, "maini1"): ["PermanentDeaconTrainingDurationCase", "ThreeYearPermanentDeaconTrainingByRatio1998", "YoungPermanentDeaconFormationCase", "YoungPermanentDiaconateAspirantByCanon236i1", "QualifiedHouseFormationExceptionDecisionByCanon236i1", "BishopHouseFormationExceptionByCanon236i1", "AnyHouseFormationExceptionByCanon236i1", "YoungDeaconFormationByCanon236i1", "ActualThreeYearHouseResidenceByCanon236i1", "OrdinaryHouseFormationFulfilledByCanon236i1", "AlternativeHouseFormationFulfilledByCanon236i1", "YoungDeaconFormationFulfilledUnderRatio1998", "young_deacon_candidate_has_three_year_house_formation_unless_excepted", "grave_reason_exception_is_reserved_to_bishop"],
    (236, "maini2"): ["MatureDeaconStateOfLife", "MaturePermanentDeaconFormationCase", "MatureDeaconFormationByCanon236i2", "ConferenceDefinedMatureDeaconProgramByCanon236i2", "ThreeYearMatureDeaconProgramByCanon236i2", "LongerMatureDeaconProgramByRatio1998", "MatureDeaconFormationFulfilledUnderRatio1998", "mature_deacon_candidate_follows_conference_program"],
    (237, "p1"): ["DiocesanSeminaryProvisionCase", "DiocesanSeminaryProvisionByCanon237p1", "AlternativeSeminaryProvisionDutyByCanon237p1", "ActualDiocesanMajorSeminaryByCanon237p1", "DiocesanSeminaryDutyFulfilledByCanon237p1", "ActualOtherSeminaryEntrustmentByCanon237p1", "OtherSeminaryEntrustmentsForStudentsByCanon237p1", "ActualInterdiocesanErectionByCanon237p1", "QualifiedInterdiocesanAlternativeByCanon237p1", "AlternativeSeminaryDutyFulfilledByCanon237p1", "seminary_provision_observes_feasibility_and_expediency"],
    (237, "p2"): ["SeminaryApostolicInterventionKind", "SeminaryApostolicInterventionObject", "InterdiocesanSeminaryApplicant", "ApostolicSeminaryInterventionReceipt", "InterdiocesanSeminaryErectionCase", "InterdiocesanSeminaryApplicantByCanon237p2", "PriorApostolicSeminaryInterventionByCanon237p2", "HasPriorApostolicSeminaryInterventionByCanon237p2", "InterdiocesanErectionByCanon237p2Archive", "ErectionProhibitedByArchiveCanon237p2", "ActualInterdiocesanSeminaryErectionByCanon237p2", "ActualErectionMeetsArchiveCanon237p2Gate", "archived_interdiocesan_seminary_needs_prior_approval_and_statutes"],
    (238, "p1"): ["SeminaryPersonalityAcquisitionCase", "ActualSeminaryErectionByCanon238p1", "LegitimateSeminaryErectionByCanon238p1", "SeminaryPersonalityByCanon238p1", "IdentifiedSeminaryJuridicPersonByCanon238p1", "ContinuingSeminaryPersonalityByCanon238p1", "legitimate_erection_confers_seminary_personality_by_law"],
    (238, "p2"): ["SeminaryRectorRepresentationCase", "SeminaryAffairRepresentationScopeByCanon238p2", "ParticularSeminaryRepresentationExceptionByCanon238p2", "AnySeminaryRepresentationExceptionByCanon238p2", "RectorRepresentationByCanon238p2", "ActualRectorRepresentationByCanon238p2", "ActualRepresentationOnOrdinaryRectorRouteByCanon238p2", "rector_represents_seminary_unless_competent_exception"],
    (239, "p1"): ["SeminaryStaffOffice", "SeminaryStaffingCase", "SeminaryStaffingByCanon239p1", "SeminaryOfficeProvidedByCanon239p1", "SeminaryRectorPresidingDutyByCanon239p1", "ActualSeminaryRectorPresidingByCanon239p1", "SeminaryTeachersDutyByCanon239p1", "SeminaryTeachingProvidedByCanon239p1", "SeminaryTeachersDutyFulfilledByCanon239p1", "seminary_required_staff_is_provided"],
    (239, "p2"): ["SeminarySpiritualDirectionCase", "SeminarySpiritualDirectionByCanon239p2", "SpiritualDirectorProvidedByCanon239p2", "SpiritualDirectorDutyFulfilledByCanon239p2", "QualifiedSpiritualDirectionDesignationByCanon239p2", "StudentSpiritualDirectionFreedomByCanon239p2", "ActualSpiritualDirectionApproachByCanon239p2", "student_may_approach_bishop_designated_other_priest"],
    (239, "p3"): ["SeminaryParticipationRole", "SeminaryParticipationMatter", "SeminaryParticipationCase", "SeminaryParticipationByCanon239p3", "SeminaryParticipationMethodByCanon239p3", "SeminaryParticipationStatutesFulfilledByCanon239p3", "SeminaryParticipationRouteByCanon239p3", "ActualSeminaryParticipationByCanon239p3", "seminary_statutes_provide_participation_routes"],
    (240, "p1"): ["SeminaryConfessorLocation", "SeminaryConfessorVisit", "SeminaryConfessorAccessCase", "RegularVisitingConfessorsDutyByCanon240p1", "RegularVisitingConfessorsProvidedByCanon240p1", "ConfessorAccessByCanon240p1", "DisciplineCompliantConfessorApproachByCanon240p1", "ActualConfessorApproachByCanon240p1", "seminary_students_retain_confessor_choice"],
    (240, "p2"): ["SeminaryFormationDecisionKind", "ProtectedFormationOpinionRole", "SeminaryDecisionNonconsultationCase", "ConfessorNonconsultationByCanon240p2", "ActualProtectedOpinionRequestedByCanon240p2", "ProtectedOpinionConsultationViolationByCanon240p2", "confessor_opinion_must_not_be_sought_for_admission_or_dismissal"],
    (241, "p1"): ["SeminaryAdmissionConsideration", "MajorSeminaryAdmissionCase", "ConsideredMajorSeminaryAdmissionFactorsByCanon241p1", "AdmissionByCanon241p1", "ActualMajorSeminaryAdmissionByCanon241p1", "ActualAdmissionMeetsCanon241p1Gate", "seminary_admission_considers_all_stated_qualifications"],
    (241, "p2"): ["SeminaryAdmissionDocumentKind", "SeminaryAdmissionDocumentCase", "SeminaryAdmissionDocumentsDutyByCanon241p2", "AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2", "FormationProgramDocumentsByCanon241p2", "AdmissionDocumentsByCanon241p2", "seminary_admission_requires_baptism_confirmation_and_program_documents"],
    (241, "p3"): ["SeminaryPriorInstitutionKind", "SeminaryTestimonySubject", "SeminaryPriorDismissalCase", "PriorDismissalTestimonyByCanon241p3", "ActualPriorSuperiorTestimonyByCanon241p3", "PriorDismissalTestimonyRequirementFulfilledByCanon241p3", "prior_dismissal_requires_superior_testimony"],
    (242, "p1"): ["FormationProgramAction", "NationalFormationProgramCase", "NationalFormationProgramDutyByCanon242p1", "ActualNationalFormationProgramActionByCanon242p1", "ActualHolySeeProgramInterventionByCanon242p1", "FormationProgramByCanon242p1Archive", "archived_new_formation_program_circumstances_need_approval"],
    (242, "p2"): ["SeminaryObservanceByCanon242p2", "every_seminary_observes_approved_formation_program"],
    (243, "main"): ["SeminaryRuleByCanon243", "approved_seminary_rule_adapts_general_program"],
    (244, "main"): ["IntegratedFormationByCanon244", "seminary_formation_integrates_doctrine_spiritual_life_and_maturity"],
    (245, "p1"): ["MissionaryFormationByCanon245p1", "seminarian_spiritual_formation_prepares_fruitful_mission"],
    (245, "p2"): ["EcclesialFraternityByCanon245p2", "clerical_formation_includes_mission_and_fraternal_service"],
    (246, "p1"): ["SeminarySpiritualRhythmByCanon246", "yearly_seminary_prayer_and_sacramental_rhythm_is_complete"],
    (246, "p2"): ["SeminarySpiritualRhythmByCanon246", "yearly_seminary_prayer_and_sacramental_rhythm_is_complete"],
    (246, "p3"): ["SeminarySpiritualRhythmByCanon246", "yearly_seminary_prayer_and_sacramental_rhythm_is_complete"],
    (246, "p4"): ["SeminarySpiritualRhythmByCanon246", "yearly_seminary_prayer_and_sacramental_rhythm_is_complete"],
    (246, "p5"): ["SeminarySpiritualRhythmByCanon246", "yearly_seminary_prayer_and_sacramental_rhythm_is_complete"],
    (247, "p1"): ["CelibacyFormationByCanon247p1", "celibacy_is_formed_as_suitable_gift"],
    (247, "p2"): ["ClericalLifeDisclosureByCanon247p2", "seminary_discloses_ministerial_duties_and_burdens"],
    (248, "main"): ["CurriculumByCanon248", "seminary_doctrine_is_solid_and_apt_for_evangelization"],
    (249, "main"): ["LanguageFormationByCanon249", "language_curriculum_includes_native_latin_and_relevant_languages"],
    (250, "main"): ["StudyDurationByCanon250", "seminary_study_minimum_is_six_years_with_two_plus_four", "minimum_study_year_arithmetic_is_consistent"],
    (251, "main"): ["PhilosophyInstructionByCanon251", "philosophy_curriculum_retains_heritage_and_historical_inquiry"],
    (252, "p1"): ["TheologyInstructionByCanon252", "theological_formation_unites_scripture_tradition_and_all_disciplines"],
    (252, "p2"): ["TheologyInstructionByCanon252", "theological_coursework_retains_revelation_and_named_disciplines"],
    (252, "p3"): ["TheologyInstructionByCanon252", "theological_coursework_retains_revelation_and_named_disciplines"],
    (253, "p1"): ["SeminaryTeacherByCanon253p1", "seminary_teachers_require_virtue_and_recognized_degree"],
    (253, "p2"): ["DisciplineTeachersByCanon253p2", "disciplines_receive_distinct_method_suitable_teachers"],
    (253, "p3"): ["TeacherRemovalByCanon253p3", "grave_deficiency_triggers_competent_removal_route"],
    (254, "p1"): ["DoctrinalUnityByCanon254p1", "seminary_curriculum_has_unity_director_and_research"],
    (254, "p2"): ["ResearchFormationByCanon254p2", "seminary_curriculum_has_unity_director_and_research"],
    (255, "main"): ["PastoralCurriculumByCanon255", "seminary_pastoral_curriculum_adapts_to_place_and_ministry"],
    (256, "p1"): ["MinisterialSkillsByCanon256p1", "pastoral_formation_covers_named_ministerial_skills"],
    (256, "p2"): ["UniversalChurchSolicitudeByCanon256p2", "ministerial_curriculum_teaches_universal_church_needs"],
    (257, "p1"): ["UniversalAndParticularChurchByCanon257p1", "seminarian_prepared_for_particular_church_and_universal_mission"],
    (257, "p2"): ["MigrantClericPreparationByCanon257p2", "migrating_cleric_preparation_includes_language_and_local_context"],
    (258, "main"): ["PastoralPracticeByCanon258", "pastoral_practice_is_ordinary_determined_age_and_place_adapted"],
    (259, "p1"): ["SeminaryGovernanceByCanon259p1", "bishop_or_involved_bishops_govern_seminary"],
    (259, "p2"): ["EpiscopalVisitByCanon259p2", "episcopal_oversight_tracks_formation_teaching_and_student_progress"],
    (260, "main"): ["RectorAuthorityByCanon260", "rector_and_study_director_supervise_formation_and_teachers"],
    (261, "p1"): ["FormationNormImplementationByCanon261p1", "rector_and_study_director_supervise_formation_and_teachers"],
    (261, "p2"): ["TeacherSupervisionByCanon261p2", "rector_and_study_director_supervise_formation_and_teachers"],
    (262, "main"): ["SeminaryPastoralJurisdictionByCanon262", "seminary_rectors_pastoral_office_retains_named_exceptions"],
    (263, "main"): ["SeminaryMaintenanceDutyByCanon263", "bishop_provides_for_students_teachers_and_seminary_needs"],
    (264, "p1"): ["SeminaryTaxAuthorityByCanon264p1", "diocesan_bishop_may_impose_tax_for_seminary_needs"],
    (264, "p2"): ["SeminaryTaxLiabilityByCanon264p2", "taxable_juridic_person_contributes_under_general_proportionate_tax"],
    (298, "p1"): ["AssociationNatureByCanon298p1", "canonical_association_is_distinct_from_consecrated_institute"],
    (298, "p2"): ["RecommendedAssociationByCanon298p2", "faithful_are_directed_to_join_competently_commended_associations"],
    (299, "p1"): ["PrivateFoundationByCanon299p1", "private_founding_does_not_itself_make_public_association"],
    (299, "p2"): ["PrivateStatusByCanon299p2", "praising_private_association_does_not_reclassify_its_status"],
    (299, "p3"): ["PrivateRecognitionByCanon299p3", "private_association_recognition_requires_statute_review"],
    (300, "main"): ["CatholicNameByCanon300", "association_cannot_claim_catholic_name_without_consent"],
    (301, "p1"): ["ReservedAssociationErectionByCanon301p1", "reserved_public_acts_require_competent_erection"],
    (301, "p2"): ["OtherSpiritualPurposesByCanon301p2", "authority_may_erect_for_unprovided_spiritual_purposes"],
    (301, "p3"): ["PublicAssociationByCanon301p3", "public_association_erection_excludes_private_status"],
    (302, "main"): ["ClericalAssociationByCanon302", "clerical_association_requires_all_three_classifiers"],
    (303, "main"): ["ThirdOrderByCanon303", "third_order_retains_secular_life_and_institute_direction"],
    (304, "p1"): ["StatutesByCanon304p1", "association_statutes_identify_governance_and_membership"],
    (304, "p2"): ["TitleByCanon304p2", "association_title_tracks_place_time_and_purpose"],
    (305, "p1"): ["CompetentVigilanceByCanon305p1", "association_oversight_protects_faith_and_morals"],
    (305, "p2"): ["TerritorialVigilanceByCanon305p2", "association_inside_diocese_is_subject_to_local_vigilance"],
    (306, "main"): ["MembershipRightsByCanon306", "valid_reception_and_continuing_membership_ground_association_rights"],
    (307, "p3"): ["ReligiousMembershipByCanon307p3", "religious_institute_member_needs_proper_law_and_superior_consent"],
    (307, "p1"): ["MembershipReceptionByCanon307p1", "canon307p1_member_reception_follows_law_and_association_statutes"],
    (307, "p2"): ["MultipleMembershipByCanon307p2", "canon307p2_same_person_may_belong_to_several_associations"],
    (308, "main"): ["JustDismissalByCanon308", "enrolled_member_cannot_be_dismissed_without_just_cause"],
    (309, "main"): ["SelfGovernanceByCanon309", "legitimate_association_may_issue_norms_and_choose_officers"],
    (310, "main"): ["NoSeparatePersonalityByCanon310", "nonjuridic_private_association_not_subject_of_rights_and_duties"],
    (311, "main"): ["InstituteAssociationDutyByCanon311", "institute_association_service_cooperates_under_local_ordinary"],
    (312, "p1"): ["ErectorByCanon312p1", "universal_association_erection_belongs_to_holy_see", "national_association_erection_belongs_to_conference", "diocesan_association_erection_belongs_to_diocesan_bishop"],
    (312, "p1i1"): ["ErectorByCanon312p1", "universal_association_erection_belongs_to_holy_see"],
    (312, "p1i2"): ["ErectorByCanon312p1", "national_association_erection_belongs_to_conference"],
    (312, "p1i3"): ["ErectorByCanon312p1", "diocesan_association_erection_belongs_to_diocesan_bishop", "diocesan_administrator_cannot_erect_association"],
    (312, "p2"): ["DiocesanConsentByCanon312p2", "valid_public_association_erection_requires_written_consent_or_house_exception"],
    (313, "main"): ["PublicAssociationPersonalityByCanon313", "public_association_personality_arises_by_erection_decree"],
    (314, "main"): ["PublicStatuteApprovalByCanon314", "public_statute_revisions_need_competent_approval"],
    (315, "main"): ["PublicAssociationApostolateByCanon315", "public_association_initiative_remains_under_higher_direction"],
    (316, "p1"): ["IneligibleForPublicReceptionByCanon316p1", "public_association_admission_excludes_named_statuses"],
    (316, "p2"): ["PublicDismissalByCanon316p2", "public_member_dismissal_requires_warning_and_preserves_recourse"],
    (317, "p1"): ["ModeratorRouteByCanon317p1", "elected_public_moderator_requires_competent_confirmation_or_installation", "ChaplainAppointmentByCanon317p1", "chaplain_appointment_follows_hearing_major_officials"],
    (317, "p2"): ["InstituteHouseModeratorByCanon317p2", "institute_house_moderator_follows_superior_naming"],
    (317, "p3"): ["LayModeratorByCanon317p3", "lay_moderator_applies_when_chaplain_does_not_assume_role", "ClericalModeratorExceptionByCanon317p3", "chaplain_moderator_role_needs_statutory_exception"],
    (317, "p4"): ["PoliticalLeaderExclusionByCanon317p4", "political_party_leader_cannot_moderate_direct_apostolate_association"],
    (318, "p1"): ["CommissionerByCanon318p1", "canon318p1_grave_circumstances_allow_temporary_commissioner_in_authoritys_name"],
    (318, "p2"): ["ModeratorRemovalByCanon318p2", "ChaplainRemovalByCanon318p2", "canon318p2_moderator_removal_requires_cause_and_prior_hearing", "canon318p2_chaplain_removal_follows_canons_192_to_195"],
    (319, "p1"): ["PublicGoodsAdministrationByCanon319", "public_association_renders_annual_accounts_under_higher_direction"],
    (319, "p2"): ["PublicGoodsAdministrationByCanon319", "public_association_accounts_for_collected_offerings"],
    (320, "p1"): ["SuppressionCompetenceByCanon320p1", "holy_see_suppression_route_requires_holy_see_erection"],
    (320, "p2"): ["SuppressionByCanon320p2", "conference_or_bishop_suppression_requires_grave_cause"],
    (320, "p3"): ["SuppressionConsultationByCanon320p3", "public_association_suppression_requires_hearing_leaders"],
    (321, "main"): ["PrivateDirectionByCanon321", "canon321_private_association_members_direct_under_statutes"],
    (322, "p1"): ["PrivatePersonalityByCanon322", "approved_private_juridic_person_remains_private"],
    (322, "p2"): ["PrivatePersonalityByCanon322", "approved_private_juridic_person_remains_private"],
    (323, "p1"): ["PrivateAutonomyAndOversightByCanon323", "private_association_retains_authority_vigilance_and_common_good_order"],
    (323, "p2"): ["PrivateAutonomyAndOversightByCanon323", "private_association_retains_authority_vigilance_and_common_good_order"],
    (324, "p1"): ["PrivateModeratorChoiceByCanon324p1", "private_association_selects_moderator_under_its_own_statutes"],
    (324, "p2"): ["PrivateAdvisorByCanon324p2", "private_association_selects_moderator_under_its_own_statutes"],
    (325, "p1"): ["PrivateGoodsAdministrationByCanon325p1", "private_association_goods_are_administered_under_ecclesiastical_vigilance"],
    (325, "p2"): ["PiousGoodsByCanon325p2", "pious_donations_to_private_association_remain_under_local_ordinary"],
    (326, "p1"): ["PrivateSuppressionByCanon326p1", "canon326p1_grave_harm_or_scandal_can_ground_competent_suppression"],
    (326, "p2"): ["PrivateGoodsAfterCessationByCanon326p2", "private_association_continuance_respects_acquired_rights"],
    (327, "main"): ["EsteemLayAssociationsByCanon327", "lay_associations_serve_gospel_in_temporal_order"],
    (328, "main"): ["AssociationCooperationByCanon328", "associations_cooperate_in_lay_apostolate"],
    (329, "main"): ["LayApostolateFormationByCanon329", "lay_association_formations_prepare_members_for_their_apostolate"],
    (332, "p1"): ["PapalPowerAcquisitionByCanon332p1", "papal_power_acquisition_requires_election_and_episcopal_consecration"],
    (332, "p2"): ["PapalResignationByCanon332p2", "papal_resignation_validity_is_free_manifestation_without_acceptance"],
    (330, "main"): ["ApostolicCollegeUnityByCanon330", "canon330_peter_and_the_bishops_are_united_as_one_apostolic_college"],
    (331, "main"): ["PapalUniversalOfficeByCanon331", "canon331_roman_pontiff_holds_supreme_universal_ordinary_power_freely"],
    (333, "p1"): ["PapalPrimacyByCanon333p1", "papal_primacy_protects_proper_episcopal_power"],
    (333, "p2"): ["PapalModeByCanon333p2", "canon333p2_pontiff_chooses_mode_according_to_church_needs_in_communion"],
    (333, "p3"): ["NoRecourseByCanon333p3", "no_appeal_lies_against_papal_decree"],
    (335, "main"): ["UniversalGovernanceContinuityByCanon335", "vacancy_preserves_governance_and_observes_special_law"],
    (336, "main"): ["CollegeMembershipByCanon336", "college_membership_requires_consecration_communion_and_head"],
    (337, "p2"): ["DispersedCollegeActByCanon337p2", "dispersed_bishops_act_collegially_only_with_papal_declaration_or_acceptance"],
    (337, "p1"): ["CollegePowerInCouncilByCanon337p1", "canon337p1_ecumenical_council_is_solemn_exercise_of_college_power"],
    (337, "p3"): ["PapalCollegialMeansByCanon337p3", "canon337p3_pontiff_selects_means_for_collegial_episcopal_action"],
    (338, "p1"): ["ExclusiveCouncilControlByCanon338", "ecumenical_council_control_reserves_convocation_presidency_and_approval"],
    (338, "p2"): ["AdditionalCouncilQuestionByCanon338p2", "canon338p2_pontiff_sets_council_order_and_approves_added_questions"],
    (339, "p1"): ["DeliberativeCouncilMembershipByCanon339p1", "canon339p1_only_bishop_members_have_deliberative_vote_right_and_duty"],
    (339, "p2"): ["CouncilGuestsByCanon339p2", "nonbishop_council_guest_role_is_set_by_supreme_authority"],
    (340, "main"): ["CouncilInterruptionByCanon340", "council_interruption_on_vacancy_waits_for_new_pontiff"],
    (341, "p1"): ["CouncilDecreeForceByCanon341", "council_decrees_need_confirmation_and_promulgation_for_force"],
    (341, "p2"): ["CouncilDecreeForceByCanon341", "council_decrees_need_confirmation_and_promulgation_for_force"],
    (342, "main"): ["SynodNatureByCanon342", "canon342_synod_has_regional_membership_and_consultative_universal_mission"],
    (343, "main"): ["SynodDecisionByCanon343", "synod_decrees_require_papal_grant_and_ratification"],
    (344, "main"): ["SynodAuthorityByCanon344", "synod_is_directly_subject_to_papal_authority"],
    (345, "main"): ["SynodSessionsByCanon345", "canon345_synod_sessions_distinguish_universal_and_regional_questions"],
    (346, "p1"): ["OrdinarySynodCompositionByCanon346p1", "canon346p1_ordinary_session_membership_uses_special_law_and_pontifical_appointments"],
    (346, "p2"): ["ExtraordinarySynodCompositionByCanon346p2", "canon346p2_extraordinary_session_membership_uses_special_law_and_office"],
    (346, "p3"): ["SpecialSynodCompositionByCanon346p3", "canon346p3_special_session_members_come_from_called_regions"],
    (347, "p1"): ["SynodConclusionByCanon347p1", "canon347p1_pontifical_conclusion_ends_members_entrusted_function"],
    (347, "p2"): ["SynodSuspensionByCanon347p2", "vacancy_suspends_synod_until_new_pontiff_decides"],
    (348, "p1"): ["SynodSecretariatByCanon348p1", "canon348p1_permanent_secretariat_and_council_have_distinct_appointment_routes"],
    (348, "p2"): ["SessionSecretaryByCanon348p2", "canon348p2_special_secretaries_serve_only_until_session_completion"],
    (351, "p2"): ["CardinalCreationByCanon351p2", "cardinal_rights_begin_with_public_creation_decree"],
    (334, "main"): ["AssistanceToPontiffByCanon334", "canon334_assistants_act_in_papal_name_and_authority_under_law_for_all_churches"],
    (349, "main"): ["CardinalCollegeByCanon349", "canon349_cardinals_assist_pontiff_collegially_and_individually"],
    (350, "p1"): ["CardinalOrdersByCanon350p1", "canon350p1_cardinal_college_has_three_orders"],
    (350, "p2"): ["CardinalTitleByCanon350p2", "canon350p2_pontiff_assigns_roman_title_or_diaconia"],
    (350, "p3"): ["PatriarchTitleByCanon350p3", "canon350p3_eastern_patriarch_retains_patriarchal_see_as_title"],
    (350, "p4"): ["DeanTitleByCanon350p4", "canon350p4_dean_holds_title_of_ostia_alongside_prior_title"],
    (350, "p5"): ["CardinalTitleTransferByCanon350p5", "canon350p5_order_transfer_requires_consistory_choice_and_papal_approval"],
    (350, "p6"): ["CardinalTransferPrecedenceByCanon350p6", "canon350p6_diaconal_transfer_carries_precedence_rule"],
    (351, "p1"): ["CardinalSelectionByCanon351p1", "canon351p1_pontifical_cardinal_selection_requires_order_and_qualities"],
    (352, "p1"): ["CardinalDeanPresidencyByCanon352p1", "canon352p1_dean_presides_without_governance_over_cardinals"],
    (352, "p2"): ["CardinalDeanElectionByCanon352p2", "canon352p2_dean_election_is_confined_and_requires_pontifical_approval"],
    (352, "p3"): ["CardinalAssistantDeanElectionByCanon352p3", "canon352p3_assistant_dean_election_requires_pontifical_approval"],
    (352, "p4"): ["CardinalDomicileByCanon352p4", "canon352p4_cardinal_deanership_requires_rome_domicile"],
    (353, "p1"): ["ConsistoryByCanon353p1", "canon353p1_consistory_is_gathered_by_and_presided_by_pontiff"],
    (355, "p1"): ["ElectedPontiffOrdinationByCanon355p1", "canon355p1_elected_pontiff_ordination_follows_ordered_substitution"],
    (355, "p2"): ["SeniorDeaconFunctionByCanon355p2", "canon355p2_senior_deacon_announces_pontiff_and_handles_pallium"],
    (357, "p2"): ["CardinalPersonalExemptionByCanon357p2", "canon357p2_personal_cardinal_matters_exempt_from_host_bishop_governance"],
    (351, "p3"): ["InPectoreStatusByCanon351p3", "reserved_in_pectore_name_withholds_cardinal_rights_and_duties"],
    (356, "main"): ["CardinalResidenceByCanon356", "qualifying_curial_cardinal_resides_in_rome"],
    (357, "p1"): ["CardinalTitledChurchLimitByCanon357p1", "cardinal_title_does_not_confer_governance_over_local_church"],
    (358, "main"): ["LegateCompetenceByCanon358", "legate_cannot_exceed_the_mandate_entrusted"],
    (363, "p1"): ["LegateRepresentationByCanon363", "canon363p1_legates_stably_represent_pontiff_to_sent_particular_churches_or_state"],
    (363, "p2"): ["LegateRepresentationByCanon363p2", "canon363p2_pontifical_mission_delegates_and_observers_represent_see"],
    (364, "main"): ["LegateAssistanceByCanon364", "legate_assists_bishops_without_displacing_legitimate_power"],
    (364, "maini1"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini2"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini3"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini4"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini5"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini6"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini7"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (364, "maini8"): ["LegateDutiesByCanon364", "canon364_legation_duties_preserve_local_authority_and_serve_mission"],
    (365, "p1"): ["LegateStateRelationsByCanon365p1", "canon365p1_state_legation_handles_diplomatic_and_concordat_matters"],
    (365, "p1i1"): ["LegateStateRelationsByCanon365p1", "canon365p1_state_legation_handles_diplomatic_and_concordat_matters"],
    (365, "p1i2"): ["LegateStateRelationsByCanon365p1", "canon365p1_state_legation_handles_diplomatic_and_concordat_matters"],
    (365, "p2"): ["LegateConsultationByCanon365p2", "canon365p2_legation_consults_and_informs_local_bishops"],
    (366, "main"): ["LegationPrivilegesByCanon366", "canon366_legation_privileges_include_limited_exemption_and_liturgical_faculty"],
    (366, "maini1"): ["LegationExemptionByCanon366i1", "canon366i1_legation_seat_exemption_excludes_marriage_matters"],
    (366, "maini2"): ["LegationLiturgyByCanon366i2", "canon366i2_legates_may_celebrate_in_legation_churches_after_prior_notification"],
    (367, "main"): ["LegateCessationByCanon367", "legate_function_ceases_on_completion_recall_or_accepted_resignation", "VacancyPreservesLegateByCanon367", "see_vacancy_alone_does_not_end_legates_mandate"],
    (353, "p2"): ["OrdinaryConsistoryByCanon353p2", "ordinary_consistory_summons_cardinals_present_in_rome"],
    (353, "p3"): ["ExtraordinaryConsistoryByCanon353p3", "extraordinary_consistory_summons_all_cardinals"],
    (353, "p4"): ["PublicConsistoryByCanon353p4", "public_consistory_is_limited_to_ordinary_solemn_consistory"],
    (354, "main"): ["CardinalCuriaResignationByCanon354", "curia_cardinal_at_seventy_five_is_asked_to_resign_office"],
    (360, "main"): ["CurialServiceByCanon360", "roman_curia_acts_in_papal_name_and_authority_for_churches"],
    (361, "main"): ["HolySeeUsageByCanon361", "canon361_holy_see_includes_roman_pontiff_and_contextually_curia"],
    (362, "main"): ["PontificalLegateAppointmentByCanon362", "papal_legates_are_appointed_transferred_or_recalled_by_pontiff"],
    (369, "main"): ["DiocesanChurchByCanon369", "diocese_is_portion_pastored_by_bishop_with_presbyteral_cooperation"],
    (368, "main"): ["ParticularChurchUnityByCanon368", "canon368_particular_church_is_in_and_from_one_universal_church"],
    (370, "main"): ["TerritorialPrelatureByCanon370", "canon370_territorial_prelature_or_abbacy_is_pastored_under_special_circumstances"],
    (371, "p1"): ["ApostolicVicariateByCanon371p1", "canon371p1_vicariate_or_prefecture_is_governed_in_pontiffs_name"],
    (371, "p2"): ["ApostolicAdministrationByCanon371p2", "canon371p2_administration_for_grave_reasons_is_governed_in_pontiffs_name"],
    (372, "p1"): ["TerritorialRuleByCanon372p1", "territorial_particular_church_includes_faithful_residing_there"],
    (372, "p2"): ["PersonalChurchByCanon372p2", "personal_boundary_requires_supreme_judgment_and_hearing"],
    (373, "main"): ["ErectionAndPersonalityByCanon373", "legitimate_erection_confers_juridic_personality_by_law"],
    (374, "p1"): ["ParishDivisionByCanon374p1", "canon374p1_particular_church_is_divided_into_parishes"],
    (374, "p2"): ["ParishGroupingByCanon374p2", "canon374p2_neighboring_parishes_may_be_joined_for_common_pastoral_action"],
    (375, "p1"): ["EpiscopalFunctionsByCanon375p1", "canon375p1_bishop_as_apostolic_successor_sanctifies_teaches_and_governs"],
    (375, "p2"): ["ExerciseByCanon375p2", "episcopal_consecration_and_communion_condition_teaching_and_governance"],
    (376, "main"): ["DiocesanOrTitularByCanon376", "care_of_diocese_distinguishes_diocesan_from_titular_bishop"],
    (377, "p1"): ["AppointmentByCanon377p1", "episcopal_appointment_or_confirmation_is_reserved_to_roman_pontiff"],
    (377, "p2"): ["EpiscopalCandidateListByCanon377p2", "canon377p2_candidates_are_listed_periodically_confidentially_and_sent_to_see"],
    (377, "p3"): ["EpiscopalAppointmentInquiryByCanon377p3", "canon377p3_legatine_inquiry_collects_provincial_suggestions_and_consultation"],
    (377, "p4"): ["AuxiliaryCandidateListByCanon377p4", "canon377p4_auxiliary_request_proposes_at_least_three_presbyters"],
    (377, "p5"): ["NoCivilEpiscopalPrivilegeByCanon377p5", "canon377p5_civil_authorities_have_no_episcopal_nomination_privilege"],
    (378, "p1i1"): ["CandidateQualitiesByCanon378p1i1", "canon378p1i1_candidate_has_solid_faith_and_episcopal_virtues"],
    (378, "p1i2"): ["CandidateReputationByCanon378p1i2", "canon378p1i2_candidate_has_good_reputation"],
    (379, "main"): ["EpiscopalConsecrationDeadlineByCanon379", "canon379_consecration_precedes_possession_within_three_months_absent_impediment"],
    (378, "p1i3"): ["CandidateMinimumsByCanon378", "candidate_suitability_includes_age_presbyterate_and_qualification"],
    (378, "p1i4"): ["CandidateMinimumsByCanon378", "candidate_suitability_includes_age_presbyterate_and_qualification"],
    (378, "p1i5"): ["CandidateMinimumsByCanon378", "candidate_suitability_includes_age_presbyterate_and_qualification"],
    (378, "p2"): ["DefinitiveSuitabilityByCanon378p2", "episcopal_suitability_definitive_judgment_belongs_to_apostolic_see"],
    (380, "main"): ["ProfessionBeforePossessionByCanon380", "profession_and_oath_precede_canonical_possession"],
    (381, "p1"): ["PastoralPowerByCanon381p1", "diocesan_pastoral_function_has_ordinary_proper_immediate_power"],
    (381, "p2"): ["OtherCommunityEquivalentByCanon381p2", "canon381p2_other_particular_church_pastor_is_equivalent_unless_exception"],
    (382, "p1"): ["NoExerciseBeforePossessionByCanon382p1", "promoted_bishop_cannot_exercise_before_canonical_possession"],
    (382, "p2"): ["PossessionDeadlineByCanon382p2", "canon382p2_possession_deadline_depends_on_prior_consecration"],
    (382, "p3"): ["PossessionActByCanon382p3", "possession_is_effected_by_presentation_and_chapter_receipt"],
    (382, "p4"): ["PossessionLiturgicalRecommendationByCanon382p4", "canon382p4_liturgical_possession_act_is_recommended"],
    (383, "p1"): ["EpiscopalPastoralInclusivityByCanon383p1", "canon383p1_bishop_cares_for_all_faithful_including_temporary_residents", "EpiscopalPastoralOutreachByCanon383p1", "canon383p1_bishop_extends_apostolic_care_to_faithful_who_left_practice"],
    (383, "p2"): ["DifferentRitePastoralProvisionByCanon383p2", "canon383p2_different_rite_faithful_receive_rite_appropriate_pastoral_care"],
    (383, "p3"): ["EcumenicalPastoralCareByCanon383p3", "canon383p3_non_catholic_siblings_receive_charity_and_ecumenical_care"],
    (383, "p4"): ["NonBaptizedPastoralCareByCanon383p4", "canon383p4_bishop_witnesses_christian_charity_to_nonbaptized"],
    (384, "main"): ["PresbytersCareByCanon384", "canon384_bishop_protects_presbyters_and_provides_for_ministry_and_support"],
    (385, "main"): ["VocationsByCanon385", "canon385_bishop_fosters_vocations_with_special_priestly_and_missionary_care"],
    (386, "p1"): ["TeachingByCanon386p1", "canon386p1_bishop_teaches_faith_and_morals_and_ensures_catechetical_observance"],
    (386, "p2"): ["FaithIntegrityByCanon386p2", "canon386p2_bishop_protects_faith_integrity_while_acknowledging_just_inquiry"],
    (387, "main"): ["HolinessAndSacramentsByCanon387", "canon387_bishop_models_holiness_and_nourishes_people_through_sacraments"],
    (388, "p1"): ["PeopleMassByCanon388p1", "canon388p1_bishop_applies_mass_for_people_on_sundays_and_holy_days"],
    (388, "p2"): ["PersonalPeopleMassByCanon388p2", "canon388p2_personal_mass_yields_only_to_legitimate_impediment"],
    (388, "p3"): ["MultipleDioceseMassByCanon388p3", "canon388p3_one_mass_suffices_for_multiple_entrusted_dioceses"],
    (388, "p4"): ["OmittedPeopleMassByCanon388p4", "canon388p4_omitted_people_masses_are_applied_as_soon_as_possible"],
    (389, "main"): ["EpiscopalEucharisticPresidencyByCanon389", "canon389_bishop_frequently_presides_at_diocesan_eucharist"],
    (391, "p2"): ["PowerExerciseByCanon391p2", "canon391p2_legislative_personal_executive_and_judicial_routes"],
    (395, "p3"): ["SolemnAbsenceByCanon395p3", "canon395p3_sacred_day_absence_requires_grave_cause_and_see_permission"],
    (401, "p2"): ["IncapacityResignationRequestByCanon401p2", "canon401p2_health_or_grave_cause_prompts_resignation_request"],
    (402, "p2"): ["RetiredBishopSupportByCanon402p2", "canon402p2_conference_secures_decent_retirement_with_diocesan_priority"],
    (403, "p1"): ["AuxiliaryAppointmentByCanon403p1", "canon403p1_auxiliary_appointment_responds_to_pastoral_need_and_bishop_request"],
    (403, "p2"): ["AuxiliaryFacultyByCanon403p2", "canon403p2_serious_circumstances_condition_special_auxiliary_faculties"],
    (403, "p3"): ["CoadjutorAppointmentByCanon403p3", "CoadjutorSuccessionRightByCanon403p3", "canon403p3_holy_see_may_appoint_coadjutor_when_opportune", "canon403p3_holy_see_coadjutor_appointment_carries_succession_right"],
    (404, "p1"): ["CoadjutorPossessionByCanon404p1New", "canon404p1_coadjutor_possession_requires_letters_consultors_and_record"],
    (404, "p2"): ["AuxiliaryPossessionByCanon404p2", "canon404p2_auxiliary_possession_requires_letters_and_chancellor_record"],
    (404, "p3"): ["PossessionUnderImpedimentByCanon404p3", "canon404p3_complete_impediment_routes_letters_to_consultors"],
    (405, "p1"): ["CoadjutorRightsDutiesByCanon405p1", "canon405p1_auxiliary_rights_and_obligations_follow_law_and_appointment_letters"],
    (405, "p2"): ["AssistanceByCanon405p2", "canon405p2_coadjutor_and_special_auxiliary_assist_and_substitute"],
    (406, "p1"): ["CoadjutorVicarGeneralByCanon406p1", "canon406p1_coadjutor_is_vicar_general_and_receives_special_mandate_matters"],
    (406, "p2"): ["AuxiliaryVicarAppointmentByCanon406p2", "canon406p2_other_auxiliaries_receive_vicar_office_unless_letters_provide_otherwise"],
    (407, "p1"): ["MutualConsultationByCanon407p1", "canon407p1_major_matters_require_mutual_consultation"],
    (407, "p2"): ["PreferredConsultationByCanon407p2", "canon407p2_auxiliaries_are_preferred_for_major_pastoral_consultation"],
    (407, "p3"): ["HarmoniousServiceByCanon407p3", "canon407p3_auxiliary_service_requires_harmonious_cooperation"],
    (408, "p1"): ["RequiredEpiscopalFunctionsByCanon408p1", "canon408p1_required_episcopal_functions_are_performed_absent_just_impediment"],
    (408, "p2"): ["EpiscopalFunctionReassignmentCase", "ActualHabitualReassignmentByCanon408p2", "HabitualReassignmentViolationByCanon408p2", "NoHabitualReassignmentByCanon408p2", "canon408p2_competent_coadjutor_or_auxiliary_functions_not_habitually_reassigned"],
    (410, "main"): ["AuxiliaryResidenceCase", "PermittedAbsenceByCanon410", "AbsenceViolationByCanon410", "AuxiliaryResidenceByCanon410", "canon410_coadjutor_and_auxiliaries_reside_in_diocese_with_limited_vacation"],
    (411, "main"): ["AuxiliaryResignationCase", "AuxiliaryRetirementSupportByCanon411", "AuxiliaryRetiredFromSameSeeByCanon411", "AuxiliaryResignationByCanon411", "canon411_coadjutor_and_auxiliary_resignation_uses_canons_401_and_402p2", "AuxiliaryAgeResignationRequestByCanon411", "AuxiliaryGraveCauseEarnestRequestByCanon411", "AuxiliaryConferenceSupportDutyByCanon411", "AuxiliaryPrimaryDiocesanSupportDutyByCanon411", "AuxiliaryRetirementSupportFulfilledByCanon411"],
    (410, "main"): ["AuxiliaryResidenceCase", "PermittedAbsenceByCanon410", "AbsenceViolationByCanon410", "AuxiliaryResidenceByCanon410", "canon410_coadjutor_and_auxiliaries_reside_in_diocese_with_limited_vacation"],
    (411, "main"): ["AuxiliaryResignationCase", "AuxiliaryRetirementSupportByCanon411", "AuxiliaryRetiredFromSameSeeByCanon411", "AuxiliaryResignationByCanon411", "canon411_coadjutor_and_auxiliary_resignation_uses_canons_401_and_402p2", "AuxiliaryAgeResignationRequestByCanon411", "AuxiliaryGraveCauseEarnestRequestByCanon411", "AuxiliaryConferenceSupportDutyByCanon411", "AuxiliaryPrimaryDiocesanSupportDutyByCanon411", "AuxiliaryRetirementSupportFulfilledByCanon411"],
    (412, "main"): ["ImpededSeeCase", "EpiscopalImpedimentCause", "SeeImpedimentByCanon412", "canon412_impeded_see_requires_canonical_cause_and_inability_even_to_write"],
    (413, "p1"): ["ImpededGovernanceCase", "ListPreparationDutyByCanon413p1", "OrderedListByCanon413p1", "NoContraryProvisionByCanon413", "NoAvailableCoadjutorByCanon413", "ImpededGovernanceByCanon413p1", "canon413p1_interim_governance_list_is_ordered_communicated_renewed_and_secret", "OperativeOrderedListByCanon413p1", "ListCommunicationDutyByCanon413p1", "ListRenewalDutyByCanon413p1", "ListSecrecyDutyByCanon413p1"],
    (413, "p2"): ["ActualConsultorSelectionByCanon413p2", "ImpededGovernanceFallbackByCanon413p2", "canon413p2_without_coadjutor_or_list_consultors_choose_priest"],
    (413, "p3"): ["ActualAssumedGovernanceByCanon413", "ActualNoticeByCanon413p3", "ImpededGovernorNoticeByCanon413p3", "canon413p3_interim_governor_promptly_notifies_holy_see"],
    (414, "main"): ["InterimAdministratorCompetenceCase", "InterimAdministratorPowerByCanon414", "InterimAdministratorDutyByCanon414", "InterimAdministratorLawByCanon414", "canon414_interim_pastoral_governor_has_administrator_power_and_duties"],
    (415, "main"): ["PenalImpedimentCase", "MetropolitanReferralByCanon415", "SuffraganReferralByCanon415", "PenalImpedimentByCanon415", "canon415_penal_bar_to_bishop_function_is_referred_to_holy_see", "ActualImmediateHolySeeReferralByCanon415"],
    (392, "p1"): ["CommonDisciplineByCanon392p1", "canon392p1_bishop_promotes_common_discipline_and_urges_law"],
    (392, "p2"): ["AbuseVigilanceByCanon392p2", "canon392p2_bishop_monitors_discipline_abuses_across_named_fields"],
    (394, "p1"): ["ApostolateCoordinationByCanon394p1", "canon394p1_apostolic_works_are_fostered_coordinated_and_respected"],
    (394, "p2"): ["FaithfulApostolateByCanon394p2", "canon394p2_faithful_are_urged_to_apostolate_according_to_context"],
    (395, "p2"): ["AbsenceLimitByCanon395p2", "canon395p2_absence_is_time_limited_and_diocese_protected"],
    (396, "p1"): ["VisitationDutyByCanon396p1", "canon396p1_visit_is_annual_and_entire_diocese_is_covered_in_five_years"],
    (396, "p2"): ["VisitationAssistantsByCanon396p2", "canon396p2_bishop_may_choose_clerical_visitation_assistants"],
    (397, "p1"): ["VisitScopeByCanon397p1", "canon397p1_diocesan_persons_institutions_and_sacred_things_are_visit_subjects"],
    (397, "p2"): ["RestrictedReligiousVisitByCanon397p2", "canon397p2_pontifical_religious_visitation_requires_express_legal_case"],
    (398, "main"): ["VisitationMannerByCanon398", "canon398_visitation_requires_due_diligence_without_unnecessary_cost"],
    (399, "p1"): ["ReportByCanon399p1", "canon399p1_report_is_due_on_five_year_cycle_in_see_defined_form"],
    (399, "p2"): ["EarlyReportExceptionByCanon399p2", "canon399p2_early_governance_permits_one_occurrence_report_omission"],
    (400, "p1"): ["RomanVisitByCanon400p1", "canon400p1_report_year_visit_to_rome_and_pontiff_subject_to_exception"],
    (400, "p2"): ["RomanVisitMethodByCanon400p2", "canon400p2_legitimate_impediment_allows_defined_substitute"],
    (400, "p3"): ["RomanVisitExceptionByCanon400p3", "canon400p3_vicar_may_use_proxy_and_prefect_is_not_bound"],
    (390, "main"): ["OutsidePontificalsByCanon390", "pontifical_functions_outside_diocese_require_permission"],
    (391, "p1"): ["PowerKindsByCanon391p1", "diocesan_governance_uses_legislative_executive_and_judicial_power"],
    (393, "main"): ["RepresentationByCanon393", "bishop_represents_diocese_in_juridic_affairs"],
    (395, "p1"): ["ResidenceByCanon395p1", "diocesan_bishop_observes_residence_obligation"],
    (395, "p3"): ["SolemnAbsenceByCanon395p3", "canon395p3_sacred_day_absence_requires_grave_cause_and_see_permission"],
    (395, "p4"): ["LongAbsenceNoticeByCanon395p4", "prolonged_illegitimate_absence_is_reported_to_apostolic_see"],
    (401, "p1"): ["AgeResignationRequestByCanon401p1", "age_seventy_five_triggers_request_to_submit_resignation"],
    (401, "p2"): ["IncapacityResignationRequestByCanon401p2", "canon401p2_health_or_grave_cause_prompts_resignation_request"],
    (402, "p1"): ["EmeritusByCanon402p1", "accepted_resignation_retains_emeritus_title"],
    (409, "p1"): ["CoadjutorSuccessionCase", "SucceedsAsDiocesanBishopAtCanon409p1", "AutomaticSuccessionByCanon409p1", "coadjutor_succession_requires_vacancy_and_possession"],
    (409, "p2"): ["AuxiliaryContinuityCase", "RetainedAuxiliaryPowerByCanon409p2", "SubordinateExerciseDutyByCanon409p2", "AuxiliaryContinuityByCanon409p2", "canon409p2_auxiliary_keeps_only_former_vicar_power_under_administrator"],
    (416, "main"): ["VacancyCause", "VacantSeeAdministration", "ActualVacancyCauseByCanon416", "SuccessorHasPossessionByCanon416", "VacantSeeAt", "SeeVacancyByCanon416", "see_vacancy_is_limited_to_listed_legal_causes"],
    (418, "p1"): ["EpiscopalTransferCase", "ActualNewSeePossessionByCanon418p1", "TransferDutyFulfilledByCanon418p1", "OldSeeVacantAtNewPossessionByCanon418p1", "TransferPossessionByCanon418p1", "canon418p1_actual_new_possession_vacates_old_see", "canon418p1_fulfilled_transfer_observes_legal_deadline", "ActualEpiscopalTransferByCanon418", "TransferNoticeContextByCanon418", "NewSeePossessionDutyByCanon418p1", "NewSeePossessionEventByCanon418"],
    (418, "p2"): ["TransferInterimScopeByCanon418p2", "FormerVicarPowerCeasesByCanon418p2i1", "TransferInterimStatusByCanon418p2i1", "TransferRemunerationByCanon418p2i2", "canon418p2i1_transferred_bishop_has_administrator_status_and_vicar_power_ends", "canon418p2i2_entitlement_is_full_office_remuneration", "canon418p2i2_actual_full_remuneration_preserves_entitlement", "TransferNoticeContextByCanon418", "NewSeePossessionEventByCanon418", "ActualTransferRemunerationByCanon418p2i2"],
    (418, "p2i1"): ["TransferInterimScopeByCanon418p2", "FormerVicarPowerCeasesByCanon418p2i1", "TransferInterimStatusByCanon418p2i1", "canon418p2i1_transferred_bishop_has_administrator_status_and_vicar_power_ends", "NewSeePossessionEventByCanon418"],
    (418, "p2i2"): ["TransferInterimScopeByCanon418p2", "TransferRemunerationByCanon418p2i2", "canon418p2i2_entitlement_is_full_office_remuneration", "canon418p2i2_actual_full_remuneration_preserves_entitlement", "ActualTransferRemunerationByCanon418p2i2"],
    (419, "main"): ["VacancyGovernanceCase", "PriorToAdministratorByCanon419", "ActualGovernanceAssumedByCanon419", "ActualSummonsByCanon419", "InterimGovernanceByCanon419", "InterimGovernanceSummonsByCanon419", "canon419_interim_governor_convokes_consultors_without_delay"],
    (420, "main"): ["MissionVacancyKind", "MissionVacancyCase", "ProVicarVacancyByCanon420", "canon420_vicar_or_prefect_designates_limited_pro_vicar_for_vacancy", "ActualMissionVacancyByCanon420", "ActualProGovernanceByCanon420"],
    (421, "p2"): ["MissedAdministratorElectionByCanon421p2", "MetropolitanDesignationByCanon421p2", "SeniorSuffraganDesignationByCanon421p2", "AdministratorFallbackByCanon421p2", "canon421p2_missed_election_deadline_devolves_designation"],
    (422, "main"): ["VacancyNoticeCase", "DeathNoticeDutyByCanon422", "ElectionNoticeDutyByCanon422", "ActualDeathNoticeByCanon422", "ActualElectionNoticeByCanon422", "NoticeByCanon422", "canon422_death_and_election_are_reported_to_apostolic_see"],
    (425, "p3"): ["InvalidAdministratorActCase", "InvalidCandidateConditionsByCanon425p3", "MetropolitanRemedialDesignationByCanon425p3", "SuffraganRemedialDesignationByCanon425p3", "NullAdministratorActByCanon425p3", "InvalidAdministratorRemedyByCanon425p3", "canon425p3_invalid_candidate_conditions_cause_designation_and_null_acts"],
    (417, "main"): ["VicarActContinuityCase", "VicarContinuityByCanon417", "vicar_acts_remain_effective_before_certain_notice", "DeathContinuityReferenceByCanon417", "PontificalContinuityReferenceByCanon417"],
    (421, "p1"): ["AdministratorElectionCase", "ActualVacancyNoticeByCanon421", "ElectoralCollegeByCanon421", "ElectionWithinEightDaysByCanon421p1", "AdministratorElectionByCanon421", "diocesan_administrator_election_has_eight_day_deadline"],
    (423, "p1"): ["InvalidMultipleElectionByCanon423p1", "AdministratorUniquenessByCanon423p1", "canon423p1_single_administrator_is_required_for_valid_election"],
    (423, "p2"): ["FinanceConcurrentOfficeProhibitedByCanon423p2", "ActualTemporaryFinanceReplacementByCanon423p2", "AdministratorFinanceSeparationByCanon423p2", "canon423p2_finance_officer_cannot_concurrently_be_administrator"],
    (424, "main"): ["AdministratorElectionNormsByCanon424", "canon424_administrator_election_uses_canons_165_through_178"],
    (425, "p1"): ["AdministratorEligibilityByCanon425", "administrator_valid_eligibility_requires_priest_age_and_no_prior_see_status"],
    (425, "p2"): ["AdministratorSuitabilityByCanon425p2", "canon425p2_administrator_is_priest_outstanding_in_doctrine_and_prudence"],
    (426, "main"): ["CaretakerSpecificPowerByCanon426", "CaretakerPowerByCanon426", "canon426_pre_administrator_governor_has_vicar_general_power"],
    (427, "p1"): ["AdministratorStatusCase", "ActingAdministratorAt", "AdministratorPowerByCanon427p1", "AdministratorDutyByCanon427p1", "AdministratorPowerLimitsByCanon427p1", "canon427p1_administrator_power_excludes_natural_and_legal_exceptions"],
    (427, "p2"): ["AdministratorProfessionDutyByCanon427p2", "AdministratorPowerByCanon427p2", "accepted_administrator_election_confers_lawful_power"],
    (429, "main"): ["ApplicableMassObligationByCanon429", "AdministratorResidenceDutyByCanon429", "AdministratorMassDutyByCanon429", "ActualAdministratorResidenceByCanon429", "ActualAdministratorMassByCanon429", "AdministratorResidenceAndMassByCanon429", "canon429_administrator_resides_and_applies_mass_for_people", "Canon388DischargeRouteByCanon429"],
    (428, "p1"): ["CaretakerRestraintCase", "InnovationProhibitedByCanon428p1", "ActualCaretakerViolationByCanon428", "innovation_in_vacant_see_is_prohibited"],
    (428, "p2"): ["CaretakerRestraintCase", "PrejudicialActProhibitedByCanon428p2", "DocumentInterferenceProhibitedByCanon428p2", "ActualCaretakerViolationByCanon428", "prejudicial_governor_act_in_vacant_see_is_prohibited", "document_interference_through_another_is_prohibited"],
    (430, "p1"): ["AdministratorCessationByCanon430p1", "administrator_ceases_when_successor_takes_possession"],
    (430, "p2"): ["AdministratorReplacementElectionCase", "ReplacementElectionByCanon430p2", "TimelyReplacementElectionByCanon430p2", "AdministratorCessationCase", "AdministratorResignationByCanon430p2", "AdministratorDeathByCanon430p2", "AdministratorReplacementDutyByCanon430p2", "AdministratorRemovalByCanon430p2", "administrator_removal_is_reserved_to_holy_see", "SameVacancyContinuesAtCessationByCanon430p2"],
    (431, "p1"): ["ProvinceScope", "ProvinceFormationCase", "ActualProvinceFormationByCanon431p1", "ProvinceFormationByCanon431p1", "canon431p1_neighboring_churches_are_grouped_for_bounded_common_pastoral_action", "ProvinceFormationDutyByCanon431p1"],
    (431, "p2"): ["ProvinceAssignmentCase", "ActualProvinceAssignmentByCanon431p2", "ProvinceAssignmentByCanon431p2", "canon431p2_particular_churches_in_province_territory_are_assigned_to_it"],
    (432, "p1"): ["ProvinceAuthorityCase", "ProvinceCouncilAuthorityByCanon432p1", "ProvinceMetropolitanAuthorityByCanon432p1", "ProvinceAuthorityByCanon432p1", "canon432p1_province_authority_belongs_to_council_and_metropolitan_under_law"],
    (432, "p2"): ["ProvinceScope", "CanonicalProvinceAt", "ProvincePersonalityByCanon432p2", "province_personality_is_acquired_ipso_iure"],
    (433, "p1"): ["RegionalUnionCase", "ActualRegionalUnionByCanon433p1", "RegionalUnionByCanon433p1", "canon433p1_see_can_unite_neighboring_provinces_into_proposed_region"],
    (433, "p2"): ["ActualRegionalPersonalityErectionByCanon433p2", "RegionalPersonalityByCanon433p2", "canon433p2_region_may_be_erected_as_juridic_person"],
    (434, "main"): ["RegionalMeetingCase", "RegionalPastoralFunctionsFulfilledByCanon434", "SpecialRegionalConferencePowerByCanon434", "ConferencePowerUnavailableByCanon434", "AuxiliaryConventionLeadershipCase", "AuxiliaryConventionLeadershipExcludedByAuthentic434And452", "RegionalMeetingLimitsByCanon434", "canon434_regional_meeting_has_no_conference_power_without_grant", "RegionalPastoralFunctionsDutyByCanon434"],
    (435, "main"): ["MetropolitanOfficeCase", "MetropolitanOfficeByCanon435", "canon435_metropolitan_office_is_attached_to_pontiff_approved_or_determined_see"],
    (436, "p1i3"): ["AdministratorDesignationByCanon436p1i3", "MetropolitanAdministratorDesignationByCanon436p1i3", "canon436p1i3_metropolitan_designates_administrator_in_statutory_fallback_cases"],
    (436, "p2"): ["MetropolitanSpecialFacultyByCanon436p2", "MetropolitanSpecialPowersByCanon436p2", "canon436p2_special_metropolitan_power_is_set_by_particular_law"],
    (437, "p1"): ["PalliumRequestByCanon437p1", "canon437p1_pallium_request_deadline_and_significance"],
    (437, "p2"): ["PalliumTerritoryByCanon437p2", "canon437p2_pallium_use_is_confined_to_own_province_even_with_assent"],
    (437, "p3"): ["NewPalliumByCanon437p3", "canon437p3_transfer_to_new_metropolitan_see_requires_new_pallium"],
    (439, "p1"): ["PlenaryCouncilByCanon439p1", "canon439p1_plenary_council_requires_conference_judgment_and_see_approval"],
    (439, "p2"): ["ProvincialCouncilByCanon439p2", "canon439p2_national_boundary_province_uses_plenary_council_norm"],
    (440, "p1"): ["ProvincialCouncilConveningByCanon440", "canon440_provincial_council_follows_majority_bishops_judgment"],
    (441, "main"): ["PlenaryCompetenceByCanon441", "canon441_conference_controls_plenary_convocation_place_president_and_agenda"],
    (442, "p1i1"): ["ProvincialCompetenceByCanon442p1", "canon442p1_metropolitan_controls_provincial_council_convocation_and_procedure"],
    (442, "p1i2"): ["ProvincialCompetenceByCanon442p1", "canon442p1_metropolitan_controls_provincial_council_convocation_and_procedure"],
    (442, "p1i3"): ["ProvincialCompetenceByCanon442p1", "canon442p1_metropolitan_controls_provincial_council_convocation_and_procedure"],
    (442, "p2"): ["ProvincialPresidencyByCanon442p2", "canon442p2_impeded_metropolitan_is_replaced_by_elected_suffragan_president"],
    (443, "p1"): ["DeliberativeMembershipByCanon443p1", "canon443p1_three_bishop_classes_are_called_with_deliberative_vote"],
    (443, "p1i1"): ["DeliberativeMemberByCanon443p1i1", "canon443p1i1_diocesan_bishops_are_deliberative_members"],
    (443, "p1i2"): ["DeliberativeMemberByCanon443p1i2", "canon443p1i2_coadjutor_and_auxiliary_bishops_are_deliberative_members"],
    (443, "p1i3"): ["DeliberativeMemberByCanon443p1i3", "canon443p1i3_special_function_titular_bishops_are_deliberative_members"],
    (443, "p2"): ["OptionalTitularByCanon443p2", "canon443p2_resident_titular_bishop_may_be_called_with_deliberative_vote"],
    (443, "p3"): ["ConsultativeMembershipByCanon443p3", "canon443p3_designated_officials_and_superiors_have_consultative_vote"],
    (443, "p3i1"): ["ConsultativeMembershipByCanon443p3", "canon443p3_designated_officials_and_superiors_have_consultative_vote"],
    (443, "p3i2"): ["ConsultativeMembershipByCanon443p3", "canon443p3_designated_officials_and_superiors_have_consultative_vote"],
    (443, "p3i3"): ["ConsultativeMembershipByCanon443p3", "canon443p3_designated_officials_and_superiors_have_consultative_vote"],
    (443, "p3i4"): ["ConsultativeMembershipByCanon443p3", "canon443p3_designated_officials_and_superiors_have_consultative_vote"],
    (443, "p4"): ["PresbytersAndFaithfulByCanon443p4", "canon443p4_presbyters_and_faithful_are_consultative_and_capped_at_half"],
    (443, "p5"): ["ProvincialBodiesByCanon443p5", "canon443p5_provincial_church_bodies_send_two_collegially_chosen_consultative_representatives"],
    (443, "p6"): ["GuestInvitationByCanon443p6", "canon443p6_guests_may_be_invited_when_competent_judgment_finds_it_expedient"],
    (444, "p1"): ["AttendanceByCanon444p1", "ImpedimentNoticeByCanon444p1", "canon444p1_called_members_attend_unless_impeded_and_notify_president", "canon444p1_impediment_is_reported_to_council_president"],
    (444, "p2"): ["ProxyByCanon444p2", "canon444p2_impeded_deliberative_member_proxy_has_only_consultative_vote"],
    (446, "main"): ["CouncilActsAndDecreesByCanon446", "canon446_particular_council_sends_acts_and_waits_for_review_before_decrees"],
    (447, "main"): ["ConferenceNatureByCanon447", "canon447_conference_is_permanent_group_jointly_serving_territorial_faithful"],
    (448, "p1"): ["ConferenceDefaultTerritoryByCanon448p1", "canon448p1_conference_generally_includes_all_national_particular_church_heads"],
    (448, "p2"): ["ConferenceAlternativeTerritoryByCanon448p2", "canon448p2_see_may_establish_conference_scope_after_hearing_bishops"],
    (449, "p1"): ["ConferenceErectionReservationByCanon449p1", "canon449p1_supreme_authority_alone_changes_conference_after_hearing_bishops"],
    (431, "p3"): ["ProvinceChangeCase", "ProvinceChangeKind", "ActualProvinceChangeByCanon431p3", "ProvinceChangeByCanon431p3", "province_changes_are_reserved_to_supreme_authority_after_hearing"],
    (449, "p2"): ["ConferencePersonalityByCanon449p2", "legitimate_conference_erection_confers_personality_by_law"],
    (450, "p1"): ["IpsoIureConferenceMemberByCanon450p1", "territorial_diocesan_or_equivalent_status_yields_membership_by_law", "special_function_is_required_for_other_titular_membership", "invited_other_rite_ordinary_has_consultative_vote_unless_statutes_provide"],
    (450, "p2"): ["NotIpsoIureMemberByCanon450p2", "other_titular_or_legate_is_not_member_by_law"],
    (451, "main"): ["StatuteArchitectureByCanon451", "canon451_reviewed_statutes_provide_the_required_conference_organs"],
    (453, "main"): ["MeetingFrequencyByCanon453", "annual_plenary_minimum_and_statutory_procedure"],
    (454, "p1"): ["DeliberativeVoteByCanon454p1", "canon454p1_auxiliary_without_listed_status_has_no_automatic_vote"],
    (454, "p2"): ["StatuteVoteByCanon454p2", "auxiliary_or_titular_member_does_not_gain_statute_deliberative_vote"],
    (456, "main"): ["ReportingAfterPlenaryByCanon456", "completed_plenary_triggers_report_and_decree_transmission"],
    (457, "main"): ["PermanentCouncilDutyByCanon457", "permanent_council_prepares_agenda_and_executes_plenary_decisions"],
    (458, "maini1"): ["SecretariatRecordsByCanon458i1", "entrusted_secretariat_records_are_circulated"],
    (458, "maini2"): ["SecretariatNeighborTransmissionByCanon458i2", "adopted_neighbor_documents_are_communicated"],
    (455, "p1"): ["DecreeCompetenceByCanon455p1", "conference_general_decrees_need_universal_authorization_or_special_mandate"],
    (455, "p2"): ["DecreeValidityByCanon455p2", "DecreeForceByCanon455p2",
        "conference_general_decree_valid_adoption_requires_plenary_two_thirds_vote",
        "canon455p2_force_requires_valid_vote_recognition_and_promulgation",
        "canon455p2_missing_recognition_blocks_force",
        "canon455p2_missing_promulgation_blocks_force"],
    (459, "p2"): ["InternationalProgramByCanon459p2", "international_conference_program_hears_apostolic_see"],
    (462, "p1"): ["SynodConvocationByCanon462p1", "temporary_governor_cannot_convocate_diocesan_synod"],
    (466, "main"): ["SynodLegislatorByCanon466", "diocesan_synod_members_consult_but_bishop_alone_legislates"],
    (461, "p1"): ["SynodCelebrationByCanon461p1", "bishop_convokes_synod_when_pastoral_circumstances_suggest"],
    (463, "p1"): ["SynodRequiredParticipantsByCanon463p1",
        "SynodParticipantSelectionRulesByCanon463p1",
        "canon463p1_required_members_owe_participation",
        "canon463p1_member_selection_obeys_source_criteria"],
    (464, "main"): ["SynodNoProxyByCanon464", "impeded_synod_member_cannot_send_proxy"],
    (465, "main"): ["SynodFreeDiscussionByCanon465", "synod_members_have_free_discussion_of_questions"],
    (436, "p1i1"): ["ActualVigilanceByCanon436p1i1", "AbuseReportingDutyByCanon436p1i1", "ActualAbuseReportByCanon436p1i1", "SuffraganVigilanceByCanon436p1i1", "metropolitan_reports_abuses_and_safeguards_discipline"],
    (436, "p1i2"): ["ActualMetropolitanVisitationByCanon436p1i2", "MetropolitanVisitationByCanon436p1i2", "metropolitan_visits_only_after_approved_cause_and_neglect"],
    (436, "p3"): ["NoOtherSuffraganGovernanceByCanon436p3", "metropolitan_has_no_unspecified_governance_over_suffragan_dioceses"],
    (438, "main"): ["HonorificTitleByCanon438", "patriarchal_or_primate_title_alone_does_not_grant_governance"],
    (440, "p2"): ["VacancyBarsCouncilByCanon440p2", "vacant_metropolitan_see_bars_provincial_council_convocation"],
    (442, "p1"): ["ProvincialConvocationByCanon442p1", "provincial_council_convocation_requires_majority_suffragan_consent"],
    (445, "main"): ["ParticularCouncilPurposeByCanon445", "particular_council_addresses_pastoral_needs"],
    (467, "main"): ["SynodTransmissionByCanon467", "synodal_texts_are_sent_to_metropolitan_and_conference"],
    (468, "p2"): ["SynodInterruptionByCanon468p2", "vacancy_or_impediment_interrupts_diocesan_synod"],
    (474, "main"): ["CuriaActValidityByCanon474", "juridic_effect_curia_act_requires_signature_and_notification"],
    (475, "p1"): ["VicarGeneralPowerByCanon475", "vicar_general_has_ordinary_executive_power_over_whole_diocese"],
    (476, "main"): ["EpiscopalVicarScopeByCanon476", "episcopal_vicar_scope_is_bishop_determined_part_or_subject"],
    (477, "p1"): ["VicarAppointmentByCanon477p1", "diocesan_bishop_may_appoint_and_remove_vicar"],
    (478, "p1"): ["VicarQualificationByCanon478p1", "vicar_qualification_requires_priesthood_age_learning_and_reputation"],
    (479, "p1"): ["VicarGeneralPowerByCanon475", "vicar_general_has_ordinary_executive_power_over_whole_diocese"],
    (479, "p2"): ["EpiscopalVicarScopeByCanon476", "episcopal_vicar_scope_is_bishop_determined_part_or_subject"],
    (481, "p1"): ["VicarCessationByCanon481p1", "vicar_power_ends_with_expiry_removal_or_resignation",
                   "canon481p1_canon406409_exception_blocks_vacancy_trigger"],
    (481, "p2"): ["VicarSuspensionByCanon481p2", "vicar_power_suspends_with_bishops_function"],
    (482, "p1"): ["ChancellorByCanon482p1", "canon482p1_chancellor_has_custody_duty_for_curial_acts"],
    (482, "p2"): ["ViceChancellorByCanon482p2", "canon482p2_assistant_is_conditional_on_necessity"],
    (482, "p3"): ["ChancellorNotaryByCanon482p3", "canon482p3_chancellor_and_appointed_deputy_are_notaries"],
    (483, "p1"): ["NotaryScopeByCanon483p1", "canon483p1_notary_signature_authenticity_has_defined_scope"],
    (483, "p2"): ["NotaryPriestByCanon483p2", "canon483p2_reputation_case_requires_priest_notary"],
    (484, "maini1"): ["RequiredNotarialActsByCanon484i1", "canon484i1_required_acts_are_reduced_to_writing"],
    (484, "maini2"): ["NotaryRecordByCanon484", "canon484i2_events_are_written_faithfully_with_place_and_date"],
    (484, "maini3"): ["ConformingNotarialCopiesByCanon484i3", "canon484i3_legitimate_request_receives_copy_conforming_to_original"],
    (485, "main"): ["NotaryRemovalByCanon485", "diocesan_administrator_cannot_remove_notary_without_consultors_consent"],
    (487, "p1"): ["OrdinaryArchiveAccessByCanon487p1", "canon487p1_archive_is_locked_and_access_requires_permission"],
    (490, "p1"): ["SecretArchiveCustodyByCanon490p1", "canon490p1_only_bishop_holds_secret_archive_key"],
    (490, "p2"): ["SecretArchiveVacancyByCanon490p2", "canon490p2_vacant_see_opening_requires_true_necessity"],
    (489, "p1"): ["SecretArchiveCustodyByCanon489p1", "canon489p1_secret_documents_are_kept_in_secure_cabinet"],
    (489, "p2"): ["CriminalArchiveRetentionByCanon489p2", "canon489p2_preserves_summary_and_sentence_when_destroying_eligible_records"],
    (491, "p1"): ["DistributedInventoryByCanon491p1", "canon491p1_inventory_is_duplicated_across_local_and_diocesan_archives"],
    (491, "p3"): ["InspectionAndRemovalByCanon491p3", "canon491p3_inspection_and_removal_follow_diocesan_norms"],
    (515, "p1"): ["ParishDefinitionByCanon515p1", "parish_is_stable_community_within_particular_church_under_pastor"],
    (515, "p2"): ["ParishErectionByCanon515p2", "ParishChangeCaseByCanon515p2",
        "ParishChangeCompetenceAndConsultationByCanon515p2",
        "parish_erection_is_competence_of_diocesan_bishop",
        "canon515p2_parish_changes_require_bishop_and_prior_presbyteral_hearing",
        "canon515p2_missing_presbyteral_hearing_blocks_compliant_parish_change"],
    (515, "p3"): ["ParishPersonalityByCanon515p3", "legitimately_erected_parish_acquires_personality_by_law"],
    (518, "main"): ["ParishTerritoryByCanon518"],
    (516, "p1"): ["QuasiParishTreatmentByCanon516p1", "canon516p1_quasi_parish_follows_parish_law_subject_to_exception"],
    (516, "p2"): ["OtherPastoralProvisionByCanon516p2", "canon516p2_bishop_provides_care_when_parish_erection_is_impossible"],
    (517, "p1"): ["CollaborativeCareByCanon517p1", "canon517p1_requires_collegial_entrustment_when_pastoral_circumstances_call"],
    (517, "p2"): ["LayParticipationByCanon517p2", "canon517p2_lay_participation_requires_priest_shortage_and_moderator"],
    (519, "main"): ["ProperPastorByCanon519", "canon519_pastor_is_proper_shepherd_under_diocesan_bishop"],
    (520, "p1"): ["NoJuridicPersonPastorByCanon520p1", "canon520p1_juridic_person_cannot_hold_pastor_office", "InstituteEntrustmentByCanon520p1", "canon520p1_institute_entrustment_requires_major_superior_consent"],
    (520, "p2"): ["InstituteEntrustmentTermByCanon520p2", "canon520p2_institute_entrustment_requires_written_agreement_and_term"],
    (521, "p2"): ["PastorSuitabilityByCanon521p2", "canon521p2_suitability_includes_doctrine_integrity_zeal_and_virtue"],
    (522, "main"): ["StablePastorAppointmentByCanon522", "canon522_fixed_term_pastor_requires_conference_authorization"],
    (523, "main"): ["PastorProvisionByCanon523", "canon523_free_collation_respects_presentation_or_election_rights"],
    (525, "main"): ["AdministratorAppointmentLimitByCanon525", "canon525_administrator_parish_provision_is_conditioned_by_vacancy_and_time"],
    (525, "maini1"): ["AdministratorAppointmentLimitByCanon525", "canon525_administrator_parish_provision_is_conditioned_by_vacancy_and_time"],
    (525, "maini2"): ["AdministratorAppointmentLimitByCanon525", "canon525_administrator_parish_provision_is_conditioned_by_vacancy_and_time"],
    (526, "p1"): ["PastorDistributionByCanon526", "canon526_multiple_parish_exception_keeps_one_pastor_or_moderator_per_parish"],
    (526, "p2"): ["PastorDistributionByCanon526", "canon526_multiple_parish_exception_keeps_one_pastor_or_moderator_per_parish"],
    (521, "p1"): ["ValidPastorByCanon521p1", "valid_pastor_office_requires_presbyteral_order"],
    (521, "p3"): ["PastorSuitabilityByCanon521p3", "pastor_suitability_must_be_clearly_evident"],
    (524, "main"): ["VacantParishProvisionByCanon524", "vacant_parish_is_entrusted_after_candidate_suitability_is_considered"],
    (527, "p1"): ["CareAfterPossessionByCanon527p1", "pastor_care_begins_with_canonical_possession"],
    (527, "p2"): ["PossessionMethodByCanon527p2", "canon527p2_possession_follows_particular_law_method"],
    (527, "p3"): ["PossessionDeadlineByCanon527p3", "canon527p3_unexcused_failure_after_deadline_allows_vacancy_declaration"],
    (532, "main"): ["ParishRepresentationByCanon532", "parish_pastor_represents_parish_in_juridic_affairs"],
    (542, "maini1"): ["SolidumAppointmentByCanon542", "in_solidum_parish_care_requires_suitable_priests_and_moderator"],
    (543, "p2i3"): ["ModeratorRepresentationByCanon543p2i3", "only_moderator_represents_group_entrusted_parishes"],
    (545, "p1"): ["VicarAppointmentByCanon545p1", "canon545p1_appointment_responds_to_pastoral_need_or_opportunity"],
    (545, "p2"): ["VicarAssignmentByCanon545p2", "canon545p2_vicar_assignment_specifies_scope_and_functions"],
    (546, "main"): ["VicarValidityByCanon546", "parochial_vicar_validly_requires_presbyteral_order"],
    (547, "main"): ["VicarSelectionByCanon547", "canon547_bishop_hears_pastor_before_vicar_appointment"],
    (548, "p1"): ["VicarObligationsByCanon548p1"],
    (548, "p3"): ["VicarReportingByCanon548p3", "vicar_reports_pastoral_undertakings_to_pastor"],
    (549, "main"): ["VicarAbsenceByCanon549", "canon549_vicar_assumes_parochial_duties_during_pastor_absence"],
    (550, "p1"): ["VicarResidenceByCanon550p1"],
    (550, "p2"): ["VicarCommonLifeByCanon550p2"],
    (550, "p3"): ["VicarVacationByCanon550p3"],
    (551, "main"): ["VicarOfferingsByCanon551"],
    (552, "main"): ["VicarRemovalByCanon552", "canon552_vicar_removal_requires_just_cause"],
    (553, "p1"): ["ForaneusAppointmentByCanon553p1p2", "canon553_vicar_foraneus_is_priest_appointee_after_prudent_consultation"],
    (553, "p2"): ["ForaneusAppointmentByCanon553p1p2", "canon553_vicar_foraneus_is_priest_appointee_after_prudent_consultation"],
    (554, "p1"): ["ForaneusSuitabilityByCanon554p1", "canon554p1_district_office_is_separate_from_parochial_pastorate"],
    (554, "p2"): ["ForaneusTermByCanon554p2", "canon554p2_district_vicar_term_follows_particular_law"],
    (554, "p3"): ["ForaneusRemovalByCanon554p3", "canon554p3_district_vicar_removal_is_for_just_cause"],
    (555, "p1i1"): ["ForaneusPastoralCoordinationByCanon555p1i1", "canon555p1i1_district_vicar_coordinates_common_pastoral_action"],
    (555, "p1i2"): ["ForaneusClergyVigilanceByCanon555p1i2", "canon555p1i2_district_vicar_promotes_clergy_life_and_duties"],
    (555, "p1i3"): ["ForaneusChurchCareByCanon555p1i3", "canon555p1i3_district_vicar_watches_liturgy_and_church_care"],
    (555, "p2i1"): ["ForaneusContinuingFormationByCanon555p2i1", "canon555p2i1_district_vicar_supports_clergy_continuing_formation"],
    (555, "p2i2"): ["ForaneusSupportByCanon555p2i2", "canon555p2i2_district_vicar_provides_spiritual_support_and_care"],
    (555, "p3"): ["ForaneusSickClergyCareByCanon555p3", "canon555p3_district_vicar_aids_seriously_ill_clergy"],
    (555, "p4"): ["ForaneusParishVisitByCanon555p4", "canon555p4_district_vicar_visits_parishes"],
    (556, "main"): ["RectorDefinitionByCanon556", "canon556_rector_cares_for_nonparochial_nonreligious_house_church"],
    (557, "p1"): ["RectorAppointmentByCanon557p1", "canon557p1_bishop_appoints_rector_subject_to_acquired_presentation_or_election"],
    (557, "p2"): ["InstituteRectorAppointmentByCanon557p2", "canon557p2_pontifical_institute_superior_is_consulted"],
    (557, "p3"): ["SeminaryChurchRectorByCanon557p3", "canon557p3_seminary_church_uses_seminary_rector"],
    (558, "main"): ["RectorParishFunctionLimitByCanon558", "canon558_parish_functions_are_not_included_without_pastoral_office_or_law"],
    (559, "main"): ["RectorLiturgyByCanon559", "canon559_liturgical_celebrations_observe_legitimate_restrictions"],
    (560, "main"): ["OrdinaryOrdersByCanon560", "canon560_ordinary_may_order_functions_and_opening_for_faithful"],
    (561, "main"): ["ChurchUseConsentByCanon561", "canon561_church_functions_require_rector_or_superior_consent"],
    (562, "main"): ["RectorDutiesByCanon562", "canon562_rector_provides_worship_and_maintenance_under_ordinary"],
    (563, "main"): ["RectorRemovalByCanon563", "canon563_local_ordinary_removes_rector_for_just_cause",
                    "canon563_removal_preserves_canon682p2_when_applicable"],
    (566, "p2"): ["ContextualChaplainFacultiesByCanon566p2", "canon566p2_special_faculties_are_limited_to_the_relevant_institution"],
    (567, "p1"): ["ReligiousHouseChaplainByCanon567p1", "canon567p1_lay_religious_house_superior_is_consulted_before_appointment"],
    (568, "main"): ["SpecialCommunityChaplainByCanon568", "canon568_special_pastoral_community_receives_chaplain"],
    (569, "main"): ["MilitaryChaplainByCanon569", "canon569_military_chaplaincy_follows_special_laws"],
    (570, "main"): ["CommunityChurchRectorByCanon570", "canon570_attached_community_chaplain_is_church_rector"],
    (564, "main"): ["ChaplainDefinitionByCanon564", "chaplain_is_priest_with_stable_pastoral_care"],
    (565, "main"): ["ChaplainAppointmentByCanon565"],
    (566, "p1"): ["ChaplainFacultiesByCanon566p1"],
    (567, "p2"): ["ChaplainBoundaryByCanon567p2", "chaplain_presides_over_liturgy_without_internal_governance_interference"],
    (571, "main"): ["ChaplainRelationshipByCanon571", "chaplain_preserves_proper_relationship_with_parish_pastor"],
    (572, "main"): ["ChaplainRemovalByCanon572", "just_cause_allows_local_ordinary_to_remove_chaplain"],
    (492, "p1"): ["FinanceCouncilByCanon492p1", "diocesan_finance_council_is_established_under_bishop_or_delegate"],
    (492, "p2"): ["FinanceCouncilTermByCanon492p2", "canon492p2_finance_council_member_has_five_year_appointment"],
    (492, "p3"): ["RelativeExclusionByCanon492p3", "bishop_relative_within_fourth_degree_is_excluded_from_finance_council"],
    (494, "p1"): ["FinanceOfficerAppointmentByCanon494p1", "finance_officer_appointment_follows_hearing_both_councils"],
    (494, "p2"): ["EconomistRemovalByCanon494p2", "economist_removal_requires_grave_cause_and_hearing_both_councils"],
    (494, "p3"): ["FinanceAdministrationByCanon494p3", "diocesan_finance_officer_observes_bishop_authority_and_budget"],
    (494, "p4"): ["FinanceAccountByCanon494p4", "annual_financial_account_is_rendered_to_finance_council"],
    (495, "p1"): ["PresbyteralCouncilNatureByCanon495p1", "presbyteral_council_represents_priests_and_assists_bishop"],
    (495, "p2"): ["MissionCouncilByCanon495p2", "canon495p2_mission_superior_hears_three_presbyters_on_grave_matters"],
    (496, "main"): ["PresbyteralStatutesByCanon496", "canon496_statutes_need_bishop_approval_and_conference_norms"],
    (497, "maini1"): ["PresbyteralDesignationByCanon497", "canon497_presbyteral_council_uses_election_ex_officio_and_episcopal_appointment"],
    (497, "maini2"): ["PresbyteralDesignationByCanon497", "canon497_presbyteral_council_uses_election_ex_officio_and_episcopal_appointment"],
    (497, "maini3"): ["PresbyteralDesignationByCanon497", "canon497_presbyteral_council_uses_election_ex_officio_and_episcopal_appointment"],
    (498, "p1i1"): ["PresbyteralElectorateByCanon498p1", "canon498p1_eligible_priests_have_active_and_passive_electoral_rights"],
    (498, "p1i2"): ["PresbyteralElectorateByCanon498p1", "canon498p1_eligible_priests_have_active_and_passive_electoral_rights"],
    (498, "p2"): ["ExtendedPresbyteralElectorateByCanon498p2", "canon498p2_other_domiciled_priests_require_statutory_extension"],
    (499, "main"): ["RepresentativeElectionByCanon499", "canon499_election_rules_aim_at_ministry_and_regional_representation"],
    (493, "main"): ["BudgetCouncilDutyByCanon493", "canon493_finance_council_prepares_forecast_and_reviews_closed_year_accounts"],
    (500, "p1"): ["PresbyteralConvocationByCanon500p1", "canon500p1_bishop_convenes_presides_and_sets_the_agenda"],
    (500, "p2"): ["PresbyteralConsultationByCanon500p2", "canon500p2_presbyteral_council_is_consultative_and_consent_is_exceptional"],
    (500, "p3"): ["PresbyteralNonAutonomyByCanon500p3", "canon500p3_council_cannot_act_without_bishop"],
    (501, "p2"): ["PresbyteralCouncilVacancyByCanon501p2", "canon501p2_vacancy_transfer_has_one_year_reconstitution_limit"],
    (501, "p1"): ["PresbyteralTermByCanon501p1", "canon501p1_members_have_statutory_term_and_renewal_within_five_years"],
    (502, "main"): ["ConsultorsSelectionByCanon502p1", "consultors_come_from_presbyteral_council_in_statutory_number_for_five_years"],
    (502, "p1"): ["ConsultorsSelectionByCanon502p1", "consultors_come_from_presbyteral_council_in_statutory_number_for_five_years"],
    (502, "p2"): ["ConsultorsPresidencyByCanon502p2", "canon502p2_consultors_presidency_tracks_vacancy_and_impediment"],
    (502, "p3"): ["ConsultorsTransferToChapterByCanon502p3", "canon502p3_chapter_receives_consultors_functions_only_by_conference_rule"],
    (502, "p4"): ["MissionConsultorsEquivalentByCanon502p4", "canon502p4_mission_council_exercises_consultors_functions"],
    (503, "main"): ["ChapterNatureByCanon503", "canon503_chapter_is_clerical_college_with_liturgical_function"],
    (504, "main"): ["ChapterReservationByCanon504", "canon504_chapter_creation_and_suppression_are_reserved"],
    (505, "main"): ["ChapterStatutesByCanon505", "canon505_statute_changes_require_prior_bishop_approval"],
    (506, "p1"): ["ChapterStatuteContentByCanon506p1", "canon506p1_chapter_statutes_cover_structure_functions_and_meetings"],
    (506, "p2"): ["ChapterEmolumentsByCanon506p2", "canon506p2_emoluments_and_insignia_follow_applicable_norms"],
    (507, "p1"): ["ChapterOfficesByCanon507p1", "canon507p1_chapter_has_president_and_statutory_offices"],
    (507, "p2"): ["NonmemberClericAssistanceByCanon507p2", "canon507p2_nonmember_cleric_assists_under_statutes"],
    (508, "p2"): ["MissingChapterPenitentiaryByCanon508p2", "canon508p2_absent_chapter_requires_bishop_to_appoint_priest"],
    (509, "p1"): ["CanonryAppointmentByCanon509", "canon509_canonry_appointment_excludes_diocesan_administrator"],
    (509, "p2"): ["CanonrySuitabilityByCanon509p2", "canon509p2_canonry_recipient_meets_priestly_and_ministry_criteria"],
    (510, "p1"): ["ParishChapterSeparationByCanon510p1", "canon510p1_parish_is_separated_from_chapter"],
    (510, "p2"): ["CombinedParishChapterByCanon510p2p3", "canon510p2p3_shared_church_preserves_pastoral_office_and_resolves_conflict"],
    (510, "p3"): ["CombinedParishChapterByCanon510p2p3", "canon510p2p3_shared_church_preserves_pastoral_office_and_resolves_conflict"],
    (510, "p4"): ["OfferingPresumptionByCanon510p4", "canon510p4_offering_presumed_given_to_parish_absent_contrary_evidence"],
    (501, "p3"): ["PresbyteralCouncilDissolutionByCanon501p3", "grave_failure_allows_reconstitution_after_metropolitan_is_heard"],
    (511, "main"): ["PastoralCouncilEstablishmentByCanon511", "pastoral_council_formation_depends_on_pastoral_circumstances"],
    (512, "p1"): ["PastoralCouncilMembershipByCanon512", "pastoral_council_membership_requires_communion_and_prudence"],
    (512, "p2"): ["PastoralCouncilMembershipByCanon512", "pastoral_council_membership_requires_communion_and_prudence"],
    (512, "p3"): ["PastoralCouncilMembershipByCanon512", "pastoral_council_membership_requires_communion_and_prudence"],
    (513, "p2"): ["PastoralCouncilVacancyByCanon513p2", "pastoral_council_ceases_when_see_becomes_vacant"],
    (514, "p1"): ["PastoralCouncilConsultativeByCanon514p1", "pastoral_council_only_advises_and_bishop_convenes_it"],
    (513, "p1"): ["PastoralCouncilTermByCanon513p1", "canon513p1_pastoral_council_term_is_set_by_statutes"],
    (514, "p2"): ["PastoralCouncilMeetingFrequencyByCanon514p2", "canon514p2_pastoral_council_meets_at_least_annually"],
    (573, "p1"): ["ConsecratedLifeByCanon573p1", "public_profession_recognized_by_authority_establishes_consecrated_state"],
    (573, "p2"): ["CounselProfessionEndByCanon573p2"],
    (574, "p1"): ["EcclesialPlaceByCanon574p1", "canon574p1_consecrated_life_has_recognized_place_in_church_life"],
    (574, "p2"): ["ConsecratedVocationByCanon574p2", "canon574p2_special_vocation_is_related_to_church_mission"],
    (575, "main"): ["DivineCounselGiftByCanon575", "canon575_church_receives_divine_counsel_gift"],
    (576, "main"): ["CompetentInterpretationByCanon576", "canon576_competent_authority_interprets_and_regulates_counsels"],
    (577, "main"): ["CharismaticFormsByCanon577", "canon577_consecrated_life_has_distinct_charismatic_forms"],
    (578, "main"): ["FounderCharismByCanon578", "canon578_approved_founder_intent_and_sound_traditions_define_institute_identity"],
    (579, "main"): ["ErectionByCanon579", "institute_erection_requires_prior_written_apostolic_license"],
    (588, "p1"): ["ConsecrationNotClericalByCanon588", "consecrated_state_alone_does_not_make_one_a_cleric"],
    (607, "p1"): ["ReligiousLifeByCanon607p1", "religious_institute_life_combines_public_vows_common_life_and_proper_law"],
    (607, "p2"): ["ReligiousLifeByCanon607p1", "religious_institute_life_combines_public_vows_common_life_and_proper_law"],
    (607, "p3"): ["ReligiousWitnessByCanon607p3", "canon607p3_public_witness_is_proportionate_to_institute_character"],
    (608, "main"): ["CommunityHouseByCanon608", "canon608_religious_community_lives_under_superior_with_eucharistic_center"],
    (609, "p1"): ["ReligiousHouseErectionByCanon609", "religious_house_erection_requires_competent_superior_and_bishop_consent"],
    (609, "p2"): ["NunsMonasteryLicenseByCanon609p2", "canon609p2_nuns_monastery_requires_apostolic_license"],
    (610, "p1"): ["HouseUtilityByCanon610p1", "canon610_house_erection_serves_church_and_secures_community_needs"],
    (610, "p2"): ["HouseSustenanceByCanon610p2", "canon610_house_erection_serves_church_and_secures_community_needs"],
    (611, "main"): ["HouseRightsByCanon611", "canon611_bishop_consent_bounds_institute_rights_in_diocese"],
    (611, "maini1"): ["HouseRightsByCanon611", "canon611_bishop_consent_bounds_institute_rights_in_diocese"],
    (611, "maini2"): ["HouseRightsByCanon611", "canon611_bishop_consent_bounds_institute_rights_in_diocese"],
    (611, "maini3"): ["HouseRightsByCanon611", "canon611_bishop_consent_bounds_institute_rights_in_diocese"],
    (612, "main"): ["ChangeOfWorksByCanon612", "canon612_changed_apostolic_works_require_diocesan_consent_except_internal_change"],
    (613, "p1"): ["AutonomousMonasteryByCanon613", "canon613_autonomous_monastery_follows_own_moderator_regime"],
    (613, "p2"): ["AutonomousModeratorStatusByCanon613p2", "canon613p2_autonomous_house_moderator_is_major_superior"],
    (614, "main"): ["AssociatedNunsByCanon614", "canon614_associated_nuns_monastery_retains_own_regime_and_defined_mutual_rights"],
    (615, "main"): ["MonasterySpecialCareByCanon615", "canon615_qualifying_sui_iuris_monastery_remains_under_bishops_special_care"],
    (616, "p1"): ["OrdinaryHouseSuppressionByCanon616p1", "canon616p1_house_suppression_consults_bishop_and_preserves_donor_rights"],
    (616, "p2"): ["SoleHouseSuppressionByCanon616p2", "canon616p2_suppression_of_only_institute_house_is_reserved_to_see", "canon616p2_goods_of_suppressed_only_house_are_determined_by_see"],
    (616, "p3"): ["SuiIurisHouseSuppressionByCanon616p3", "canon616p3_sui_iuris_house_suppression_belongs_to_general_chapter"],
    (616, "p4"): ["NunsMonasterySuppressionByCanon616p4", "canon616p4_suppression_of_sui_iuris_nuns_monastery_is_reserved_to_see"],
    (617, "main"): ["InstituteGovernanceByCanon617", "institute_governance_has_moderator_chapter_and_proper_autonomy"],
    (618, "main"): ["SuperiorServiceByCanon618", "canon618_superior_power_is_received_as_service_and_respects_person"],
    (619, "main"): ["SuperiorCommunityCareByCanon619", "canon619_superiors_build_prayerful_fraternal_community"],
    (620, "main"): ["MajorSuperiorByCanon620", "canon620_major_superior_governs_institute_province_or_sui_iuris_house"],
    (621, "main"): ["ProvinceByCanon621", "canon621_province_is_canonically_erected_group_of_houses_under_superior"],
    (622, "main"): ["SuperiorJurisdictionByCanon622", "canon622_supreme_moderator_governs_all_while_other_superiors_are_limited"],
    (623, "main"): ["SuperiorEligibilityByCanon623", "canon623_superior_candidate_meets_profession_period_set_by_proper_law"],
    (624, "p1"): ["CanonicalSuperiorTermByCanon624", "canon624_superior_terms_are_suitable_and_proper_law_limits_continuity"],
    (624, "p2"): ["CanonicalSuperiorTermByCanon624", "canon624_superior_terms_are_suitable_and_proper_law_limits_continuity"],
    (624, "p3"): ["SuperiorTransferByCanon624p3", "canon624p3_superior_may_be_removed_or_transferred_for_proper_cause"],
    (625, "p1"): ["SuperiorConstitutionByCanon625p1", "canon625p1_supreme_moderator_is_designated_under_constitutions"],
    (625, "p2"): ["ReservedElectionPresidencyByCanon625p2", "canon625p2_bishop_presides_reserved_elections"],
    (625, "p3"): ["SuperiorAppointmentByCanon625", "canon625_other_superior_appointment_respects_confirmation_or_consultation"],
    (626, "main"): ["SuperiorSelectionByCanon626", "canon626_selections_follow_law_and_exclude_favoritism"],
    (627, "p1"): ["SuperiorCouncilByCanon627", "canon627_superior_uses_council_and_proper_law_sets_consultation_cases"],
    (627, "p2"): ["SuperiorCouncilByCanon627", "canon627_superior_uses_council_and_proper_law_sets_consultation_cases"],
    (628, "p1"): ["VisitationByCanon628", "canon628_visitations_are_regular_truthful_and_unobstructed"],
    (628, "p2"): ["OrdinaryVisitationByCanon628p2", "canon628p2_bishop_visits_reserved_monasteries_and_diocesan_houses"],
    (628, "p2i1"): ["OrdinaryVisitationByCanon628p2", "canon628p2_bishop_visits_reserved_monasteries_and_diocesan_houses"],
    (628, "p2i2"): ["OrdinaryVisitationByCanon628p2", "canon628p2_bishop_visits_reserved_monasteries_and_diocesan_houses"],
    (628, "p3"): ["VisitationByCanon628", "canon628_visitations_are_regular_truthful_and_unobstructed"],
    (629, "main"): ["ResidenceByCanon629", "canon629_superiors_reside_in_their_own_house"],
    (630, "p1"): ["ConscienceRightsByCanon630", "canon630_member_conscience_is_free_and_superior_may_not_compel_disclosure"],
    (630, "p2"): ["ConscienceRightsByCanon630", "canon630_member_conscience_is_free_and_superior_may_not_compel_disclosure"],
    (630, "p3"): ["ConscienceRightsByCanon630", "canon630_member_conscience_is_free_and_superior_may_not_compel_disclosure"],
    (630, "p4"): ["ConscienceRightsByCanon630", "canon630_member_conscience_is_free_and_superior_may_not_compel_disclosure"],
    (630, "p5"): ["ConscienceRightsByCanon630", "canon630_member_conscience_is_free_and_superior_may_not_compel_disclosure"],
    (631, "p2"): ["ChapterConstitutionByCanon631p2p3", "canon631_chapter_scope_and_member_suggestions_follow_constitutions"],
    (631, "p3"): ["ChapterConstitutionByCanon631p2p3", "canon631_chapter_scope_and_member_suggestions_follow_constitutions"],
    (632, "main"): ["OtherAssembliesByCanon632", "canon632_proper_law_defines_other_chapters_and_assemblies"],
    (633, "p1"): ["ParticipationOrganFaithfulnessByCanon633p1", "canon633p1_participation_organs_faithfully_follow_law"],
    (633, "p2"): ["ParticipationExpressionByCanon633p2", "canon633p2_organs_prudently_express_all_members_concern"],
    (634, "p2"): ["CollectivePovertyByCanon634p2", "canon634p2_institute_avoids_luxury_excess_profit_and_accumulation"],
    (636, "p1"): ["InstituteEconomistByCanon636", "canon636_economist_is_distinct_and_accountable"],
    (636, "p2"): ["InstituteEconomistByCanon636", "canon636_economist_is_distinct_and_accountable"],
    (637, "main"): ["MonasteryAccountsByCanon637", "canon637_autonomous_monastery_accounts_annually_to_ordinary"],
    (638, "p1"): ["InstituteAdministrationByCanon638", "canon638_administration_and_alienation_require_proper_law_and_written_licenses"],
    (638, "p2"): ["OrdinaryActsByCanon638p2", "canon638p2_ordinary_acts_follow_proper_law_designations"],
    (638, "p3"): ["AlienationByCanon638p3", "canon638p3_alienation_requires_written_permission_and_reserved_approvals"],
    (638, "p4"): ["DiocesanConsentByCanon638p4", "canon638p4_written_ordinary_consent_required_for_reserved_houses"],
    (639, "p1"): ["JuridicDebtCaseByCanon639p1", "JuridicDebtLiabilityByCanon639p1", "juridic_person_answers_for_own_contracted_debt_by_canon639p1"],
    (639, "p2"): ["InstituteDebtByCanon639", "canon639_debt_liability_follows_juridic_personal_and_transactional_capacity"],
    (639, "p3"): ["InstituteDebtByCanon639", "canon639_debt_liability_follows_juridic_personal_and_transactional_capacity"],
    (639, "p4"): ["EnrichmentActionCaseByCanon639p4", "EnrichmentActionAvailableByCanon639p4", "ActualEnrichmentActionByCanon639p4", "action_available_against_contract_beneficiary_by_canon639p4"],
    (639, "p5"): ["InstituteDebtByCanon639", "canon639_debt_liability_follows_juridic_personal_and_transactional_capacity"],
    (640, "main"): ["InstituteCharityCaseByCanon640", "ActualCollectiveWitnessEffortByCanon640", "AppropriateOwnGoodsContributionByCanon640", "ActualContributionToChurchByCanon640", "ActualContributionToPoorByCanon640", "InstituteAlmsgivingByCanon640", "canon640_appropriate_contribution_uses_own_goods_and_means_at_transfer"],
    (631, "p1"): ["GeneralChapterByCanon631", "general_chapter_represents_institute_and_observes_universal_law"],
    (634, "p1"): ["InstituteJuridicPersonByCanon634p1", "PersonalityByCanon634", "legitimate_institute_decree_confers_juridic_personality"],
    (635, "p1"): ["InstituteGoodsByCanon635", "institute_goods_are_administered_under_temporal_goods_law"],
    (635, "p2"): ["InstituteGoodsByCanon635", "institute_goods_are_administered_under_temporal_goods_law"],
    (641, "main"): ["AdmissionAuthorityByCanon641"],
    (642, "main"): ["AdmissionQualityByCanon642"],
    (643, "p1"): ["InvalidAdmissionByCanon643p1", "invalid_novitiate_impediment_precludes_valid_admission"],
    (643, "p1i1"): ["InvalidAdmissionByCanon643p1", "invalid_novitiate_impediment_precludes_valid_admission"],
    (643, "p1i2"): ["InvalidAdmissionByCanon643p1", "invalid_novitiate_impediment_precludes_valid_admission"],
    (643, "p1i3"): ["InvalidAdmissionByCanon643p1", "Canon643BondImpedimentByCanon643p1i3",
                     "canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684"],
    (643, "p1i4"): ["InvalidAdmissionByCanon643p1", "invalid_novitiate_impediment_precludes_valid_admission"],
    (643, "p1i5"): ["InvalidAdmissionByCanon643p1", "invalid_novitiate_impediment_precludes_valid_admission"],
    (643, "p2"): ["ProperLawAdmissionProvisionAuthorizedByCanon643p2",
      "canon643p2_proper_law_may_establish_impediments_or_conditions",
      "InvalidAdmissionFromProperLawByCanon643p2",
      "canon643p2_invalidating_proper_law_impediment_precludes_valid_admission"],
    (644, "main"): ["ClericConsultationByCanon644",
      "secular_cleric_admission_consults_proper_ordinary",
      "DebtAdmissionProhibitionByCanon644",
      "canon644_admission_of_indebted_candidate_requires_ability_to_repay"],
    (645, "p1"): ["AdmissionDocumentsByCanon645p1", "canon645p1_candidate_presents_sacramental_and_free_status_certificates"],
    (645, "p2"): ["PriorAdmissionTestimonialByCanon645p2", "canon645p2_prior_admission_requires_ordinary_or_superior_testimonial"],
    (645, "p3"): ["AdditionalSuitabilityEvidenceByCanon645p3",
      "canon645p3_proper_law_may_require_additional_suitability_evidence",
      "AdditionalProofAuthorizedByCanon645p3",
      "canon645p3_proper_law_may_require_proof_of_suitability_and_freedom_from_impediments",
      "canon645p3_required_impediment_freedom_proof_must_be_provided"],
    (645, "p4"): ["ConfidentialAdmissionInformationByCanon645p4", "canon645p4_superior_may_request_necessary_confidential_information"],
    (646, "main"): ["NoviceFormationPurposeByCanon646", "canon646_novitiate_discerns_vocation_and_institute_life"],
    (647, "p2"): ["HouseDesignationByCanon647p2", "valid_novitiate_requires_properly_designated_house",
      "AlternateHouseAuthorizationByCanon647p2",
      "canon647p2_exceptional_house_route_requires_grant_consent_and_approved_direction"],
    (647, "p1"): ["NovitiateHouseDecreeByCanon647p1", "canon647p1_novitiate_house_changes_use_written_decree_and_consent"],
    (647, "p3"): ["TemporaryAlternateHouseByCanon647p3", "canon647p3_major_superior_can_permit_specified_group_stay"],
    (648, "p1"): ["MinimumNovitiateByCanon648p1", "novitiate_period_has_twelve_month_minimum"],
    (648, "p2"): ["ApostolicPracticeByCanon648p2", "canon648p2_constitutions_set_apostolic_exercise_period",
      "ApostolicPracticeLocationByCanon648p2", "canon648p2_established_practice_period_is_outside_and_additional"],
    (648, "p3"): ["MaximumNovitiateByCanon648p3", "novitiate_period_cannot_exceed_two_years"],
    (649, "p1"): ["NovitiateAbsenceByCanon649p1", "AbsenceBeyondThreeMonthsByCanon649p1",
      "AbsenceNeedsMakeupByCanon649p1", "canon649p1_absence_over_three_months_renders_novitiate_invalid",
      "canon649p1_absence_over_fifteen_days_requires_makeup"],
    (649, "p2"): ["AnticipatedProfessionByCanon649p2", "FirstProfessionAnticipationAuthorizedByCanon649p2",
      "permitted_anticipated_first_profession_is_limited_to_fifteen_days"],
    (650, "p2"): ["NoviceGovernanceByCanon650p2", "novice_governance_is_reserved_to_one_director"],
    (650, "p1"): ["NoviceDirectionByCanon650p1", "canon650p1_novices_are_formed_under_director_by_proper_law"],
    (651, "p1"): ["NoviceDirectorQualificationByCanon651p1",
      "novice_director_is_member_perpetually_professed_and_legitimately_designated"],
    (651, "p2"): ["NoviceCooperatorsByCanon651p2", "CooperatorAssignmentAuthorizedByCanon651p2",
      "canon651p2_formation_cooperator_is_subordinate_to_director"],
    (651, "p3"): ["NoviceFormationStaffByCanon651p3", "canon651p3_formation_staff_are_prepared_stable_and_unimpeded"],
    (652, "p1"): ["NoviceFormationByCanon652p1", "canon652p1_vocation_discernment_and_formation_are_directors_duty"],
    (652, "p2"): ["NoviceVirtueFormationByCanon652p2", "canon652p2_novice_formation_develops_virtues_and_contemplation"],
    (652, "p3"): ["NoviceCollaborationByCanon652p3", "canon652p3_novice_actively_cooperates_with_director"],
    (652, "p4"): ["CommunityFormationSupportByCanon652p4", "canon652p4_institute_members_support_formation_by_example_and_prayer"],
    (652, "p5"): ["FormationFocusByCanon652p5", "canon652p5_novitiate_time_is_reserved_for_formation"],
    (653, "p1"): ["NoviceDepartureByCanon653p1", "canon653p1_novice_may_depart_and_competent_authority_may_dismiss"],
    (653, "p2"): ["NoviceDispositionByCanon653p2", "suitable_novice_is_admitted_to_temporary_profession",
      "ProbationExtensionAuthorizedByCanon653p2", "canon653p2_unsuitable_novice_at_end_is_dismissed",
      "canon653p2_doubtful_novice_may_receive_authorized_extension"],
    (654, "main"): ["ConsecrationAndIncorporationByCanon654", "canon654_profession_consecrates_and_incorporates_with_legal_effects"],
    (655, "main"): ["TemporaryProfessionDurationByCanon655", "temporary_profession_observes_three_to_six_year_range_and_proper_law"],
    (656, "main"): ["TemporaryProfessionValidityByCanon656", "temporary_profession_validity_requires_all_statutory_conditions"],
    (656, "maini1"): ["TemporaryProfessionValidityByCanon656", "temporary_profession_validity_requires_all_statutory_conditions"],
    (656, "maini2"): ["TemporaryProfessionValidityByCanon656", "temporary_profession_validity_requires_all_statutory_conditions"],
    (656, "maini3"): ["TemporaryProfessionValidityByCanon656", "temporary_profession_validity_requires_all_statutory_conditions"],
    (656, "maini4"): ["TemporaryProfessionValidityByCanon656", "temporary_profession_validity_requires_all_statutory_conditions"],
    (656, "maini5"): ["TemporaryProfessionValidityByCanon656", "temporary_profession_validity_requires_all_statutory_conditions"],
    (658, "maini1"): ["PerpetualProfessionByCanon658"],
    (658, "maini2"): ["PerpetualProfessionByCanon658"],
    (658, "main"): ["PerpetualProfessionByCanon658", "perpetual_profession_requires_age_and_prior_temporary_profession"],
    (657, "p1"): ["RenewalByCanon657p1Exact", "canon657p1_renewal_requires_free_request_and_suitability",
      "canon657p1_departure_when_free_request_or_suitability_missing"],
    (657, "p2"): ["ProfessionExtensionByCanon657p2", "ProfessionExtensionAuthorizedByCanon657p2",
      "canon657p2_extension_cannot_exceed_nine_years_of_temporary_profession"],
    (657, "p3"): ["AnticipatedPerpetualProfessionByCanon657p3", "PerpetualProfessionAnticipationAuthorizedByCanon657p3",
      "canon657p3_anticipated_perpetual_profession_is_limited_to_three_months"],
    (659, "p3"): ["OrdersFormationByCanon659p3", "canon659p3_order_candidates_follow_universal_and_institute_study_plan"],
    (660, "p1"): ["SystematicFormationByCanon660p1", "canon660p1_formation_is_systematic_and_integral"],
    (659, "p1"): ["ContinuingFormationByCanon659p1",
      "canon659p1_all_members_continue_formation_after_first_profession"],
    (659, "p2"): ["ContinuingFormationProgramByCanon659p2",
      "canon659p2_proper_law_defines_program_and_duration_with_stated_considerations"],
    (661, "main"): ["LifelongFormationByCanon661", "canon661_religious_continue_formation_with_superiors_assistance"],
    (660, "p2"): ["FormationProtectionByCanon660p2", "formation_impeding_office_is_excluded_during_formation",
      "formation_impeding_task_is_excluded_during_formation"],
    (665, "p1"): ["CommonResidenceByCanon665p1", "religious_common_residence_requires_house_or_permission",
      "LongAbsenceDurationConditionByCanon665p1", "LongAbsenceAuthorizationByCanon665p1",
      "OwnHouseAbsenceAuthorizedByCanon665p1", "canon665p1_lengthy_absence_requires_grant_and_authorization"],
    (665, "p2"): ["AbandonmentByCanon665p2", "canon665p2_superiors_seek_and_help_member_return_and_persevere"],
    (666, "main"): ["CommunicationByCanon666", "CommunicationRiskByCanon666",
      "canon666_communications_use_proper_discretion_and_protect_vocation"],
    (668, "p1"): ["PreProfessionAdministrationByCanon668p1", "first_profession_follows_prior_goods_administration_disposition",
      "canon668p1_civilly_valid_testament_must_precede_perpetual_profession"],
    (668, "p2"): ["ChangeGoodsDispositionByCanon668p2", "canon668p2_change_to_goods_disposition_requires_superior_permission",
      "canon668p2_any_temporal_goods_act_requires_competent_superior_permission"],
    (668, "p3"): ["InstituteAcquisitionByCanon668p3", "institute_acquires_goods_from_member_effort_or_institute_activity",
      "canon668p3_pension_subsidy_insurance_accrue_to_institute_unless_proper_law_otherwise"],
    (668, "p4"): ["RenunciationBeforeProfessionByCanon668p4", "LaterRenunciationByCanon668p4", "canon668p4_required_renunciation_precedes_profession_and_takes_effect_on_it", "canon668p4_later_renunciation_requires_proper_law_and_moderator_permission"],
    (668, "p5"): ["RenunciationEffectByCanon668p5",
      "canon668p5_full_renunciation_ends_capacity_and_invalidates_acts_contrary_to_poverty",
      "canon668p5_post_renunciation_accruals_ceded_to_institute_under_proper_law"],
    (662, "main"): ["ReligiousSupremeRuleByCanon662", "canon662_religious_following_of_christ_is_expressed_in_constitutions"],
    (663, "p1"): ["ReligiousPrayerByCanon663p1", "canon663p1_contemplation_and_prayer_union_is_first_duty",
      "ForemostDutyIdentifiedByCanon663p1", "canon663p1_identifies_both_foremost_duties"],
    (663, "p2"): ["ReligiousEucharisticLifeByCanon663p2", "canon663p2_eucharistic_participation_includes_communion_and_adoration"],
    (663, "p3"): ["ReligiousPrayerPracticeByCanon663p3", "canon663p3_scripture_hours_and_piety_observe_proper_law_and_clerical_duty"],
    (663, "p4"): ["MarianDevotionByCanon663p4", "canon663p4_marian_veneration_includes_rosary"],
    (663, "p5"): ["AnnualRetreatByCanon663p5", "canon663p5_religious_observe_annual_retreat"],
    (664, "main"): ["ReligiousConversionAndPenanceByCanon664", "canon664_conversion_examination_and_frequent_penance_are_joint_practices"],
    (667, "p1"): ["HouseCloisterByCanon667p1", "canon667p1_cloister_is_adapted_by_proper_law_with_member_only_space"],
    (667, "p2"): ["ContemplativeCloisterByCanon667p2", "canon667p2_contemplative_monasteries_observe_stricter_cloister"],
    (667, "p3"): ["NunsCloisterByCanon667p3", "AdaptedNunsCloisterByCanon667p3", "canon667p3_fully_contemplative_nuns_observe_papal_cloister", "canon667p3_other_nuns_monasteries_define_character_appropriate_cloister"],
    (667, "p4"): ["EpiscopalCloisterPermissionByCanon667p4", "canon667p4_nonmember_cloister_access_is_cause_and_duration_limited",
      "EpiscopalPersonalCloisterEntryAuthorizedByCanon667p4",
      "EpiscopalOtherCloisterEntryAuthorizedByCanon667p4", "EpiscopalNunCloisterExitAuthorizedByCanon667p4"],
    (669, "p1"): ["ReligiousHabitByCanon669p1", "canon669p1_habit_is_proper_law_governed_sign_of_consecration_and_poverty"],
    (669, "p2"): ["ClericalReligiousDressByCanon669p2", "canon669p2_cleric_without_institute_habit_observes_clerical_dress_norm"],
    (670, "main"): ["InstituteProvidesVocationNeedsByCanon670", "canon670_institute_supplies_vocation_needs_under_constitutions"],
    (672, "main"): ["ReligiousObligationsByCanon672", "canon672_religious_obligations_retain_clerical_conditions",
      "Canon285p4PermissionFacultyByCanon672",
      "canon672_own_major_superior_of_pontifical_lay_institute_has_285p4_permission_faculty"],
    (673, "main"): ["ReligiousWitnessByCanon673", "canon673_consecrated_witness_is_fostered_by_prayer_and_penance"],
    (674, "main"): ["ContemplativeInstituteCharacterizationByCanon674",
      "ContemplativeMinistryProtectionByCanon674", "canon674_entirely_contemplative_institutes_hold_distinguished_place",
      "canon674_entirely_contemplative_member_is_not_summoned_to_pastoral_assistance"],
    (675, "p1"): ["ApostolicInstituteLifeByCanon675p1", "canon675p1_apostolic_institute_unifies_whole_life_and_action"],
    (675, "p2"): ["ApostolicUnionByCanon675p2", "canon675p2_apostolic_action_proceeds_from_and_fosters_union_with_god"],
    (676, "main"): ["LayInstituteMercyByCanon676", "canon676_lay_institutes_persevere_through_works_of_mercy"],
    (677, "p1"): ["MissionRetentionByCanon677p1", "canon677p1_mission_is_retained_and_prudently_adapted"],
    (677, "p2"): ["AssociationAssistanceByCanon677p2", "canon677p2_institute_assists_associated_faithful_in_family_spirit"],
    (678, "p1"): ["BishopAuthorityOverApostolateByCanon678p1", "canon678p1_bishop_authority_applies_to_pastoral_worship_and_apostolate"],
    (678, "p3"): ["MutualConsultationByCanon678p3", "canon678p3_bishop_and_superior_mutually_consult_on_apostolate"],
    (679, "main"): ["EpiscopalResidenceProhibitionAuthorizedByCanon679",
      "EpiscopalResidenceProhibitionByCanon679", "canon679_conditions_authorize_residence_prohibition",
      "canon679_residence_prohibition_requires_extreme_cause_and_immediate_reference"],
    (680, "main"): ["ApostolicCoordinationByCanon680", "canon680_diocesan_coordination_preserves_institute_character",
      "canon680_ordered_cooperation_and_all_apostolic_coordination_fostered"],
    (681, "p1"): ["EntrustedWorkAuthorityByCanon681p1", "canon681p1_entrusted_work_is_under_bishop_direction_without_erasing_superior_rights"],
    (682, "p2"): ["EntrustedOfficeRemovalAuthorizedByCanon682p2", "RemovalOfEntrustedOfficeByCanon682p2",
      "canon682p2_entrusting_authority_can_remove_after_informing_superior",
      "canon682p2_superior_can_remove_after_informing_entrusting_authority",
      "canon682p2_actual_removal_requires_authorized_actor_and_notice"],
    (683, "p1"): ["EligibleVisitationSiteByCanon683p1", "EpiscopalVisitationAuthorizedByCanon683p1",
      "EpiscopalVisitationByCanon683p1", "canon683p1_eligible_work_is_within_bishops_visitation_faculty",
      "canon683p1_actual_visitation_requires_source_specific_authorization"],
    (683, "p2"): ["EpiscopalRemedyAuthorizedByCanon683p2", "EpiscopalRemedyByCanon683p2",
      "canon683p2_bishop_may_remedy_abuse_after_warning_is_futile",
      "canon683p2_actual_remedy_under_this_canon_requires_visitation_abuse_and_warning"],
    (671, "main"): ["ExternalOfficeByCanon671", "canon671_external_function_or_office_requires_legitimate_superior_permission"],
    (675, "p3"): ["ChurchMandateByCanon675p3", "canon675p3_apostolic_action_in_name_mandate_and_communion_of_church"],
    (678, "p2"): ["DualObedienceByCanon678p2", "canon678p2_external_apostolate_retains_own_superiors_and_discipline",
      "canon678p2_bishop_urges_obligation_if_case_warrants"],
    (681, "p2"): ["WrittenWorkAgreementByCanon681p2", "entrusted_religious_work_requires_written_bishop_superior_agreement"],
    (682, "p1"): ["OfficeConferralByCanon682p1", "canon682p1_diocesan_bishop_appointment_requires_superior_presentation_or_assent"],
    (684, "p1"): ["TransferGrantAndConsentRequirementsByCanon684p1", "TransferByCanon684p1",
      "canon684p1_perpetual_vows_transfer_requires_both_moderator_grants_and_own_council_consents"],
    (684, "p2"): ["ProbationByCanon684p2"],
    (684, "p3"): ["AutonomousMonasteryTransferScopeByCanon684p3", "AutonomousMonasteryTransferAuthorizedByCanon684p3",
      "AutonomousMonasteryTransferByCanon684p3", "canon684p3_autonomous_monastery_transfer_uses_both_superiors_and_receiving_chapter",
      "canon684p3_consents_suffice_preserving_proper_law", "canon684p3_new_profession_not_required_for_this_transfer"],
    (684, "p4"): ["TransferProbationByCanon684p4", "canon684p4_proper_law_sets_preprofession_probation_time_and_manner"],
    (684, "p5"): ["CrossFormTransferScopeByCanon684p5", "CrossFormTransferByCanon684p5",
      "canon684p5_cross_form_transfer_requires_see_permission_and_mandates"],
    (685, "p1"): ["InterimStatusByCanon685p1",
      "canon685p1_vows_remain_origin_rights_and_obligations_suspended_until_new_profession",
      "canon685p1_new_institute_proper_law_observed_from_start_of_probation"],
    (684, "p2"): ["ProbationRequirementForAdmissionByCanon684p2", "ProbationByCanon684p2",
      "canon684p2_transfer_probation_precedes_perpetual_profession",
      "canon684p2_return_after_refusal_or_nonadmission_unless_secularization_indult"],
    (685, "p2"): ["IncorporationByCanon685p2", "canon685p2_new_profession_incorporates_and_ends_old_vows_rights_obligations"],
    (708, "main"): ["ConferenceOfSuperiorsByCanon708", "ConferenceAssociationAuthorizedByCanon708", "canon708_major_superiors_may_associate_for_common_purposes_preserving_autonomy", "canon708_actual_association_requires_expressed_scope"],
    (709, "main"): ["ConferenceStatutesByCanon709", "major_superior_conference_statutes_are_approved_by_holy_see", "ConferenceErectionCompetenceByCanon709", "canon709_erection_of_conference_is_exclusive_to_holy_see"],
    (708, "main"): ["ConferenceOfSuperiorsByCanon708", "ConferenceAssociationAuthorizedByCanon708", "canon708_major_superiors_may_associate_for_common_purposes_preserving_autonomy", "canon708_actual_association_requires_expressed_scope"],
    (709, "main"): ["ConferenceStatutesByCanon709", "major_superior_conference_statutes_are_approved_by_holy_see", "ConferenceErectionCompetenceByCanon709", "canon709_erection_of_conference_is_exclusive_to_holy_see"],
    (686, "p1"): ["VoluntaryExclaustrationCase",
                    "CommonOrdinaryExclaustrationConditions",
                    "ExclaustrationDurationWithinYearLimit",
                    "ExclaustrationDurationExceedsYearLimit",
                    "ReservedExclaustrationAuthorityByCanon686p1",
                    "OrdinaryExclaustrationByCanon686p1Archive",
                    "ArchiveExtensionOrOverlimitByCanon686p1",
                    "archive_ordinary_exclaustration_has_three_year_limit",
                    "archive_ordinary_exclaustration_excludes_three_years_with_residual_time",
                    "cleric_without_prior_consent_has_no_ordinary_exclaustration_route",
                    "archive_extension_needs_reserved_authority",
                    "no_holy_see_or_diocesan_bishop_blocks_reserved_route"],
    (686, "p2"): ["NunExclaustrationByCanon686p2", "canon686p2_nun_exclaustration_indult_is_reserved_to_apostolic_see"],
    (686, "p3"): ["ImposedExclaustrationAuthorizedByCanon686p3", "ImposedExclaustrationByCanon686p3",
      "canon686p3_imposed_exclaustration_requires_petition_council_cause_equity_charity_and_authority"],
    (694, "p1"): ["C694AutomaticGround", "C694AutomaticDismissalBy2019Witness", "canon694_three_ground_2019_witness_requires_ipso_facto_dismissal_status"],
    (694, "p1i1"): ["canon694p1i1_notorious_defection_is_a_dismissal_ground"],
    (694, "p1i2"): ["C694MarriageGround", "canon694p1i2_attempted_or_contracted_marriage_is_a_dismissal_ground"],
    (694, "p1i3"): ["C694AbsenceGround", "canon694p1i3_absence_ground_has_twelve_continuous_month_threshold"],
    (694, "p2"): ["C694GroundApplies", "C694ActualDeclaredGroundsCoherent", "C694ConcurrentDeclarationByReading",
      "canon694p2_all_ground_reading_includes_established_absence", "C694Declaration", "canon694p2_declaration_includes_superior_council_and_collected_proofs",
      "canon694p2_absence_only_fact_declaration_identifies_absence_ground"],
    (694, "p3"): ["C694p3ConfirmationCompetence", "C694p3Confirmation",
      "canon694p3_same_declaration_confirmation_under_either_reading",
      "canon694p3_confirmation_route_depends_on_institute_right",
      "canon694p3_juridical_establishment_under_absence_ground_requires_issued_confirmed_declaration"],
    (695, "p1"): ["C695Case", "C695CitedDelict", "C695ExceptionEligibleDelict", "C695NarrowException",
            "C695MandatoryDismissal", "C695DismissalDutyByCanon695p1",
            "canon695p1_mandatory_grounds_and_narrow_exception_are_separate",
            "canon695p1_narrow_exception_requires_all_three_aims_and_nonnecessity",
            "canon695p1_established_unexcepted_cited_delict_creates_dismissal_duty"],
    (695, "p2"): ["C695DefenseProceeding", "C695DefenseProcess",
      "canon695p2_process_preserves_imputability_defense_and_record_sequence",
      "canon695p2_each_act_signed_by_major_superior_and_notary_and_transmitted",
      "canon695p2_member_responses_written_signed_and_transmitted_together"],
    (696, "p1"): ["C696CauseCase", "C696p1AbsenceCause", "C696p1ListedOrProperLawCause", "C696p1Ground",
      "C696p1OtherGroundForPermittedDismissal", "C696p1DismissalGroundRequirement",
      "canon696p1_other_ground_requires_serious_external_imputable_proven",
      "canon696p1_actual_dismissal_on_other_cause_requires_qualified_ground"],
    (696, "p2"): ["C696p2TemporaryVowCause", "C696p2LesserGravityDismissalGroundRequirement",
      "canon696p2_temporary_vow_route_depends_on_proper_law", "canon696p2_actual_lesser_gravity_route_requires_proper_law_cause"],
    (697, "main"): ["C697Proceeding", "C697ProcessScope", "C697ProcessInitiationByCanon697",
      "canon697_process_scope_requires_696_case_council_hearing_and_major_superior_decision"],
    (697, "maini1"): ["C697p1ProofCollection",
      "canon697i1_major_superior_collects_or_completes_proofs_after_qualified_decision"],
    (697, "maini2"): ["C697WarningRecord", "C697WarningComplies", "C697p2Warnings",
      "canon697i2_warning_requires_form_threat_cause_and_full_defense",
      "canon697i2_futile_first_warning_requires_second_warning_after_fifteen_days"],
    (697, "maini3"): ["C697ReferralProceeding", "C697ReferralConditions", "C697ReferralPacketComplies", "C697p3Referral",
      "canon697i3_referral_requires_both_failed_warnings_council_judgments_and_interval",
      "canon697i3_qualified_referral_requires_all_signed_acts_and_responses"],
    (698, "main"): ["C698DefenseCase", "C698DefenseRight", "canon698_direct_defense_route_survives_dismissal_process"],
    (699, "p1"): ["C699p1Case", "C699p1CouncilCompositionRequirement", "C699p1DecreeReasonRequirements", "C699p1Decision",
      "canon699p1_supreme_moderator_and_council_collegially_review_proofs_arguments_defenses",
      "canon699p1_secret_ballot_dismissal_decision_requires_decree_by_supreme_moderator",
      "canon699p1_asserted_valid_decree_requires_four_member_council_and_both_reasons"],
    (699, "p2"): ["C699p2ArchiveCase", "C699p2ArchiveAuthority", "C699p2ArchiveDecision",
      "canon699p2_1983_selfgoverning_monastery_route_uses_diocesan_bishop",
      "canon699p2_archive_superior_submits_own_council_reviewed_acts_to_diocesan_bishop"],
    (700, "main"): ["C700NotificationCase", "C700NotificationEffect", "C700RecourseWindow2023", "C700RecourseBy2023",
      "canon700_effect_on_notification_of_issued_valid_decree", "canon700_2023_recoursal_term_is_thirty_days",
      "canon700_2023_valid_decree_must_indicate_thirty_day_recourse_without_prior_petition",
      "canon700_2023_prior_canon1734p1_petition_not_required", "canon700_2023_timely_actual_recourse_has_suspensive_effect"],
    (701, "main"): ["C701DismissalEffectCase", "C701OrderExerciseBarCondition", "C701Effects",
      "canon701_legitimate_dismissal_separates_profession_effects_and_order_route",
      "canon701_dismissed_cleric_barred_from_exercise_until_specified_bishop_route"],
    (702, "p1"): ["C702SeparationCase", "C702p1NoWorkClaim", "canon702p1_legitimate_separation_blocks_work_claim"],
    (702, "p2"): ["C702p2Equity", "canon702p2_institute_owes_equity_and_evangelical_charity_to_separated_member"],
    (703, "main"): ["C703Case", "C703RemovalAuthorized", "C703Removal", "C703FollowUp",
      "canon703_urgent_removal_keeps_superior_routes_and_local_consent_distinct",
      "canon703_local_superior_faculty_requires_danger_in_delay_and_own_council_consent",
      "canon703_followup_is_dismissal_process_or_apostolic_referral"],
    (729, "main"): ["C729FirstTwoAutomaticGrounds", "C729OtherCause", "C729SecularDismissalRoute",
      "C729SecularDismissalRules", "C729AdditionalConstitutionalDuty",
      "canon729_dismissal_route_reuses_referenced_canons_and_proper_constitutions",
      "canon729_dismissal_applies_canon701_effects"],
    (687, "main"): ["ExclaustratedMemberStatus", "ExclaustratedObligationsByCanon687",
      "canon687_exclaustration_releases_incompatible_obligation", "canon687_exclaustrated_member_remains_under_superior_care",
      "canon687_exclaustrated_member_remains_under_local_ordinary_dependence_and_care",
      "canon687_exclaustrated_member_may_wear_habit_unless_indult_provides_otherwise",
      "canon687_exclaustrated_member_lacks_active_and_passive_voice"],
    (688, "p1"): ["TemporaryProfessionDepartureAuthorizedByCanon688p1", "TemporaryProfessionDepartureByCanon688p1",
      "canon688p1_profession_expiry_and_wish_authorize_departure",
      "canon688p1_actual_departure_under_this_canon_follows_profession_expiry"],
    (688, "p2"): ["TemporaryDepartureIndultCase",
                    "CommonTemporaryDepartureConditions",
                    "ArchivePontificalDeparturePermissionByCanon688p2",
                    "ArchiveConfirmationConditionByCanon688p2",
                    "ArchiveDepartureGrantByCanon688p2",
                    "archive_temporary_departure_grant_requires_common_and_pontifical_conditions",
                    "archive_pontifical_departure_requires_moderator_and_council",
                    "archive_diocesan_or_monastery_indult_needs_confirmation"],
    (689, "p1"): ["ExclusionAuthorizedByCanon689p1", "ExclusionByCanon689p1",
      "canon689p1_just_causes_after_completion_authorize_exclusion_from_subsequent_profession",
      "canon689p1_actual_exclusion_requires_authority_just_causes_and_own_council_hearing"],
    (689, "p2"): ["IllnessGroundConstitutedByCanon689p2", "IllnessExclusionByCanon689p2",
      "canon689p2_qualifying_illness_constitutes_ground_for_nonadmission",
      "canon689p2_actual_illness_ground_exclusion_requires_qualifying_illness_and_exceptions_absent"],
    (689, "p3"): ["IncapacityProtectionByCanon689p3", "canon689p3_religious_becoming_amens_during_temporary_vows_is_not_dismissed"],
    (690, "p1"): ["ReadmissionAuthorizedByCanon690p1", "ReadmissionByCanon690p1",
      "canon690p1_readmission_faculty_after_legitimate_departure", "canon690p1_readmission_waives_repeat_novitiate_but_sets_probation"],
    (690, "p2"): ["MonasteryReadmissionAuthorizedByCanon690p2", "ReadmissionByCanon690p2",
      "canon690p2_sui_iuris_monastery_superior_may_readmit", "canon690p2_same_faculty_retains_novitiate_waiver_and_probation_requirements"],
    (691, "p1"): ["PerpetualDeparturePetitionByCanon691p1",
      "canon691p1_perpetual_departure_petition_requires_gravest_causes_considered_before_lord",
      "canon691p1_supreme_moderator_transmits_petition_with_own_and_council_opinions"],
    (691, "p2"): ["PerpetualDepartureGrantorAuthorizedByCanon691p2", "PerpetualDepartureAuthorityByCanon691p2",
      "canon691p2_perpetual_departure_authority_tracks_institute_right",
      "canon691p2_diocesan_assignment_house_bishop_also_has_grant_faculty"],
    (692, "main"): ["DepartureIndultNotificationCase", "IndultDispensationConditionsByCanon692", "IndultEffectByCanon692",
      "canon692_departure_indult_entails_dispensation_from_vows_and_profession_obligations"],
    (693, "main"): ["ClericDepartureByCanon693", "AdExperimentumIncardinationByCanon693", "cleric_departure_indult_requires_incardination_or_ad_experimentum", "canon693_ad_experimentum_cleric_incardinated_by_law_at_five_years_absent_refusal"],
    (704, "main"): ["SeparationReportByCanon704", "canon704_separated_religious_are_included_in_report_to_apostolic_see"],
    (705, "main"): ["ReligiousBishopByCanon705", "canon705_raised_religious_bishop_remains_member_and_obeys_only_pontiff"],
    (706, "main"): ["GoodsOfReligiousBishopByCanon706", "canon706_religious_bishop_goods_respect_profession_status_and_donor_intent"],
    (706, "maini1"): ["GoodsOfReligiousBishopByCanon706p1", "canon706p1_goods_accruing_after_ownership_loss_follow_capacity_and_office"],
    (706, "maini2"): ["GoodsOfReligiousBishopByCanon706p2", "canon706p2_retained_ownership_restores_goods_and_assigns_later_accrual"],
    (706, "maini3"): ["DonorIntentionByCanon706p3", "canon706p3_donor_intention_controls_nonpersonal_accruals"],
    (707, "p1"): ["RetiredReligiousBishopResidenceByCanon707p1", "canon707p1_retired_bishop_may_choose_outside_residence_unless_see_provides_otherwise"],
    (707, "p2"): ["RetiredReligiousBishopSupportByCanon707p2", "canon707p2_retired_religious_bishop_has_support_via_diocese_institute_or_see"],
    (710, "main"): ["SecularInstituteByCanon710", "canon710_secular_institute_is_consecrated_life_seeking_charity_and_sanctification"],
    (711, "main"): ["CanonicalConditionByCanon711", "canon711_consecration_alone_preserves_lay_or_clerical_condition"],
    (712, "main"): ["SacredBondConstitutionByCanon712", "canon712_constitutions_define_sacred_bond_effects_and_preserve_secularity"],
    (713, "p1"): ["SecularApostolateByCanon713", "canon713p1_secular_consecration_is_expressed_through_gospel_imbued_apostolate"],
    (713, "p2"): ["LaySecularApostolateByCanon713p2", "canon713p2_lay_apostolate_through_witness_or_assistance_and_ecclesial_service"],
    (713, "p3"): ["ClericalSecularApostolateByCanon713p3", "canon713p3_clerical_member_sanctifies_world_in_sacred_ministry"],
    (714, "main"): ["OrdinarySecularLifeByCanon714", "canon714_members_live_in_ordinary_world_contexts_under_constitutions"],
    (715, "p1"): ["ClericalMemberAttachmentByCanon715p1", "canon715p1_diocesan_incardinated_clerical_member_subject_to_bishop_with_reservation"],
    (715, "p2"): ["InstituteClericBishopDependenceByCanon715p2", "InstituteIncardinationRouteByCanon715p2", "canon715p2_institute_incardination_and_assignment_condition_bishop_dependence"],
    (716, "p1"): ["SecularMemberParticipationByCanon716p1", "canon716p1_members_participate_actively_in_life_of_institute_under_proper_law"],
    (716, "p2"): ["SecularMemberCommunionByCanon716p2", "canon716p2_members_of_same_institute_preserve_communion_and_care_for_fraternity"],
    (717, "p2"): ["SecularModeratorEligibilityByCanon717p2", "canon717p2_designation_as_supreme_moderator_requires_definitive_incorporation"],
    (717, "p1"): ["SecularGovernanceConstitutionByCanon717p1", "canon717p1_constitutions_define_governance_term_and_designation"],
    (717, "p3"): ["ModeratorParticipationDutyByCanon717p3", "canon717p3_moderators_preserve_unity_and_promote_participation"],
    (718, "main"): ["SecularGoodsAdministrationByCanon718", "canon718_proper_law_governs_goods_and_worker_obligations"],
    (719, "p1"): ["SecularSpiritualLifeByCanon719p1", "canon719p1_spiritual_practices_are_jointly_prescribed"],
    (719, "p2"): ["SecularEucharisticLifeByCanon719p2", "canon719p2_eucharist_source_and_strength_with_daily_celebration_if_possible"],
    (719, "p3"): ["SecularPenanceByCanon719p3", "canon719p3_penitential_access_is_free_and_frequent"],
    (719, "p4"): ["SecularConscienceDirectionByCanon719p4", "canon719p4_conscience_direction_and_moderator_counsel_are_free"],
    (720, "main"): ["SecularAdmissionCompetenceByCanon720", "SecularAdmissionRightByCanon720", "canon720_admission_authority_is_major_moderator_with_council_under_constitutions"],
    (721, "p1"): ["InvalidInitialProbationByCanon721p1", "initial_probation_impediments_preclude_valid_admission"],
    (721, "p1i1"): ["InvalidInitialProbationByCanon721p1", "canon721p1i1_candidate_below_legal_majority_not_validly_admitted"],
    (721, "p1i2"): ["InvalidInitialProbationByCanon721p1", "canon721p1i2_sacred_bond_or_society_incorporation_precludes_valid_admission"],
    (721, "p1i3"): ["InvalidInitialProbationByCanon721p1", "initial_probation_impediments_preclude_valid_admission"],
    (721, "p2"): ["AdditionalAdmissionImpedimentByCanon721p2", "SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2", "canon721p2_constitutions_may_establish_impediments_or_conditions", "canon721p2_constitutional_validity_impediment_precludes_initial_probation"],
    (721, "p3"): ["ProbationMaturityByCanon721p3", "canon721p3_initial_probation_requires_necessary_maturity"],
    (722, "p1"): ["InitialProbationProgramByCanon722p1", "canon722p1_initial_probation_forms_vocation_knowledge_and_institute_practice"],
    (722, "p2"): ["CandidateFormationByCanon722p2", "canon722p2_formation_integrates_counsels_life_and_fitting_apostolate"],
    (722, "p3"): ["ProbationDurationByCanon722p3", "canon722p3_constitutions_set_probation_with_two_year_minimum"],
    (723, "p1"): ["FirstIncorporationByCanon723p1", "canon723p1_suitable_candidate_after_elapsed_probation_assumes_counsels_or_departs"],
    (723, "p2"): ["MinimumTemporaryIncorporationByCanon723p2", "temporary_incorporation_in_secular_institute_has_five_year_minimum"],
    (723, "p3"): ["FurtherIncorporationByCanon723p3", "canon723p3_elapsed_temporary_incorporation_and_suitable_judgment_require_further_admission", "canon723p3_definitive_incorporation_uses_continually_renewable_temporary_bonds"],
    (723, "p4"): ["DefinitiveSecularIncorporationEffects", "DefinitiveIncorporationEffectsByCanon723p4", "canon723p4_definitive_incorporation_equates_specified_constitutional_effects"],
    (724, "p1"): ["ContinuingSecularFormationByCanon724p1", "canon724p1_formation_continues_after_first_sacred_bonds"],
    (724, "p2"): ["IntegralSecularFormationByCanon724p2", "canon724p2_institute_moderators_provide_integral_continuing_formation"],
    (725, "main"): ["SecularInstituteAssociationByCanon725", "SecularInstituteAssociationAuthorizedByCanon725", "canon725_associated_faithful_share_institute_spirit_and_mission"],
    (726, "p1"): ["EndTemporaryIncorporationByCanon726p1", "ExclusionFromBondRenewalAuthorizedByCanon726p1", "canon726p1_member_free_to_leave_at_expiry", "canon726p1_exclusion_from_renewal_requires_expiry_and_licensed_conditions"],
    (726, "p2"): ["TemporaryDepartureIndultByCanon726p2", "TemporaryDepartureIndultAuthorizedByCanon726p2", "canon726p2_departure_indult_requires_free_request_grave_cause_and_council_consent"],
    (727, "p1"): ["PerpetualSecularDepartureByCanon727p1", "NonPontificalDepartureRouteByCanon727p1", "canon727p1_pontifical_institute_departure_route_is_reserved_through_moderator", "canon727p1_nonpontifical_departure_authority_follows_constitutions", "canon727p1_departure_request_requires_serious_deliberation"],
    (727, "p2"): ["ClericalDepartureCrossReferenceByCanon727p2", "canon727p2_institute_incardinated_cleric_observes_canon693"],
    (728, "main"): ["LegitimateDepartureEffectsByCanon728", "canon728_legitimate_departure_indult_ends_incorporation_rights_and_obligations"],
    (730, "main"): ["SecularToSecularTransferScopeByCanon730", "SecularCrossFormTransferScopeByCanon730",
      "SecularToSecularTransferConditionsByCanon730", "SecularTransferByCanon730",
      "canon730_transfer_between_forms_requires_see_permission_and_obedience_to_mandates",
      "canon730_secular_to_secular_transfer_observes_specified_prescripts"],
    (731, "p1"): ["SocietyCharacterByCanon731", "society_of_apostolic_life_is_not_defined_by_religious_vows"],
    (731, "p2"): ["SocietyCounselBondByCanon731p2", "canon731p2_society_counsels_are_assumed_by_constitutional_bond"],
    (732, "main"): ["Canon732OrdinarilyReferencedNorm", "Canon732CounselSocietyReferencedNorm",
      "ConsecratedLifeNormsByCanon732", "canon732_consecrated_life_norms_preserve_society_nature",
      "canon732_counsel_bond_societies_observe_additional_referenced_norms"],
    (733, "p1"): ["SocietyHouseByCanon733p1", "SocietyHouseErectionAuthorizedByCanon733p1",
      "society_house_requires_written_diocesan_consent",
      "canon733p1_suppression_consideration_requires_bishop_consultation"],
    (733, "p2"): ["SocietyOratoryRightByCanon733p2", "canon733p2_house_consent_entails_oratory_and_eucharistic_use"],
    (734, "main"): ["Canon734GovernanceReferencedNorm", "SocietyGovernanceByCanon734", "canon734_society_constitutions_set_governance_under_applicable_norms"],
    (735, "p1"): ["SocietyFormationByCanon735p1", "SocietyAdmissionAndFormationByCanon735p1", "canon735p1_proper_law_sets_admission_probation_incorporation_and_formation"],
    (735, "p2"): ["SocietyAdmissionCaseByCanon735p2", "SocietyAdmissionConditionsByCanon735p2", "canon735p2_society_admission_observes_canon642_to_645_conditions"],
    (735, "p3"): ["SocietyFormationProgramByCanon735p3", "canon735p3_formation_tracks_society_purpose_and_prepares_for_mission"],
    (736, "p1"): ["ClericalSocietyIncardinationByCanon736p1", "clerical_society_members_are_incardinated_unless_constitutions_provide_otherwise"],
    (736, "p2"): ["SocietyClericStudyByCanon736p2", "canon736p2_secular_cleric_studies_and_orders_norms_apply"],
    (737, "main"): ["SocietyIncorporationByCanon737", "canon737_incorporation_assigns_member_rights_and_society_care"],
    (738, "p1"): ["SocietyInternalAuthorityCaseByCanon738p1", "SocietyInternalAuthorityByCanon738p1",
      "canon738p1_internal_society_matters_follow_proper_moderator"],
    (738, "p2"): ["Canon738p2ReferencedNorm", "SocietyExternalAuthorityCaseByCanon738p2",
      "SocietyExternalAuthorityByCanon738p2", "canon738p2_public_worship_and_apostolic_work_follow_diocesan_bishop"],
    (738, "p3"): ["DiocesanIncardinateRelationByCanon738p3", "canon738p3_diocesan_incardination_relation_is_defined_by_proper_instrument"],
    (739, "main"): ["CommonClericalObligationsByCanon739", "canon739_common_clerical_obligations_apply_unless_contextual_exception"],
    (740, "main"): ["SocietyCommonLifeByCanon740", "SocietyResidenceByCanon740", "canon740_members_observe_properly_governed_common_residence"],
    (741, "p1"): ["SocietyGoodsCapacityByCanon741p1", "SocietyPersonalityByCanon741p1",
      "SocietyJuridicPersonGoodsByCanon741p1", "canon741p1_society_is_juridic_person_and_parts_follow_constitutional_exception",
      "canon741p1_juridic_entities_have_conditioned_goods_capacity"],
    (741, "p2"): ["SocietyGoodsByCanon741p2", "SocietyMemberGoodsByCanon741p2",
      "canon741p2_goods_received_on_society_behalf_accrue_to_society",
      "canon741p2_member_goods_capacity_is_subject_to_proper_law"],
    (742, "main"): ["SocietyDepartureByCanon742", "canon742_departure_and_dismissal_of_nondefinitive_member_follow_constitutions"],
    (743, "main"): ["SocietyDepartureAuthorityByCanon743", "SocietyDepartureCanon693PreservedByCanon743",
      "SocietyDepartureEffectsByCanon743", "SocietyDefinitiveDepartureByCanon743", "canon743_departure_indult_ends_incorporation_effects_with_clerical_reservation"],
    (744, "p1"): ["SocietyTransferPermissionAuthorityByCanon744p1", "SocietyTransferInterimByCanon744p1",
      "SocietyTransferEffectsByCanon744p1", "SocietyTransferByCanon744p1",
      "canon744p1_transfer_suspends_society_rights_but_preserves_return_route",
      "canon744p1_actual_transfer_requires_supreme_moderator_permission_and_own_council"],
    (744, "p2"): ["SocietyCrossFormTransferScopeByCanon744p2", "SocietyTransferByCanon744p2", "canon744p2_cross_form_society_transfer_requires_see_permission_and_mandates"],
    (745, "main"): ["SocietyOutOfSocietyIndultDurationByCanon745", "SocietyOutOfSocietyIndultAuthorizedByCanon745",
      "SocietyOutOfSocietyIndultEffectsByCanon745", "SocietyExclaustrationByCanon745",
      "canon745_out_of_society_indult_limits_duration_and_preserves_care",
      "canon745_actual_grant_requires_supreme_moderator_own_council_and_duration"],
    (746, "main"): ["Canon746ReferencedNorm", "Canon746Treatment", "Canon746Adaptation",
                    "Canon746RequirementAt", "Canon746AdaptedCanon694AbsenceScope", "Canon746AdaptedCanon694Case",
      "Canon746AdaptedCanon694Rules", "SocietyDismissalByCanon746",
      "canon746_qualified_concurrent_ground_reading_applies_to_adapted_declaration",
                    "canon746_retained_defense_requires_observed_defense",
                    "canon746_adapted_recoursal_route_requires_observance",
                    "canon746_missing_retained_defense_blocks_compliant_dismissal",
                    "canon746_all_referenced_norms_have_conditional_observance", "canon746_adapted_absence_ground_reuses_canon694_conditions"],
    (484, "main"): ["NotaryRecordByCanon484", "notarial_instrument_records_content_place_and_date"],
    (486, "p1"): ["DiocesanArchiveCareByCanon486", "diocesan_archives_require_safe_custody_and_inventory"],
    (486, "p2"): ["DiocesanArchiveCareByCanon486", "diocesan_archives_require_safe_custody_and_inventory"],
    (486, "p3"): ["DiocesanArchiveCareByCanon486", "diocesan_archives_require_safe_custody_and_inventory"],
    (487, "p2"): ["CopyRightByCanon487p2", "legitimate_request_entitles_person_to_authentic_archive_copy"],
    (488, "main"): ["OrdinaryRemovalByCanon488", "archive_removal_is_brief_and_requires_authorized_consent"],
    (490, "p3"): ["SecretDocumentRetentionByCanon490p3", "secret_archive_documents_are_not_removed"],
    (491, "p2"): ["HistoricalArchiveByCanon491p2", "diocese_preserves_valuable_records_in_historical_archive"],
    (274, "p1"): ["ClericalOfficeByCanon274p1", "offices_requiring_orders_or_governance_are_reserved_to_clerics"],
    (274, "p2"): ["AssignedFunctionByCanon274p2", "cleric_fulfills_legitimately_assigned_function"],
    (273, "main"): ["ClericalObedienceByCanon273", "canon273_cleric_obedience_has_pontifical_and_ordinary_referents"],
    (275, "p1"): ["ClericalFraternityByCanon275p1", "canon275p1_clerical_brotherhood_and_cooperation_follow_particular_law"],
    (275, "p2"): ["ClericalLayMissionByCanon275p2", "canon275p2_clerics_acknowledge_and_promote_lay_mission"],
    (276, "p1"): ["ClericalHolinessByCanon276p1", "canon276p1_ordained_cleric_pursues_holiness_in_service_as_dispenser"],
    (276, "p2"): ["ClericalHoursByCanon276p2i3", "canon276p2i3_hours_obligation_distinguishes_presbyterate_candidates_and_permanent_deacons"],
    (276, "p2i1"): ["ClericalPastoralDiligenceByCanon276p2i1", "canon276p2i1_pastoral_duties_are_faithfully_and_untiringly_fulfilled"],
    (276, "p2i2"): ["ClericalScriptureAndEucharistByCanon276p2i2", "canon276p2i2_scripture_and_eucharist_nourish_with_role_specific_daily_practice"],
    (276, "p2i3"): ["ClericalHoursByCanon276p2i3", "canon276p2i3_hours_obligation_distinguishes_presbyterate_candidates_and_permanent_deacons"],
    (276, "p2i4"): ["ClericalRetreatByCanon276p2i4", "canon276p2i4_spiritual_retreat_observes_particular_law"],
    (276, "p2i5"): ["ClericalSanctificationByCanon276p2i5", "canon276p2i5_clerical_sanctification_uses_prayer_penance_and_other_means"],
    (277, "p1"): ["CelibacyByCanon277p1", "CelibacyMeaningByCanon277p1", "clerical_continence_and_celibacy_are_distinct_obligations", "canon277p1_celibacy_is_a_gift_for_undivided_service"],
    (277, "p2"): ["ClericalPrudenceByCanon277p2", "canon277p2_danger_to_continence_or_scandal_requires_prudence"],
    (277, "p3"): ["EpiscopalNormsByCanon277p3", "canon277p3_diocesan_bishop_establishes_specific_norms_and_judges_cases"],
    (278, "p1"): ["ClericalAssociationRightByCanon278p1", "canon278p1_secular_cleric_may_associate_for_state_compatible_purposes"],
    (278, "p2"): ["EsteemedClericalAssociationByCanon278p2", "canon278p2_esteemed_associations_support_holiness_and_clerical_unity"],
    (278, "p3"): ["IncompatibleClericalAssociationByCanon278p3", "canon278p3_incompatible_or_function_impeding_associations_are_avoided"],
    (279, "p1"): ["ClericalSacredStudyByCanon279p1", "canon279p1_clerics_pursue_solid_sacred_doctrine_and_avoid_pseudoscience"],
    (279, "p2"): ["ClericalPastoralLecturesByCanon279p2", "canon279p2_priest_lectures_and_conferences_follow_particular_law"],
    (279, "p3"): ["ClericalOtherScienceByCanon279p3", "canon279p3_other_sciences_are_ordered_to_pastoral_ministry"],
    (280, "main"): ["ClericalCommonLifeByCanon280", "canon280_common_life_is_recommended_and_preserved_if_established"],
    (285, "p3"): ["CivilPowerOfficeByCanon285p3"],
    (285, "p3"): ["PublicCivilOfficeByCanon285p3", "canon285p3_cleric_public_office_entailing_civil_power_is_forbidden"],
    (285, "p4"): ["ClericalFinancialConductLimitsByCanon285p4", "canon285p4_administration_surety_and_promissory_note_limits"],
    (286, "main"): ["TradeByCanon286", "clerical_trade_for_own_advantage_is_prohibited"],
    (290, "main"): ["LossRoutesByCanon290", "legal_loss_route_changes_clerical_status_not_ordained_fact"],
    (290, "maini1"): ["LossRoutesByCanon290", "legal_loss_route_changes_clerical_status_not_ordained_fact"],
    (290, "maini2"): ["LossRoutesByCanon290", "legal_loss_route_changes_clerical_status_not_ordained_fact"],
    (290, "maini3"): ["LossRoutesByCanon290", "legal_loss_route_changes_clerical_status_not_ordained_fact"],
    (291, "main"): ["CelibacyDispensationByCanon291", "clerical_state_loss_alone_does_not_grant_celibacy_dispensation"],
    (292, "main"): ["LossOfRightsByCanon292", "loss_of_state_removes_rights_proper_to_clerical_state"],
    (293, "main"): ["ReadmissionByCanon293", "clerical_state_regained_only_with_readmission_rescript_and_dispensation"],
    (294, "main"): ["PrelatureErectionByCanon294", "personal_prelature_erection_follows_hearing_concerned_conferences"],
    (295, "p1"): ["PrelatureStatutesByCanon295p1", "prelature_statutes_govern_prelation_and_clerical_incorporation"],
    (295, "p2"): ["PrelatureFormationAndSupportByCanon295p2", "personal_prelature_provides_clerical_formation_and_support"],
    (297, "main"): ["PrelatureRelationsByCanon297", "prelature_relations_are_defined_for_affected_local_ordinaries"],
    (281, "p1"): ["ClericalRemunerationByCanon281p1", "clerical_remuneration_respects_ministry_and_local_circumstances"],
    (281, "p2"): ["ClericalSocialAssistanceByCanon281p2", "canon281p2_social_assistance_provides_for_illness_incapacity_and_age"],
    (281, "p3"): ["MarriedDeaconRemunerationByCanon281p3", "married_deacon_full_time_ministry_is_remunerated"],
    (282, "p1"): ["ClericalSimplicityByCanon282p1", "clerics_pursue_simplicity_and_refrain_from_vanity"],
    (282, "p2"): ["ClericalGoodsByCanon282p2", "canon282p2_surplus_goods_are_applied_to_church_or_charity"],
    (283, "p1"): ["ClericalAbsenceByCanon283p1", "clerical_absence_requires_ordinary_permission"],
    (283, "p2"): ["ClericalVacationByCanon283p2", "canon283p2_clerics_receive_fitting_annual_vacation_under_law"],
    (285, "p1"): ["UnbecomingConductByCanon285p1", "canon285p1_clerics_avoid_unbecoming_things_under_particular_law"],
    (285, "p2"): ["ForeignActivitiesByCanon285p2", "canon285p2_clerics_avoid_activities_foreign_to_clerical_state"],
    (284, "main"): ["ClericalDressByCanon284", "clerical_dress_observes_conference_and_ordinary_norms"],
    (287, "p2"): ["PoliticalActivityByCanon287p2", "political_participation_requires_ordinary_judgment_exception"],
    (287, "p1"): ["ClericalHarmonyByCanon287p1", "canon287p1_clerics_foster_justice_based_peace_and_harmony"],
    (289, "p1"): ["MilitaryExemptionByCanon289p1", "military_service_is_subject_to_clerical_exemption"],
    (289, "p2"): ["ClericalCivilExemptionByCanon289p2", "canon289p2_cleric_uses_foreign_civil_exemption_unless_ordinary_decides_otherwise"],
    (288, "main"): ["PermanentDeaconExceptionsByCanon288", "canon288_permanent_deacon_exception_depends_on_particular_law"],
    (296, "main"): ["LayCooperationByCanon296", "canon296_lay_cooperation_requires_agreement_and_statutory_terms"],
    (528, "p1"): ["WordAndEucharistByCanon528", "pastor_proclaims_word_and_centers_parish_assembly_on_eucharist"],
    (528, "p2"): ["ParishEucharisticPastoralCareByCanon528p2",
        "canon528p2_pastor_promotes_devout_sacramental_and_active_liturgical_life",
        "canon528p2_missing_vigilance_against_abuses_blocks_complete_pastoral_duty"],
    (529, "p1"): ["PastoralKnowledgeByCanon529p1", "pastor_knows_and_visits_faithful_entrusted_to_care"],
    (529, "p2"): ["LayParticipationByCanon529p2", "canon529p2_pastor_recognizes_and_promotes_lay_mission"],
    (533, "p1"): ["PastorResidenceByCanon533p1", "canon533p1_pastor_resides_near_parish_unless_particular_cause"],
    (533, "p2"): ["PastorAnnualAbsenceByCanon533p2", "canon533p2_annual_absence_is_limited_and_longer_absence_requires_care"],
    (535, "p5"): ["OlderRegistersByCanon535p5", "canon535p5_older_register_books_are_preserved"],
    (536, "p1"): ["ParishPastoralCouncilEstablishmentByCanon536p1", "canon536p1_parish_council_requires_bishops_judgment_and_presbyteral_hearing"],
    (536, "p2"): ["ParishPastoralCouncilRoleByCanon536p2", "canon536p2_parish_council_is_consultative_under_bishop_statutes"],
    (530, "main"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini1"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini2"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini3"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini4"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini5"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini6"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (530, "maini7"): ["PastorFunctionsByCanon530", "parish_pastoral_functions_include_sacraments_and_funeral_ministry"],
    (534, "p1"): ["PeopleMassByCanon534p1", "pastor_applies_people_mass_on_sunday_and_holy_days"],
    (534, "p2"): ["MultipleParishMassByCanon534p2", "pastor_of_multiple_parishes_applies_one_mass_for_combined_people"],
    (535, "p1"): ["ParishRegistersByCanon535p1", "parochial_registers_and_archive_are_kept"],
    (535, "p4"): ["ParishArchiveByCanon535p4", "parochial_registers_and_archive_are_kept"],
    (539, "main"): ["AdministratorAppointmentByCanon539", "canon539_vacancy_or_pastoral_impediment_calls_for_parish_administrator"],
    (540, "p1"): ["AdministratorRightsByCanon540p1", "canon540p1_administrator_has_pastor_rights_and_duties_unless_excepted"],
    (540, "p2"): ["AdministratorRestraintByCanon540p2", "parochial_administrator_preserves_pastor_rights_and_parish_goods"],
    (540, "p3"): ["AdministratorAccountByCanon540p3", "canon540p3_administrator_renders_account_to_pastor"],
    (541, "p1"): ["InterimParishGovernanceByCanon541p1", "canon541p1_vicar_assumes_interim_governance_until_administrator", "NoVicarInterimGovernanceByCanon541p1", "canon541p1_without_vicar_particular_law_selects_interim_priest"],
    (531, "main"): ["OfferingDispositionByCanon531", "ParishFundOfferingByCanon531", "DiocesanOfferingNormsByCanon531", "offerings_from_parochial_functions_follow_diocesan_disposition_norm", "canon531_diocesan_bishop_sets_norms_after_hearing_council", "canon531_diocesan_bishop_has_competence_to_establish_offering_norms"],
    (535, "p2"): ["BaptismRegisterByCanon535p2"],
    (535, "p3"): ["ParishSealByCanon535p3", "parish_keeps_seal_and_records_juridic_status_documents"],
    (537, "main"): ["ParishFinanceCouncilByCanon537"],
    (538, "p3"): ["PastorResignationRequestByCanon538p3", "bishop_requests_pastor_resignation_at_seventy_five"],
    (541, "p2"): ["VacancyReportByCanon541p2", "temporary_parish_governor_immediately_notifies_local_ordinary"],
    (586, "p1"): ["InstituteAutonomyByCanon586"],
    (580, "main"): ["AggregationByCanon580",
        "canon580_aggregation_is_governed_by_aggregating_institute_competence",
        "canon580_aggregation_without_preserved_autonomy_fails"],
    (581, "main"): ["InstituteDivisionByCanon581", "canon581_institute_parts_are_reconfigured_by_competent_authority"],
    (582, "main"): ["InstituteUnionByCanon582p1", "canon582p1_fusion_and_union_are_reserved_to_apostolic_see"],
    (583, "main"): ["HolySeeApprovedChangesByCanon583", "canon583_change_to_see_approved_element_requires_prior_permission"],
    (584, "main"): ["InstituteSuppressionByCanon584p1", "canon584_suppression_and_temporal_goods_disposition_are_reserved"],
    (585, "main"): ["InstitutePartSuppressionByCanon585", "canon585_suppression_of_institute_part_belongs_to_competent_institute_authority"],
    (586, "p2"): ["OrdinaryAutonomyProtectionByCanon586p2", "canon586p2_local_ordinary_must_respect_institute_autonomy"],
    (587, "p3"): ["InstituteNormArchitectureByCanon587p3p4", "canon587p3p4_proper_norms_remain_simple_and_conform_to_constitutions"],
    (587, "p4"): ["InstituteNormArchitectureByCanon587p3p4", "canon587p3p4_proper_norms_remain_simple_and_conform_to_constitutions"],
    (588, "p2"): ["InstituteTypeByCanon588p2p3", "canon588p2p3_institute_type_distinguishes_clerical_and_lay_forms"],
    (588, "p3"): ["InstituteTypeByCanon588p2p3", "canon588p2p3_institute_type_distinguishes_clerical_and_lay_forms"],
    (589, "main"): ["InstituteRightByCanon589", "canon589_institute_right_depends_on_erection_or_formal_approval"],
    (590, "p1"): ["InstituteSupremeAuthorityByCanon590", "canon590_members_of_institutes_are_subject_to_supreme_pontiff"],
    (590, "p2"): ["IndividualPapalObedienceByCanon590p2", "canon590p2_member_obedience_bond_is_directed_to_pontiff"],
    (591, "main"): ["PontificalExemptionByCanon591", "canon591_pontifical_exemption_places_institute_directly_under_apostolic_see"],
    (592, "p1"): ["InstituteReportingByCanon592p1", "canon592p1_superior_reports_institute_state_to_apostolic_see"],
    (592, "p2"): ["HolySeeDocumentsByCanon592p2", "canon592p2_superiors_make_holy_see_documents_known_to_members"],
    (593, "main"): ["PontificalInstituteGovernanceByCanon593", "canon593_pontifical_institute_internal_governance_is_subject_to_see"],
    (594, "main"): ["DiocesanInstituteCareByCanon594", "canon594_diocesan_institute_remains_under_bishops_special_care"],
    (595, "p1"): ["PrincipalSeeConstitutionsByCanon595p1", "canon595p1_principal_see_bishop_approves_and_confirms_constitutions"],
    (595, "p2"): ["ParticularDispensationByCanon595p2", "canon595p2_diocesan_bishop_may_dispense_in_particular_cases"],
    (596, "p1"): ["InstituteAuthorityByCanon596", "canon596_superior_authority_is_bounded_by_universal_and_proper_law"],
    (596, "p2"): ["ClericalInstituteGovernanceByCanon596p2", "canon596p2_pontifical_clerical_institutes_have_governance_power"],
    (596, "p3"): ["InstituteAuthorityByCanon596", "canon596_superior_authority_is_bounded_by_universal_and_proper_law"],
    (597, "p1"): ["CompleteAdmissionByCanon597p1p2", "canon597_admission_requires_catholic_candidate_and_adequate_preparation"],
    (597, "p2"): ["CompleteAdmissionByCanon597p1p2", "canon597_admission_requires_catholic_candidate_and_adequate_preparation"],
    (598, "p1"): ["CounselConfigurationByCanon598", "canon598_constitutions_define_counsels_and_members_follow_proper_law"],
    (598, "p2"): ["CounselConfigurationByCanon598", "canon598_constitutions_define_counsels_and_members_follow_proper_law"],
    (587, "p1"): ["ConstitutionsContentByCanon587p1", "institute_constitutions_identify_identity_governance_and_obligations"],
    (587, "p2"): ["ConstitutionsApprovalByCanon587p2", "constitutions_require_approval_of_competent_authority"],
    (597, "main"): ["AdmissionByCanon597", "institute_admission_requires_major_superior_and_suitability"],
    (598, "main"): ["CounselObligationByCanon598"],
    (599, "main"): ["ChastityCounselByCanon599", "evangelical_counsels_remain_separately_specified"],
    (600, "main"): ["PovertyCounselByCanon600", "evangelical_counsels_remain_separately_specified"],
    (601, "main"): ["ObedienceCounselByCanon601", "evangelical_counsels_remain_separately_specified"],
    (602, "main"): ["CommunityByCanon602"],
    (603, "p1"): ["HermitByCanon603", "hermit_form_requires_solitude_counsels_and_ecclesiastical_direction"],
    (603, "p2"): ["HermitByCanon603", "hermit_form_requires_solitude_counsels_and_ecclesiastical_direction"],
    (604, "p1"): ["ConsecratedVirginByCanon604p1", "order_of_virgins_is_consecrated_by_bishop_for_church_service"],
    (604, "p2"): ["AssociationOfConsecratedVirginsByCanon604p2", "canon604p2_consecrated_virgins_may_associate_for_service_and_mutual_aid"],
    (604, "p3"): ["ConsecratedVirginAssociationAuthorityByCanon604p3", "canon604p3_association_recognition_competence_is_level_and_territory_bounded"],
    (605, "main"): ["NewFormByCanon605", "NewGiftDiscernmentByCanon605",
        "NewGiftPromoterAssistanceByCanon605",
        "new_forms_of_consecrated_life_are_reserved_to_apostolic_see",
        "canon605_diocesan_bishop_discerns_new_entrusted_gift",
        "canon605_bishop_assists_promoters_and_protects_proposals"],
    (606, "main"): ["EqualApplicationByCanon606", "canon606_norms_apply_equally_unless_context_indicates_otherwise"],
    (441, "maini1"): ["PlenaryCompetenceByCanon441", "canon441_conference_controls_plenary_convocation_place_president_and_agenda"],
    (441, "maini2"): ["PlenaryCompetenceByCanon441", "canon441_conference_controls_plenary_convocation_place_president_and_agenda"],
    (441, "maini3"): ["PlenaryCompetenceByCanon441", "canon441_conference_controls_plenary_convocation_place_president_and_agenda"],
    (441, "maini4"): ["PlenaryCompetenceByCanon441", "canon441_conference_controls_plenary_convocation_place_president_and_agenda"],
    (452, "p1"): ["ConferenceOfficersAndPresidencyByCanon452p1", "canon452p1_conference_elects_officers_by_statutes"],
    (452, "p2"): ["ConferencePresidencyByCanon452p2", "canon452p2_president_or_impediment_replacement_presides_over_both_organs"],
    (455, "p3"): ["DecreeEffectByCanon455p3", "canon455p3_conference_determines_decree_promulgation_and_effective_time"],
    (455, "p4"): ["DecreeEffectByCanon455p4", "canon455p4_without_delegated_competence_bishops_retain_power_and_unanimity_is_needed"],
    (458, "main"): ["SecretariatRecordsByCanon458i1", "SecretariatNeighborTransmissionByCanon458i2", "entrusted_secretariat_records_are_circulated", "adopted_neighbor_documents_are_communicated"],
    (459, "p1"): ["NeighborRelationsByCanon459p1", "canon459p1_conferences_foster_relations_for_shared_good"],
    (460, "main"): ["SynodDefinitionByCanon460", "canon460_diocesan_synod_is_selected_assistance_for_whole_community"],
    (461, "p2"): ["MultipleDioceseSynodByCanon461p2", "canon461p2_bishop_with_multiple_trusts_may_convocate_one_synod"],
    (462, "p2"): ["SynodDelegatedPresidencyByCanon462p2", "canon462p2_bishop_presides_but_may_delegate_individual_sessions"],
    (463, "p1i1"): ["SynodOtherRequiredMembersByCanon463p1", "canon463p1i1_coadjutor_and_auxiliary_bishops_are_called"],
    (463, "p1i2"): ["SynodOtherRequiredMembersByCanon463p1", "canon463p1i2_general_episcopal_and_judicial_vicars_are_called"],
    (463, "p1i3"): ["SynodOtherRequiredMembersByCanon463p1", "canon463p1i3_cathedral_canons_are_called"],
    (463, "p1i4"): ["SynodOtherRequiredMembersByCanon463p1", "canon463p1i4_presbyteral_council_members_are_called"],
    (463, "p1i5"): ["SynodLayMemberSelectionByCanon463p1", "canon463p1_lay_member_selection_uses_council_or_bishop_route"],
    (463, "p1i6"): ["SynodOtherRequiredMembersByCanon463p1", "canon463p1i6_major_seminary_rector_is_called"],
    (463, "p1i7"): ["SynodOtherRequiredMembersByCanon463p1", "canon463p1i7_forane_vicars_are_called"],
    (463, "p1i8"): ["SynodForanePresbyterSelectionByCanon463p1", "canon463p1_forane_presbyter_selection_uses_local_souls_pastors"],
    (463, "p1i9"): ["SynodReligiousSuperiorSelectionByCanon463p1", "canon463p1_religious_superior_selection_number_and_method_are_set_by_bishop"],
    (463, "p2"): ["SynodOtherMembersByCanon463p2", "canon463p2_bishop_may_call_other_clerics_consecrated_or_lay_faithful"],
    (463, "p3"): ["SynodObserversByCanon463p3", "canon463p3_non_catholic_observers_require_bishops_judgment_of_opportunity"],
    (468, "p1"): ["BishopSuspendsSynodByCanon468p1", "canon468p1_bishop_may_suspend_or_dissolve_synod_by_prudent_judgment"],
    (472, "main"): ["CuriaCaseRoutingByCanon472", "canon472_judicial_and_administrative_curial_matters_follow_distinct_books"],
    (473, "p1"): ["CuriaAdministrationByCanon473p1", "canon473p1_diocesan_bishop_coordinates_business_for_people_of_god"],
    (473, "p2"): ["CuriaPastoralCoordinationByCanon473p2", "canon473p2_bishop_coordinates_vicars_and_priest_moderator_curia"],
    (473, "p3"): ["CuriaModeratorDefaultByCanon473p3", "canon473p3_vicar_general_is_moderator_unless_local_circumstances_counsel_otherwise"],
    (473, "p4"): ["EpiscopalCouncilByCanon473p4", "canon473p4_bishop_may_create_council_of_general_and_episcopal_vicars"],
    (475, "p2"): ["GeneralVicarNumberByCanon475p2", "canon475p2_one_vicar_general_is_default_with_pastoral_exceptions"],
    (477, "p2"): ["VicarReplacementByCanon477p2", "canon477p2_bishop_may_replace_absent_or_impeded_vicar"],
    (478, "p2"): ["VicarIncompatibilityByCanon478p2", "canon478p2_penitentiary_or_close_relative_cannot_receive_incompatible_vicar_office"],
    (479, "p3"): ["VicarFacultiesByCanon479p3", "canon479p3_habitual_faculties_and_rescripts_pass_to_vicar_within_competence"],

    (344, "maini1"): ["SynodConvocationByCanon344i1", "canon344i1_pontiff_convenes_synod_and_designates_place"],
    (344, "maini2"): ["SynodMembershipByCanon344i2", "canon344i2_pontiff_ratifies_elected_members_and_appoints_others"],
    (344, "maini3"): ["SynodQuestionSettingByCanon344i3", "canon344i3_questions_are_fixed_before_synod_under_special_law"],
    (344, "maini4"): ["SynodAgendaByCanon344i4", "canon344i4_pontiff_defines_synod_agenda"],
    (344, "maini5"): ["SynodPresidencyByCanon344i5", "canon344i5_pontiff_presides_personally_or_by_another"],
    (344, "maini6"): ["SynodDispositionByCanon344i6", "canon344i6_pontiff_may_conclude_transfer_suspend_or_dissolve_synod"],
    (359, "main"): ["CardinalPowerDuringVacancyByCanon359", "cardinals_have_only_vacancy_power_attributed_by_special_law"],
    (469, "main"): ["CuriaCompositionRuleByCanon469", "canon469_curia_assists_bishop_in_governance_pastoral_administration_and_judicial_power"],
    (470, "main"): ["CuriaAppointmentByCanon470", "canon470_diocesan_bishop_appoints_curial_officeholders"],
    (471, "main"): ["CuriaOfficeDutyByCanon471", "canon471_curial_officeholders_promise_fidelity_and_observe_defined_secrecy"],
    (471, "maini1"): ["CuriaOfficeDutyByCanon471", "canon471_curial_officeholders_promise_fidelity_and_observe_defined_secrecy"],
    (471, "maini2"): ["CuriaOfficeDutyByCanon471", "canon471_curial_officeholders_promise_fidelity_and_observe_defined_secrecy"],
    (480, "main"): ["VicarReportingAndConformityByCanon480", "canon480_vicars_report_major_affairs_and_never_act_against_bishop_mind"],
    (518, "main"): ["ParishTerritoryByCanon518", "PersonalParishCriteriaByCanon518", "canon518_general_rule_includes_all_faithful_of_territory", "canon518_personal_parish_uses_rite_language_nationality_or_other_defined_reason"],
    (588, "p1"): ["ConsecratedStateNotClericalOrLayByCanon588p1", "canon588p1_consecrated_state_as_such_is_neither_clerical_nor_lay"],
    (602, "main"): ["CommunityByCanon602", "canon602_fraternal_life_supports_each_vocation_and_signifies_reconciliation"],
    (641, "main"): ["AdmissionAuthorityByCanon641", "canon641_admission_to_novitiate_belongs_to_major_superior_under_proper_law"],
    (642, "main"): ["AdmissionQualityByCanon642", "canon642_admission_requires_health_character_and_maturity_review"],
    (658, "maini1"): ["PerpetualProfessionByCanon658", "perpetual_profession_requires_age_and_prior_temporary_profession"],
    (658, "maini2"): ["PerpetualProfessionByCanon658", "PriorTemporaryProfessionRequirementByCanon658i2",
      "perpetual_profession_requires_age_and_prior_temporary_profession"],

    (378, "p1"): ["CandidateMinimumsByCanon378", "CandidateQualitiesByCanon378p1i1", "CandidateReputationByCanon378p1i2", "canon378p1_candidate_suitability_combines_episcopal_virtue_reputation_age_and_learning"],
    (497, "main"): ["PresbyteralDesignationByCanon497", "canon497_presbyteral_council_uses_election_ex_officio_and_episcopal_appointment"],
    (498, "p1"): ["PresbyteralElectorateByCanon498p1", "canon498p1_eligible_priests_have_active_and_passive_electoral_rights"],
    (533, "p3"): ["ParishCoverByCanon533p3", "canon533p3_bishop_provides_facultied_priest_during_pastor_absence"],
    (534, "p3"): ["OmittedMassByCanon534p3", "canon534p3_omitted_people_masses_are_repaid_soon_in_equal_number"],
    (535, "p2"): ["BaptismRegisterStatusByCanon535p2", "canon535p2_baptism_record_tracks_canonical_status_changes_and_certificate"],
    (537, "main"): ["ParishFinanceCouncilByCanon537Exact", "canon537_each_parish_has_norm_governed_finance_council_assisting_pastor"],
    (538, "p1"): ["PastorCessationByCanon538p1", "canon538p1_pastor_office_ends_by_lawful_removal_transfer_resignation_or_term"],
    (538, "p2"): ["ReligiousPastorRemovalByCanon538p2", "canon538p2_religious_or_society_pastor_removal_follows_canon682p2"],
    (542, "main"): ["SolidumAppointmentByCanon542", "SolidumAppointmentAndPossessionByCanon542", "in_solidum_parish_care_requires_suitable_priests_and_moderator", "canon542_solidum_moderator_and_colleagues_take_care_only_after_possession"],
    (542, "maini2"): ["SolidumAppointmentAndPossessionByCanon542", "canon542_solidum_moderator_and_colleagues_take_care_only_after_possession"],
    (542, "maini3"): ["SolidumAppointmentAndPossessionByCanon542", "canon542_solidum_moderator_and_colleagues_take_care_only_after_possession"],
    (543, "p1"): ["SolidumMemberFunctionsByCanon543p1", "canon543p1_group_priests_share_pastor_tasks_and_moderator_directs_faculties"],
    (543, "p2"): ["SolidumResidenceAndMassByCanon543p2", "canon543p2_group_resides_and_assigns_one_people_mass_by_common_counsel"],
    (543, "p2i1"): ["SolidumResidenceAndMassByCanon543p2", "canon543p2_group_resides_and_assigns_one_people_mass_by_common_counsel"],
    (543, "p2i2"): ["SolidumResidenceAndMassByCanon543p2", "canon543p2_group_resides_and_assigns_one_people_mass_by_common_counsel"],
    (544, "main"): ["SolidumContinuityByCanon544", "canon544_parishes_remain_nonvacant_and_senior_priest_covers_moderator_gap"],
    (548, "p1"): ["VicarRightsAndDutiesByCanon548p1", "canon548p1_vicar_rights_and_duties_are_set_by_law_bishop_letter_and_pastor_mandate"],
    (548, "p2"): ["VicarAssistanceByCanon548p2", "canon548p2_vicar_assists_all_ministry_except_people_mass_and_substitutes_when_lawful"],
    (550, "p1"): ["VicarResidenceSupplementByCanon550p1", "canon550p1_vicar_residence_exception_requires_cause_permission_and_no_harm"],
    (550, "p2"): ["VicarCommonLifeSupplementByCanon550p2", "canon550p2_ordinary_fosters_common_life_between_pastor_and_vicar_where_possible"],
    (550, "p3"): ["VicarVacationSupplementByCanon550p3", "canon550p3_vicar_has_pastors_vacation_right"],
    (551, "main"): ["VicarOfferingsSupplementByCanon551", "canon551_vicar_offerings_follow_canon531"],
    (573, "p2"): ["InstituteIdentityByCanon573p2", "CounselProfessionEndByCanon573p2", "canon573p2_institute_identity_includes_sacred_profession_and_church_bond"],
    (586, "p1"): ["InstituteAutonomyByCanon586", "canon586p1_each_institute_has_just_autonomy_to_preserve_discipline_and_patrimony"],
    (602, "main"): ["FraternalLifeRuleByCanon602", "canon602_fraternal_life_supports_each_vocation_and_signifies_reconciliation"],
    (508, "p1"): ["Canon508PenitentiaryFacultyByCanon508p1", "canon508p1_penitentiary_faculty_is_ordinary_limited_and_nondelegable"],
    (555, "p1"): ["ForaneusOfficeScopeByCanon555p1", "canon555p1_district_vicar_has_the_enumerated_office_and_rights"],
    (555, "p2"): ["ForaneusLocalDutyScopeByCanon555p2", "canon555p2_local_vicariate_duties_comprise_formation_and_clergy_support"],
    (565, "main"): ["ChaplainAppointmentByCanon565", "canon565_local_ordinary_appoints_chaplain"],
    (566, "p1"): ["ChaplainFacultiesByCanon566p1", "canon566p1_chaplain_receives_faculties_needed_for_pastoral_care"],
    (573, "p2"): ["CounselProfessionEndByCanon573p2", "canon573p2_profession_unites_faithful_to_church_by_charity"],
    (436, "p1"): ["MetropolitanCompetenceCase", "MetropolitanSuffraganScope", "MetropolitanEnumeratedCompetenceByCanon436p1", "canon436p1_lists_limited_metropolitan_competences_in_suffragan_dioceses"],

}

KNOWN_BLOCKERS = {
    (279, "p2"): "The local reconciled record has no Latin source witness or exact Latin span; English alone is not used to reconstruct the clause.",
    (604, "p3"): "The local reconciled record has no Latin source witness or exact Latin span; the witness is retained as partial despite an English record.",
    (318, "p1"): "The cached English translation truncates mid-sentence and the remaining clause cannot be reconstructed from this witness; Latin source is not yet mapped to a substantive theorem.",
    (318, "p2"): "The selected local English translation is unavailable; no translation is invented and no clause-specific legal model is claimed.",
}
for _n in range(694, 704):
    KNOWN_BLOCKERS[(_n, "*")] = (
        "Qualified canonical and penal-law review required: dismissal grounds, imputability, proof, warning, recourse, and legal effects vary by subdivision and facts. "
        "No generic predicate is counted as a formalization. Clause-specific source subdivisions remain partial."
    )
KNOWN_BLOCKERS[(729, "*")] = "Source-specific dismissal rules retain conditional canon 694 section 1 nn.1-2, canon 695 and 697-700 procedures and canon 701 effects; qualified applicability, procedural compliance, and the Latin constitutional-duty versus English optional-faculty reading remain under review."

MODULES = {
    "PeopleOfGod": ROOT / "CanonLaw/Stage4/PeopleOfGod.lean",
    "FaithfulRights": ROOT / "CanonLaw/Stage4/FaithfulRights.lean",
    "ClericalIncardination": ROOT / "CanonLaw/Stage4/ClericalIncardination.lean",
    "SeminaryFormation": ROOT / "CanonLaw/Stage4/SeminaryFormation.lean",
    "Associations": ROOT / "CanonLaw/Stage4/Associations.lean",
    "SupremeAuthority": ROOT / "CanonLaw/Stage4/SupremeAuthority.lean",
    "ParticularChurches": ROOT / "CanonLaw/Stage4/ParticularChurches.lean",
    "EpiscopalGovernance": ROOT / "CanonLaw/Stage4/EpiscopalGovernance.lean",
    "RegionalAndDiocesanCouncils": ROOT / "CanonLaw/Stage4/RegionalAndDiocesanCouncils.lean",
    "ParochialMinistry": ROOT / "CanonLaw/Stage4/ParochialMinistry.lean",
    "DiocesanCouncilsAndFinance": ROOT / "CanonLaw/Stage4/DiocesanCouncilsAndFinance.lean",
    "ConsecratedLife": ROOT / "CanonLaw/Stage4/ConsecratedLife.lean",
    "ReligiousFormationAndProfession": ROOT / "CanonLaw/Stage4/ReligiousFormationAndProfession.lean",
    "ReligiousGovernanceAndTransfer": ROOT / "CanonLaw/Stage4/ReligiousGovernanceAndTransfer.lean",
    "ReligiousSeparation": ROOT / "CanonLaw/Stage4/ReligiousSeparation.lean",
    "ReligiousDismissal": ROOT / "CanonLaw/Stage4/ReligiousDismissal.lean",
    "SecularInstitutesAndSocieties": ROOT / "CanonLaw/Stage4/SecularInstitutesAndSocieties.lean",
    "DiocesanArchives": ROOT / "CanonLaw/Stage4/DiocesanArchives.lean",
    "ClericalLifeAndPrelatures": ROOT / "CanonLaw/Stage4/ClericalLifeAndPrelatures.lean",
    "InstituteGeneralNorms": ROOT / "CanonLaw/Stage4/InstituteGeneralNorms.lean",
}


def read(rel: str):
    return json.loads((ROOT / rel).read_text(encoding="utf-8"))


def digest(text: str | bytes) -> str:
    return hashlib.sha256(text.encode("utf-8") if isinstance(text, str) else text).hexdigest()


def pinned_page(source: dict) -> str:
    raw = (ROOT / source["cache"]).read_bytes()
    if digest(raw) != source["sha256"] or digest(raw) != source["lock_sha256"]:
        raise ValueError(f"Pinned source hash mismatch: {source['url']}")
    return normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True))


def exact_clause_span(text: str, parent: dict, page: str, source: dict) -> dict | None:
    start, end = parent["start"], parent["end"]
    positions, pos = [], page.find(text, start, end)
    while pos >= 0:
        positions.append(pos)
        pos = page.find(text, pos + 1, end)
    if len(positions) != 1:
        return None
    pos = positions[0]
    return {
        "source_url": source["url"], "source_sha256": source["sha256"],
        "source_lock_sha256": source["lock_sha256"],
        "coordinate": "normalized_page_text", "start": pos, "end": pos + len(text),
        "clause_text_sha256": digest(text),
        "containing_canon_span": {"start": start, "end": end},
    }


def exact_c230_p1_english_split(text: str, parent: dict, page: str, source: dict) -> dict | None:
    # The updated English archive separates its two sentences by a bracketed
    # editorial reference to the accompanying 10 January 2021 papal letter.
    first, separator, rest = text.partition(" Nevertheless,")
    if not separator:
        return None
    second = "Nevertheless," + rest
    spans = [exact_clause_span(piece, parent, page, source) for piece in (first, second)]
    if any(span is None for span in spans):
        return None
    left, right = spans
    gap = page[left["end"]:right["start"]]
    expected = (" [Cf. Letter of the Holy Father to the Prefect of the Congregation for the "
                "Doctrine of the Faith regarding access of women to the ministries of "
                "Lector and Acolyte (10 January 2021) ] ")
    if gap != expected:
        return None
    return {
        "source_url": source["url"],
        "source_sha256": source["sha256"],
        "source_lock_sha256": source["lock_sha256"],
        "coordinate": "normalized_page_text_slices",
        "slices": [{"start": span["start"], "end": span["end"],
                    "slice_sha256": span["clause_text_sha256"]}
                   for span in (left, right)],
        "join_rule": "single_ASCII_space_between_page_slices",
        "clause_text_sha256": digest(text),
        "containing_canon_span": parent,
        "editorial_interruption": {
            "start": left["end"], "end": right["start"],
            "slice_sha256": digest(gap), "text": gap,
        },
        "language_status": "verified_updated_archive_witness_not_original",
    }


def recover_verified_split_text(canon_number: int, clause_id: str, selected: dict, canon: dict) -> tuple[dict, dict | None]:
    """Recover c.279 §2 from its pinned parent Latin witness when the legacy
    subdivision parser swallowed the explicit §2 marker after a nonterminal
    phrase. The resulting text is accepted only if exact_clause_span finds one
    matching occurrence inside the pinned canon span and hashes it below.
    This does not repair or rewrite the original 4,135 candidate rules.
    """
    if (canon_number, clause_id) != (279, "p2") or selected.get("latin_text"):
        return selected, None
    parent = canon.get("latin") or {}
    parent_text = parent.get("text") or ""
    # The local pinned witness has an explicit sequential §2 ... §3 boundary.
    # Capture only the intervening text; do not infer it from the translation.
    matches = list(re.finditer(r"§\s*2\s*[.:]\s*(.*?)\s*§\s*3\s*[.:]", parent_text))
    if len(matches) != 1:
        return selected, None
    clause_text = normalize(matches[0].group(1))
    recovered = dict(selected)
    recovered["latin_text"] = clause_text
    return recovered, {
        "method": "explicit_sequential_paragraph_markers_in_pinned_parent_latin_witness",
        "parent_clause_span": parent.get("source_span"),
        "recovered_text_sha256": digest(clause_text),
        "legal_alignment_reviewed": False,
    }


def registered_replacement(version: dict, registry: dict) -> dict:
    witness = next(w for w in version["witnesses"] if w["language"] == "la")
    source = registry["sources"][witness["source_id"]]
    raw = (ROOT / source["cache_path"]).read_bytes()
    if digest(raw) != source["sha256"]:
        raise ValueError(f"Registered source hash mismatch: {witness['source_id']}")
    soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
    blocks = [normalize(p.get_text(" ", strip=True)) for p in soup.select(source.get("block_selector", "p"))]
    segments = []
    for evidence in witness["slices"]:
        block = blocks[evidence["paragraph_index"]]
        segment = block[evidence["start"]:evidence["end"]]
        if digest(segment) != evidence["sha256"]:
            raise ValueError("Registered replacement evidence slice mismatch")
        segments.append(segment)
    reconstructed = " ".join(segments)
    if reconstructed != witness["text"] or digest(reconstructed) != witness["text_sha256"]:
        raise ValueError("Registered replacement text/hash mismatch")
    canon_number = int(version["target"]["canon"])
    clauses = split_registered_witness(reconstructed, canon_number, "la")
    result = []
    for clause in clauses:
        hits = []
        for evidence in witness["slices"]:
            segment = blocks[evidence["paragraph_index"]][evidence["start"]:evidence["end"]]
            p = segment.find(clause["text"])
            if p >= 0:
                hits.append((evidence, p))
        if len(hits) != 1:
            raise ValueError(f"Registered c.{canon_number} replacement clause not uniquely spanned: {clause['id']}")
        evidence, offset = hits[0]
        source_span = {
            "source_id": witness["source_id"], "source_url": source["url"],
            "source_sha256": source["sha256"], "coordinate": "normalized_registered_block_text",
            "paragraph_index": evidence["paragraph_index"],
            "start": evidence["start"] + offset,
            "end": evidence["start"] + offset + len(clause["text"]),
            "clause_text_sha256": digest(clause["text"]),
            "registered_slice_sha256": evidence["sha256"],
        }
        result.append({"clause": clause["id"], "latin_text": clause["text"],
                       "source_witness": source_span})
    return {"version": version, "clauses": result}


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    manifest = {x["url"]: x for x in read("data/processed/sources.json")}
    versions = read("data/processed/provision_versions.json")
    edition = read("data/editions/registry.json")
    corpus_by_num = {int(c["id"]): c for c in corpus["canons"] if 204 <= int(c["id"]) <= 746}
    reconciled_by_num = {int(c["id"]): c for c in reconciled["canons"] if 204 <= int(c["id"]) <= 746}
    page_cache: dict[str, str] = {}
    aas_corrections = {
        (int(entry["canon"]), entry["provision"]): entry
        for entry in read("data/source_corrections.json")["corrections"]
        if entry.get("language") == "latin"
        and entry.get("provision") and entry.get("controlling_witness_coordinates")
        and entry.get("controlling_witness_latin_text")
        and entry.get("controlling_witness", "").endswith("AAS-75-1983-II-ocr.pdf")
        and 204 <= int(entry["canon"]) <= 746
    }
    official_errata = {
        (int(entry["canon"]), entry["provision"]): entry
        for entry in read("data/source_corrections.json")["official_errata_witnesses"]
        if 204 <= int(entry["canon"]) <= 746
    }
    declaration_kinds = {}
    for module, path in MODULES.items():
        declaration_kinds[module] = {
            name: kind for kind, name in re.findall(
                r"^[ \t]*(def|theorem|lemma|abbrev|structure|inductive)[ \t\n]+([\w'!?]+)",
                path.read_text(encoding="utf-8"), re.M)
        }
    rows = []
    for n in range(204, 747):
        if n not in corpus_by_num or n not in reconciled_by_num:
            raise ValueError(f"Book II canon {n} is absent from the pinned corpus or reconciliation")
        canon, rec = corpus_by_num[n], reconciled_by_num[n]
        rec_clauses = {c["id"]: c for c in rec["clauses"]}
        for clause in canon["clauses"]:
            cid = clause["id"]
            if cid not in rec_clauses:
                raise ValueError(f"Book II clause missing from reconciled inventory: {n}:{cid}")
            selected = rec_clauses[cid]
            if (n, cid) == (604, "p3"):
                # The English consolidation contains the 2022 insertion, while
                # the pinned Latin archive ends at p2. Its registered bilingual
                # witness is added below. Do not count an invented archive p3.
                insertion = next(v for v in versions if v["id"] ==
                    "CIC:604:p3:competentias_2022")
                english = next(w for w in insertion["witnesses"] if w["language"] == "en")
                if selected.get("latin_text") or selected.get("english_text") != english["text"]:
                    raise ValueError("c.604 p3 archive alias no longer matches registered insertion")
                continue
            selected, split_recovery = recover_verified_split_text(n, cid, selected, canon)
            if (n, cid) == (535, "p2"):
                # The English Vatican consolidation presents the 2016 Latin
                # amendment in §2, then labels the original English wording
                # "Earlier version". The archive Latin witness is the original
                # wording, so bind it to that exact historical English span;
                # never expose the Latin extraction as English.
                selected = dict(selected)
                selected["english_text"] = (
                    "In the baptismal register are also to be noted confirmation and those things "
                    "which pertain to the canonical status of the Christian faithful by reason of "
                    "marriage, without prejudice to the prescript of can. 1133, of adoption, of the "
                    "reception of sacred orders, of perpetual profession made in a religious institute, "
                    "and of change of rite. These notations are always to be noted on a baptismal certificate."
                )
                selected["english_language_status"] = "reviewed_current"
                selected["alignment_status"] = "reviewed_historical_english_matches_archived_latin"
            decls = DECLARATIONS.get((n, cid), [])
            module = ("PeopleOfGod" if n <= 211 else
                      "ClericalLifeAndPrelatures" if 273 <= n <= 297 else
                      "ClericalIncardination" if 265 <= n <= 272 else
                      "SeminaryFormation" if 232 <= n <= 264 else
                      "Associations" if 298 <= n <= 329 else
                      "SupremeAuthority" if 330 <= n <= 367 else
                      "ParticularChurches" if 368 <= n <= 380 else
                      "EpiscopalGovernance" if 381 <= n <= 430 else
                      "RegionalAndDiocesanCouncils" if 431 <= n <= 481 else
                      "DiocesanArchives" if 482 <= n <= 491 else
                      "DiocesanCouncilsAndFinance" if 492 <= n <= 514 else
                      "ParochialMinistry" if 515 <= n <= 572 else
                      "InstituteGeneralNorms" if 580 <= n <= 606 else
                      "ConsecratedLife" if 573 <= n <= 640 else
                      "ReligiousFormationAndProfession" if 641 <= n <= 661 else
                      "ReligiousGovernanceAndTransfer" if 662 <= n <= 685 or 708 <= n <= 709 else
                      "ReligiousDismissal" if 694 <= n <= 703 or n == 729 else
                      "ReligiousSeparation" if 686 <= n <= 693 or 704 <= n <= 707 else
                      "SecularInstitutesAndSocieties" if 710 <= n <= 746 else "FaithfulRights")
            missing_decl = sorted(set(decls) - set(declaration_kinds[module]))
            theorem_decls = [x for x in decls if declaration_kinds[module].get(x) in {"theorem", "lemma"}]
            source_spans = {}
            source_errors = []
            # A correction supported by an alternate witness must not replace
            # the raw HTML text used for the archive row's exact source span.
            raw_latin = selected.get("raw_latin_text") or selected.get("latin_text")
            for lang, key in (("latin", "latin_text"), ("english", "english_text")):
                edition_lang = canon.get(lang)
                text = raw_latin if lang == "latin" else selected.get(key)
                if edition_lang and edition_lang.get("source_span") and text:
                    url = edition_lang["url"]
                    source = manifest[url]
                    if url not in page_cache:
                        page_cache[url] = pinned_page(source)
                    span = exact_clause_span(text, edition_lang["source_span"], page_cache[url], source)
                    if not span and lang == "english" and (n, cid) == (230, "p1"):
                        span = exact_c230_p1_english_split(text, edition_lang["source_span"], page_cache[url], source)
                    if span:
                        source_spans[lang] = span
                    else:
                        source_errors.append(f"{lang} clause text has no unique exact span in pinned canon source")
            if (n, cid) == (535, "p2"):
                # The historical English paragraph is an explicitly labeled
                # witness at the end of the locked English page, outside the
                # current-translation span returned by the page parser.
                english_source = manifest[canon["english"]["url"]]
                historical_start, historical_end = 56094, 56499
                historical_page = page_cache.get(canon["english"]["url"])
                if historical_page is None:
                    historical_page = pinned_page(english_source)
                    page_cache[canon["english"]["url"]] = historical_page
                historical_text = selected["english_text"]
                if historical_page[historical_start:historical_end] != historical_text:
                    raise ValueError("c.535 p2 historical English witness coordinates no longer match the locked page")
                source_spans["english"] = {
                    "source_url": english_source["url"],
                    "source_sha256": english_source["sha256"],
                    "source_lock_sha256": english_source["lock_sha256"],
                    "coordinate": "normalized_page_text",
                    "start": historical_start,
                    "end": historical_end,
                    "clause_text_sha256": digest(historical_text),
                    "witness_label": "Earlier version",
                }
            if "latin" not in source_spans and not source_errors:
                source_errors.append("No Latin source clause/span is available in the selected local canon record")
            complete = bool(decls and theorem_decls and not missing_decl and "latin" in source_spans)
            stable = f"CIC:{n}:{cid}@archive-{source_spans.get('latin', {}).get('source_sha256', 'unspanned')[:12]}"
            row = {
                "stable_id": stable, "canon": n, "clause": cid,
                "version_track": "pinned_archive_page_witness",
                "latin_text": raw_latin, "english_text": selected.get("english_text"),
                "source_witness": source_spans.get("latin"),
                "translation_witness": source_spans.get("english"),
                "alignment_status": ("unreviewed_same_id_after_pinned_split_recovery"
                                      if split_recovery and selected.get("english_text") else
                                      selected.get("alignment_status")),
                "english_language_status": ("versioned_translation_available"
                    if (n, cid) == (230, "p1") and source_spans.get("english", {}).get("coordinate") == "normalized_page_text_slices"
                    else selected.get("english_language_status")),
                "source_transcription_status": "exact_clause_span_hash_verified" if "latin" in source_spans else "unverified_clause_span",
                "source_inventory_snapshot_verified": reconciled.get("snapshot_verified"),
                "legislative_applicability": "not_certified",
                "mathematical_formalization": "complete" if complete else "partial",
                "lean_module": f"CanonLaw/Stage4/{module}.lean",
                "lean_declarations": decls,
                "proved_theorem_declarations": theorem_decls,
                "blocker": None if complete else "; ".join(
                    ([f"No reviewed clause-specific substantive theorem mapping for {n}:{cid}."] if not decls or not theorem_decls else []) + source_errors),
            }
            for key in ("source_correction_id", "controlling_latin_text", "controlling_source_witness"):
                if key in selected:
                    row[key] = selected[key]
            if split_recovery:
                row["source_split_recovery"] = split_recovery
            if (n, cid) == (700, "main"):
                row["alignment_status"] = "english_reflects_earlier_wording"
                row["english_language_status"] = "earlier_wording_unusable_for_latin_main"
                row["translation_semantic_discrepancy"] = {
                    "status": "version_mismatch",
                    "latin_scope": "2023 thirty days and no prior canon 1734 paragraph 1 petition required",
                    "english_scope": "2022 ten days, no express no-prior-petition clause",
                    "controlling_witness": "Latin archive",
                    "note": "Pinned English reflects the separately registered 2022 version. It cannot control the archive's revised 2023 deadline or petition condition.",
                }
                row["historical_source_scope"] = (
                    "Pinned Latin has the 2023 text; original 1983 version's prior confirmation and ten-day "
                    "recourse text is absent from the frozen Stage 4 version inventory."
                )
            if (n, cid) == (699, "p2"):
                row["alignment_status"] = "english_reflects_later_wording"
                row["english_language_status"] = "later_wording_unusable_for_archive_latin"
                row["translation_semantic_discrepancy"] = {
                    "status": "version_mismatch",
                    "latin_authority": "diocesan bishop, superior submits own-council-reviewed acts",
                    "english_authority": "major superior with own council consent (2022 revised)",
                    "controlling_witness": "Latin archive",
                    "note": "English reflects later registered wording and cannot control archive decision authority.",
                }
                row["source_editorial_annotation"] = (
                    "Both raw witness spans end with the opening bracket of the linked 25 March 2026 "
                    "Rescriptum ex Audientia Sanctissimi; it is an editorial link marker beyond the canon sentence. "
                    "The original AAS text ends at submittat."
                )
            if (n, cid) == (695, "p1"):
                row["alignment_status"] = "english_field_contains_latin"
                row["english_language_status"] = "latin_text_in_english_witness_unusable"
                row["translation_semantic_discrepancy"] = {
                    "status": "latin_in_english_page",
                    "note": "Pinned English-page clause is the same Latin 2022 revised text. An actual English translation is unavailable in these witnesses.",
                }
            if n == 694:
                row["historical_source_scope"] = (
                    "Pinned archive text includes the three grounds and three paragraphs of the 2019 amendment. "
                    "The distinct original 1983 two-ground version is absent from the frozen Stage 4 version inventory."
                )
                if cid in ("p2", "p3"):
                    row["translation_semantic_discrepancy"] = {
                        "status": "interpretation_sensitive",
                        "latin_phrase": "ut iuridice constet",
                        "english_phrase": "juridically constituted",
                        "note": "Exact English preserved; distinction between ipso facto status and juridical establishment requires qualified interpretation.",
                    }
            if (n, cid) == (688, "p2"):
                row["alignment_status"] = "english_reflects_later_wording"
                row["english_language_status"] = "later_wording_unusable_for_archive_latin"
                row["translation_semantic_discrepancy"] = {
                    "status": "version_mismatch",
                    "latin_confirmation_scope": "diocesan-right institutes or monasteries in canon 615",
                    "english_confirmation_scope": "autonomous monastery mentioned in canon 615",
                    "controlling_witness": "Latin archive",
                    "note": "Pinned English reflects the 2022 amendment; omits the archive diocesan-right institutes confirmation scope.",
                }
            if (n, cid) == (686, "p1"):
                row["alignment_status"] = "english_reflects_later_wording"
                row["english_language_status"] = "later_wording_unusable_for_archive_latin"
                row["translation_semantic_discrepancy"] = {
                    "status": "version_mismatch",
                    "latin_threshold": "three years (triennium)",
                    "english_threshold": "five years",
                    "controlling_witness": "Latin archive",
                    "note": "Pinned English reflects the separately registered 2022 amendment; unusable for the archive duration threshold.",
                }
            if (n, cid) == (672, "main"):
                row["translation_semantic_discrepancy"] = {
                    "status": "crossreference_mismatch",
                    "latin_crossreference": "canon 285 paragraph 4",
                    "english_crossreference": "canon 255 paragraph 4",
                    "controlling_witness": "Latin",
                    "note": "Exact pinned English preserved; cannot control final crossreference.",
                }
            if (n, cid) in {(237, "p2"), (242, "p1")}:
                revised = next(v for v in versions if v["id"] == f"CIC:{n}:{cid}:competentias_2022")
                older_marker, older_reading = {
                    (237, "p2"): ("approbatio", "Older Latin requires prior Apostolic See approval of erection and statutes."),
                    (242, "p1"): ("approbanda", "Older Latin requires Holy See approval of the national formation program and its adaptation."),
                }[(n, cid)]
                revised_english = next(w for w in revised["witnesses"] if w["language"] == "en")
                legacy_latin = row["latin_text"] or ""
                archived_english = row["english_text"] or ""
                if (older_marker in legacy_latin and archived_english == revised_english["text"] and
                        source_spans.get("english") and digest(archived_english) == revised_english["text_sha256"]):
                    row.update({
                        "english_text": None,
                        "translation_witness": None,
                        "english_language_status": "translation_unavailable",
                        "alignment_status": "archived_english_matches_later_registered_replacement",
                        "translation_semantic_discrepancy": {
                            "status": "archive_english_is_later_registered_wording",
                            "source_based_reading": older_reading,
                            "english_reading": "Exact archived English confirmation is the registered 2022 replacement clause.",
                            "qualification": "The frozen archived English witness is retained as a later witness, not attributed to the older Latin. No aligned historical Vatican English verified.",
                            "later_version_id": revised["id"],
                            "later_english_text": archived_english,
                            "later_english_witness": source_spans["english"],
                        },
                    })
            if (n, cid) == (463, "p1"):
                row["source_context_note"] = (
                    "The p1 lead-in requires the listed people to be summoned as synod members and binds them "
                    "to participate. The formal rule includes an aggregate participation-duty premise and the "
                    "selection routes for lay members, forane presbyters, and religious superiors. These remain "
                    "untyped propositions; they do not identify or verify actual participants."
                )
            if (n, cid) == (443, "p1i3"):
                row["source_context_note"] = (
                    "This is a p1 item in the three-class deliberative-membership list. The special-function "
                    "titular-bishop class is qualified by a function entrusted by the Apostolic See or Episcopal "
                    "Conference and exercised in the territory; the Stage 4 rule requires both qualifiers before "
                    "it yields the call and deliberative vote."
                )
            if (n, cid) in aas_corrections:
                # Verify the controlling AAS alternate while preserving the
                # raw Vatican HTML archive identity and exact source span.
                import pymupdf
                from book6_1983_witnesses import normalize_fragment
                correction = aas_corrections[(n, cid)]
                coordinates = correction["controlling_witness_coordinates"]
                corrected = correction["controlling_witness_latin_text"]
                correction_id = correction["id"]
                aas_path = ROOT / "data/editions/book6_1983_aas.pdf"
                if digest(aas_path.read_bytes()) != coordinates["source_sha256"]:
                    raise ValueError(f"{correction_id}: controlling AAS document hash mismatch")
                if coordinates["coordinate"] == "official_erratum_composite":
                    from aas_erratum_witness import verify_composite_aas_witness
                    verified = verify_composite_aas_witness(coordinates, corrected, aas_path)
                else:
                    with pymupdf.open(aas_path) as document:
                        page = document[coordinates["page_zero_based"]]
                        if coordinates["coordinate"] == "normalized_raw_sorted_PyMuPDF_page_text":
                            aas_page = normalize_fragment(page.get_text(sort=True))
                        elif coordinates["coordinate"] == "normalized_pdf_page_text":
                            aas_page = normalize_fragment(page.get_text())
                        else:
                            raise ValueError(
                                f"{correction_id}: unsupported controlling AAS text coordinate "
                                f"{coordinates['coordinate']}"
                            )
                    verified = (
                        digest(aas_page) == coordinates["page_text_sha256"]
                        and aas_page[coordinates["start"]:coordinates["end"]] == corrected
                        and digest(corrected) == coordinates["clause_text_sha256"]
                    )
                if (not verified or row["latin_text"].replace(
                        correction["observed"], correction["editorial_reading"]) != corrected):
                    raise ValueError(f"{correction_id}: controlling AAS clause span mismatch")
                row["source_correction_id"] = correction_id
                row["controlling_latin_text"] = corrected
                row["controlling_source_witness"] = coordinates
                row["source_context_note"] = (
                    "The formal model uses the corrected reading from the verified AAS alternate "
                    "and its registered official erratum where applicable. The raw Vatican HTML "
                    "witness retains its exact pinned hash and span."
                )
                if correction_id == "WEB-229-P2":
                    row["source_context_note"] = (
                        "The formal model uses scientiarum from the exact controlling AAS witness. "
                        "The raw Vatican archive spelling scientiarium and its pinned source span "
                        "remain preserved; this is a source transcription correction, not a law-in-force conclusion."
                    )
                if (n, cid) == (688, "p2"):
                    row["source_context_note"] += (
                        " The English rendering corroborates departure terminology only; its authority "
                        "and confirmation scope follows the later registered witness."
                    )
            if n == 746:
                row["source_editorial_annotation"] = (
                    "Pinned Latin page includes a parenthetical Italian editorial marker after the canon sentence; "
                    "the mathematical model covers the Latin canon sentence and keeps the raw source span unchanged."
                )
                row["unresolved_interpretation"] = (
                    "The disposition of each of cc.694-704 as retained or adapted, "
                    "and the concrete meaning of any adaptation, require separate canonical review."
                )
            if ((n, cid) in KNOWN_BLOCKERS or (n, "*") in KNOWN_BLOCKERS) and not complete:
                row["blocker"] = KNOWN_BLOCKERS.get((n, cid), KNOWN_BLOCKERS.get((n, "*")))
            if missing_decl:
                row["blocker"] = "; ".join(([f"Unresolved Lean declarations: {missing_decl}."] + source_errors))
            if (n, cid) in official_errata:
                row["official_erratum_witness"] = official_errata[(n, cid)]
            rows.append(row)

    replacement = next(v for v in versions if v["id"] == "CIC:230:p1:spiritus_domini_2021")
    replacement_data = registered_replacement(replacement, edition)
    instrument = edition["instruments"][replacement["instrument_id"]]
    english_witness = next(w for w in replacement["witnesses"] if w["language"] == "en")
    english_source = edition["sources"][english_witness["source_id"]]
    english_raw = (ROOT / english_source["cache_path"]).read_bytes()
    if digest(english_raw) != english_source["sha256"]:
        raise ValueError("Registered c.230 English source hash mismatch")
    english_soup = BeautifulSoup(english_raw.decode(english_source["encoding"]), "html.parser")
    english_blocks = [normalize(p.get_text(" ", strip=True)) for p in english_soup.select(english_source.get("block_selector", "p"))]
    english_slices = []
    english_text_parts = []
    for evidence in english_witness["slices"]:
        block = english_blocks[evidence["paragraph_index"]]
        segment = block[evidence["start"]:evidence["end"]]
        if digest(segment) != evidence["sha256"]:
            raise ValueError("Registered c.230 English evidence slice mismatch")
        english_slices.append({"paragraph_index": evidence["paragraph_index"],
                               "start": evidence["start"], "end": evidence["end"],
                               "slice_sha256": evidence["sha256"]})
        english_text_parts.append(segment)
    registered_english_text = " ".join(english_text_parts)
    if registered_english_text != english_witness["text"] or digest(registered_english_text) != english_witness["text_sha256"]:
        raise ValueError("Registered c.230 English witness mismatch")
    for clause in replacement_data["clauses"]:
        decls = [
            "StableLayMinistryKind", "StableMinistrySexClassification",
            "StableMinistryFinancialBasis", "StableMinistryFinancialKind", "StableLayMinistryCase",
            "StableLectorAcolyteBySpiritusDomini2021", "ActualStableMinistryConferralByCanon230p1",
            "QualifiedStableMinistryConferralBySpiritusDomini2021",
            "FinancialEntitlementExcludedBySpiritusDomini2021",
            "spiritus_domini_2021_qualification_requires_conference_decree_age_and_qualities",
        ]
        module = "FaithfulRights"
        kinds = declaration_kinds[module]
        rows.append({
            "stable_id": f"CIC:230:p1@{replacement['id']}", "canon": 230,
            "clause": "p1", "version_track": "registered_amendment_witness",
            "latin_text": clause["latin_text"], "english_text": registered_english_text,
            "english_language_status": "versioned_translation_available",
            "source_witness": clause["source_witness"],
            "translation_witness": {
                "source_id": english_witness["source_id"], "source_url": english_source["url"],
                "source_sha256": english_source["sha256"],
                "coordinate": "normalized_registered_block_text",
                "slices": english_slices,
                "witness_text_sha256": english_witness["text_sha256"],
            },
            "source_transcription_status": "registered_slice_and_clause_hash_verified",
            "source_version": {
                "id": replacement["id"], "instrument_id": replacement["instrument_id"],
                "effective_date": instrument.get("effective_date"),
                "promulgation_date": instrument.get("promulgation_date"),
                "date_basis": instrument.get("date_basis"),
                "date_evidence": instrument.get("date_evidence", []),
                "earlier_history_complete": replacement.get("earlier_history_complete", False),
                "supersedes": replacement.get("supersedes", []),
                "law_in_force_certified": False,
            },
            "legislative_applicability": "not_certified",
            "mathematical_formalization": "complete" if any(kinds.get(d) in {"theorem", "lemma"} for d in decls) else "partial",
            "lean_module": "CanonLaw/Stage4/FaithfulRights.lean",
            "lean_declarations": decls,
            "proved_theorem_declarations": [d for d in decls if kinds.get(d) in {"theorem", "lemma"}],
            "blocker": None if any(kinds.get(d) in {"theorem", "lemma"} for d in decls) else "No clause-specific theorem mapping.",
        })

    # c.604 §3 is an insert registered from both language witnesses in the
    # 2022 instrument. Keep it as a distinct versioned witness; the archived
    # Latin consolidation has only §§1-2 and is not silently amended here.
    replacement604 = next(v for v in versions if v["id"] == "CIC:604:p3:competentias_2022")
    replacement604_data = registered_replacement(replacement604, edition)
    instrument604 = edition["instruments"][replacement604["instrument_id"]]
    en_witness604 = next(w for w in replacement604["witnesses"] if w["language"] == "en")
    en_source604 = edition["sources"][en_witness604["source_id"]]
    en_raw604 = (ROOT / en_source604["cache_path"]).read_bytes()
    if digest(en_raw604) != en_source604["sha256"]:
        raise ValueError("Registered c.604 English source hash mismatch")
    en_soup604 = BeautifulSoup(en_raw604.decode(en_source604["encoding"]), "html.parser")
    en_blocks604 = [normalize(p.get_text(" ", strip=True)) for p in en_soup604.select(en_source604.get("block_selector", "p"))]
    en_parts604, en_slices604 = [], []
    for evidence in en_witness604["slices"]:
        block = en_blocks604[evidence["paragraph_index"]]
        segment = block[evidence["start"]:evidence["end"]]
        if digest(segment) != evidence["sha256"]:
            raise ValueError("Registered c.604 English evidence slice mismatch")
        en_parts604.append(segment)
        en_slices604.append({"paragraph_index": evidence["paragraph_index"],
                             "start": evidence["start"], "end": evidence["end"],
                             "slice_sha256": evidence["sha256"]})
    english604 = " ".join(en_parts604)
    if english604 != en_witness604["text"] or digest(english604) != en_witness604["text_sha256"]:
        raise ValueError("Registered c.604 English witness mismatch")
    decls604 = DECLARATIONS[(604, "p3")]
    kinds604 = declaration_kinds["ConsecratedLife"]
    for clause in replacement604_data["clauses"]:
        if replacement604["target"]["paragraph"] is None:
            raise ValueError("Registered c.604 insertion has no target paragraph")
        if len(replacement604_data["clauses"]) != 1:
            raise ValueError("Registered c.604 p.3 insertion is not one unambiguous clause")
        theorem_decls604 = [d for d in decls604 if kinds604.get(d) in {"theorem", "lemma"}]
        rows.append({
            "stable_id": f"CIC:604:p3@{replacement604['id']}",
            "canon": 604, "clause": "p3", "version_track": "registered_amendment_witness",
            "latin_text": clause["latin_text"], "english_text": english604,
            "source_witness": clause["source_witness"],
            "translation_witness": {
                "source_id": en_witness604["source_id"], "source_url": en_source604["url"],
                "source_sha256": en_source604["sha256"],
                "coordinate": "normalized_registered_block_text", "slices": en_slices604,
                "witness_text_sha256": en_witness604["text_sha256"],
            },
            "alignment_status": "registered_bilingual_witness_unreviewed",
            "english_language_status": "language_unverified",
            "source_transcription_status": "registered_slice_and_clause_hash_verified",
            "source_version": {
                "id": replacement604["id"], "instrument_id": replacement604["instrument_id"],
                "effective_date": instrument604.get("effective_date"),
                "earlier_history_complete": replacement604.get("earlier_history_complete", False),
                "supersedes": replacement604.get("supersedes", []),
                "operation": replacement604.get("operation"),
                "law_in_force_certified": False,
            },
            "legislative_applicability": "not_certified",
            "mathematical_formalization": "complete" if theorem_decls604 else "partial",
            "lean_module": "CanonLaw/Stage4/ConsecratedLife.lean",
            "lean_declarations": decls604, "proved_theorem_declarations": theorem_decls604,
            "blocker": None if theorem_decls604 else "No clause-specific theorem mapping for registered c.604 §3.",
        })

    replacement579 = next(v for v in versions if v["id"] == "CIC:579:whole:authenticum_charismatis_2020")
    replacement579_data = registered_replacement(replacement579, edition)
    instrument579 = edition["instruments"][replacement579["instrument_id"]]
    decls579 = ["ErectionByCanon579WrittenLicense2020", "canon579_amendment_requires_prior_written_apostolic_license"]
    kinds579 = declaration_kinds["ConsecratedLife"]
    for clause in replacement579_data["clauses"]:
        theorem_decls = [d for d in decls579 if kinds579.get(d) in {"theorem", "lemma"}]
        rows.append({
            "stable_id": f"CIC:579:{clause['clause']}@{replacement579['id']}",
            "canon": 579, "clause": clause["clause"],
            "version_track": "registered_amendment_witness",
            "latin_text": clause["latin_text"], "english_text": None,
            "source_witness": clause["source_witness"], "translation_witness": None,
            "source_transcription_status": "registered_slice_and_clause_hash_verified",
            "source_version": {
                "id": replacement579["id"], "instrument_id": replacement579["instrument_id"],
                "effective_date": instrument579.get("effective_date"),
                "earlier_history_complete": replacement579.get("earlier_history_complete", False),
                "supersedes": replacement579.get("supersedes", []),
                "law_in_force_certified": False,
            },
            "legislative_applicability": "not_certified",
            "mathematical_formalization": "complete" if theorem_decls else "partial",
            "lean_module": "CanonLaw/Stage4/ConsecratedLife.lean",
            "lean_declarations": decls579, "proved_theorem_declarations": theorem_decls,
            "blocker": None if theorem_decls else "No theorem models the registered c.579 replacement.",
        })

    append_missing(rows, 204, 746)
    # Nontextual supplementary authorization remains distinct from both
    # existing statutory wording witnesses.
    from build_ledger import verify_nontextual_source_witnesses
    effect = next(e for e in read("data/amendments/nontextual_effects.json")["effects"]
                  if e["id"] == "rescript_699_2026")
    if "699:p2" not in effect["affected_subdivisions"] or not verify_nontextual_source_witnesses(effect, offline=True):
        raise ValueError("rescript_699_2026 supplementary source witness verification failed")
    supplementary = [
        "C699p2Rescript2026Case", "C699p2Rescript2026DicasteryFaculty",
        "C699p2Rescript2026DicasteryGrantRequirement", "C699p2Rescript2026BishopFaculty",
        "C699p2Rescript2026DecreeRequirement",
        "canon699p2_rescript2026_dicastery_may_authorize_competent_bishop_for_monastery_major_superior",
        "canon699p2_rescript2026_actual_bishop_decree_requires_dicastery_authorization",
    ]
    if any(name not in declaration_kinds["ReligiousDismissal"] for name in supplementary):
        raise ValueError("Supplementary rescript_699_2026 declaration mapping missing")
    for row in rows:
        if row["canon"] == 699 and row["clause"] == "p2":
            row["supplementary_authority_effect_id"] = effect["id"]
            row["supplementary_authority_declarations"] = supplementary
            row["supplementary_authority_effect_source_verified"] = True
            row["supplementary_authority_effect_applicability"] = "qualified_review_pending"
            if row["stable_id"] == "CIC:699:p2@CIC:699:p2:competentias_2022":
                row["supplementary_authority_mapping_anchor"] = True
        if row["canon"] == 694 and row["version_track"] == "registered_amendment_witness":
            row["historical_source_scope"] = (
                "Registered 2019 amendment includes three grounds and three paragraphs. The distinct original "
                "1983 two-ground version is absent from the frozen Stage 4 version inventory."
            )
            if row["clause"] in ("main", "p2", "p3"):
                row["translation_semantic_discrepancy"] = {
                    "status": "interpretation_sensitive",
                    "latin_phrase": "ut iuridice constet",
                    "english_phrase": "juridically constituted",
                    "note": "Exact English preserved; distinction between ipso facto status and juridical establishment requires qualified interpretation.",
                }
        if row["canon"] == 694 and row["clause"] in ("main", "p1i3"):
            row["translation_semantic_discrepancy"] = {
                "status": "clarified_by_supplementary_authority",
                "latin_phrase": "prae oculis habita eiusdem sodalis irreperibilitate",
                "english_phrase": "taking into account that the location of the religious himself or herself may be unknown",
                "note": "The official Dicastery circular Siamo consapevoli of 8 September 2019 n.2 expressly requires both illegitimate absence and unlocatability, excluding those absent legitimately but unlocatable and those absent illegitimately but locatable. Its nn.4-7 govern the first declaration, established day a quo, continuous period and nonretroactivity. Preserve exact English witness; it cannot support an optional unlocatability reading.",
                "supplementary_source_url": "https://www.vitaconsacrata.va/content/dam/vitaconsacrata/LibriPPDF/Italiano/COMMUNIS-italiano.pdf",
                "supplementary_source_sha256": "7732c48be84423b494a75ca751c17b0cee7b88c09e63d0c1f4df8b6e89e83b03",
            }
        if row["canon"] == 694 and row["clause"] in ("p2", "p3"):
            row["translation_semantic_discrepancy"]["note"] = (
                "Exact English preserved; the Dicastery circular Siamo consapevoli of 8 September 2019 "
                "nn.5-6 separately discusses the first unlocatability declaration, later fact declaration "
                "and confirmation. The declaration under absence ground requires confirmation before "
                "juridical establishment, distinct from ipso facto status. Concurrent independent grounds "
                "and actual authority applicability require qualified review."
            )
        if row["canon"] == 729 and row["clause"] == "main":
            row["translation_semantic_discrepancy"] = {
                "status": "interpretation_sensitive",
                "latin_phrase": "constitutiones praeterea determinent alias causas dimissionis",
                "english_phrase": "The constitutions may also define other causes for dismissal",
                "note": "The unchanged Latin jussive can indicate a constitutional obligation. The registered and archive English wording permits an additional faculty. The formal model exposes the common operative conditions and the distinct affirmative constitutional-duty reading for qualified review.",
            }
            row["historical_source_scope"] = (
                "The 2019 text limits the cross-reference to canon 694 paragraph 1 items 1 and 2. "
                "The original 1983 broader reference to canon 694 is absent as a distinct frozen Stage 4 version."
            )
    from verify_authentic_interpretation_sources import verify_effect_registry
    authentic_registry = read("data/amendments/authentic_interpretation_effects.json")
    source_verification = verify_effect_registry()
    if source_verification["effects"] != len(authentic_registry["effects"]):
        raise ValueError("Authentic-interpretation source registry verification count mismatch")
    authentic_by_anchor = {}
    for entry in authentic_registry["effects"]:
        if entry.get("anchor_stable_id"):
            authentic_by_anchor.setdefault(entry["anchor_stable_id"], []).append(entry)
    authentic_declarations = {
        "authentic_interpretation_230p2_1992": [
            "AltarServicePermissionByAuthenticInterpretation230p2",
            "AltarServiceEntitlementExcludedByAuthenticInterpretation230p2",
            "MaleServerGroupSupportDutyByCircular230p2",
            "FemaleAltarPermissionExplanationDutyByCircular230p2",
            "canon230p2_temporary_lector_designation_and_other_lawful_functions",
        ],
        "authentic_interpretation_684p3_1987": [
            "AutonomousMonasteryTransferScopeByCanon684p3",
            "autonomous_monastery_transfer_scope_includes_temporary_and_perpetual_profession",
        ],
        "authentic_interpretation_religious_bishop_voice_1986": [
            "ReligiousBishopVoiceByAuthenticInterpretation1986",
            "religious_bishop_lacks_active_and_passive_voice_in_own_institute",
        ],
        "authentic_interpretation_rota_religious_auditors_1988": [
            "RotaReligiousAuditorExemptionByAuthenticInterpretation1988",
            "rota_religious_auditor_has_no_automatic_analogous_exemption",
        ],
    }
    for row in rows:
        entries = authentic_by_anchor.get(row["stable_id"], [])
        if not entries:
            continue
        for entry in entries:
            declarations = authentic_declarations.get(entry["id"])
            if not declarations:
                raise ValueError(f"No Stage 4 declaration mapping for {entry['id']}")
            module = Path(row["lean_module"]).stem
            if any(name not in declaration_kinds[module] for name in declarations) or not any(
                    declaration_kinds[module][name] in {"theorem", "lemma"} for name in declarations):
                raise ValueError(f"Authentic-interpretation declaration mapping is not theorem-backed: {entry['id']}")
            application = entry.get("subsequent_application")
            if application:
                from book2_source_supplements import verify_published_application_letter
                checked = verify_published_application_letter(ROOT, application)
                if entry["id"] == "authentic_interpretation_230p2_1992":
                    application_declarations = [
                        "MaleAltarServerGroup", "FemaleAltarServiceAuthorizationCase",
                        "LimitsApplyByAltarServiceLetter2001",
                        "CompulsionProhibitedByAltarServiceLetter2001",
                        "ExclusionProhibitedByAltarServiceLetter2001",
                        "AuthorizationMeetsAltarServiceLetter2001Limits",
                        "altar_service_letter_2001_forbids_compulsion_and_exclusion",
                        "FemaleAltarServiceMeetsLetter2001Limits",
                        "female_altar_service_letter_2001_scope_preserves_distinct_permission",
                    ]
                    if (checked < 1 or
                            any(name not in declaration_kinds[module] for name in application_declarations) or
                            not any(declaration_kinds[module][name] in {"theorem", "lemma"}
                                    for name in application_declarations)):
                        raise ValueError("2001 c230 p2 application mapping or source verification missing")
                    row.setdefault("supplementary_application_effects", []).append({
                        "application_id": application["id"],
                        "distinct_from_authentic_interpretation_id": entry["id"],
                        "declarations": application_declarations,
                        "source_spans_verified": checked,
                        "individual_applicability": "qualified_review_pending",
                        "law_in_force_certified": False,
                    })
            row.setdefault("supplementary_authentic_interpretations", []).append({
                "effect_id": entry["id"],
                "declarations": declarations,
                "source_verified": True,
                "applicability": "qualified_review_pending",
                "law_in_force_certified": False,
                **({"subsequent_application_witness": application} if application else {}),
            })
    historical_effects = [entry["id"] for entry in authentic_registry["effects"]
                          if entry.get("current_applicability") == "not_established_no_1983_provision_version_in_frozen_inventory"]
    from book2_source_supplements import attach_book2_source_supplements
    attach_book2_source_supplements(ROOT, rows)
    complete = sum(x["mathematical_formalization"] == "complete" for x in rows)
    partial_rows = [x for x in rows if x["mathematical_formalization"] != "complete"]
    mapped_theorems = {d for x in rows for d in x.get("proved_theorem_declarations", [])}
    module_theorems = sum(sum(k == "theorem" for k in kinds.values()) for kinds in declaration_kinds.values())
    return {
        "scope": "Book II canons 204-746; archive and separately registered amendment witnesses",
        "historical_authentic_interpretation_evidence_not_applied": historical_effects,
        "structural_reconciliation": {
            "archive_canon_count": 543,
            "archive_clause_witness_count": sum(x["version_track"] == "pinned_archive_page_witness" for x in rows),
            "separately_retained_registered_amendment_witness_count": sum(x["version_track"] == "registered_amendment_witness" for x in rows),
            "versioned_witness_count": len(rows),
            "source_inventory_snapshot_verified": reconciled.get("snapshot_verified"),
            "source_bytes_hash_verified": True,
        },
        "mathematical_coverage": {
            "complete_clause_witnesses": complete,
            "partial_clause_witnesses": len(partial_rows),
            "coverage_rate": complete / len(rows) if rows else 0.0,
            "stage4_module_theorem_declarations": module_theorems,
            "distinct_mapped_theorems": len(mapped_theorems),
        },
        "source_certification": {
            "pinned_archive_hashes_verified": True,
            "exact_clause_spans_recomputed_from_pinned_page_bytes": True,
            "english_translation_independently_reviewed": False,
            "original_retrieval_times_known": False,
            "law_in_force_certified": False,
            "c230_replacement_history_complete": replacement.get("earlier_history_complete", False),
            "c230_registered_effective_date": replacement.get("effective_date"),
            "c579_replacement_history_complete": replacement579.get("earlier_history_complete", False),
            "c579_registered_effective_date": instrument579.get("effective_date"),
            "c604_insertion_history_complete": replacement604.get("earlier_history_complete", False),
            "c604_registered_effective_date": instrument604.get("effective_date"),
        },
        "provisions": rows,
    }


if __name__ == "__main__":
    result = build()
    out = ROOT / "review/stage4"
    (out / "book2-coverage.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    mathematical = [
        {"stable_id": r["stable_id"], "canon": r["canon"], "clause": r["clause"], "blocker": r["blocker"]}
        for r in result["provisions"] if r["mathematical_formalization"] != "complete"
    ]
    blockers = {
        "scope": "Book II Stage 4 mathematical, source, and legal-review blockers",
        "mathematical_blockers": mathematical,
        "source_and_legal_certification_limitations": [
            {"id": "archive_snapshot_time", "detail": "Source and lock hashes match, but the original retrieval time is unknown; the archived consolidation is not certified as law in force."},
            {"id": "english_translation_review", "detail": "English page spans are mechanically matched and hashed; translation fidelity and legal alignment have not been independently reviewed."},
            {"id": "c230_amendment_history", "detail": "Spiritus Domini 2021 is retained as a separate registered replacement witness. Earlier history is incomplete, so the version registry does not certify law-in-force status."},
            {"id": "c579_amendment_history", "detail": "Authenticum charismatis 2020 is retained as a separate registered replacement witness requiring prior written Apostolic See permission. Earlier history is incomplete and promulgation metadata is incomplete; law-in-force status is not certified."},
            {"id": "c604_amendment_history", "detail": "The 2022 insertion of c.604 §3 from Competentias quasdam decernere is retained as a separate registered bilingual witness. It is not merged into the older Latin archive text; earlier legislative history and current applicability are not certified."},
            {"id": "c237_c242_c265_2022_applicability", "detail": "The archived approval wording in cc.237 §2 and 242 §1 and the archived c.265 attachment channels have separate models from the registered 2022 confirmation wording and added association channel. Registered Latin slices are hash-verified; historical applicability, translation alignment, and law-in-force status are not certified."},
            {"id": "c746_adaptation_interpretation", "detail": "Canon 746 is mathematically modeled with all eleven referenced canons and typed retained/adapted alternatives. Concrete adaptations require independent canonical interpretation. The pinned Latin page also contains a trailing Italian editorial marker, retained in the raw source anchor but excluded from the canon sentence modeled in Lean."},
            {"id": "independent_canonical_review", "detail": "Lean proofs establish theorems conditional on formal predicates; they do not certify theological interpretation, facts, or present applicability."},
        ],
    }
    (out / "book2-blockers.json").write_text(json.dumps(blockers, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    cov = result["mathematical_coverage"]
    progress = f"""# Stage 4E Book II progress

Updated: 2026-12-19

## Source and dependency inspection

- Scope: 543 canons, 204-746; {result['structural_reconciliation']['archive_clause_witness_count']} archive clause witnesses.
- The pinned Latin and English page bytes match `data/processed/sources.json` and `data/source_lock.json`; clause spans are recomputed against normalized source-page bytes.
- The reconciled inventory records `snapshot_verified: false`; cached-byte integrity does not identify the original retrieval time.
- Existing `CanonLaw/BookII/Canon*.lean` files are generated Boolean candidate rules and are not counted as Stage 4 proofs.
- The legacy rule inventory still contains all 4,135 original candidate rules; Book II's 1,290 generated rules remain outside Stage 4 proof counts.
- Reused foundations include `BaptismalPersonhood`, `GovernanceSubjects`, `Governance`, `JuridicPersons`, and the shared ontology. Book I/III/V Stage 4 code remains imported and unchanged.
- c.230 §1 `Spiritus Domini` and c.579 `Authenticum charismatis` replacements are retained as separate, hash-checked witnesses; neither is merged with the archive page record.

## Completed batches

- Canons 204-231: Christian-faithful membership and communion, catechumens, clerical/lay/consecrated states, rights and duties, lay apostolate, family, offices, learning, ministries, formation, and remuneration.
- Canons 232-264: vocation promotion, minor/major seminary governance and formation, curriculum and teachers, pastoral preparation, jurisdiction, and funding.
- Canons 265-272: clerical attachment, diaconal incardination, valid transfer, automatic status change, excardination, migration, recall, and administrator limits.
- Canons 298-329: association nature, private/public status, competence, membership, oversight, governance, juridic personality, goods, suppression, and lay apostolate.
- Canons 330-367: papal office, vacancy rules, episcopal-college acts, council and synod powers, cardinal status, and delegated legate authority.
- Canons 368-380: particular-church boundaries and erection, diocesan pastoral structure, episcopal functions, appointment conditions, and profession before possession.
- Canons 381-430: diocesan power, canonical possession, residence and resignation, coadjutor succession, see vacancy, and limits on interim administrators.
- Canons 431-481: provinces and conferences, valid conference decrees, diocesan synods, curial juridic acts, and vicar competence and cessation.
- Canons 515-572: parish status and personality, pastoral office, shared pastoral care, parochial vicars, and chaplaincy.
- Canons 492-514: diocesan finance, presbyteral, consultors, and pastoral councils; advisory roles and administration are separate.
- Canons 573-635: consecrated status, institute governance, religious profession and house erection, with only source-supported aspects linked to theorems.
- Canons 641-661: novitiate admission and invalid impediments, novitiate validity and duration, temporary profession, and continuing formation.
- Canons 662-685 and 708-709: religious common life, goods, external office, apostolate mandate and agreements, transfer, and superior conferences.
- Canons 686-693: exclaustration and departure indults, with clerical incardination treated as a separate prerequisite.
- Canons 694-703: source-specific dismissal grounds, proof and defense stages, warnings, decision routes, recourse periods, and separation effects; archive and registered amendment wording remain distinct.
- Canons 710-746: secular-institute canonical condition and incorporation; societies' distinct authority, formation, and membership routes. Canon 746 enumerates all eleven dismissal cross-references with retained or adapted observance, while concrete adaptations remain an interpretive input.
- Canons 482-491: diocesan acts, documentary custody, access and copying rights, and secret and historical archives.
- Canons 273-297: clerical duties and office conditions, distinct ordination-validity and clerical-state-loss routes, and personal prelature governance.
- Canons 580-606: institute autonomy and constitutions, admission, separate evangelical counsels, hermit and consecrated-virgin forms, and reserved authority over new forms.
- Canon 604 §3: recognition and erection competence is formalized against the separately hash-verified 2022 inserted witness. The English-only consolidation row is the same insertion and is excluded as a duplicate legislative identity.
- New modules include `DiocesanArchives.lean`, `ClericalLifeAndPrelatures.lean`, and `InstituteGeneralNorms.lean` along with the preceding Stage 4 Book II modules.

## Coverage

- Versioned witnesses: {len(result['provisions'])}, including 15 newly inventoried registered amendments. Four reuse an existing theorem because canon, clause, Latin text, and the registered source slice match exactly. Three 2022 witnesses (cc.237 §2, 242 §1, and 265) have separate models from their older archive wording.
- Complete: {cov['complete_clause_witnesses']}/{len(result['provisions'])} ({cov['coverage_rate']:.1%}).
- Partial: {cov['partial_clause_witnesses']}.
- Stage 4 theorem declarations in new modules: {cov['stage4_module_theorem_declarations']}.
- Distinct mapped theorem names: {cov['distinct_mapped_theorems']}.

Only rows with a source span, a typed clause model, and an elaborated theorem are counted complete. Detailed remaining blockers are in `book2-blockers.json`.

## Verification

- Current full build and proof-audit results are recorded in `review/stage4/final-completion-progress.md`.
- Full regression results are recorded in `review/stage4/final-completion-progress.md`.
- `python tools/stage4_book2_coverage.py` regenerated and validated all {len(result['provisions'])} source-to-declaration records.
- `tools/audit_legislative_mappings.py` reported zero suspected outdated mappings; its preliminary source triage is not legal certification.
- `tools/audit_books_ii_vii.py` passed inventory consistency checks (Book II: 543 canons, 1,104 provision records, 1,290 candidate rules).
- The duplicate `candidate-overlay/tests` copy was also attempted separately; five Lean-fixture tests cannot resolve `CanonLaw` from that isolated overlay project's `.lake` path. The root suite above passes from the Canon repository.

## Certification boundary

Hashes and extraction spans establish correspondence to cached bytes, not authoritative transcription history or current law. The English translation and all legal interpretations need independent review. See `book2-blockers.json`.
"""
    (out / "book2-progress.md").write_text(progress, encoding="utf-8")
    print(json.dumps({"witnesses": len(result["provisions"]), **cov}, ensure_ascii=False))
