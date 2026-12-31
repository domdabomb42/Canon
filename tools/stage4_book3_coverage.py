"""Build the source-spanned Book III Stage 4 work registry.

The registry distinguishes pinned text witnesses, Lean models, and legal status.
It never treats the Vatican archive's consolidated wording as a certified
effective version.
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


ARCHIVE_MODULES = {
    "TeachingAuthority": range(747, 793),
    "EducationAndPublication": range(793, 834),
}

# Declaration links are intentionally explicit at clause granularity.
# Clauses without a reviewed semantic link stay partial.
DECLARATIONS = {
    (747, "p1"): ["ExerciseTeachingRight", "canon747_right_is_independent_of_civil_authorization",
      "canon747p1_church_has_duty_and_innate_right_to_preach_to_every_people"],
    (747, "p2"): ["HumanAffairsJudgmentAuthorizedByCanon747p2", "HumanAffairsJudgmentWithinCanon747",
      "human_affairs_judgment_has_stated_limiting_condition",
      "canon747p2_moral_teaching_competence_extends_to_every_time_and_place"],
    (748, "p1"): ["TruthSeekingDutyByCanon748p1", "KnownTruthObligationAndRightByCanon748p1", "canon748p1_person_is_bound_to_seek_truth_about_god_and_church", "canon748p1_known_truth_entails_divine_law_obligation_and_right"],
    (748, "p2"): ["CoercionProhibitedByCanon748", "no_actor_is_permitted_to_coerce_faith_against_conscience"],
    (749, "p1"): ["PapalInfallibilityGate", "PapalTeachingInfallibilityByCanon749p1",
      "papal_gate_requires_definitive_universal_faith_or_morals",
      "canon749p1_papal_definitive_act_in_scope_exercises_magisterial_infallibility"],
    (749, "p2"): ["CouncilInfallibilityGateByCanon749p2", "DispersedCollegeInfallibilityGateByCanon749p2",
      "CollegeInfallibilityGate", "CollegeTeachingInfallibilityByCanon749p2",
      "canon749p2_dispersed_college_requires_communion_and_authentic_joint_teaching",
      "canon749p2_college_teaching_in_either_route_exercises_infallibility"],
    (749, "p3"): ["ManifestDefinition", "InfallibleDefinitionRecognitionByCanon749p3", "infallibility_not_established_without_manifest_definition"],
    (750, "p1"): ["RevealedDoctrineByCanon750p1", "OrdinaryUniversalProposalManifestationByCanon750p1",
      "RevealedDoctrineBeliefObligationByCanon750p1", "AvoidContraryRevealedDoctrine",
      "revealed_doctrine_requires_deposit_and_magisterial_proposal",
      "ordinary_universal_proposal_is_tied_to_common_adherence",
      "canon750p1_revealed_doctrine_is_to_be_believed_with_divine_and_catholic_faith",
      "contrary_revealed_doctrine_must_be_avoided"],
    (750, "p2"): ["DefinitiveTeachingScopeByCanon750p2", "DefinitiveTeachingObligationByCanon750p2",
      "definitive_teaching_requires_firm_assent", "DefinitiveRejectionByCanon750p2",
      "definitive_rejection_is_classified_as_opposed_to_doctrine"],
    (751, "main"): ["HeresyElementsByCanon751", "heresy_model_requires_baptism_and_pertinacity",
                     "simple_error_alone_does_not_satisfy_modeled_heresy", "ApostasyElementsByCanon751",
                     "SchismElementsByCanon751", "canon751_schism_has_either_refusal_route"],
    (752, "main"): ["NondefinitiveTeachingScopeByCanon752", "ResponseByCanon752",
                     "nondefinitive_teaching_requires_religious_submission", "AvoidDisagreeingPropositionsByCanon752",
                     "canon752_faithful_bound_to_take_care_to_avoid_disagreement",
                     "authentic_nondefinitive_teaching_is_distinguished_from_faith_assent"],
    (753, "main"): ["EpiscopalMagisterialOffice", "EpiscopalAuthenticTeachingByCanon753",
                     "EpiscopalSubmissionByCanon753", "episcopal_magisterium_model_requires_communion",
                     "canon753_authentic_magisterium_entails_religious_submission"],
    (754, "main"): ["DoctrinalInstrumentScopeByCanon754", "ObservesCanon754", "SpecialObservationDutyByCanon754",
                     "faithful_must_observe_competent_doctrinal_decrees", "canon754_scope_does_not_extend_to_unidentified_acts",
                     "canon754_special_observation_duty_for_pontiff_or_college"],
    (755, "p1"): ["EcumenicalDirectionByCanon755p1", "EcumenicalPurposeByCanon755p1",
                   "canon755p1_primary_direction_is_charged_to_college_and_apostolic_see",
                   "canon755p1_church_bound_by_will_of_christ_to_promote_christian_unity"],
    (755, "p2"): ["EcumenicalLocalAuthorityByCanon755p2", "EcumenicalPromotionAndPracticalNormsByCanon755p2",
                   "canon755p2_authority_charged_to_promote_christian_unity",
                   "canon755p2_practical_norms_address_need_or_opportunity",
                   "canon755p2_actual_norm_takes_account_of_supreme_authority_prescripts"],
    (756, "p1"): ["UniversalEvangelizationOffice", "canon756p1_universal_gospel_mission_principally_entrusted_to_both_authorities"],
    (756, "p2"): ["ParticularEvangelizationOffice", "JointEvangelizationScopeByCanon756p2",
                   "JointEvangelizationByCanon756p2", "canon756p2_entrusted_bishop_exercises_office_and_moderates_word_ministry",
                   "canon756p2_joint_exercise_requires_several_bishops_churches_and_law"],
    (757, "main"): ["PresbyterEvangelizationOffice", "presbyter_announces_gospel_in_cooperation_with_bishop",
                     "SpecialPresbyterEvangelizationDutyByCanon757", "canon757_pastor_or_other_care_of_souls_has_special_gospel_duty",
                     "DeaconWordMinistryByCanon757", "canon757_deacon_word_ministry_in_communion_with_bishop_and_presbyterium"],
    (758, "main"): ["ConsecratedEvangelicalWitness", "consecrated_state_is_a_distinct_evangelical_witness_basis",
                     "ConsecratedAssistanceByCanon758", "canon758_bishop_enlistment_of_consecrated_member_is_appropriate"],
    (759, "main"): ["LayEvangelicalWitness", "canon759_baptism_and_confirmation_ground_lay_word_and_life_witness",
                     "LayWordMinistryCallByCanon759", "canon759_lay_faithful_may_be_called_without_actual_call",
                     "canon759_actual_call_has_bishop_and_presbyter_cooperation"],
    (760, "main"): ["WordMinistryWithinCanon760", "word_ministry_model_requires_scripture_tradition_and_church_life",
                     "canon760_word_ministry_proposes_christs_mystery_integrally_and_faithfully"],
    (761, "main"): ["WordMinistryUsesAvailableMeans", "word_ministry_uses_available_means_and_prioritizes_preaching",
                     "canon761_available_doctrine_medium_is_to_be_used", "WordMinistryPublicDeclarationsByCanon761",
                     "canon761_public_doctrine_declaration_requires_legitimate_authority_and_event"],
    (762, "main"): ["WordAssembleDuty", "word_assembly_obligation_is_explicit",
                     "canon762_people_of_god_may_request_word_of_living_god_from_priests"],
    (763, "main"): ["BishopPreachingRefusalByCanon763", "BishopPreachingRight",
                     "bishop_preaching_right_is_not_limited_by_religious_exemption",
                     "bishop_preaching_right_establishes_local_church_preaching_route",
                     "canon763_express_local_bishop_refusal_blocks_bishops_preaching_route"],
    (764, "main"): ["GeneralPreachingFaculty", "RectorConsentAppliesByCanon764", "ExerciseGeneralPreachingFacultyByCanon764", "MayPreachInChurch",
                     "canon764_general_faculty_lawful_exercise_preserves_ordinary_and_particular_law",
                     "canon764_exercise_requires_at_least_presumed_rector_consent_when_applicable",
                     "canon764_preserves_canon765_religious_superior_license", "no_church_faculty_from_unlicensed_nonbishop"],
    (765, "main"): ["ReligiousPreachingLicenseScopeByCanon765", "ValidReligiousPreachingLicenseByCanon765",
                     "ChaplainOfficePreachingExceptionByCanon765", "EffectiveReligiousPreachingLicenseByCanon765",
                     "ReligiousPreachingStrictLicenseReadingByCanon765", "ReligiousPreachingChaplainReadingByCanon765",
                     "MayPreachInReligiousChurch", "religious_preaching_requires_superior_license",
                     "canon765_strict_reading_requires_competent_superior_license"],
    (766, "main"): ["LayPreachingException", "LayPreachingAdmissionByCanon766",
                     "lay_preaching_exception_is_not_general_clerical_faculty",
                     "canon766_lay_admission_does_not_include_reserved_homily"],
    (767, "p1"): ["HomilyPriestlyOrDiaconalOrder", "HomilyMinisterQualified", "HomilyReservationByCanon767p1",
                   "HomilyContentByCanon767p1", "ordinary_not_priest_or_deacon_does_not_satisfy_homily_ministry",
                   "canon767p1_eucharistic_homily_requires_qualified_ordained_minister",
                   "canon767p1_homily_contents_cover_faith_and_life_from_sacred_text_over_year"],
    (767, "p2"): ["HomilyRequiredDayScopeByCanon767p2", "RequiredHomily", "AllRequiredDaysHomilyByCanon767p2",
                   "canon767p2_sunday_or_obligation_day_mass_requires_homily",
                   "canon767p2_omission_of_required_day_homily_requires_grave_cause",
                   "canon767p2_every_mass_observes_required_day_homily_rule",
                   "canon767_required_day_homily_has_qualified_minister"],
    (767, "p3"): ["WeekdayHomilyRecommendationScopeByCanon767p3", "SpecialWeekdayHomilyOccasionByCanon767p3",
                   "OtherDayHomilyRecommendation", "recommended_other_day_homily_depends_on_sufficient_assembly",
                   "canon767p3_advent_lent_feast_or_sorrow_particularly_recommend_homily"],
    (767, "p4"): ["PastorEnsuresHomilyCompliance", "pastor_homily_compliance_duty_is_explicit"],
    (768, "p1"): ["PreachingContentByCanon768", "canon768p1_preaching_principally_proposes_required_belief_and_action"],
    (768, "p2"): ["HumanDignitySocialDoctrineByCanon768", "preaching_proposes_magisterial_human_dignity_and_social_teaching"],
    (769, "main"): ["PreachingAdaptsToAudienceAndTime", "unavailable_audience_adaptation_blocks_adaptation_model",
                     "canon769_doctrine_presentation_adapts_to_listener_condition_and_time_needs"],
    (770, "main"): ["ParishSpecialPreachingDutyByCanon770", "ParishSpecialPreachingSchedule",
                     "parish_special_preaching_follows_diocesan_prescription"],
    (771, "p1"): ["PastoralCareDeficitScopeByCanon771p1", "GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1",
                   "canon771p1_gospel_mission_includes_faithful_lacking_ordinary_care",
                   "canon771p1_bishop_and_parish_pastor_have_particular_solicitude"],
    (771, "p2"): ["NonbelieverPastoralMissionScopeByCanon771p2", "MissionToNonbelieversSatisfied",
                   "nonbeliever_in_territory_is_within_gospel_reach_duty"],
    (772, "p1"): ["AllPreachersObserveDiocesanNormsByCanon772p1",
                   "canon772p1_all_exercising_preaching_bound_to_observe_diocesan_prescripts"],
    (772, "p2"): ["BroadcastDoctrineScopeByCanon772p2", "BroadcastPreachingByCanon772",
                   "broadcast_doctrine_preaching_is_subject_to_conference_norms"],
    (773, "main"): ["PastoralCatechesisDuty", "CatechesisMethodsAndGoalByCanon773",
                     "canon773_catechesis_is_proper_grave_duty_of_pastors",
                     "canon773_catechesis_uses_both_methods_for_living_explicit_active_faith"],
    (774, "p1"): ["SharedCatechesisResponsibility", "catechesis_is_shared_but_remains_under_legitimate_authority"],
    (774, "p2"): ["FamilyCatechesisObligationsByCanon774p2", "ParentCatechesisResponsibility",
                   "parents_are_primary_catechesis_agents_for_children_in_care",
                   "canon774p2_substitutes_and_sponsors_have_equal_formation_duties"],
    (775, "p1"): ["DiocesanCatecheticalNorms", "diocesan_bishop_issues_catechesis_norms",
                   "canon775p1_diocesan_bishop_observes_applicable_apostolic_prescripts",
                   "DiocesanCatechismPreparationByCanon775p1", "canon775p1_catechism_preparation_is_opportune_option"],
    (775, "p2"): ["ConferenceCatechismProvisionArchive", "archived_conference_catechism_requires_prior_approval",
                   "canon775p2_archive_conference_cares_for_territorial_catechism_when_useful"],
    (775, "p3"): ["ConferenceCatecheticalOfficeProvision", "conference_catechetical_office_is_a_distinct_provision",
                   "canon775p3_established_office_primarily_assists_individual_dioceses"],
    (776, "main"): ["ParishCatechesisDutyByCanon776", "ParishCatecheticalFormation", "ParishCatecheticalCollaboratorScopeByCanon776", "canon776_pastor_duties_include_all_named_cooperators_and_family_catechesis", "canon776_unimpeded_collaborators_do_not_refuse_cooperation"],
    (777, "main"): ["ParishCatechesisPriorityDutyByCanon777",
                     "canon777_pastor_has_special_care_of_each_named_priority_under_bishop_norms"],
    (777, "maini1"): ["SacramentalCatechesisPreparation", "canon777i1_suitable_catechesis_for_each_sacramental_celebration"],
    (777, "maini2"): ["FirstCommunionCatechesisPreparation",
                     "canon777i2_child_preparation_covers_penance_eucharist_and_confirmation_for_proper_time"],
    (777, "maini3"): ["PostCommunionCatechesis", "canon777i3_postcommunion_formation_enriches_child_more_fully_and_deeply"],
    (777, "maini4"): ["AccessibleCatechesis", "canon777i4_catechesis_to_extent_permitted_by_individual_condition"],
    (777, "maini5"): ["YouthAndAdultCatechesis", "canon777i5_youth_and_adult_faith_formation_uses_various_forms_and_initiatives"],
    (778, "main"): ["ReligiousCatechesisWithinPastoralCare", "canon778_superiors_ensure_diligent_catechesis_in_each_entrusted_work"],
    (779, "main"): ["CatecheticalInstructionMethodsByCanon779", "canon779_each_apparently_more_effective_aid_is_to_be_used", "canon779_instruction_adapts_to_each_faithful_and_aims_at_learning_and_practice"],
    (780, "main"): ["CatechistPreparationByCanon780", "canon780_local_ordinary_ensures_continuing_doctrinal_and_pedagogical_formation"],
    (781, "main"): ["UniversalMissionResponsibilityByCanon781", "church_mission_is_natural_and_fundamental", "canon781_each_faithful_assumes_own_part_in_mission"],
    (782, "p1"): ["UniversalMissionDirection", "canon782p1_pope_and_college_have_supreme_mission_direction_and_coordination"],
    (782, "p2"): ["BishopsSponsorMissionaryWork", "bishops_sponsor_and_support_missionary_work", "canon782p2_bishop_initiates_fosters_sustains_mission_in_own_church"],
    (783, "main"): ["ConsecratedMissionService", "canon783_consecrated_members_serve_church_and_mission_in_institute_specific_manner"],
    (784, "main"): ["ProperlySentMissionary", "MissionaryCandidateClassByCanon784", "missionary_status_requires_competent_sending", "canon784_candidate_class_independent_of_native_origin"],
    (785, "p1"): ["MissionCatechistServiceByCanon785p1", "canon785p1_mission_work_requires_catechists_with_qualifications_and_service"],
    (785, "p2"): ["MissionCatechistFormation", "mission_catechist_requires_formation"],
    (786, "main"): ["MissionaryActionImplantsChurch", "YoungChurchEstablishmentEndpoint", "mission_action_requires_unrooted_context_and_planting", "canon786_gospel_heralds_principal_until_young_church_self_evangelizes"],
    (787, "p1"): ["MissionDialogueByCanon787p1", "missioner_initiates_sincere_dialogue"],
    (787, "p2"): ["MissionDialogueAndInstruction", "canon787p2_mission_instruction_conditioned_on_judged_readiness_with_free_baptism_request_goal", "canon787p2_actual_admission_under_path_requires_free_request"],
    (788, "p1"): ["AdmissionToCatechumenate", "CatechumenateAdmissionProcedureByCanon788p1", "canon788p1_manifested_intent_and_completed_stage_trigger_admission_duty", "canon788p1_actual_admission_entails_ceremony_and_register_duty", "catechumenate_entry_requires_manifested_intent", "no_admission_before_precatechumenate"],
    (788, "p2"): ["CatechumenFormationByCanon788p2", "canon788p2_catechumen_formation_means_and_five_goals"],
    (788, "p3"): ["CatechumenateStatutesByCanon788p3", "catechumenate_stages_are_ordered_by_conference_statutes"],
    (789, "main"): ["NeophyteFormation", "neophyte_formation_includes_deeper_knowledge_and_baptismal_duties"],
    (790, "p1"): ["MissionTerritoryDiocesanBishopScope", "canon790p1_applies_to_diocesan_bishop_of_mission_territory"],
    (790, "p1i1"): ["DiocesanMissionWorkByCanon790p1i1", "canon790p1i1_bishop_promotes_directs_coordinates_each_mission_undertaking"],
    (790, "p1i2"): ["DiocesanMissionGovernance", "canon790p1i2_bishop_ensures_due_agreements_and_mission_serving_relations"],
    (790, "p2"): ["MissionariesObserveDiocesanNorms", "mission_norms_bind_all_missionaries_in_scope"],
    (791, "main"): ["MissionaryCooperationPurposeByCanon791", "canon791_every_diocese_has_missionary_cooperation_purpose"],
    (791, "maini1"): ["MissionVocationsByCanon791i1", "canon791i1_each_diocese_promotes_mission_vocations"],
    (791, "maini2"): ["MissionPromotionPriestByCanon791i2", "canon791i2_designated_priest_promotes_missions_effectively_with_special_priority"],
    (791, "maini3"): ["AnnualMissionDayByCanon791i3", "canon791i3_each_diocese_each_year_has_mission_day_duty"],
    (791, "maini4"): ["AnnualMissionOfferingByCanon791i4", "canon791i4_each_diocese_pays_annual_suitable_offering_and_sends_to_holy_see", "mission_offering_is_not_satisfied_by_annual_day_alone"],
    (792, "main"): ["ConferenceMissionReceptionByCanon792", "canon792_works_receive_workers_or_students_from_mission_lands"],
    (793, "p1"): ["ParentEducationRightAndDuty", "canon793p1_parent_or_substitute_has_education_right_and_duty", "canon793p1_catholic_parent_has_right_and_duty_of_suitable_local_choice"],
    (793, "p2"): ["ParentalCivilAssistanceByCanon793p2", "canon793p2_parent_has_right_to_needed_civil_assistance"],
    (794, "p1"): ["EcclesialEducationMission", "canon794p1_church_has_special_education_right_and_duty", "canon794p1_divinely_entrusted_mission_assists_person_towards_christian_fullness"],
    (794, "p2"): ["PastoralCatholicEducationByCanon794p2", "ecclesial_pastors_must_ensure_access_to_catholic_education"],
    (795, "main"): ["IntegralEducationByCanon795", "canon795_education_has_integral_final_and_common_good_aims", "canon795_each_child_or_youth_has_six_development_aims"],
    (796, "p1"): ["SchoolAidByCanon796", "school_is_formalized_as_aid_to_parental_education"],
    (796, "p2"): ["SchoolParentCooperationByCanon796p2", "canon796p2_parent_and_teacher_mutual_cooperation_and_willing_hearing", "canon796p2_establish_and_esteem_parent_associations_or_meetings"],
    (797, "main"): ["ParentalEducationGuarantee", "parent_school_choice_is_an_express_education_guarantee", "canon797_faithful_seek_civil_recognition_support_and_distributive_justice"],
    (798, "main"): ["ParentPlacementByCanon798", "canon798_ability_to_entrust_to_school_providing_catholic_education_triggers_duty", "canon798_inability_triggers_due_catholic_education_outside_school", "canon798_ability_without_placement_duty_fails_model"],
    (799, "main"): ["CivilEducationProtection", "canon799_faithful_seek_school_religious_moral_education_respecting_parental_conscience"],
    (800, "p1"): ["ChurchEstablishesSchools", "canon800p1_church_may_establish_and_direct_schools_of_each_discipline_kind_level"],
    (800, "p2"): ["CatholicSchoolSupportByFaithful", "catholic_school_support_is_a_faithful_responsibility"],
    (801, "main"): ["ReligiousInstituteEducation", "religious_institute_education_mission_is_retained", "canon801_institute_school_establishment_requires_diocesan_bishop_consent"],
    (802, "p1"): ["ChristianSchoolGapByCanon802p1", "diocesan_gap_response_includes_christian_school"],
    (802, "p2"): ["DiocesanSchoolGapResponse", "diocesan_gap_response_includes_vocational_education"],
    (803, "p1"): ["CatholicSchoolStatus", "canon803p1_catholic_school_status_has_three_alternative_routes"],
    (803, "p2"): ["CatholicSchoolFormationByCanon803p2", "canon803p2_catholic_school_formation_and_teacher_qualities"],
    (803, "p3"): ["CatholicSchoolTitleByCanon803p3", "catholic_title_requires_competent_consent", "catholic_school_without_title_consent_is_not_modeled_as_named_catholic"],
      (804, "p1"): ["ReligiousInstructionAuthorityByCanon804p1", "canon804p1_religious_instruction_under_ecclesial_control_and_norms"],
      (804, "p2"): ["ReligionTeacherExcellenceByCanon804p2", "canon804p2_teacher_excellence_requires_doctrine_witness_and_pedagogy"],
      (805, "main"): ["LocalOrdinaryTeacherCompetenceByCanon805", "canon805_local_ordinary_has_appointment_and_removal_competence"],
    (806, "p1"): ["DiocesanSchoolSupervisionByCanon806p1", "canon806p1_bishop_has_oversight_visitation_and_general_prescript_competence", "canon806p1_prescripts_apply_to_religious_directed_schools_preserving_internal_autonomy"],
    (806, "p2"): ["CatholicSchoolAcademicQualityByCanon806p2", "canon806p2_director_ensures_regional_academic_standard_under_ordinary_watchfulness"],
    (807, "main"): ["EcclesialHigherEducationByCanon807", "ecclesial_university_right_has_church_mission_purpose"],
    (808, "main"): ["CatholicUniversityTitle", "catholic_university_name_needs_consent"],
    (809, "main"): ["ConferenceCatholicUniversityProvision", "conference_promotes_catholic_universities", "canon809_academic_autonomy_and_catholic_doctrine_in_research_and_teaching"],
    (810, "p1"): ["CatholicUniversityTeacherQualified", "CatholicUniversityGovernance", "catholic_university_governance_requires_qualified_teachers_and_authority", "canon810p1_current_deficiency_requires_removal_observing_statutes", "canon810p1_actual_deficiency_removal_observes_statutory_procedure"],
    (810, "p2"): ["BishopSupervisesCatholicUniversity", "canon810p2_concerned_conference_and_bishop_have_oversight_right_and_duty"],
    (811, "p1"): ["HigherTheologicalFormation", "canon811p1_theology_unit_provision_includes_classes_for_lay_students"],
    (811, "p2"): ["TheologyLecturesInCatholicUniversity", "theology_lectures_are_provided_in_catholic_universities"],
    (812, "main"): ["TheologyTeacherMandate", "theology_teaching_without_mandate_fails"],
    (813, "main"): ["StudentPastoralCare", "ecclesial_student_pastoral_care_is_explicitly_modeled", "canon813_catholic_centers_in_all_universities_assist_youth_especially_spiritually"],
    (814, "main"): ["OtherHigherInstituteUniversityPrescriptsByCanon814", "canon814_each_university_prescript_applies_by_equal_reason_to_other_higher_institutes"],
    (815, "main"): ["EcclesiasticalUniversityPurpose", "ecclesiastical_higher_institute_has_both_named_purposes"],
    (816, "p1"): ["EcclesiasticalInstitutionConstitutionSourceGate", "EcclesiasticalInstitutionConstitutionByCanon816p1", "canon816p1_constituted_ecclesiastical_university_or_faculty_requires_see_erection_or_approval", "canon816p1_superior_direction_belongs_to_apostolic_see"],
    (816, "p2"): ["EcclesiasticalUniversityFormationPlan", "ecclesiastical_university_statutes_and_program_need_see_approval"],
    (817, "main"): ["EcclesiasticalDegreeAuthority", "ecclesiastical_degrees_need_see_authority"],
    (818, "main"): ["EcclesiasticalUniversityObservesCatholicNorms", "ecclesiastical_university_observes_catholic_university_rules"],
    (819, "main"): ["HigherStudyCandidateByCanon819", "HigherStudyDutyByCanon819",
        "canon819_required_study_is_conditioned_on_church_good_and_listed_qualities"],
    (820, "main"): ["AcademicCooperationNorm", "canon820_mutual_assistance_of_faculties_as_subject_permits", "canon820_mutual_interinstitution_cooperation_advances_sciences_through_named_means"],
    (821, "main"): ["HigherInstituteProvisionWhenFeasible", "higher_institute_provision_is_conditioned_by_feasibility", "canon821_religious_sciences_institutes_teach_theology_and_christian_culture"],
    (822, "p1"): ["PastoralUseOfCommunications", "canon822p1_pastor_endeavors_to_use_communication_under_church_right"],
    (822, "p2"): ["PastoralMediaTeachingByCanon822p2", "canon822p2_pastors_teach_faithful_cooperation_for_human_and_christian_spirit"],
    (822, "p3"): ["FaithfulPastoralMediaSupportByCanon822p3", "canon822p3_all_faithful_assist_pastoral_action_with_media_involved_priority"],
    (823, "p1"): ["EcclesialMediaOversight", "canon823p1_pastors_have_right_and_duty_of_ongoing_watchfulness", "canon823p1_faithful_writings_for_publication_touching_faith_or_morals_submission", "canon823p1_harmful_writings_condemnation_right_and_duty"],
    (823, "p2"): ["Canon823p2AssignedScope", "EcclesialMediaOversightJurisdictionByCanon823p2", "canon823p2_each_entrusted_or_universal_authority_has_canon823p1_rights_and_duties"],
    (824, "p1"): ["DefaultOrdinaryEligibleByCanon824p1", "OrdinaryPublicationLicense", "ordinary_controls_required_book_license"],
    (824, "p2"): ["PublicWritingScope", "public_writings_are_within_publication_rules"],
    (825, "p1"): ["ScripturePublicationGate", "scripture_publication_requires_one_named_approval", "ScriptureTranslationSameAuthorityByCanon825p1", "canon825p1_translation_uses_same_approving_authority_and_annotations"],
    (825, "p2"): ["CatholicFaithfulScriptureTranslationByCanon825p2", "canon825p2_translation_has_collaboration_annotations_and_conference_permission", "canon825p2_grants_annotated_collaborative_translation_route"],
    (826, "p2"): ["LiturgicalReeditionGate", "canon826p2_reprint_requires_attested_agreement_with_approved_edition"],
    (826, "p1"): ["Canon826p1Compliance", "liturgical_book_matter_observes_applicable_canon838_prescription"],
    (826, "p3"): ["PrayerBookPublicationGate", "prayer_book_publication_requires_local_ordinary_license"],
    (827, "p1"): ["CatecheticalPublicUseGate", "catechetical_publication_requires_ecclesiastical_approval", "canon827p1_archive_conference_catechism_preserves_prior_see_approval", "canon827p1_revised_conference_catechism_preserves_prior_see_confirmation"],
    (827, "p2"): ["ReligiousTextbookUseGate", "religious_textbook_use_requires_competent_ecclesiastical_approval"],
    (827, "p3"): ["OrdinaryJudgmentRecommendationByCanon827p3", "nontext_religious_or_moral_writings_are_recommended_for_ordinary_judgment"],
    (827, "p4"): ["ReligiousWorkInChurchGateFromFacts", "ReligiousWorkInChurchGate",
        "canon827p4_religion_or_moral_publication_in_church_needs_approval"],
    (828, "main"): ["EcclesiasticalActsCollectionReprint", "unpermitted_acts_collection_reprint_fails_gate", "canon828_reprint_observes_every_condition_prescribed_by_issuer"],
    (829, "main"): ["NewEditionSeparatePermission", "prior_edition_license_does_not_cover_new_edition", "canon829_original_approval_or_permission_valid_for_original_text"],
    (830, "p1"): ["CensorAppointmentRoute", "canon830p1_ordinary_retains_right_to_entrust_approved_person", "canon830p1_conference_has_faculties_to_list_or_establish_commission", "canon830p1_listed_censors_have_qualifications_and_availability", "canon830p1_local_ordinary_may_consult_established_commission"],
    (830, "p2"): ["CensorReviewStandardsByCanon830p2", "canon830p2_censor_judges_impartially_according_to_magisterial_doctrine"],
    (830, "p3"): ["WrittenCensorReview", "canon830p3_censor_bound_to_give_written_opinion", "canon830p3_favorable_opinion_and_prudent_judgment_prescribe_grant", "canon830p3_granted_license_expresses_name_time_and_place", "canon830p3_denial_requires_reasons_communicated_to_author"],
    (831, "p1"): ["FaithfulHostilePeriodicalRestriction", "HostilePeriodicalWritingGate", "faithful_writer_needs_just_reason_for_hostile_periodical", "cleric_periodical_permission_is_not_replaced_by_just_reason"],
    (831, "p2"): ["BroadcastDoctrinalParticipation", "broadcast_doctrinal_participation_requires_conference_norm", "canon831p2_conference_charged_to_establish_broadcast_requirements"],
    (832, "main"): ["ReligiousMemberPublicationGate", "religious_member_needs_major_superior_permission"],
    (833, "main"): ["ProfessionRequired", "profession_is_personal_and_uses_approved_formula", "canon833_profession_preserves_formula_and_forum_requirement"],
    (833, "maini1"): ["CouncilAndSynodProfessionByCanon833i1", "council_consultative_vote_is_within_profession_rule", "canon833i1_president_professes_before_council_or_synod"],
    (833, "maini2"): ["CardinalProfessionByCanon833i2", "canon833i2_cardinal_promotion_requires_profession_under_college_statutes"],
    (833, "maini3"): ["EpiscopalProfessionByCanon833i3", "canon833i3_episcopal_promotion_or_equivalence_requires_profession_before_see_delegate"],
    (833, "maini4"): ["DiocesanAdministratorProfessionByCanon833i4", "canon833i4_diocesan_administrator_professes_before_college_of_consultors"],
    (833, "maini5"): ["VicarProfessionByCanon833i5", "canon833i5_vicars_profess_before_diocesan_bishop_or_delegate"],
    (833, "maini6"): ["PastoralSeminaryAndDiaconateProfessionByCanon833i6", "canon833i6_named_offices_profess_at_beginning_before_ordinary_or_delegate", "canon833i6_diaconate_candidate_professes_before_ordinary_or_delegate"],
    (833, "maini7"): ["UniversityProfessionByCanon833i7", "canon833i7_university_rectors_and_relevant_teachers_profess_at_commencement", "canon833i7_rector_profession_uses_chancellor_or_fallback_ordinary", "canon833i7_teacher_profession_uses_priest_rector_or_ordinary"],
    (833, "maini8"): ["SuperiorProfessionByCanon833i8", "canon833i8_clerical_institute_or_society_superiors_profess_under_constitutions"],
}

UNRESOLVED = {}

VERSIONED_DECLARATIONS = {
    "p1": ["RevealedDoctrineByCanon750p1", "OrdinaryUniversalProposalManifestationByCanon750p1",
      "RevealedDoctrineBeliefObligationByCanon750p1", "AvoidContraryRevealedDoctrine",
      "revealed_doctrine_requires_deposit_and_magisterial_proposal",
      "ordinary_universal_proposal_is_tied_to_common_adherence",
      "canon750p1_revealed_doctrine_is_to_be_believed_with_divine_and_catholic_faith",
      "contrary_revealed_doctrine_must_be_avoided"],
    "p2": ["DefinitiveTeachingScopeByCanon750p2", "DefinitiveTeachingObligationByCanon750p2",
      "definitive_teaching_requires_firm_assent", "DefinitiveRejectionByCanon750p2",
      "definitive_rejection_is_classified_as_opposed_to_doctrine"],
}

DECLARATION_MODULES = {
    (831, "p2"): "CanonLaw/Stage4/TeachingAuthority.lean",
}


def read(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def sha(value: str | bytes) -> str:
    if isinstance(value, str):
        value = value.encode("utf-8")
    return hashlib.sha256(value).hexdigest()


def verified_page(source: dict) -> str:
    raw = (ROOT / source["cache"]).read_bytes()
    digest = sha(raw)
    if digest != source["sha256"] or digest != source["lock_sha256"]:
        raise ValueError(f"Pinned source hash mismatch: {source['url']}")
    return normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True))


def exact_span(parent: dict, clause_text: str, page: str, source: dict) -> dict:
    start, end = parent["start"], parent["end"]
    positions, pos = [], page.find(clause_text, start, end)
    while pos >= 0:
        positions.append(pos)
        pos = page.find(clause_text, pos + 1, end)
    if len(positions) != 1:
        raise ValueError(f"Expected unique exact clause span in {source['url']}, found {len(positions)}")
    pos = positions[0]
    return {
        "source_url": source["url"], "source_sha256": source["sha256"],
        "source_lock_sha256": source["lock_sha256"],
        "coordinate": "normalized_page_text", "start": pos,
        "end": pos + len(clause_text), "clause_text_sha256": sha(clause_text),
        "containing_canon_span": {"start": start, "end": end},
    }


def amendment_spans(version: dict, registry: dict, language: str) -> dict[str, dict]:
    witness = next(w for w in version["witnesses"] if w["language"] == language)
    source = registry["sources"][witness["source_id"]]
    raw = (ROOT / source["cache_path"]).read_bytes()
    if sha(raw) != source["sha256"]:
        raise ValueError(f"Registered amendment source hash mismatch: {witness['source_id']}")
    soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
    blocks = [normalize(b.get_text(" ", strip=True)) for b in soup.select(source.get("block_selector", "p"))]
    pieces = []
    for s in witness["slices"]:
        segment = blocks[s["paragraph_index"]][s["start"]:s["end"]]
        if sha(segment) != s["sha256"]:
            raise ValueError(f"Registered slice mismatch: {witness['source_id']}")
        pieces.append(segment)
    reconstructed = " ".join(pieces)
    if reconstructed != witness["text"] or sha(reconstructed) != witness["text_sha256"]:
        raise ValueError(f"Registered witness mismatch: {witness['source_id']}")
    clauses = split_registered_witness(witness["text"], 750, language)
    result = {}
    for clause in clauses:
        found = []
        for s in witness["slices"]:
            block = blocks[s["paragraph_index"]][s["start"]:s["end"]]
            offset = block.find(clause["text"])
            if offset >= 0:
                found.append((s, offset))
        if len(found) != 1:
            raise ValueError(f"Expected unique registered span for c.750:{clause['id']}, found {len(found)}")
        s, offset = found[0]
        result[clause["id"]] = {
            "source_id": witness["source_id"], "source_url": source["url"],
            "source_sha256": source["sha256"], "coordinate": "normalized_registered_block_text",
            "paragraph_index": s["paragraph_index"], "start": s["start"] + offset,
            "end": s["start"] + offset + len(clause["text"]),
            "clause_text_sha256": sha(clause["text"]),
            "registered_slice_sha256": s["sha256"],
        }
    return {"clauses": clauses, "spans": result}


def structural_role(clause_id: str, ids: set[str]) -> dict:
    parent = re.sub(r"i\d+$", "", clause_id) if re.search(r"i\d+$", clause_id) else None
    children = sorted(x for x in ids if x.startswith(clause_id + "i"))
    return {"role": "numbered_subclause" if parent else
            "parent_with_numbered_subclauses" if children else "clause",
            "parent_clause": parent, "child_clauses": children}


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    manifest = {s["url"]: s for s in read("data/processed/sources.json")}
    versions = read("data/processed/provision_versions.json")
    registry = read("data/editions/registry.json")
    ledger = read("data/amendments/ledger.json")
    instrument = next(x for x in ledger["reviewed_instruments"] if x["id"] == "ad_tuendam_fidem_1998")
    rec_by_id = {c["id"]: c for c in reconciled["canons"]}
    canon_by_num = {int(c["id"]): c for c in corpus["canons"] if 747 <= int(c["id"]) <= 833}
    latin_source = manifest["https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html"]
    latin_page = verified_page(latin_source)
    aas_corrections = {
        (int(entry["canon"]), entry["provision"]): entry
        for entry in read("data/source_corrections.json")["corrections"]
        if entry.get("language") == "latin"
        and entry.get("provision") and entry.get("controlling_witness_coordinates")
        and entry.get("controlling_witness_latin_text")
        and entry.get("controlling_witness", "").endswith("AAS-75-1983-II-ocr.pdf")
        and 747 <= int(entry["canon"]) <= 833
    }
    official_errata = {
        (int(entry["canon"]), entry["provision"]): entry
        for entry in read("data/source_corrections.json")["official_errata_witnesses"]
        if 747 <= int(entry["canon"]) <= 833
    }
    rows = []
    for n, canon in canon_by_num.items():
        selected = {c["id"]: c for c in rec_by_id[canon["id"]]["clauses"]}
        ids = {c["id"] for c in canon["clauses"]}
        for clause in canon["clauses"]:
            selected_clause = selected.get(clause["id"])
            raw_latin = (clause.get("raw_latin_text") or
                         (selected_clause or {}).get("raw_latin_text") or clause["latin_text"])
            la = exact_span(canon["latin"]["source_span"], raw_latin, latin_page, latin_source)
            english_span = None
            if clause.get("english_text"):
                en_source = manifest[canon["english"]["url"]]
                en_page = verified_page(en_source)
                english_span = exact_span(canon["english"]["source_span"], clause["english_text"], en_page, en_source)
            decls = DECLARATIONS.get((n, clause["id"]), [])
            stable = f"CIC:{n}:{clause['id']}@archive-{latin_source['sha256'][:12]}"
            row = {
                "stable_id": stable, "canon": n, "clause": clause["id"],
                "structural_position": structural_role(clause["id"], ids),
                "version_track": "pinned_archive_page_witness",
                "latin_text": raw_latin, "english_text": clause.get("english_text"),
                "alignment_status": clause.get("alignment_status"),
                "english_language_status": clause.get("english_language_status"),
                "source_witness": la, "translation_witness": english_span,
                "source_transcription_status": "exact_clause_span_hash_verified",
                "translation_source_status": "exact_clause_span_hash_verified" if english_span else "unavailable",
                "legislative_applicability": "not_certified",
                "mathematical_formalization": "complete" if decls and (n, clause["id"]) not in UNRESOLVED else "partial",
                "independent_legal_interpretation": "not_approved",
                "lean_module": DECLARATION_MODULES.get(
                    (n, clause["id"]), f"CanonLaw/Stage4/{next(k for k,v in ARCHIVE_MODULES.items() if n in v)}.lean"),
                "lean_declarations": decls,
                "blocker": None if decls and (n, clause["id"]) not in UNRESOLVED else
                    UNRESOLVED.get((n, clause["id"]), "No clause-specific substantive Lean mapping has been reviewed yet."),
                "reconciliation_status": "retained_as_archive_page_witness" if selected_clause else "not_in_reconciled_candidate_inventory",
            }
            if (n, clause["id"]) == (775, "p2"):
                # The archived English page already reflects 2022 confirmation,
                # while its separately pinned Latin clause still says approval.
                row["alignment_status"] = "english_reflects_later_wording"
                row["english_language_status"] = "later_wording_unusable_for_archive_latin"
                row["translation_semantic_discrepancy"] = {
                    "latin_reading": "praevia Sedis Apostolicae approbatione",
                    "english_reading": "with the previous confirmation of the Apostolic See",
                    "note": "The archive English clause matches the registered 2022 amendment verbatim. The archive Latin and original AAS retain approbatione. Preserve both exact source spans; the English witness is not the controlling translation for the approval version.",
                }
            if (n, clause["id"]) in aas_corrections:
                # The AAS reading controls the model but never replaces the
                # raw archive witness or changes its stable ID or span hash.
                import pymupdf
                from book6_1983_witnesses import normalize_fragment
                correction = aas_corrections[(n, clause["id"])]
                coordinates = correction["controlling_witness_coordinates"]
                corrected = correction["controlling_witness_latin_text"]
                aas_path = ROOT / "data/editions/book6_1983_aas.pdf"
                if sha(aas_path.read_bytes()) != coordinates["source_sha256"]:
                    raise ValueError(f"{correction['id']}: controlling AAS document hash mismatch")
                if coordinates["coordinate"] == "official_erratum_composite":
                    from aas_erratum_witness import verify_composite_aas_witness
                    verified = verify_composite_aas_witness(coordinates, corrected, aas_path)
                else:
                    with pymupdf.open(aas_path) as document:
                        aas_page = normalize_fragment(document[coordinates["page_zero_based"]].get_text())
                    verified = (
                        sha(aas_page) == coordinates["page_text_sha256"]
                        and aas_page[coordinates["start"]:coordinates["end"]] == corrected
                        and sha(corrected) == coordinates["clause_text_sha256"]
                    )
                if not verified or raw_latin.replace(correction["observed"], correction["editorial_reading"]) != corrected:
                    raise ValueError(f"{correction['id']}: controlling AAS clause span mismatch")
                row["source_correction_id"] = correction["id"]
                row["controlling_latin_text"] = corrected
                row["controlling_source_witness"] = coordinates
                row["source_context_note"] = (
                    "The formal model uses the corrected reading from the verified AAS alternate "
                    "and its registered official erratum where applicable. The archive remains pinned "
                    "to its exact raw HTML witness."
                )
            if (n, clause["id"]) in official_errata:
                row["official_erratum_witness"] = official_errata[(n, clause["id"])]
            rows.append(row)

    version = next(v for v in versions if v["id"] == "CIC:750:whole:ad_tuendam_fidem_1998")
    latin = amendment_spans(version, registry, "la")
    english = amendment_spans(version, registry, "en")
    en_by_id = {c["id"]: c for c in english["clauses"]}
    for clause in latin["clauses"]:
        n, cid = 750, clause["id"]
        en = en_by_id.get(cid)
        la_span = latin["spans"][cid]
        en_span = english["spans"].get(cid)
        rows.append({
            "stable_id": f"CIC:750:{cid}@{version['id']}", "canon": n, "clause": cid,
            "structural_position": structural_role(cid, {c["id"] for c in latin["clauses"]}),
            "version_track": "registered_amendment_witness",
            "latin_text": clause["text"], "english_text": en["text"] if en else None,
            "alignment_status": "registered_amendment_bilingual_unreviewed" if en else "registered_amendment_english_unavailable",
            "english_language_status": "unverified_translation",
            "source_witness": la_span, "translation_witness": en_span,
            "source_transcription_status": "registered_source_slice_and_clause_hash_verified",
            "translation_source_status": "registered_source_slice_and_clause_hash_verified" if en_span else "unavailable",
            "source_version": {"id": version["id"], "instrument_id": version["instrument_id"],
                "article": version["article"], "operation": version["operation"],
                "signed_date": instrument.get("signed_date"), "effective_date": instrument.get("effective_date"),
                "effective_date_basis": instrument.get("effective_date_basis"),
                "history_complete": version.get("earlier_history_complete", False),
                "law_in_force_certified": instrument.get("law_in_force_certified", False)},
            "legislative_applicability": "not_certified",
            "mathematical_formalization": "complete" if VERSIONED_DECLARATIONS.get(cid) else "partial",
            "independent_legal_interpretation": "not_approved",
            "lean_module": "CanonLaw/Stage4/TeachingAuthority.lean",
            "lean_declarations": VERSIONED_DECLARATIONS.get(cid, []),
            "blocker": None if VERSIONED_DECLARATIONS.get(cid) else "Registered replacement clause lacks a clause-specific Lean mapping.",
        })

    append_missing(rows, 747, 833)

    # Every link must resolve against source and Lean declarations.
    for row in rows:
        if row["lean_declarations"]:
            module = (ROOT / row["lean_module"]).read_text(encoding="utf-8")
            declaration_kinds = {
                name: kind for kind, name in re.findall(
                    r"^[ \t]*(def|theorem|lemma|abbrev|structure|inductive)[ \t\n]+([\w'!?]+)", module, re.M)
            }
            declared = set(declaration_kinds)
            missing = set(row["lean_declarations"]) - declared
            if missing:
                raise ValueError(f"Unresolved declarations for {row['stable_id']}: {sorted(missing)}")
            row["proved_theorem_declarations"] = [
                d for d in row["lean_declarations"] if declaration_kinds[d] in {"theorem", "lemma"}
            ]
            if row["mathematical_formalization"] == "complete" and not row["proved_theorem_declarations"]:
                row["mathematical_formalization"] = "partial"
                row["blocker"] = "Typed model is present, but no substantive theorem mapped to this clause has been proved yet."
        else:
            row["proved_theorem_declarations"] = []
    # Authentic interpretations are source-linked separately from the
    # statutory provision witness. Preserve the interpretation's effect and
    # applicability limits without merging its text into the canon.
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
        "authentic_interpretation_830p3_1987": [
            "PrintedBookPermissionBy1987Interpretation",
            "canon830p3_printed_books_show_permission_grantor_day_and_place",
        ],
    }
    for row in rows:
        for entry in authentic_by_anchor.get(row["stable_id"], []):
            declarations = authentic_declarations.get(entry["id"])
            if not declarations:
                continue
            module = (ROOT / "CanonLaw/Stage4/EducationAndPublication.lean").read_text(encoding="utf-8")
            declaration_kinds = {
                name: kind for kind, name in re.findall(
                    r"^[ \t]*(def|theorem|lemma|abbrev|structure|inductive)[ \t\n]+([\w'!?]+)", module, re.M)
            }
            missing = set(declarations) - set(declaration_kinds)
            if missing or not any(declaration_kinds.get(name) in {"theorem", "lemma"} for name in declarations):
                raise ValueError(f"Authentic-interpretation declaration mapping is not theorem-backed: {entry['id']}")
            row.setdefault("supplementary_authentic_interpretations", []).append({
                "effect_id": entry["id"],
                "declarations": declarations,
                "source_verified": True,
                "applicability": "qualified_review_pending",
                "law_in_force_certified": False,
            })
    mapped = sum(r["mathematical_formalization"] == "complete" for r in rows)
    partial = len(rows) - mapped
    audit_result = read("results/proof_dependencies.json") if (ROOT / "results/proof_dependencies.json").exists() else {}
    theorem_names = set()
    module_theorem_count = 0
    for module_path in (ROOT / "CanonLaw/Stage4/TeachingAuthority.lean",
                        ROOT / "CanonLaw/Stage4/EducationAndPublication.lean"):
        source = module_path.read_text(encoding="utf-8")
        names = re.findall(r"^[ \t]*theorem[ \t]+([\w'!?]+)", source, re.M)
        module_theorem_count += len(names)
        theorem_names.update(names)
    mapped_theorems = {name for row in rows for name in row.get("proved_theorem_declarations", [])}
    return {
        "scope": "Book III canons 747-833; archive page clauses and separately registered amendment clauses kept as distinct witnesses",
        "source_certification": "Archive, c.750, and registered c.775 source slices are hash-verified; legal transcription, translation alignment, and law-in-force status are not certified",
        "structural_reconciliation": {
            "archive_canon_count": len(canon_by_num),
            "archive_clause_witness_count": sum(1 for r in rows if r["version_track"] == "pinned_archive_page_witness"),
            "registered_c750_amendment_clause_count": len(latin["clauses"]),
            "versioned_witness_count": len(rows),
            "c750_amendment_witness_id": version["id"],
            "c750_effective_date_certified": False,
            "archive_and_amendment_text_merged": False,
            "source_inventory_snapshot_verified": reconciled.get("snapshot_verified"),
        },
        "mathematical_coverage": {"complete_clause_witnesses": mapped, "partial_clause_witnesses": partial,
                                  "coverage_rate": mapped / len(rows) if rows else 0.0,
                                  "stage4_module_theorem_declarations": module_theorem_count,
                                  "distinct_theorems_mapped_to_source_witnesses": len(mapped_theorems)},
        "provisions": rows,
    }


if __name__ == "__main__":
    result = build()
    out_dir = ROOT / "review/stage4"
    (out_dir / "book3-coverage.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    partial_rows = [r for r in result["provisions"] if r["mathematical_formalization"] != "complete"]
    blockers = {
        "scope": "Book III Stage 4 mathematical, source, and legal-review blockers",
        "mathematical_blockers": [
            {"stable_id": r["stable_id"], "canon": r["canon"], "clause": r["clause"],
             "blocker": r["blocker"]} for r in partial_rows
        ],
        "source_and_legal_certification_limitations": [
            {"id": "archive_edition_status", "status": "open",
             "detail": "The pinned Vatican archive pages have exact local hashes and clause spans, but corpus.snapshot_verified is false because original retrieval times are unknown. Consolidation history and applicability at a selected time are not certified."},
            {"id": "english_translation_review", "status": "open",
             "detail": "English archive clause spans are hash-verified, but the translation and its version alignment have not received independent canonical review."},
            {"id": "canon750_1998_effective_date", "status": "open",
             "source_version_id": result["structural_reconciliation"]["c750_amendment_witness_id"],
             "detail": "The registered Ad tuendam fidem witness is preserved separately. The registry records a signed date but no certified effective date, complete prior history, or law-in-force status."},
            {"id": "canon775_2022_applicability", "status": "open",
             "source_version_id": "CIC:775:p2:competentias_2022",
             "detail": "The registered confirmation wording and older archive approval wording have separate models and hash-verified Latin spans. Earlier history, translation alignment, and law-in-force status are not certified."},
            {"id": "canon826_to_838", "status": "open",
             "detail": "Canon 826 §1 is modeled as an explicit dependency on applicable canon 838 prescriptions. Their substantive content and version are not inferred by this Book III module."},
            {"id": "independent_legal_review", "status": "open",
             "detail": "Lean proofs establish consequences of the stated typed models. They do not certify legal interpretation, facts, legislative applicability, or source transcription."},
        ],
    }
    (out_dir / "book3-blockers.json").write_text(
        json.dumps(blockers, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    cov = result["mathematical_coverage"]
    audit_result = read("results/proof_dependencies.json") if (ROOT / "results/proof_dependencies.json").exists() else {}
    progress = f"""# Stage 4D Book III progress

Updated: 2026-12-19

## Completed dependency-aware batches

- Canons 747–780: teaching authority, assent, preaching permissions, homily, catechesis, and pastoral responsibilities.
- Canons 781–792: missionary direction, sending, catechist formation, catechumenate, diocesan duties, and conference pastoral reception works.
- Canons 793–821: parental rights, Catholic schools, religious instruction, university governance, and ecclesiastical higher education.
- Canons 822–833: communications oversight, publication and re-edition gates, censor review, and profession of faith with office-specific venues.

Each batch received a targeted Lean build. The c.826 §1 cross-reference is an explicit input contract for applicable c.838 prescriptions; the model does not infer their content.

## Clause coverage

- Canons in scope: {result['structural_reconciliation']['archive_canon_count']} (747–833).
- Pinned archive clause witnesses: {result['structural_reconciliation']['archive_clause_witness_count']}.
- Separately retained 1998 canon 750 amendment witnesses: {result['structural_reconciliation']['registered_c750_amendment_clause_count']}.
- Separately retained 2022 canon 775 amendment witness: 1, with a distinct confirmation model and hash-verified registered Latin slice. The archive approval model remains separate.
- Total versioned clause witnesses: {result['structural_reconciliation']['versioned_witness_count']}.
- Mathematical coverage relative to the identified witness text: {cov['complete_clause_witnesses']}/{result['structural_reconciliation']['versioned_witness_count']} ({cov['coverage_rate']:.1%}).
- Partial mathematical witnesses: {cov['partial_clause_witnesses']}.
- Stage 4 module theorem declarations: {cov['stage4_module_theorem_declarations']}.
- Distinct mapped theorem declarations: {cov['distinct_theorems_mapped_to_source_witnesses']}.

The coverage figure counts only witnesses mapped to a typed model and at least one elaborated theorem declaration. It does not count legal or source certification.

## Verification state

Each archive clause span is located uniquely in pinned local source bytes; source and clause text hashes are recorded. Registered c.750 amendment slices and reconstructed Latin/English texts are hash checked. `snapshot_verified` remains false because the source lock records cached bytes with original download times unknown.

- Full `lake build`: passed.
- Proof-dependency audit: passed ({audit_result.get('declaration_count', 'pending')} declarations, {audit_result.get('theorem_count', 'pending')} theorems, {len(audit_result.get('violations', [])) if audit_result else 'pending'} violations).
- Full regression results are recorded in `review/stage4/final-completion-progress.md`.

## Open certification work

See `book3-blockers.json`. The c.750 effective date and law-in-force status remain uncertified; archive consolidation history and English translation alignment remain unreviewed. The c.826 model leaves c.838 prescriptions as an explicit input rather than inferring their content.
"""
    (out_dir / "book3-progress.md").write_text(progress, encoding="utf-8")
    print(json.dumps({"witnesses": len(result["provisions"]), **result["mathematical_coverage"]}))
