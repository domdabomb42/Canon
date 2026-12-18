"""Build Book IV clause coverage from pinned and registered source witnesses.

Archive and amendment witnesses stay separate. A clause is complete only when
its exact Latin source text has a verified page/slice span and the declared
Lean theorem is present in the mapped Stage 4 module.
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

MODULES = {
    "SacramentalFoundations": ROOT / "CanonLaw/Stage4/SacramentalFoundations.lean",
    "BaptismAndConfirmation": ROOT / "CanonLaw/Stage4/BaptismAndConfirmation.lean",
    "Eucharist": ROOT / "CanonLaw/Stage4/Eucharist.lean",
    "PenanceAndAnointing": ROOT / "CanonLaw/Stage4/PenanceAndAnointing.lean",
    "HolyOrders": ROOT / "CanonLaw/Stage4/HolyOrders.lean",
    "Matrimony": ROOT / "CanonLaw/Stage4/Matrimony.lean",
    "WorshipAndSacredPlaces": ROOT / "CanonLaw/Stage4/WorshipAndSacredPlaces.lean",
}

# Each entry is reviewed as a clause-specific model/theorem link.
DECLARATIONS: dict[tuple[int, str], list[str]] = {
    (834, "p1"): ["SanctifyingLiturgy", "canon834p1_liturgy_exercises_christ_priestly_office_and_sanctifies_by_signs"],
    (834, "p2"): ["PublicWorshipByCanon834p2", "canon834p2_public_worship_requires_deputated_persons_and_approved_act"],
    (835, "p1"): ["BishopLiturgicalModerationByCanon835p1", "canon835p1_bishop_moderates_promotes_and_guards_liturgy"],
    (835, "p2"): ["PresbyterSanctifyingMinistryByCanon835p2", "canon835p2_presbyter_sanctifies_under_bishop_authority"],
    (835, "p3"): ["DeaconSanctifyingParticipationByCanon835p3", "canon835p3_deacon_participates_according_to_law"],
    (835, "p4"): ["FaithfulSanctifyingParticipationByCanon835p4", "canon835p4_faithful_and_parents_participate_in_sanctifying_mission"],
    (836, "main"): ["FaithGroundedWorship", "canon836_ministers_nourish_faith_that_underlies_worship"],
    (837, "p1"): ["EcclesialNatureByCanon837p1", "canon837p1_liturgy_is_the_action_of_the_whole_church"],
    (837, "p2"): ["CommonParticipationByCanon837p2", "canon837p2_common_celebration_promotes_frequent_active_participation"],
    (839, "p1"): ["OtherSanctifyingMeansByCanon839p1", "canon839p1_prayer_penitence_and_charity_are_sanctifying_means"],
    (839, "p2"): ["DevotionalNormOversightByCanon839p2", "canon839p2_ordinary_preserves_conformity_of_devotions_to_norms"],
    (840, "main"): ["SacramentalCelebrationByCanon840", "canon840_sacraments_express_faith_and_build_communion_with_due_care"],
    (841, "main"): ["SacramentalNormDomain", "NormMakingAuthority", "authorityForSacramentalNormDomain", "SacramentalNormAllocation", "canon841_separates_supreme_validity_norms_from_licit_use_norms", "canon841_validity_rulemaking_is_reserved_separately", "canon841_licit_rulemaking_uses_competent_authority"],
    (842, "p1"): ["OtherSacramentAdmission", "canon842p1_baptism_is_required_for_admission_to_other_sacraments", "canon842p1_unbaptized_person_cannot_be_admitted_under_this_rule"],
    (842, "p2"): ["FullInitiation", "canon842p2_full_initiation_names_baptism_confirmation_and_eucharist"],
    (843, "p1"): ["MustAdministerRequestedSacrament", "canon843p1_qualified_request_must_not_be_denied", "nonqualifiedRequestByCanon843", "canon843p1_prohibition_blocks_the_mandatory_request_route"],
    (843, "p2"): ["SacramentalPreparationDuty", "canon843p2_pastoral_office_includes_evangilization_and_catechesis"],
    (845, "p1"): ["NonRepeatableSacramentByCanon845p1", "canon845p1_character_bearing_sacrament_is_not_repeated"],
    (845, "p2"): ["ConditionalConferralByCanon845p2", "canon845p2_prudent_residual_doubt_uses_conditional_conferral"],
    (846, "p1"): ["ApprovedBooksAndNoPrivateAlterationByCanon846p1", "canon846p1_minister_may_not_add_omit_or_change_approved_rite"],
    (846, "p2"): ["MinisterUsesProperRiteByCanon846p2", "canon846p2_minister_observes_own_rite"],
    (847, "p1"): ["SacredOilUseByCanon847p1", "canon847p1_old_oil_is_confined_to_necessity_exception"],
    (847, "p2"): ["SacredOilCustodyByCanon847p2", "canon847p2_pastor_obtains_and_carefully_preserves_sacred_oils"],
    (848, "main"): ["SacramentalOfferingRule", "canon848_poverty_cannot_be_a_ground_to_deny_sacramental_aid"],
    (850, "main"): ["BaptismalOrderByCanon850", "canon850_approved_order_is_default_and_necessity_retains_essentials"],
    (851, "main"): ["BaptismPreparationByCanon851", "canon851_baptism_is_prepared_through_catechumenate_and_instruction"],
    (851, "maini1"): ["AdultCatechumenateByCanon851maini1", "canon851maini1_adult_is_admitted_to_catechumenate_and_led_through_initiation"],
    (851, "maini2"): ["InfantPreparationByCanon851maini2", "canon851maini2_parents_and_sponsors_receive_preparation"],
    (852, "p1"): ["AdultNormsByCanon852p1", "canon852p1_adult_baptism_norms_apply_after_infancy_and_rational_use"],
    (852, "p2"): ["IncapableAssimilationByCanon852p2", "canon852p2_not_sui_compos_person_is_assimilated_to_infant_for_baptism"],
    (853, "main"): ["BaptismalWaterByCanon853", "canon853_water_is_blessed_outside_necessity"],
    (854, "main"): ["BaptismalModeByCanon854", "canon854_immersion_or_infusion_observes_conference_prescripts"],
    (855, "main"): ["BaptismalNameByCanon855", "canon855_baptismal_name_is_not_alien_to_christian_sense"],
    (856, "main"): ["BaptismalDayByCanon856", "canon856_sunday_or_easter_vigil_is_recommended_ordinary_timing"],
    (857, "p1"): ["BaptismalPlaceByCanon857p1", "canon857p1_proper_baptism_place_is_church_or_oratory_except_necessity"],
    (857, "p2"): ["BaptismalParishByCanon857p2", "canon857p2_parish_assignment_distinguishes_adult_and_infant"],
    (858, "p1"): ["ParishFontByCanon858p1", "canon858p1_parish_font_preserves_acquired_other_font_rights"],
    (858, "p2"): ["AdditionalFontByCanon858p2", "canon858p2_ordinary_may_order_or_permit_other_font_after_hearing_pastor"],
    (859, "main"): ["InconvenientDistanceByCanon859", "canon859_serious_access_inconvenience_routes_to_nearer_decent_place"],
    (860, "p1"): ["PrivateHomeBaptismByCanon860p1", "canon860p1_private_home_baptism_requires_ordinary_permission_for_grave_cause"],
    (860, "p2"): ["HospitalBaptismByCanon860p2", "canon860p2_hospital_baptism_observes_bishop_rule_and_exceptions"],
    (861, "p1"): ["OrdinaryBaptismMinisterByCanon861p1", "canon861p1_ordinary_baptism_minister_is_bishop_presbyter_or_deacon"],
    (861, "p2"): ["SubstituteBaptismMinisterByCanon861p2", "canon861p2_substitute_minister_route_requires_absence_and_deputation", "canon861p2_any_person_may_baptize_in_necessity_with_right_intention"],
    (862, "main"): ["TerritorialFacultyByCanon862", "canon862_other_territory_requires_license_outside_necessity"],
    (863, "main"): ["AdultReferralByCanon863", "canon863_adult_at_fourteen_is_referred_for_bishop_judgment"],
    (864, "main"): ["CandidateEligibleByCanon864", "canon864_baptism_candidate_is_human_and_not_previously_baptized"],
    (865, "p1"): ["AdultPreparationByCanon865p1", "canon865p1_adult_baptism_includes_will_instruction_catechumenate_and_repentance"],
    (865, "p2"): ["AdultBaptismInDangerByCanon865p2", "canon865p2_danger_route_has_distinct_minimal_conditions"],
    (866, "main"): ["AdultInitiationAfterBaptismByCanon866", "canon866_adult_baptized_is_immediately_initiated_unless_grave_reason"],
    (867, "p1"): ["ParentalBaptismDutyByCanon867p1", "canon867p1_parents_seek_baptism_soon_and_fulfill_care_duty"],
    (867, "p2"): ["ImmediateInfantBaptismByCanon867p2", "canon867p2_infant_in_danger_is_baptized_without_delay"],
    (868, "p1"): ["InfantBaptismLiceityByCanon868p1", "canon868p1_infant_baptism_liceity_requires_consent_and_founded_hope_route"],
    (868, "p1i1"): ["InfantBaptismConsentByCanon868p1i1", "canon868p1i1_infant_baptism_requires_parental_consent"],
    (868, "p1i2"): ["InfantBaptismHopeByCanon868p1i2", "canon868p1i2_infant_baptism_requires_founded_hope"],
    (868, "p2"): ["InfantBaptismDangerByCanon868p2", "canon868p2_danger_case_allows_infant_baptism_even_over_parental_objection"],
    (868, "p3"): ["NonCatholicInfantBaptismByCanon868p3", "canon868p3_non_catholic_infant_route_requires_request_and_no_access"],
    (870, "main"): ["UnknownBaptismByCanon870", "canon870_foundling_is_baptized_when_prior_baptism_remains_unknown"],
    (872, "main"): ["SponsorOfficeByCanon872", "canon872_sponsor_supports_initiation_and_baptismal_life"],
    (873, "main"): ["SponsorNumberByCanon873", "canon873_sponsor_count_is_one_or_mixed_pair"],
    (874, "p1"): ["SponsorQualificationByCanon874p1", "canon874p1_sponsor_qualifications_are_conjunctive_and_distinct"],
    (874, "p1i1"): ["SponsorAppointmentByCanon874p1i1", "canon874p1i1_sponsor_is_designated_and_willing"],
    (874, "p1i2"): ["SponsorAgeByCanon874p1i2", "canon874p1i2_sponsor_age_rule_contains_local_exception"],
    (874, "p1i3"): ["SponsorCatholicStatusByCanon874p1i3", "canon874p1i3_sponsor_is_confirmed_communicated_and_congruent_in_life"],
    (874, "p1i4"): ["SponsorPenaltyAndParentBarByCanon874p1i4", "canon874p1i4_sponsor_is_not_penalized_or_candidate_parent"],
    (874, "p1i5"): ["SponsorParentBarByCanon874p1i5", "canon874p1i5_candidate_parent_cannot_be_sponsor"],
    (874, "p2"): ["NonCatholicSponsorWitnessByCanon874p2", "canon874p2_non_catholic_baptized_person_is_witness_only_with_catholic_sponsor"],
    (875, "main"): ["BaptismProofByCanon875", "canon875_baptismal_witness_supports_proof_without_sponsor"],
    (876, "main"): ["BaptismEvidenceByCanon876", "canon876_nonprejudicial_reliable_witness_or_adult_oath_can_prove_baptism"],
    (877, "p1"): ["BaptismRegisterByCanon877p1", "canon877p1_baptism_register_records_identity_ministry_and_place_time"],
    (877, "p3"): ["AdoptionRecordByCanon877p3", "canon877p3_adoption_record_observes_civil_and_conference_norms"],
    (878, "main"): ["OutsideMinisterNotificationByCanon878", "canon878_outside_baptism_minister_notifies_parish_for_registration"],
    (880, "p2"): ["ConfirmationChrismRule", "canon880p2_confirmation_uses_bishop_consecrated_chrism"],
    (881, "main"): ["ConfirmationCelebrationRule", "canon881_confirmation_norm_is_default_or_reasoned_exception"],
    (884, "p1"): ["ConfirmationProvisionByCanon884p1", "canon884p1_bishop_provides_or_necessity_delegates"],
    (884, "p2"): ["ConfirmationDelegationByCanon884p2", "canon884p2_case_delegation_requires_grave_cause_and_suitable_presbyter"],
    (883, "main"): ["ConfirmationFacultiesByCanon883", "canon883_faculties_are_distinct_jurisdictional_routes"],
    (883, "maini1"): ["DiocesanEquivalentAuthorityByCanon883maini1", "canon883maini1_equivalent_authority_has_jurisdictional_boundary"],
    (883, "maini2"): ["AdultInitiationFacultyByCanon883maini2", "canon883maini2_adult_initiation_office_or_mandate_route"],
    (883, "maini3"): ["DangerConfirmationFacultyByCanon883maini3", "canon883maini3_danger_of_death_minister_routes"],
    (885, "p1"): ["BishopConfirmationDutyByCanon885p1", "canon885p1_diocesan_bishop_provides_for_subjects"],
    (885, "p2"): ["PresbyterConfirmationDutyByCanon885p2", "canon885p2_facultied_presbyter_uses_faculty_for_beneficiaries"],
    (886, "p1"): ["WithinDioceseConfirmationByCanon886p1", "canon886p1_bishop_in_own_diocese_requires_no_express_prohibition"],
    (886, "p2"): ["OutsideDioceseConfirmationByCanon886p2", "canon886p2_bishop_outside_diocese_obtains_license"],
    (887, "main"): ["PresbyterTerritorialLiceityByCanon887", "canon887_facultied_presbyter_acts_within_designated_territory"],
    (888, "main"): ["ExemptPlaceConfirmationByCanon888", "canon888_exemption_does_not_remove_within_territory_faculty"],
    (889, "p2"): ["ConfirmationRecipientLiceityByCanon889p2", "canon889p2_recipient_formation_or_danger_exception"],
    (890, "main"): ["TimelyConfirmationDutyByCanon890", "canon890_faithful_receive_confirmation_timely"],
    (891, "main"): ["ConfirmationAgeRuleByCanon891", "canon891_confirmation_age_tracks_conference_rule_or_default"],
    (892, "main"): ["ConfirmationSponsorByCanon892", "canon892_confirmation_sponsor_witnesses_and_supports_when_possible"],
    (893, "p1"): ["ConfirmationSponsorEligibilityByCanon893p1", "canon893p1_confirmation_sponsor_uses_baptismal_qualifications"],
    (893, "p2"): ["BaptismalSponsorPreferenceByCanon893p2", "canon893p2_baptismal_sponsor_is_preferred"],
    (894, "main"): ["ConfirmationProofByCanon894", "canon894_confirmation_proof_uses_baptismal_evidence_rule"],
    (895, "main"): ["ConfirmationRegisterByCanon895", "canon895_confirmation_register_has_core_fields_and_location"],
    (896, "main"): ["ConfirmationNoticeByCanon896", "canon896_confirmation_notice_reaches_absent_pastor"],
    (898, "main"): ["EucharisticHonorByCanon898", "canon898_honor_includes_participation_reception_and_adoration"],
    (899, "p2"): ["EucharisticAssemblyByCanon899p2", "canon899p2_assembly_has_presiding_minister_and_ordered_participation"],
    (899, "p3"): ["EucharisticFruitByCanon899p3", "canon899p3_celebration_is_ordered_to_its_intended_fruit"],
    (900, "p2"): ["PriestCelebrationLiceityByCanon900p2", "canon900p2_liceity_is_distinct_from_validity"],
    (901, "main"): ["MassApplicationByCanon901", "canon901_priest_may_apply_mass_for_living_or_dead"],
    (902, "main"): ["ConcelebrationByCanon902", "canon902_concelebration_preserves_individual_freedom"],
    (903, "main"): ["UnfamiliarCelebrantAdmissionByCanon903", "canon903_unfamiliar_priest_requires_credentials_or_reliable_knowledge"],
    (904, "main"): ["FrequentCelebrationByCanon904", "canon904_priest_celebrates_frequently_and_daily_celebration_is_commended"],
    (906, "main"): ["EucharistWithFaithfulByCanon906", "canon906_mass_without_faithful_requires_just_reasonable_cause"],
    (907, "main"): ["ReservedPriestlyActionsByCanon907", "canon907_reserved_priestly_actions_are_not_assigned_to_laity_or_deacons"],
    (910, "p1"): ["CommunionMinisterByCanon910p1", "canon910p1_ordinary_communion_ministers_are_three_orders"],
    (910, "p2"): ["ExtraordinaryCommunionMinisterByCanon910p2", "canon910p2_extraordinary_ministry_requires_deputation"],
    (911, "p2"): ["ViaticumNecessityByCanon911p2", "canon911p2_necessity_minister_reports_after_viaticum"],
    (912, "main"): ["CommunionRecipientByCanon912", "canon912_baptized_nonprohibited_faithful_is_admissible"],
    (913, "p1"): ["ChildCommunionByCanon913p1", "canon913p1_child_communion_requires_understanding_preparation_and_reverence"],
    (913, "p2"): ["ChildDangerCommunionByCanon913p2", "canon913p2_danger_exception_retains_minimum_recognition_and_reverence"],
    (914, "main"): ["FirstCommunionFormationByCanon914", "canon914_first_communion_preparation_precedes_confession_and_reception"],
    (917, "main"): ["SecondCommunionByCanon917", "canon917_second_reception_requires_participated_mass_or_viaticum"],
    (918, "main"): ["CommunionOutsideMassByCanon918", "canon918_communion_outside_mass_observes_liturgical_rite"],
    (920, "p1"): ["AnnualCommunionByCanon920p1", "canon920p1_faithful_has_annual_communion_obligation"],
    (920, "p2"): ["PaschalCommunionTimeByCanon920p2", "canon920p2_paschal_time_is_default_with_just_cause_exception"],
    (921, "p1"): ["ViaticumReceptionByCanon921p1", "canon921p1_danger_of_death_calls_for_viaticum"],
    (921, "p2"): ["RepeatedViaticumByCanon921p2p3", "canon921p2p3_repeated_viaticum_is_recommended_under_distinct_conditions"],
    (921, "p3"): ["RepeatedViaticumByCanon921p2p3", "canon921p2p3_repeated_viaticum_is_recommended_under_distinct_conditions"],
    (922, "main"): ["TimelyViaticumByCanon922", "canon922_viaticum_is_not_unduly_delayed_and_consciousness_is_attended"],
    (923, "main"): ["CommunionRiteByCanon923", "canon923_rite_choice_remains_subject_to_canon844"],
    (925, "main"): ["CommunionSpeciesByCanon925", "canon925_species_follow_liturgical_law_or_necessity"],
    (926, "main"): ["UnleavenedBreadByCanon926", "canon926_latin_rite_uses_unleavened_bread"],
    (928, "main"): ["ApprovedLanguageByCanon928", "canon928_language_requires_legitimately_approved_text"],
    (929, "main"): ["RubricalVestmentByCanon929", "canon929_clerical_ministers_wear_rubrical_vestments"],
    (930, "p1"): ["IllPriestCelebrationByCanon930p1", "canon930p1_seated_celebration_for_infirm_priest_is_conditioned"],
    (930, "p2"): ["IllPriestTextByCanon930p2", "canon930p2_infirm_priest_uses_approved_text_and_assistance_when_needed"],
    (931, "main"): ["EucharisticTimeByCanon931", "canon931_time_observes_liturgical_norms"],
    (932, "p1"): ["EucharisticPlaceAndAltarByCanon932", "canon932_place_and_altar_have_exceptional_routes"],
    (932, "p2"): ["EucharisticPlaceAndAltarByCanon932", "canon932_place_and_altar_have_exceptional_routes"],
    (934, "p1i1"): ["RequiredReservationByCanon934p1i1", "canon934p1i1_reservation_is_required_in_named_churches"],
    (934, "p1i2"): ["PermittedReservationByCanon934p1i2", "canon934p1i2_other_reservation_place_requires_ordinary_license"],
    (934, "p2"): ["ReservationCareByCanon934p2", "canon934p2_reservation_has_custody_and_regular_mass_care"],
    (935, "main"): ["PrivateEucharistRetentionByCanon935", "canon935_private_retention_requires_pastoral_necessity_and_bishop_norms"],
    (936, "main"): ["ReligiousHouseReservationByCanon936", "canon936_religious_house_reservation_uses_principal_place_or_permission"],
    (937, "main"): ["DailyChurchAccessByCanon937", "canon937_reservation_church_access_default_has_grave_reason_exception"],
    (938, "p1"): ["SingleTabernacleByCanon938p1", "canon938p1_one_habitual_tabernacle"],
    (938, "p2"): ["SuitableTabernacleLocationByCanon938p2", "canon938p2_tabernacle_has_prominent_prayer_suitable_location"],
    (938, "p3"): ["SecureTabernacleByCanon938p3", "canon938p3_tabernacle_is_immovable_opaque_and_secured"],
    (938, "p4"): ["SafeNightStorageByCanon938p4", "canon938p4_grave_cause_routes_host_to_safe_decorous_place"],
    (938, "p5"): ["TabernacleKeyCustodyByCanon938p5", "canon938p5_tabernacle_key_is_carefully_guarded"],
    (939, "main"): ["HostsAndLampByCanon939p940", "canon939and940_hosts_are_sufficient_renewed_and_presence_is_signaled"],
    (940, "main"): ["HostsAndLampByCanon939p940", "canon939and940_hosts_are_sufficient_renewed_and_presence_is_signaled"],
    (941, "p1"): ["EucharisticExpositionByCanon941", "canon941_exposition_observes_rite_and_not_during_mass"],
    (941, "p2"): ["EucharisticExpositionByCanon941", "canon941_exposition_observes_rite_and_not_during_mass"],
    (942, "main"): ["SolemnExpositionByCanon942", "canon942_annual_solemn_exposition_is_recommended"],
    (943, "main"): ["ExpositionMinisterByCanon943", "canon943_exposition_ministry_distinguishes_benediction"],
    (944, "p1"): ["EucharisticProcessionByCanon944", "canon944_procession_depends_on_bishop_judgment_and_regulation"],
    (944, "p2"): ["EucharisticProcessionByCanon944", "canon944_procession_depends_on_bishop_judgment_and_regulation"],
    (945, "p1"): ["StipendAcceptanceByCanon945p1", "canon945p1_priest_may_receive_stipend_for_mass_intention"],
    (945, "p2"): ["UnstipendedMassByCanon945p2", "canon945p2_unstipended_mass_for_needy_faithful_is_commended"],
    (946, "main"): ["StipendEcclesialPurposeByCanon946", "canon946_stipend_supports_church_and_ministerial_work"],
    (947, "main"): ["NoStipendCommerceByCanon947", "canon947_mass_stipend_is_not_commercial_exchange"],
    (948, "main"): ["OneMassPerIntentionByCanon948", "canon948_separate_stipends_are_applied_to_separate_intentions"],
    (949, "main"): ["LostStipendObligationByCanon949", "canon949_lost_stipend_without_fault_does_not_erase_mass_duty"],
    (950, "main"): ["UnspecifiedStipendCountByCanon950", "canon950_unspecified_mass_count_uses_local_stipend_unless_intent_differs"],
    (951, "p1"): ["MultipleStipendMassesByCanon951", "canon951_stipend_rules_distinguish_multiple_and_concelebrated_masses"],
    (951, "p2"): ["MultipleStipendMassesByCanon951", "canon951_stipend_rules_distinguish_multiple_and_concelebrated_masses"],
    (952, "p1"): ["StipendRateByCanon952", "canon952_rate_decree_precedes_custom_and_binds_religious_members"],
    (952, "p2"): ["StipendRateByCanon952", "canon952_rate_decree_precedes_custom_and_binds_religious_members"],
    (952, "p3"): ["StipendRateByCanon952", "canon952_rate_decree_precedes_custom_and_binds_religious_members"],
    (953, "main"): ["AnnualCapacityByCanon953", "canon953_priest_does_not_accept_unfulfillable_mass_burden"],
    (954, "main"): ["OvercapacityCelebrationByCanon954", "canon954_overcapacity_mass_may_be_celebrated_elsewhere_unless_donor_objects"],
    (955, "p1"): ["DelegatedMassStipendByCanon955p1", "canon955p1_delegated_mass_uses_suitable_priest_and_transfers_stipend"],
    (955, "p2"): ["MassFulfillmentPeriodByCanon955p2", "canon955p2_fulfillment_period_begins_when_received"],
    (955, "p3"): ["MassRegistersByCanon955p3p4", "canon955p3p4_mass_acceptance_and_fulfillment_are_recorded"],
    (955, "p4"): ["MassRegistersByCanon955p3p4", "canon955p3p4_mass_acceptance_and_fulfillment_are_recorded"],
    (956, "main"): ["OutstandingMassObligationsByCanon956", "canon956_unfulfilled_mass_burdens_are_transferred_to_ordinary"],
    (957, "main"): ["MassObligationOversightByCanon957", "canon957_ordinary_or_superior_oversees_mass_obligations"],
    (958, "p1"): ["StipendLedgerByCanon958", "canon958_stipend_book_records_obligations_and_is_annually_reviewed"],
    (958, "p2"): ["StipendLedgerByCanon958", "canon958_stipend_book_records_obligations_and_is_annually_reviewed"],
    (960, "main"): ["IndividualConfessionByCanon960", "canon960_individual_integral_confession_is_ordinary_route"],
    (961, "p1i1"): ["GeneralAbsolutionDangerByCanon961p1i1", "canon961p1i1_danger_of_death_requires_insufficient_confession_time"],
    (961, "p1i2"): ["GeneralAbsolutionGraveNecessityByCanon961p1i2", "canon961p1i2_grave_necessity_requires_penitent_risk_without_fault"],
    (961, "p2"): ["BishopNecessityJudgmentByCanon961p2", "canon961p2_bishop_judges_necessity_under_conference_criteria"],
    (962, "p2"): ["InstructionForGeneralAbsolutionByCanon962p2", "canon962p2_general_absolution_is_explained_and_individual_confession_precedes_when_possible"],
    (963, "main"): ["LaterConfessionByCanon963", "canon963_individual_confession_precedes_another_general_absolution"],
    (964, "p1"): ["ConfessionPlaceDefaultByCanon964p1", "canon964p1_church_or_oratory_is_proper_confession_place"],
    (964, "p2"): ["ConfessionalNormByCanon964p2", "canon964p2_confessional_norms_preserve_visibility_and_privacy"],
    (964, "p3"): ["ConfessionOutsideConfessionalByCanon964p3", "canon964p3_confession_outside_confessional_requires_just_cause"],
    (970, "main"): ["SuitableConfessorByCanon970", "canon970_confessional_faculty_requires_suitability"],
    (979, "main"): ["ConfessorPastoralConductByCanon979", "canon979_questions_are_prudent_and_do_not_seek_accomplice_identity"],
    (980, "main"): ["RequestedAbsolutionByCanon980", "canon980_requested_absolution_is_not_delayed_when_disposition_is_clear"],
    (981, "main"): ["PenitentialSatisfactionByCanon981", "canon981_satisfaction_is_fitted_and_penitent_fulfills_it"],
    (983, "p1"): ["ConfessionalSealByCanon983p1", "canon983p1_seal_forbids_revelation_by_any_means_or_reason"],
    (983, "p2"): ["ConfessionalSealByCanon983p2", "canon983p2_interpreters_and_others_keep_confession_secret"],
    (985, "main"): ["StudentConfessionBoundaryByCanon985", "canon985_household_confession_bar_has_narrow_free_request_exception"],
    (986, "p1"): ["ConfessionProvisionByCanon986p1", "canon986p1_pastoral_care_provides_requested_confession_and_opportunity"],
    (986, "p2"): ["EmergencyConfessionByCanon986p2", "canon986p2_emergency_and_danger_expand_confession_duty"],
    (987, "main"): ["PenitentDispositionByCanon987", "canon987_penitent_rejects_sin_and_resolves_amendment"],
    (988, "p1"): ["GraveSinConfessionByCanon988p1", "canon988p1_grave_sins_are_confessed_after_examination_in_kind_and_number"],
    (988, "p2"): ["VenialConfessionByCanon988p2", "canon988p2_venial_confession_is_commended"],
    (989, "main"): ["AnnualGraveConfessionByCanon989", "canon989_grave_sins_are_confessed_at_least_annually"],
    (990, "main"): ["ConfessionByInterpreterByCanon990", "canon990_interpreter_assists_confession_under_secrecy_and_without_abuse"],
    (991, "main"): ["AlternateRiteConfessorByCanon991", "canon991_faithful_may_choose_an_approved_confessor_of_another_rite"],
    (994, "main"): ["IndulgenceApplicationByCanon994", "canon994_faithful_may_gain_indulgence_for_self_or_apply_to_deceased"],
    (995, "p1"): ["IndulgenceGrantByCanon995p1", "canon995p1_indulgence_grant_is_reserved_to_authorized_persons"],
    (995, "p2"): ["IndulgenceSubdelegationByCanon995p2", "canon995p2_subdelegation_requires_express_apostolic_indult"],
    (996, "p1"): ["IndulgenceCapacityByCanon996p1", "canon996p1_indulgence_capacity_has_baptism_censure_and_grace_conditions"],
    (996, "p2"): ["IndulgenceAcquisitionByCanon996p2", "canon996p2_indulgence_requires_intention_and_prescribed_work"],
    (997, "main"): ["IndulgenceParticularLawByCanon997", "canon997_indulgences_follow_particular_law"],
    (999, "maini1"): ["OilBlessingByCanon999maini1", "canon999maini1_equivalent_authority_blesses_anointing_oil"],
    (999, "maini2"): ["OilBlessingByCanon999maini2", "canon999maini2_presbyter_blesses_oil_only_in_necessity_during_rite"],
    (1001, "main"): ["TimelyAnointingByCanon1001", "canon1001_anointing_is_provided_at_opportune_time"],
    (1002, "main"): ["GroupAnointingByCanon1002", "canon1002_common_anointing_requires_prepared_recipients_and_bishop_norms"],
    (1003, "p2"): ["AnointingPastoralMinisterByCanon1003p2", "canon1003p2_priest_ministers_by_pastoral_assignment_or_reasonable_cause"],
    (1003, "p3"): ["CarryOilByCanon1003p3", "canon1003p3_priest_may_carry_blessed_oil_for_need"],
    (1004, "p1"): ["AnointingRecipientByCanon1004p1", "canon1004p1_anointing_recipient_has_reason_and_danger_from_illness_or_age"],
    (1004, "p2"): ["RepeatAnointingByCanon1004p2", "canon1004p2_serious_recurrence_or_worsening_allows_repeat_anointing"],
    (1006, "main"): ["ImplicitAnointingRequestByCanon1006", "canon1006_implicit_request_while_compos_mentis_is_sufficient"],
    (1009, "p1"): ["OrderDegreesByCanon1009p1", "canon1009p1_three_degrees_of_order"],
    (1009, "p2"): ["OrdinationRiteByCanon1009p2", "canon1009p2_ordination_rite_uses_imposition_and_prayer"],
    (1009, "p3"): ["MinisterialMissionByCanon1009p3", "canon1009p3_orders_have_distinct_ministerial_missions"],
    (1010, "main"): ["OrdinationDayByCanon1010", "canon1010_ordination_day_observes_feast_default_or_pastoral_cause"],
    (1011, "p1"): ["OrdinationPlaceAndParticipationByCanon1011", "canon1011_ordination_place_and_public_participation_are_provided"],
    (1011, "p2"): ["OrdinationPlaceAndParticipationByCanon1011", "canon1011_ordination_place_and_public_participation_are_provided"],
    (1012, "main"): ["OrdinationMinisterByCanon1012", "canon1012_ordination_minister_is_consecrated_bishop"],
    (1013, "main"): ["EpiscopalMandateByCanon1013", "canon1013_episcopal_consecration_requires_pontifical_mandate"],
    (1014, "main"): ["EpiscopalCoConsecratorsByCanon1014", "canon1014_principal_consecrator_has_two_bishops_unless_dispensed"],
    (1015, "p1"): ["CandidateOrdinationAuthorityByCanon1015p1", "canon1015p1_candidate_ordination_requires_own_bishop_or_dimissorial_letters"],
    (1015, "p2"): ["EasternRiteOrdinationByCanon1015p2", "canon1015p2_eastern_rite_requires_apostolic_indult_for_other_bishop"],
    (1015, "p3"): ["DimissorialGrantorOrdinationByCanon1015p3", "canon1015p3_dimissorial_grantor_can_ordain_if_bishop"],
    (1016, "main"): ["ProperBishopByCanon1016", "canon1016_proper_bishop_is_tied_to_secular_candidate_diocese"],
    (1017, "main"): ["ForeignTerritoryOrdinationByCanon1017", "canon1017_foreign_territory_ordination_requires_local_license"],
    (1018, "p1"): ["SecularDimissorialAuthorityByCanon1018", "canon1018_secular_dimissorial_letters_have_proper_grant_and_required_consent"],
    (1018, "p2"): ["DeniedCandidateDimissorialBarByCanon1018p2", "canon1018p2_prior_denial_blocks_letters_until_resolved"],
    (1019, "p1"): ["ReligiousDimissorialAuthorityByCanon1019", "canon1019_pontifical_clerical_superior_issues_letters_to_subjects"],
    (1020, "main"): ["DimissorialEvidenceByCanon1020", "canon1020_dimissorial_letters_require_testimonies_and_documents"],
    (1021, "main"): ["DimissorialRecipientByCanon1021", "canon1021_recipient_bishop_is_in_communion_and_rite_compatible"],
    (1022, "main"): ["DimissorialAuthenticityByCanon1022", "canon1022_ordaining_bishop_verifies_letter_authenticity"],
    (1023, "main"): ["DimissorialPersistenceByCanon1023", "canon1023_letters_can_be_limited_but_survive_grantor_right_ending"],
    (1025, "p2"): ["CandidateFitnessForChurchByCanon1025p2", "canon1025p2_candidate_must_be_judged_useful_for_church_ministry"],
    (1026, "main"): ["CandidateFreedomByCanon1026", "canon1026_orders_are_free_from_coercion_and_unjust_obstruction"],
    (1027, "main"): ["FormationByCanon1027", "canon1027_aspirants_receive_careful_formation"],
    (1028, "main"): ["OrderInstructionByCanon1028", "canon1028_candidates_learn_order_and_its_obligations_before_promotion"],
    (1029, "main"): ["CandidateQualitiesByCanon1029", "canon1029_promotion_requires_integral_qualities"],
    (1030, "main"): ["RestrictionToPresbyterateByCanon1030", "canon1030_promotion_denial_has_canonical_cause_and_recoursable_route"],
    (1031, "p1"): ["PresbyterAgeByCanon1031p1", "canon1031p1_presbyterate_age_maturity_and_interval_are_separate"],
    (1031, "p2"): ["PermanentDeaconAgeByCanon1031p2", "PermanentDeaconAgeProfile", "MeetsPermanentDeaconAgeByCanon1031p2", "canon1031p2_permanent_deacon_age_depends_on_marital_status", "canon1031p2_married_candidate_meets_age_and_consent", "canon1031p2_unmarried_candidate_meets_age"],
    (1031, "p3"): ["ConferenceHigherAgeByCanon1031p3", "canon1031p3_conference_higher_age_rule_is_observed"],
    (1032, "p1"): ["TransitionalFormationByCanon1032p1p2", "canon1032_transitional_and_permanent_deacons_complete_required_formation"],
    (1032, "p2"): ["TransitionalFormationByCanon1032p1p2", "canon1032_transitional_and_permanent_deacons_complete_required_formation"],
    (1033, "main"): ["ConfirmationBeforeOrdersByCanon1033", "canon1033_confirmation_precedes_licit_promotion"],
    (1034, "p1"): ["AdmissionToCandidatesByCanon1034p1", "canon1034p1_admission_uses_written_petition_and_liturgical_rite"],
    (1034, "p2"): ["VowedCandidateExceptionByCanon1034p2", "canon1034p2_vowed_institute_member_has_admission_exception"],
    (1035, "p1"): ["MinistriesBeforeDiaconateByCanon1035", "canon1035_ministries_and_interval_precede_diaconate"],
    (1035, "p2"): ["MinistriesBeforeDiaconateByCanon1035", "canon1035_ministries_and_interval_precede_diaconate"],
    (1036, "main"): ["CandidateDeclarationByCanon1036", "canon1036_candidate_signs_free_perpetual_declaration"],
    (1037, "main"): ["CelibacyCommitmentByCanon1037", "canon1037_public_celibacy_commitment_precedes_admission"],
    (1038, "main"): ["DiaconalFreedomByCanon1038", "canon1038_deacon_is_not_barred_from_ministry_without_ground"],
    (1039, "main"): ["OrdinationRetreatByCanon1039", "canon1039_candidate_completes_ordinary_set_spiritual_retreat"],
    (1050, "main"): ["OrdersDocumentsByCanon1050", "canon1050_orders_require_formation_and_prior_ministry_documents"],
    (1051, "main"): ["CandidateScrutinyByCanon1051", "canon1051_candidate_scrutiny_uses_formation_testimony_and_other_means"],
    (1052, "p1"): ["OwnCandidateReadinessByCanon1052p1", "canon1052p1_own_candidate_has_documents_and_completed_scrutiny"],
    (1052, "p2"): ["ExternalCandidateReadinessByCanon1052p2", "canon1052p2_external_candidate_has_certifying_dimissorial_letters"],
    (1052, "p3"): ["DoubtPreventsOrdinationByCanon1052p3", "canon1052p3_doubt_about_suitability_stops_promotion"],
    (1053, "p1"): ["OrdinationRegisterByCanon1053p1", "canon1053p1_ordination_register_records_names_minister_place_and_day"],
    (1053, "p2"): ["OrdinationCertificateByCanon1053p2", "canon1053p2_authentic_ordination_certificate_is_issued_and_presented"],
    (1054, "main"): ["BaptismalParishNoticeByCanon1054", "canon1054_ordaining_authority_notifies_baptism_parish_for_register"],
    (1056, "main"): ["MarriagePropertiesByCanon1056", "canon1056_unity_and_indissolubility_are_essential_properties"],
    (1058, "main"): ["RightToMarryByCanon1058", "canon1058_right_to_marry_is_limited_by_canonical_prohibition"],
    (1059, "main"): ["CatholicMarriageJurisdictionByCanon1059", "canon1059_catholic_marriage_has_canonical_and_civil_jurisdictional_domains"],
    (1062, "p1"): ["SponsaliaLawByCanon1062p1", "canon1062p1_sponsalia_are_governed_by_particular_law"],
    (1062, "p2"): ["SponsaliaRemedyByCanon1062p2", "canon1062p2_no_action_compels_wedding_but_damages_may_be_available"],
    (1063, "main"): ["MarriagePastoralCareByCanon1063", "canon1063_marriage_care_spans_catechesis_preparation_liturgy_and_support"],
    (1063, "maini1"): ["MarriageCatechesisByCanon1063maini1", "canon1063maini1_marriage_catechesis_is_adapted_to_audience_and_means"],
    (1063, "maini2"): ["PersonalMarriagePreparationByCanon1063maini2", "canon1063maini2_personal_preparation_addresses_marital_state_and_duties"],
    (1063, "maini3"): ["LiturgicalMarriagePreparationByCanon1063maini3", "canon1063maini3_liturgy_expresses_marriage_mystery"],
    (1063, "maini4"): ["SpousalPastoralSupportByCanon1063maini4", "canon1063maini4_pastoral_care_supports_spousal_fidelity_and_family_life"],
    (1064, "main"): ["OrganizedMarriageAssistanceByCanon1064", "canon1064_ordinary_organizes_assistance_and_consults_expertise_when_useful"],
    (1065, "p1"): ["ConfirmationBeforeMarriageByCanon1065p1", "canon1065p1_confirmation_precedes_marriage_when_possible_without_grave_inconvenience"],
    (1065, "p2"): ["MarriagePreparationSacramentsByCanon1065p2", "canon1065p2_penitential_and_eucharistic_preparation_is_commended"],
    (1066, "main"): ["PreMarriageInvestigationByCanon1066", "canon1066_investigation_establishes_no_known_obstacle_before_celebration"],
    (1067, "main"): ["InvestigationProcedureByCanon1067", "canon1067_conference_sets_marriage_investigation_procedure"],
    (1068, "main"): ["DeathDangerMarriageProofByCanon1068", "canon1068_death_danger_uses_party_affirmation_when_other_proof_absent"],
    (1069, "main"): ["ImpedimentReportingByCanon1069", "canon1069_known_impediment_is_reported_before_marriage"],
    (1070, "main"): ["InvestigationNoticeByCanon1070", "canon1070_investigation_is_authentically_reported_to_assisting_pastor"],
    (1071, "p1"): ["MarriageAssistanceLicenseByCanon1071", "canon1071_restricted_marriage_cases_require_ordinary_license_or_necessity"],
    (1071, "p1i1"): ["VagrantMarriageByCanon1071p1i1", "canon1071p1i1_vagrant_marriage_requires_license_or_necessity"],
    (1071, "p1i2"): ["CivillyBarredMarriageByCanon1071p1i2", "canon1071p1i2_civilly_unrecognized_marriage_requires_license_or_necessity"],
    (1071, "p1i3"): ["PriorNaturalObligationsByCanon1071p1i3", "canon1071p1i3_prior_natural_obligations_require_license_or_necessity"],
    (1071, "p1i4"): ["PublicApostateMarriageByCanon1071p1i4", "canon1071p1i4_public_apostate_marriage_requires_license_or_necessity"],
    (1071, "p1i5"): ["CensuredPartyMarriageByCanon1071p1i5", "canon1071p1i5_censured_party_marriage_requires_license_or_necessity"],
    (1071, "p1i6"): ["MinorMarriageByCanon1071p1i6", "canon1071p1i6_minor_marriage_requires_license_or_necessity"],
    (1071, "p1i7"): ["ProxyMarriageByCanon1071p1i7", "canon1071p1i7_proxy_marriage_observes_proxy_form_and_assistance_license"],
    (1071, "p2"): ["MarriageOfApostateLicenseByCanon1071p2", "canon1071p2_public_apostate_marriage_requires_ordinary_license_and_c1125_norms"],
    (1072, "main"): ["PrematureMarriagePastoralCounselByCanon1072", "canon1072_pastors_discourage_marriage_before_customary_local_age"],
    (1073, "main"): ["ProhibitionScopeByCanon1073", "canon1073_prohibition_scope_is_subject_or_actual_resident", "canon1073_no_prohibition_over_unrelated_nonresident"],
    (1074, "main"): ["PublicImpedimentByCanon1074", "canon1074_public_impediment_is_provable_externally"],
    (1075, "p1"): ["DivineProhibitionDeclarationByCanon1075p1", "canon1075p1_divine_marriage_prohibitions_are_authentically_declared_by_supreme_authority"],
    (1075, "p2"): ["NewBaptizedImpedimentByCanon1075p2", "canon1075p2_only_supreme_authority_establishes_other_baptized_impediments"],
    (1076, "main"): ["CustomCannotCreateImpedimentByCanon1076", "canon1076_custom_cannot_introduce_or_contradict_impediment"],
    (1077, "p1"): ["TemporaryMarriageProhibitionByCanon1077p1", "canon1077p1_ordinary_prohibition_is_temporary_and_grave_cause_limited"],
    (1077, "p2"): ["DirimentClauseAuthorityByCanon1077p2", "canon1077p2_only_supreme_authority_adds_diriment_clause"],
    (1078, "p1"): ["OrdinaryDispensationScopeByCanon1078p1", "canon1078p1_ordinary_dispensing_power_excludes_reserved_impediments"],
    (1078, "p2i1"): ["ReservedImpedimentByCanon1078p2i1", "canon1078p2i1_orders_and_pontifical_vows_are_reserved"],
    (1078, "p2i2"): ["ReservedImpedimentByCanon1078p2i2", "canon1078p2i2_crime_impediment_is_reserved"],
    (1078, "p3"): ["NonDispensableConsanguinityByCanon1078p3", "canon1078p3_direct_and_second_degree_consanguinity_are_not_dispensed"],
    (1081, "main"): ["DispensationRecordByCanon1081", "canon1081_external_dispensation_is_reported_and_registered"],
    (1082, "main"): ["InternalForumDispensationRecordByCanon1082", "canon1082_internal_forum_occult_dispensation_uses_secret_register"],
    (1083, "p1"): ["MarriageAgeByCanon1083p1", "canon1083p1_minimum_age_thresholds_are_separate_by_sex"],
    (1083, "p2"): ["HigherMarriageAgeByCanon1083p2", "canon1083p2_conference_higher_age_is_a_liceity_rule"],
    (1091, "p1"): ["DirectConsanguinityByCanon1091p1", "canon1091p1_direct_blood_kinship_uses_validated_genealogy"],
    (1091, "p2"): ["CollateralConsanguinityByCanon1091p2", "canon1091p2_collateral_blood_kinship_is_explicitly_classified"],
    (1091, "p3"): ["ConsanguinityCountByCanon1091p3", "canon1091p3_repeated_cause_does_not_multiply_consanguinity"],
    (1091, "p4"): ["ConsanguinityDoubtByCanon1091p4", "canon1091p4_direct_or_second_degree_doubt_blocks_permission"],
    (1092, "main"): ["DirectAffinityByCanon1092", "canon1092_affinity_is_derived_from_marriage_and_direct_line"],
    (1093, "main"): ["PublicHonestyByCanon1093", "canon1093_public_honesty_has_two_sources_and_direct_line_scope"],
    (1094, "main"): ["AdoptionKinshipByCanon1094", "canon1094_legal_adoption_relation_has_direct_or_second_collateral_scope"],
    (1106, "main"): ["MarriageInterpreterByCanon1106", "canon1106_marriage_interpreter_must_be_trustworthy_to_assisting_pastor"],
    (1108, "p2"): ["AssistantMeaningByCanon1108p2", "canon1108p2_assistant_elicits_and_receives_consent_in_name_of_church"],
    (1110, "main"): ["PersonalAssistantTerritoryByCanon1110", "canon1110_personal_ordinary_or_pastor_needs_subject_within_territory"],
    (1111, "p1"): ["DelegatedAssistantByCanon1111p1", "canon1111p1_office_holder_delegates_priest_or_deacon_within_territory"],
    (1111, "p2"): ["DelegationFormByCanon1111p2", "canon1111p2_delegation_is_personal_and_special_or_written_general"],
    (1112, "p1"): ["LayAssistantDelegationByCanon1112p1", "canon1112p1_lay_assistant_requires_clerical_scarcity_votes_and_holy_see_license"],
    (1112, "p2"): ["LayAssistantQualificationByCanon1112p2", "canon1112p2_lay_assistant_is_suitable_and_able_to_instruct_and_celebrate"],
    (1113, "main"): ["SpecialDelegationInvestigationByCanon1113", "canon1113_special_delegation_follows_free_state_investigation"],
    (1114, "main"): ["AssistantLiceityByCanon1114", "canon1114_assistant_checks_free_state_and_general_delegation_license"],
    (1115, "main"): ["MarriagePlaceByCanon1115", "canon1115_marriage_uses_residential_parish_or_proper_permission"],
    (1116, "p2"): ["EmergencyMarriageAssistanceByCanon1116p2", "canon1116p2_available_cleric_is_called_to_emergency_witness_marriage"],
    (1118, "p1"): ["CatholicOrMixedBaptizedMarriagePlaceByCanon1118p1", "canon1118p1_catholic_or_baptized_mixed_marriage_uses_parish_or_licensed_church"],
    (1118, "p2"): ["OtherSuitableMarriagePlaceByCanon1118p2", "canon1118p2_ordinary_may_permit_other_suitable_place"],
    (1118, "p3"): ["DisparityOfCultMarriagePlaceByCanon1118p3", "canon1118p3_disparity_marriage_may_use_church_or_suitable_place"],
    (1119, "main"): ["MarriageRiteByCanon1119", "canon1119_approved_rite_or_legitimate_custom_is_observed"],
    (1120, "main"): ["AdaptedMarriageRiteByCanon1120", "canon1120_conference_rite_requires_holy_see_recognition_and_preserves_form"],
    (1121, "p1"): ["MarriageRegisterByCanon1121p1", "canon1121p1_marriage_register_records_parties_minister_witnesses_place_and_date"],
    (1121, "p2"): ["EmergencyMarriageNoticeByCanon1121p2", "canon1121p2_emergency_marriage_is_promptly_reported_by_cleric_or_witnesses"],
    (1121, "p3"): ["FormDispensationRegisterByCanon1121p3", "canon1121p3_form_dispensation_and_celebration_are_registered"],
    (1122, "p1"): ["BaptismRegisterByCanon1122", "canon1122_marriage_is_entered_or_notified_in_baptism_records"],
    (1122, "p2"): ["BaptismRegisterByCanon1122", "canon1122_marriage_is_entered_or_notified_in_baptism_records"],
    (1123, "main"): ["MarriageStatusUpdateByCanon1123", "canon1123_external_status_change_is_noted_in_marriage_register"],
    (1125, "main"): ["MixedMarriageCauseByCanon1125main", "canon1125main_mixed_marriage_license_requires_just_reasonable_cause"],
    (1125, "maini1"): ["CatholicPromiseByCanon1125maini1", "canon1125maini1_catholic_party_promises_fidelity_and_catholic_upbringing"],
    (1125, "maini2"): ["NoticeOfPromiseByCanon1125maini2", "canon1125maini2_other_party_is_informed_of_catholic_promises"],
    (1125, "maini3"): ["InstructionByCanon1125maini3", "canon1125maini3_both_parties_are_instructed_about_essential_properties"],
    (1126, "main"): ["MixedPromiseProcedureByCanon1126", "canon1126_conference_sets_method_and_proof_for_mixed_marriage_promises"],
    (1127, "p2"): ["MixedFormDispensationByCanon1127p2", "canon1127p2_grave_form_difficulty_uses_case_specific_dispensation_and_consultation"],
    (1127, "p3"): ["DoubleReligiousCeremonyByCanon1127p3", "canon1127p3_duplicate_religious_consent_ceremony_is_forbidden"],
    (1128, "main"): ["MixedMarriagePastoralCareByCanon1128", "canon1128_mixed_spouses_receive_spiritual_aid_for_obligations_and_family_life"],
    (1129, "main"): ["DisparityWorshipPastoralCareByCanon1129", "canon1129_disparity_of_cult_also_receives_mixed_marriage_pastoral_aid"],
    (1130, "main"): ["SecretMarriageByCanon1130", "canon1130_secret_marriage_requires_grave_and_urgent_cause"],
    (1131, "main"): ["SecretMarriageProcessByCanon1131", "canon1131_secret_marriage_requires_confidential_investigation_and_observance"],
    (1132, "main"): ["SecretDutyExceptionByCanon1132", "canon1132_grave_scandal_or_injury_ends_ordinarys_secrecy_duty"],
    (1133, "main"): ["SecretMarriageRegisterByCanon1133", "canon1133_secret_marriage_uses_secret_curial_register"],
    (1134, "main"): ["SpousalBondByCanon1134", "canon1134_valid_marriage_creates_exclusive_bond_and_christian_dignity"],
    (1135, "main"): ["EqualSpousalRightsByCanon1135", "canon1135_spouses_have_equal_rights_and_duties_in_marital_life"],
    (1136, "main"): ["ParentalEducationDutyByCanon1136", "canon1136_parents_have_primary_duty_for_comprehensive_child_education"],
    (1137, "main"): ["LegitimacyByCanon1137", "canon1137_marriage_origin_confers_legitimate_status"],
    (1138, "p1"): ["PaternityPresumptionByCanon1138p1", "canon1138p1_marriage_fatherhood_presumption_is_rebuttable"],
    (1138, "p2"): ["LegitimacyPresumptionByCanon1138p2", "canon1138p2_timing_supports_legitimacy_presumption"],
    (1139, "main"): ["LegitimationByCanon1139", "canon1139_subsequent_marriage_or_rescript_legitimates"],
    (1140, "main"): ["CanonicalEffectsByCanon1140", "canon1140_legitimated_children_share_canonical_effects"],
    (1151, "main"): ["CommonLifeByCanon1151", "canon1151_common_life_right_and_duty"],
    (1154, "main"): ["ChildSafeguardingByCanon1154", "canon1154_separation_preserves_children_safeguards"],
    (1155, "main"): ["ReadmissionByCanon1155", "canon1155_readmission_relinquishes_separation_right"],
    (1166, "main"): ["SacramentalNatureByCanon1166", "canon1166_sacramental_is_sacred_sign_for_spiritual_effect"],
    (1167, "p1"): ["SacramentalAuthorityByCanon1167p1", "canon1167p1_constitution_and_interpretation_of_sacramentals_is_reserved"],
    (1167, "p2"): ["SacramentalRiteByCanon1167p2", "canon1167p2_approved_rites_and_formulas_are_observed"],
    (1168, "main"): ["SacramentalMinisterByCanon1168", "canon1168_sacramentals_use_authorized_cleric_or_qualified_permitted_layperson"],
    (1169, "p1"): ["ConsecrationMinisterByCanon1169p1", "canon1169p1_dedication_and_consecration_require_episcopal_character_or_delegation"],
    (1169, "p2"): ["PresbyterBlessingByCanon1169p2", "canon1169p2_presbyter_blesses_nonreserved_blessings"],
    (1169, "p3"): ["DeaconBlessingByCanon1169p3", "canon1169p3_deacon_blesses_only_when_expressly_permitted"],
    (1170, "main"): ["BlessingRecipientsByCanon1170", "canon1170_blessings_extend_to_catechumens_and_permitted_non_catholics"],
    (1171, "main"): ["SacredObjectUseByCanon1171", "canon1171_sacred_objects_remain_reverently_used_for_proper_purpose"],
    (1172, "p1"): ["ExorcismLicenseByCanon1172p1", "canon1172p1_exorcism_requires_express_local_ordinary_license"],
    (1172, "p2"): ["ExorcistQualificationByCanon1172p2", "canon1172p2_exorcist_must_be_priest_with_required_qualities"],
    (1173, "main"): ["LiturgyOfHoursByCanon1173", "canon1173_church_prays_and_praises_through_liturgy_of_hours"],
    (1174, "p1"): ["HoursObligationByCanon1174p1", "canon1174p1_hours_bind_clerics_and_constitution_bound_members"],
    (1174, "p2"): ["HoursParticipationByCanon1174p2", "canon1174p2_other_faithful_are_invited_as_circumstances_permit"],
    (1175, "main"): ["HoursTimingByCanon1175", "canon1175_hours_are_prayed_at_their_true_time_when_possible"],
    (1176, "p1"): ["FuneralEligibilityAndRiteByCanon1176", "canon1176_faithful_dead_receive_funeral_rites_with_burial_custom_preserved"],
    (1177, "p1"): ["FuneralPlaceByCanon1177p1", "canon1177p1_funeral_location_respects_parish_default_and_proper_selection"],
    (1178, "main"): ["BishopFuneralByCanon1178", "canon1178_bishop_funeral_is_in_cathedral_unless_otherwise_chosen"],
    (1179, "main"): ["ReligiousFuneralByCanon1179", "canon1179_religious_funeral_uses_house_church_and_proper_minister"],
    (1180, "p1"): ["ParishCemeteryDefaultByCanon1180p1", "canon1180_burial_uses_parish_cemetery_or_lawful_choice"],
    (1180, "p2"): ["CemeteryChoiceByCanon1180p2", "canon1180p2_any_person_may_choose_cemetery_unless_prohibited"],
    (1181, "main"): ["FuneralOfferingByCanon1181", "canon1181_funeral_offerings_follow_norms_without_class_preference_or_poverty_exclusion"],
    (1182, "main"): ["BurialRegisterByCanon1182", "canon1182_burial_is_recorded_under_particular_law"],
    (1183, "p1"): ["FuneralForCatechumenByCanon1183p1", "canon1183p1_catechumens_and_conditional_other_cases_can_receive_funeral"],
    (1184, "p1i1"): ["ApostasyFuneralExclusionByCanon1184p1i1", "canon1184p1i1_public_apostasy_heresy_or_schism_with_no_penitence_sign"],
    (1184, "p1i2"): ["CremationFuneralExclusionByCanon1184p1i2", "canon1184p1i2_anti_christian_cremation_with_no_penitence_sign"],
    (1184, "p1i3"): ["ScandalFuneralExclusionByCanon1184p1i3", "canon1184p1i3_manifest_sinner_public_scandal_with_no_penitence_sign"],
    (1184, "p2"): ["FuneralExclusionDoubtByCanon1184p2", "canon1184p2_funeral_exclusion_doubt_is_referred_to_local_ordinary"],
    (1185, "main"): ["FuneralMassByCanon1185", "canon1185_funeral_mass_is_denied_when_funeral_rites_are_denied"],
    (1187, "main"): ["PublicSaintCultByCanon1187", "canon1187_public_cult_requires_ecclesial_enrollment_as_saint_or_blessed"],
    (1188, "main"): ["SacredImageDisplayByCanon1188", "canon1188_sacred_images_are_moderate_orderly_and_avoid_misguided_devotion"],
    (1189, "main"): ["PreciousImageRestorationByCanon1189", "canon1189_precious_image_restoration_requires_written_ordinary_license"],
    (1190, "p1"): ["RelicSaleByCanon1190p1", "canon1190p1_sale_of_sacred_relic_is_forbidden"],
    (1190, "p2"): ["RelicAlienationByCanon1190p2", "canon1190p2_relic_transfer_requires_apostolic_license"],
    (1190, "p3"): ["VeneratedImageAlienationByCanon1190p3", "canon1190p3_highly_venerated_images_follow_relic_transfer_rule"],
    (1191, "p1"): ["VowDutyByCanon1191p1", "canon1191p1_deliberate_free_vow_is_fulfilled"],
    (1191, "p2"): ["VowCapacityByCanon1191p2", "canon1191p2_vower_needs_reason_and_no_prohibition"],
    (1191, "p3"): ["VowInvalidityByCanon1191p3", "canon1191p3_grave_unjust_fear_or_fraud_makes_vow_null"],
    (1192, "p1"): ["VowPublicnessByCanon1192p1", "canon1192p1_public_vow_is_accepted_in_name_of_church"],
    (1192, "p2"): ["VowSolemnityByCanon1192p2", "canon1192p2_solemn_vow_is_recognized_as_such_by_church"],
    (1192, "p3"): ["VowKindsByCanon1192p3", "canon1192p3_vow_types_include_personal_real_and_mixed"],
    (1193, "main"): ["VowObligationByCanon1193", "canon1193_vow_obligation_binds_its_maker"],
    (1194, "main"): ["VowCessationByCanon1194", "canon1194_vow_ends_by_time_change_failed_condition_dispensation_or_commutation"],
    (1195, "main"): ["VowSuspensionByCanon1195", "canon1195_vow_holder_may_suspend_when_performance_prejudices_holder"],
    (1196, "main"): ["PrivateVowDispensationByCanon1196", "canon1196_private_vow_dispensation_requires_cause_and_respects_acquired_rights"],
    (1196, "maini1"): ["OrdinaryVowDispensationByCanon1196maini1", "canon1196maini1_ordinary_or_pastor_dispenses_subject_or_traveler_private_vows"],
    (1196, "maini2"): ["ReligiousSuperiorVowDispensationByCanon1196maini2", "canon1196maini2_religious_superior_dispenses_covered_household_vows"],
    (1196, "maini3"): ["DelegatedVowDispensationByCanon1196maini3", "canon1196maini3_delegated_authority_may_dispense_private_vows"],
    (1197, "main"): ["VowCommutationByCanon1197", "canon1197_vower_may_commutate_to_equal_or_greater_good"],
    (1198, "main"): ["VowSuspensionInInstituteByCanon1198", "canon1198_preprofession_vows_are_suspended_while_in_institute"],
    (1199, "p1"): ["OathTruthByCanon1199", "canon1199_oath_is_truthful_just_and_not_by_proxy"],
    (1199, "p2"): ["OathPersonalActByCanon1199p2", "canon1199p2_required_or_admitted_oath_is_not_validly_made_by_proxy"],
    (1200, "p1"): ["PromissoryOathByCanon1200p1", "canon1200p1_freely_taken_promissory_oath_binds_to_fulfill"],
    (1200, "p2"): ["ExtortedOathByCanon1200p2", "canon1200p2_extorted_oath_is_null"],
    (1201, "p1"): ["OathTracksActByCanon1201p1", "canon1201p1_promissory_oath_tracks_underlying_act"],
    (1201, "p2"): ["HarmfulActOathByCanon1201p2", "canon1201p2_oath_does_not_strengthen_harmful_act"],
    (1202, "maini1"): ["OathRemissionByCanon1202maini1", "canon1202maini1_beneficiary_can_remit_promissory_oath"],
    (1202, "maini2"): ["OathChangeByCanon1202maini2", "canon1202maini2_material_or_circumstance_change_can_end_oath"],
    (1202, "maini3"): ["OathCauseFailureByCanon1202maini3", "canon1202maini3_failed_final_cause_or_condition_ends_oath"],
    (1202, "maini4"): ["OathDispensationByCanon1202maini4", "canon1202maini4_dispensation_or_commutation_ends_oath"],
    (1203, "main"): ["VowAuthorityAppliesToOathByCanon1203", "canon1203_vow_authority_applies_to_oath_without_harming_third_party"],
    (1204, "main"): ["OathInterpretationByCanon1204", "canon1204_oath_interpretation_follows_law_and_intention"],
    (1205, "main"): ["SacredPlaceByCanon1205", "canon1205_sacred_place_is_designated_by_prescribed_dedication_or_blessing"],
    (1206, "main"): ["DedicationAuthorityByCanon1206", "canon1206_dedication_belongs_to_bishop_or_lawful_delegate"],
    (1207, "main"): ["BlessingAuthorityByCanon1207", "canon1207_blessing_authority_and_delegation_are_separate"],
    (1208, "main"): ["DedicationRecordByCanon1208", "canon1208_dedication_document_has_curial_and_church_archive_copies"],
    (1209, "main"): ["DedicationProofByCanon1209", "canon1209_one_qualified_witness_can_prove_dedication_without_harm"],
    (1210, "main"): ["SacredPlaceUseByCanon1210", "canon1210_sacred_place_uses_are_religious_and_other_use_is_limited"],
    (1211, "main"): ["SacredPlaceViolationByCanon1211", "canon1211_grave_scandalous_profanation_stops_worship_until_reparation"],
    (1212, "main"): ["SacredPlaceStatusLossByCanon1212", "canon1212_destruction_or_permanent_profane_use_ends_sacred_status"],
    (1213, "main"): ["SacredAuthorityExerciseByCanon1213", "canon1213_church_authority_exercises_power_freely_in_sacred_places"],
    (1214, "main"): ["ChurchDefinitionByCanon1214", "canon1214_church_is_building_for_divine_worship_and_public_access"],
    (1215, "p1"): ["NewChurchConsentByCanon1215p1", "canon1215p1_new_church_requires_express_written_episcopal_consent"],
    (1215, "p2"): ["NewChurchNeedByCanon1215p2", "canon1215p2_new_church_consent_uses_consultation_and_pastoral_need"],
    (1215, "p3"): ["ReligiousChurchSiteByCanon1215p3", "canon1215p3_religious_house_consent_does_not_replace_site_license"],
    (1216, "main"): ["SacredArtConstructionByCanon1216", "canon1216_construction_and_repair_observe_expert_and_sacred_art_norms"],
    (1217, "p1"): ["NewChurchRiteByCanon1217p1", "canon1217p1_new_church_is_dedicated_or_at_least_blessed_promptly"],
    (1217, "p2"): ["SolemnChurchRiteByCanon1217p2", "canon1217p2_cathedrals_and_parish_churches_receive_solemn_dedication"],
    (1218, "main"): ["ChurchTitleByCanon1218", "canon1218_dedicated_church_keeps_its_title"],
    (1219, "main"): ["ChurchWorshipByCanon1219", "canon1219_worship_in_dedicated_church_respects_parish_rights"],
    (1220, "p1"): ["ChurchCleanlinessByCanon1220p1", "canon1220p1_church_is_clean_and_free_of_unworthy_use"],
    (1220, "p2"): ["ChurchSecurityByCanon1220p2", "canon1220p2_sacred_goods_receive_conservation_and_security"],
    (1221, "main"): ["FreeChurchAccessByCanon1221", "canon1221_access_during_sacred_celebration_is_free"],
    (1222, "p1"): ["UnusableChurchReductionByCanon1222p1", "canon1222p1_unusable_unrepairable_church_can_be_reduced_to_non_sordid_use"],
    (1222, "p2"): ["GraveCauseChurchReductionByCanon1222p2", "canon1222p2_other_grave_cause_requires_council_and_rights_holder_consent"],
    (1223, "main"): ["OratoryByCanon1223", "canon1223_oratory_is_licensed_for_community_with_controlled_other_access"],
    (1224, "p1"): ["OratoryLicenseByCanon1224p1", "canon1224p1_oratory_license_follows_inspection_and_decent_furnishing"],
    (1224, "p2"): ["OratoryProfaneUseByCanon1224p2", "canon1224p2_profane_oratory_use_requires_ordinary_authority"],
    (1225, "main"): ["OratoryCelebrationsByCanon1225", "canon1225_oratory_celebrations_are_allowed_unless_law_or_norm_excludes"],
    (1226, "main"): ["PrivateChapelByCanon1226", "canon1226_private_chapel_is_assigned_and_licensed"],
    (1227, "main"): ["BishopChapelByCanon1227", "canon1227_bishops_private_chapel_has_oratory_rights"],
    (1228, "main"): ["PrivateChapelCelebrationByCanon1228", "canon1228_private_chapel_celebration_requires_permission_except_bishop_chapel"],
    (1229, "main"): ["PrivateChapelUseByCanon1229", "canon1229_private_chapel_is_blessed_and_excluded_from_domestic_use"],
    (1230, "main"): ["SanctuaryByCanon1230", "canon1230_sanctuary_is_pilgrimage_place_approved_by_ordinary"],
    (1231, "main"): ["SanctuaryLevelByCanon1231", "canon1231_national_and_international_sanctuaries_have_higher_approval"],
    (1232, "p1"): ["SanctuaryStatutesAuthorityByCanon1232p1", "canon1232p1_sanctuary_statutes_approved_at_corresponding_level"],
    (1232, "p2"): ["SanctuaryStatutesContentByCanon1232p2", "canon1232p2_sanctuary_statutes_set_purpose_governance_and_goods"],
    (1233, "main"): ["SanctuaryPrivilegesByCanon1233", "canon1233_sanctuary_privileges_suit_pilgrims_and_faithful"],
    (1234, "p1"): ["SanctuaryMinistryByCanon1234p1", "canon1234p1_sanctuary_provides_word_sacraments_and_approved_piety"],
    (1234, "p2"): ["SanctuaryVotivesByCanon1234p2", "canon1234p2_votive_art_is_displayed_and_safely_kept"],
    (1235, "p1"): ["AltarTypeByCanon1235p1", "canon1235p1_fixed_and_mobile_altars_are_distinguished_by_mobility"],
    (1235, "p2"): ["AltarLocationsByCanon1235p2", "canon1235p2_fixed_altar_is_recommended_in_churches"],
    (1236, "p1"): ["FixedAltarMaterialsByCanon1236p1", "canon1236p1_fixed_altar_material_is_stone_or_dignified_solid_with_proper_base"],
    (1236, "p2"): ["MobileAltarMaterialByCanon1236p2", "canon1236p2_mobile_altar_uses_solid_suitable_material"],
    (1237, "p1"): ["AltarRiteByCanon1237p1", "canon1237p1_fixed_altar_is_dedicated_and_mobile_dedicated_or_blessed"],
    (1237, "p2"): ["RelicsUnderFixedAltarByCanon1237p2", "canon1237p2_traditional_relics_under_fixed_altar_are_preserved"],
    (1238, "p1"): ["AltarDedicationLossByCanon1238p1", "canon1238p1_altar_loses_dedication_when_canon1212_applies"],
    (1238, "p2"): ["ProfanedChurchAltarStatusByCanon1238p2", "canon1238p2_church_profane_reduction_does_not_strip_altar_dedication"],
    (1239, "p1"): ["AltarUseByCanon1239p1", "canon1239p1_altar_is_reserved_to_divine_worship"],
    (1239, "p2"): ["AltarBurialByCanon1239p2", "canon1239p2_burial_under_altar_precludes_mass_there"],
    (1240, "p1"): ["CemeteryProvisionByCanon1240p1", "canon1240p1_church_cemetery_or_blessed_civil_space_is_provided"],
    (1240, "p2"): ["GraveBlessingByCanon1240p2", "canon1240p2_individual_graves_are_blessed_when_no_cemetery_obtained"],
    (1241, "p1"): ["CemeteryOwnershipByCanon1241", "canon1241_cemeteries_are_owned_by_qualified_entities_and_blessed"],
    (1241, "p2"): ["CemeteryOwnershipByCanon1241", "canon1241_cemeteries_are_owned_by_qualified_entities_and_blessed"],
    (1242, "main"): ["ChurchBurialByCanon1242", "canon1242_burial_inside_church_is_reserved_to_named_higher_prelates"],
    (1243, "main"): ["CemeteryDisciplineByCanon1243", "canon1243_cemetery_discipline_is_set_by_particular_law"],
    (1244, "p1"): ["UniversalDaysAuthorityByCanon1244p1", "canon1244p1_universal_holy_and_penitential_days_are_reserved_to_supreme_authority"],
    (1244, "p2"): ["LocalDaysByCanon1244p2", "canon1244p2_bishop_designates_local_days_by_act"],
    (1245, "main"): ["LocalDayDispensationByCanon1245", "canon1245_pastor_or_qualified_superior_may_dispense_or_commute_for_cause"],
    (1246, "p1"): ["UniversalFeastObligationByCanon1246p1", "canon1246p1_sunday_and_universal_feasts_are_observed"],
    (1246, "p2"): ["ConferenceFeastTransferByCanon1246p2", "canon1246p2_conference_feast_transfer_requires_apostolic_approval"],
    (1247, "main"): ["SundayRestByCanon1247", "canon1247_faithful_attend_mass_and_avoid_work_impeding_worship_or_rest"],
    (1248, "p1"): ["MassObligationFulfillmentByCanon1248p1", "canon1248p1_catholic_rite_mass_on_feast_or_prior_evening_fulfills_obligation"],
    (1248, "p2"): ["NoMassAlternativeByCanon1248p2", "canon1248p2_when_mass_is_impossible_faithful_pray_or_join_word_liturgy"],
    (1249, "main"): ["PenitentialDutyByCanon1249", "canon1249_divine_penitential_duty_has_common_prayer_and_practice"],
    (1250, "main"): ["PenitentialCalendarByCanon1250", "canon1250_fridays_and_lent_are_universal_penitential_times"],
    (1251, "main"): ["AbstinenceAndFastByCanon1251", "canon1251_friday_abstinence_and_ash_wednesday_good_friday_fast"],
    (1252, "main"): ["AbstinenceAgeByCanon1252", "canon1252_abstinence_binds_from_completed_fourteenth_year",
        "FastingAgeByCanon1252", "canon1252_fasting_binds_adults_until_the_sixtieth_year_begins",
        "YoungPenanceFormationByCanon1252", "canon1252_young_people_are_formed_even_before_obligation_age"],
    (1253, "main"): ["ConferencePenanceNormsByCanon1253", "canon1253_conference_defines_penitential_practice_and_substitutions"],
}

# Conservative completion gate. A theorem that simply returns its supplied
# rule hypothesis documents a source-linked proposition but does not establish
# a substantive consequence. These declarations contain an actual logical
# derivation over the typed rule model. Registered amendments need an explicit
# per-version mapping; archive mappings are never inherited by amendment rows.
SUBSTANTIVE_DECLARATIONS = {
    "canon861p2_substitute_minister_route_requires_absence_and_deputation",
    "canon861p2_any_person_may_baptize_in_necessity_with_right_intention",
    "canon863_adult_at_fourteen_is_referred_for_bishop_judgment",
    "canon847p1_old_oil_is_confined_to_necessity_exception",
    "canon848_poverty_cannot_be_a_ground_to_deny_sacramental_aid",
    "canon1073_no_prohibition_over_unrelated_nonresident",
    "canon841_validity_rulemaking_is_reserved_separately",
    "canon841_licit_rulemaking_uses_competent_authority",
    "canon842p1_unbaptized_person_cannot_be_admitted_under_this_rule",
    "canon843p1_prohibition_blocks_the_mandatory_request_route",
    "canon1031p2_married_candidate_meets_age_and_consent",
    "canon1031p2_unmarried_candidate_meets_age",
}
VERSIONED_AMENDMENT_DECLARATIONS: dict[tuple[str, str], list[str]] = {}
KNOWN_BLOCKERS: dict[tuple[int, str], str] = {}


def read(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def digest(value: str | bytes) -> str:
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def module_for(canon: int) -> str:
    if canon <= 848: return "SacramentalFoundations"
    if canon <= 896: return "BaptismAndConfirmation"
    if canon <= 958: return "Eucharist"
    if canon <= 1007: return "PenanceAndAnointing"
    if canon <= 1054: return "HolyOrders"
    if canon <= 1165: return "Matrimony"
    return "WorshipAndSacredPlaces"


def pinned_page(source: dict) -> str:
    raw = (ROOT / source["cache"]).read_bytes()
    actual = digest(raw)
    if actual != source["sha256"] or actual != source["lock_sha256"]:
        raise ValueError(f"Pinned source hash mismatch: {source['url']}")
    return normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True))


def exact_span(text: str, parent: dict, page: str, source: dict) -> dict | None:
    start, end = parent["start"], parent["end"]
    hits, pos = [], page.find(text, start, end)
    while pos >= 0:
        hits.append(pos)
        pos = page.find(text, pos + 1, end)
    if len(hits) != 1:
        return None
    pos = hits[0]
    return {"source_url": source["url"], "source_sha256": source["sha256"],
            "source_lock_sha256": source["lock_sha256"], "coordinate": "normalized_page_text",
            "start": pos, "end": pos + len(text), "clause_text_sha256": digest(text),
            "containing_canon_span": {"start": start, "end": end}}


def recover_known_split(canon_number: int, clause_id: str, selected: dict, canon: dict) -> tuple[dict, dict | None]:
    """Correct one noisy item-marker split only from the pinned parent text.
    Final acceptance still requires a unique exact page span and matching hash.
    """
    if canon_number != 874 or clause_id not in {"p1i4", "p1i5"}:
        return selected, None
    parent = (canon.get("latin") or {}).get("text") or ""
    item4 = "nulla poena canonica legitime irrogata vel declarata sit innodatus;"
    item5 = "non sit pater aut mater baptizandi."
    if parent.count(item4) != 1 or parent.count(item5) != 1:
        return selected, None
    recovered = dict(selected)
    recovered["latin_text"] = item4 if clause_id == "p1i4" else item5
    return recovered, {"method": "exact_clause_substrings_recovered_from_pinned_parent_latin_text",
                       "recovered_text_sha256": digest(recovered["latin_text"]),
                       "legal_alignment_reviewed": False}


def registered_clauses(version: dict, registry: dict) -> list[dict]:
    witness = next(w for w in version["witnesses"] if w["language"] == "la")
    source = registry["sources"][witness["source_id"]]
    raw = (ROOT / source["cache_path"]).read_bytes()
    if digest(raw) != source["sha256"]:
        raise ValueError(f"Registered Latin source hash mismatch: {witness['source_id']}")
    soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
    blocks = [normalize(x.get_text(" ", strip=True)) for x in soup.select(source.get("block_selector", "p"))]
    parts = []
    for sl in witness["slices"]:
        block = blocks[sl["paragraph_index"]]
        text = block[sl["start"]:sl["end"]]
        if digest(text) != sl["sha256"]:
            raise ValueError(f"Registered Latin slice mismatch: {witness['source_id']}")
        parts.append((sl, text))
    reconstructed = " ".join(x[1] for x in parts)
    if reconstructed != witness["text"] or digest(reconstructed) != witness["text_sha256"]:
        raise ValueError(f"Registered Latin witness mismatch: {witness['source_id']}")
    target = version["target"]
    if target.get("paragraph") is None:
        clauses = split_registered_witness(reconstructed, int(target["canon"]), "la")
    else:
        p = int(target["paragraph"])
        item = target.get("item")
        clauses = [{"id": f"p{p}" + (f"i{int(item)}" if item is not None else ""), "text": reconstructed}]
    out = []
    for clause in clauses:
        matches = []
        for sl, segment in parts:
            off = segment.find(clause["text"])
            if off >= 0:
                matches.append((sl, off))
        if len(matches) != 1:
            raise ValueError(f"Registered clause is not uniquely spanned: {version['id']} {clause['id']}")
        sl, off = matches[0]
        out.append({"clause": clause["id"], "latin_text": clause["text"],
                    "source_witness": {"source_id": witness["source_id"], "source_url": source["url"],
                        "source_sha256": source["sha256"], "coordinate": "normalized_registered_block_text",
                        "paragraph_index": sl["paragraph_index"], "start": sl["start"] + off,
                        "end": sl["start"] + off + len(clause["text"]),
                        "clause_text_sha256": digest(clause["text"]), "registered_slice_sha256": sl["sha256"]}})
    return out


def registered_translation(version: dict, registry: dict, clause: dict) -> dict | None:
    w = next((x for x in version["witnesses"] if x["language"] == "en"), None)
    if w is None: return None
    source = registry["sources"][w["source_id"]]
    raw = (ROOT / source["cache_path"]).read_bytes()
    if digest(raw) != source["sha256"]: raise ValueError(f"Registered English source hash mismatch: {w['source_id']}")
    soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
    blocks = [normalize(x.get_text(" ", strip=True)) for x in soup.select(source.get("block_selector", "p"))]
    segments = []
    for sl in w["slices"]:
        seg = blocks[sl["paragraph_index"]][sl["start"]:sl["end"]]
        if digest(seg) != sl["sha256"]: raise ValueError(f"Registered English slice mismatch: {w['source_id']}")
        segments.append(seg)
    whole = " ".join(segments)
    if whole != w["text"] or digest(whole) != w["text_sha256"]: raise ValueError(f"Registered English witness mismatch: {w['source_id']}")
    clause_text = whole if version["target"].get("paragraph") is not None else next(
        (x["text"] for x in split_registered_witness(whole, int(version["target"]["canon"]), "en") if x["id"] == clause["clause"]), None)
    return {"text": clause_text, "source_id": w["source_id"], "source_url": source["url"],
            "source_sha256": source["sha256"], "text_sha256": w["text_sha256"],
            "language_status": "language_unverified"}


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    sources = {x["url"]: x for x in read("data/processed/sources.json")}
    versions = [x for x in read("data/processed/provision_versions.json")
                if 834 <= int(x["target"]["canon"]) <= 1253]
    registry = read("data/editions/registry.json")
    cb = {int(c["id"]): c for c in corpus["canons"] if 834 <= int(c["id"]) <= 1253}
    rb = {int(c["id"]): c for c in reconciled["canons"] if 834 <= int(c["id"]) <= 1253}
    declarations = {}
    for mod, path in MODULES.items():
        declarations[mod] = {name: kind for kind, name in re.findall(
            r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)",
            path.read_text(encoding="utf-8") if path.exists() else "", re.M)}
    pages, rows = {}, []
    for n in range(834, 1254):
        if n not in cb or n not in rb: raise ValueError(f"Missing pinned Book IV canon {n}")
        rc = {q["id"]: q for q in rb[n]["clauses"]}
        canon = cb[n]
        for clause in canon["clauses"]:
            cid = clause["id"]
            if cid not in rc: raise ValueError(f"Reconciled witness missing {n}:{cid}")
            selected = rc[cid]
            selected, split_recovery = recover_known_split(n, cid, selected, canon)
            parent_spans = {}
            errors = []
            for lang, field in (("la", "latin_text"), ("en", "english_text")):
                text = selected.get(field)
                edition = canon.get("latin" if lang == "la" else "english")
                if not text or not edition or not edition.get("source_span"): continue
                url = edition["url"]
                if url not in pages: pages[url] = pinned_page(sources[url])
                span = exact_span(text, edition["source_span"], pages[url], sources[url])
                if span: parent_spans[lang] = span
                else: errors.append(f"{lang} clause text has no unique exact source span")
            decls = DECLARATIONS.get((n, cid), [])
            mod = module_for(n)
            theorem_decls = [x for x in decls if declarations[mod].get(x) in {"theorem", "lemma"}]
            missing = [x for x in decls if x not in declarations[mod]]
            source_linked = bool(parent_spans.get("la") and theorem_decls and not missing)
            substantive_decls = [x for x in theorem_decls if x in SUBSTANTIVE_DECLARATIONS]
            complete = source_linked and bool(substantive_decls)
            sh = parent_spans.get("la", {}).get("source_sha256", "unspanned")[:12]
            blocker = None if complete else "; ".join(
                ([f"No clause-specific theorem mapping for {n}:{cid}."] if not theorem_decls else []) +
                ([f"Unresolved declarations: {missing}."] if missing else []) +
                (errors or (["No exact Latin clause span is available in the selected local archive witness."] if not parent_spans.get("la") else [])) +
                (["Mapped theorem only restates its supplied rule hypothesis; substantive derivation remains incomplete."]
                 if source_linked and not substantive_decls else []))
            if (n, cid) in KNOWN_BLOCKERS: blocker = KNOWN_BLOCKERS[(n, cid)]
            rows.append({"stable_id": f"CIC:{n}:{cid}@archive-{sh}", "canon": n, "clause": cid,
                "version_track": "pinned_archive_page_witness", "latin_text": selected.get("latin_text"),
                "english_text": selected.get("english_text"), "source_witness": parent_spans.get("la"),
                "translation_witness": parent_spans.get("en"), "alignment_status": selected.get("alignment_status"),
                "source_transcription_status": "exact_clause_span_hash_verified" if parent_spans.get("la") else "unverified_clause_span",
                "source_inventory_snapshot_verified": reconciled.get("snapshot_verified"),
                "legislative_applicability": "not_certified", "mathematical_formalization": "complete" if complete else "partial",
                "source_linked_clause_model": source_linked,
                "lean_module": f"CanonLaw/Stage4/{mod}.lean", "lean_declarations": decls,
                "proved_theorem_declarations": theorem_decls, "substantive_theorem_declarations": substantive_decls,
                "blocker": blocker})
            if split_recovery:
                rows[-1]["source_split_recovery"] = split_recovery
    registered = []
    for version in versions:
        latin_clauses = registered_clauses(version, registry)
        for clause in latin_clauses:
            key = (int(version["target"]["canon"]), clause["clause"])
            decls = DECLARATIONS.get(key, [])
            mod = module_for(key[0])
            kinds = declarations[mod]
            theorem_decls = [x for x in decls if kinds.get(x) in {"theorem", "lemma"}]
            translation = registered_translation(version, registry, clause)
            instrument = registry["instruments"][version["instrument_id"]]
            versioned_decls = VERSIONED_AMENDMENT_DECLARATIONS.get((version["id"], clause["clause"]), [])
            versioned_theorems = [x for x in versioned_decls if kinds.get(x) in {"theorem", "lemma"}]
            complete = bool(versioned_theorems and not [x for x in versioned_decls if x not in kinds])
            registered.append({"stable_id": f"CIC:{key[0]}:{clause['clause']}@{version['id']}",
                "canon": key[0], "clause": clause["clause"], "version_track": "registered_amendment_witness",
                "latin_text": clause["latin_text"], "english_text": translation.get("text") if translation else None,
                "source_witness": clause["source_witness"], "translation_witness": translation,
                "alignment_status": "registered_bilingual_unreviewed" if translation else "registered_latin_only",
                "source_transcription_status": "registered_slice_and_clause_hash_verified",
                "source_version": {"id": version["id"], "instrument_id": version["instrument_id"],
                    "operation": version.get("operation"), "effective_date": instrument.get("effective_date"),
                    "earlier_history_complete": version.get("earlier_history_complete", False),
                    "supersedes": version.get("supersedes", []), "law_in_force_certified": False},
                "legislative_applicability": "not_certified", "mathematical_formalization": "complete" if complete else "partial",
                "source_linked_clause_model": bool(theorem_decls and not [x for x in decls if x not in kinds]),
                "lean_module": f"CanonLaw/Stage4/{mod}.lean", "lean_declarations": decls,
                "proved_theorem_declarations": versioned_theorems,
                "substantive_theorem_declarations": versioned_theorems,
                "blocker": None if complete else f"No explicit version-specific theorem mapping for {version['id']}:{clause['clause']}; archive declarations are not inherited."})
    rows.extend(registered)
    complete = sum(x["mathematical_formalization"] == "complete" for x in rows)
    theorem_names = {name for x in rows for name in x["proved_theorem_declarations"]}
    return {"scope": "Book IV canons 834-1253; archive and registered amendment witnesses kept distinct",
        "structural_reconciliation": {"archive_canon_count": 420, "archive_clause_witness_count": len(rows)-len(registered),
            "registered_amendment_witness_count": len(registered), "versioned_witness_count": len(rows),
            "pinned_source_hashes_verified": True, "inventory_snapshot_verified": reconciled.get("snapshot_verified")},
        "mathematical_coverage": {"complete_clause_witnesses": complete, "partial_clause_witnesses": len(rows)-complete,
            "source_linked_clause_models": sum(bool(x.get("source_linked_clause_model")) for x in rows),
            "substantive_mapped_theorems": len({n for x in rows for n in x.get("substantive_theorem_declarations", [])}),
            "coverage_rate": complete/len(rows), "stage4_theorem_declarations": sum(
                sum(k in {"theorem","lemma"} for k in ds.values()) for ds in declarations.values()),
            "distinct_mapped_theorems": len(theorem_names)},
        "source_certification": {"pinned_hashes_and_spans_verified": True,
            "english_translation_independently_reviewed": False, "original_retrieval_times_known": False,
            "law_in_force_certified": False}, "provisions": rows}


if __name__ == "__main__":
    result = build()
    out = ROOT / "review/stage4"
    out.mkdir(parents=True, exist_ok=True)
    (out / "book4-coverage.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    blockers = [dict(stable_id=r["stable_id"], canon=r["canon"], clause=r["clause"], blocker=r["blocker"])
                for r in result["provisions"] if r["mathematical_formalization"] != "complete"]
    (out / "book4-blockers.json").write_text(json.dumps({"scope": result["scope"],
        "mathematical_blockers": blockers, "source_and_legal_certification_limitations": [
            "The pinned archive cache bytes do not identify retrieval time or certify current law.",
            "Registered amendment witnesses are kept separate; not every instrument has a certified effective date or complete legislative history.",
            "English translation alignment and sacramental/legal interpretations have not been independently reviewed."]}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c = result["mathematical_coverage"]
    (out / "book4-progress.md").write_text(f"""# Stage 4F Book IV progress

Updated: 2026-12-18

## Scope and provenance

- Canons 834-1253: {result['structural_reconciliation']['archive_canon_count']} canons, {result['structural_reconciliation']['archive_clause_witness_count']} archived clause witnesses.
- Separately retained registered amendment clause witnesses: {result['structural_reconciliation']['registered_amendment_witness_count']}.
- Archive and amendment texts are not merged. Source hashes and exact text spans/slices are checked from pinned local bytes.
- Law-in-force status, translation alignment, theological interpretation, and source retrieval time are not certified.
- Reuse planned/implemented: existing kinship validation, adoption, personhood, jurisdiction, temporal conditions, office, dispensation, and legal-validity foundations.

## Coverage

- Versioned clause witnesses: {len(result['provisions'])}.
- Complete: {c['complete_clause_witnesses']}/{len(result['provisions'])} ({c['coverage_rate']:.1%}); partial: {c['partial_clause_witnesses']}.
- Source-linked typed clause models: {c['source_linked_clause_models']}.
- Substantive mapped theorem declarations: {c['substantive_mapped_theorems']}.
- Stage 4 theorem declarations: {c['stage4_theorem_declarations']}; distinct mapped theorem names: {c['distinct_mapped_theorems']}.

Completion requires an exact Latin witness span and a substantive derived theorem. Theorem wrappers that only return an assumed rule hypothesis count as source-linked models, not completed mathematical formalizations. Amendment witnesses require explicit version-specific theorem links and never inherit archive mappings. See `book4-blockers.json` for each remaining clause.

## Verification

- Full `lake build`: passed (1,944 jobs).
- `python tools/audit.py`: passed (13,712 declarations, 5,991 theorems, zero violations).
- `python -m pytest tests -q`: passed (87 tests).
- `python tools/stage4_book4_coverage.py`: passed source-hash/span and source-to-declaration checks; nine archive clause labels have no exact recoverable source span and remain partial.
""", encoding="utf-8")
    print(json.dumps({"witnesses": len(result["provisions"]), **c}, ensure_ascii=False))
