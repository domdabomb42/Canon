import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ASSIGNMENT = ROOT / "review/stage4/book7-parallel/book7-agent-1.json"
MODULE = ROOT / "CanonLaw/BookVII/Parallel/Agent1.lean"


CLAUSE_DECLARATIONS = {
    (1400, "p1"): ["canon1400p1_person_right_or_juridic_fact_is_judiciable"],
    (1400, "p1i1"): ["canon1400p1i1_right_and_juridic_fact_have_distinct_scope"],
    (1400, "p1i2"): [
        "canon1400p1i2_delict_scope_is_penalty_bound",
        "canon1400p1i2_delict_jurisdiction_requires_penalty_object",
    ],
    (1401, "main"): ["canon1401_ecclesiastical_exclusive_domain_matches_enumerated_objects"],
    (1402, "main"): [
        "canon1402_every_tribunal_retains_code_baseline",
        "canon1402_only_apostolic_see_tribunal_adds_particular_norms",
    ],
    (1403, "p1"): ["canon1403p1_canonization_cause_uses_special_pontifical_law"],
    (1403, "p2"): ["canon1403p2_no_referral_or_inherent_rule_excludes_code_rule"],
    (1405, "p1"): ["canon1405p1_any_enumerated_pontifical_reservation_routes_to_pontiff"],
    (1405, "p1i1"): ["canon1405p1i1_highest_state_office_case_is_pontifical"],
    (1405, "p1i2"): ["canon1405p1i2_cardinal_case_is_pontifical"],
    (1405, "p1i3"): ["canon1405p1i3_legates_and_bishops_in_penal_cases_are_pontifical"],
    (1405, "p1i4"): ["canon1405p1i4_papal_avocation_overrides_ordinary_forum"],
    (1405, "p3"): ["canon1405p3_rota_reservation_yields_rota_when_not_pontifical"],
    (1405, "p3i1"): ["canon1405p3i1_contentious_bishop_case_routes_to_rota_absent_1419_exception"],
    (1405, "p3i2"): [
        "canon1405p3i2_monastic_superior_case_routes_to_rota",
        "canon1405p3i2_pontifical_institute_moderator_case_routes_to_rota",
    ],
    (1405, "p3i3"): ["canon1405p3i3_no_lower_superior_case_routes_to_rota"],
    (1406, "p2"): ["canon1406p2_other_forum_lacks_absolute_competence"],
    (1407, "p1"): ["canon1407p1_no_first_instance_without_ecclesiastical_judge_and_title"],
    (1407, "p2"): ["canon1407p2_missing_1408_1414_title_is_relative_incompetence"],
    (1407, "p3"): ["canon1407p3_multiple_respondent_forums_require_eligible_claimant_choice"],
    (1408, "main"): [
        "canon1408_domicile_and_quasidomicile_are_independent_venue_titles",
        "canon1408_quasidomicile_alone_supplies_venue",
    ],
    (1409, "p1"): ["canon1409p1_vagus_must_be_actually_resident_here"],
    (1409, "p2"): ["canon1409p2_actor_forum_requires_no_known_respondent_location_or_other_forum"],
    (1411, "p1"): [
        "canon1411p1_contract_forum_yields_to_joint_choice",
        "canon1411p1_contract_place_is_venue_without_joint_forum_choice",
    ],
    (1411, "p2"): ["canon1411p2_other_obligation_forum_requires_origin_or_fulfilment"],
    (1413, "main"): ["canon1413main_special_venue_is_governed_by_its_case_type_and_place"],
    (1413, "maini1"): ["canon1413i1_administration_venue_tracks_place_of_administration"],
    (1413, "maini2"): [
        "canon1413i2_succession_venue_excludes_mere_legacy_execution",
        "canon1413main_special_venue_is_governed_by_its_case_type_and_place",
    ],

    (1416, "main"): [
        "canon1416_conflict_goes_to_shared_appeal_tribunal_when_shared",
        "canon1416_conflict_goes_to_signatura_without_shared_appeal_tribunal",
    ],
    (1417, "p1"): [
        "canon1417p1_faithful_party_may_refer_contentious_or_penal_cause",
        "canon1417p1_other_matter_is_not_in_the_enumerated_referral_right",
    ],
    (1418, "main"): ["canon1418_assistance_scope_is_instruction_or_notification"],
    (1419, "p2"): ["canon1419p2_represented_juridic_person_temporal_cause_begins_on_appeal_forum"],
    (1420, "p1"): [
        "canon1420p1_bishop_appoints_ordinary_judicial_vicar",
        "canon1420p1_distinct_office_is_required_unless_diocese_is_small_or_has_few_cases",
    ],
    (1420, "p2"): ["canon1420p2_unified_tribunal_does_not_include_bishop_reserved_cause"],
    (1420, "p3"): ["canon1420p3_adjutant_vicar_requires_an_appointed_judicial_vicar"],
    (1420, "p4"): [
        "canon1420p4_vicar_qualification_requires_priest_good_reputation_degree_and_age",
        "canon1420p4_age_29_is_insufficient_for_judicial_vicar",
    ],
    (1420, "p5"): [
        "canon1420p5_vacancy_protects_vicar_from_administrator_removal",
        "canon1420p5_new_bishop_requires_confirmation",
    ],
    (1421, "p1"): ["canon1421p1_diocesan_judge_must_be_cleric"],
    (1421, "p3"): ["canon1421p3_judge_requires_reputation_and_canonical_degree"],
    (1423, "p1"): ["canon1423p1_single_interdiocesan_first_instance_requires_joint_approved_agreement"],
    (1423, "p2"): ["canon1423p2_interdiocesan_competence_is_all_causes_or_defined_types"],
    (1424, "main"): ["canon1424_assessor_advice_is_optional_to_single_judge_and_exactly_two"],


    (1425, "p1i1"): [
        "canon1425p1i1_sacred_order_or_marriage_bond_is_reserved_collegial",
    ],
    (1425, "p1i2"): [
        "canon1425p1i2_dismissal_or_excommunication_case_is_reserved_collegial",
    ],
    (1425, "p2"): [
        "canon1425p2_difficult_or_major_case_may_be_delegated_to_three_or_five",
        "canon1425p2_four_judges_not_an_enumerated_collegial_size",
    ],
    (1425, "p3"): ["canon1425p3_turn_order_or_bishop_specific_direction_required"],
    (1425, "p4"): [
        "canon1425p4_single_clerical_judge_exception_requires_impossibility_permission_and_assistance",
        "canon1425p4_no_single_judge_exception_without_panel_impossibility",
    ],
    (1425, "p5"): ["canon1425p5_replacement_requires_expressed_grave_cause"],


    (1426, "p2"): [
        "canon1426p2_available_judicial_vicar_or_adjutant_has_presiding_preference",
        "canon1426p2_impossibility_of_preferred_presider_does_not_block_chair",
    ],
    (1427, "p1"): ["canon1427p1_same_institute_routes_by_monastery_autonomy_unless_constitutions_provide"],
    (1427, "p2"): ["canon1427p2_interprovince_and_intermonastery_routes"],
    (1427, "p3"): ["canon1427p3_cross_institute_or_nonreligious_party_uses_diocesan_tribunal"],


    (1428, "p1"): ["canon1428p1_auditor_must_be_appointed_by_judge_or_collegial_president_from_permitted_source"],
    (1428, "p2"): ["canon1428p2_auditor_candidate_requires_approval_and_virtues"],
    (1428, "p3"): [
        "canon1428p3_auditor_cannot_decide_merits",
        "canon1428p3_interim_evidence_decision_requires_question_and_no_prohibition",
        "canon1428p3_mandate_prohibition_blocks_interim_evidence_decisions",
    ],


    (1429, "main"): ["canon1429_president_designates_judge_and_may_substitute_only_for_just_cause"],
    (1431, "p1"): [
        "canon1431p1_bishop_assesses_public_good_only_when_promoter_intervention_not_required",
        "canon1431p1_law_required_promoter_displaces_residual_bishop_assessment",
        "canon1431p1_nature_required_promoter_displaces_residual_bishop_assessment",
    ],
    (1432, "main"): [
        "canon1432_defender_is_constituted_for_enumerated_nullity_or_dissolution_cases",
        "canon1432_reasonable_contrary_arguments_are_duty_of_constituted_defender",
        "canon1432_no_bond_defender_requirement_for_unrelated_case",
    ],


    (1434, "main"): ["canon1434main_express_exception_blocks_default_official_obligations"],
    (1434, "maini1"): [
        "canon1434i1_participating_official_is_heard_when_law_requires_hearing",
        "canon1434i1_express_exception_blocks_default_hearing_rule",
    ],
    (1434, "maini2"): ["canon1434i2_participating_promoter_or_defender_request_has_force_under_party_request_rule"],
    (1435, "main"): ["canon1435_promoter_or_defender_requires_bishop_appointment_and_qualifications"],
    (1436, "p1"): ["canon1436p1_one_person_may_hold_both_offices_only_across_different_causes"],
    (1436, "p2"): [
        "canon1436p2_official_scope_is_all_causes_or_individual_causes",
        "canon1436p2_official_removal_requires_bishop_and_just_cause",
    ],
    (1437, "p2"): [
        "canon1437p2_notarial_act_has_public_faith_when_made_by_notary",
        "canon1437p2_public_authenticity_does_not_imply_substantive_truth",
    ],


    (1438, "main"): ["canon1438main_canon1444_rota_reservation_is_preserved"],
    (1438, "maini2"): ["canon1438i2_metropolitan_appeal_requires_stable_designation_and_apostolic_approval"],
    (1438, "maini3"): ["canon1438i3_provincial_superior_and_local_abbot_appeals"],
    (1439, "p1"): [
        "canon1439p1_appeal_tribunal_obligation_except_common_metropolitan_province",
        "canon1439p1_compliance_with_obligation_requires_conference_and_approval",
        "canon1439p1_common_metropolitan_province_exception_removes_duty_under_p1",
    ],
    (1439, "p2"): ["canon1439p2_optional_tribunal_requires_conference_and_approval"],
    (1439, "p3"): ["canon1439p3_conference_or_designated_bishop_governs_second_instance_tribunal"],


    (1441, "main"): [
        "canon1441_second_instance_matches_first_composition_except_single_judge_exception",
        "canon1441_exceptional_first_single_judge_requires_collegial_appeal",
    ],
    (1442, "main"): ["canon1442_supreme_papal_judgment_uses_enumerated_channel"],
    (1443, "main"): ["canon1443_roman_rota_is_the_ordinary_papal_appeal_tribunal"],
    (1444, "p2"): [
        "canon1444p2_rota_first_instance_requires_reserved_or_papally_commissioned_cause",
        "canon1444p2_rota_retains_later_instances_unless_rescript_provides_otherwise",
    ],
    (1445, "p1"): ["canon1445p1_signatura_competence_is_source_enumerated"],
    (1445, "p1i1"): ["canon1445p1_signatura_competence_is_source_enumerated"],
    (1445, "p1i2"): ["canon1445p1_signatura_competence_is_source_enumerated"],
    (1445, "p1i3"): ["canon1445p1_signatura_competence_is_source_enumerated"],
    (1445, "p1i4"): ["canon1445p1_signatura_competence_is_source_enumerated"],
    (1445, "p2"): ["canon1445p2_administrative_competence_requires_named_submission_or_dicastery_conflict"],
    (1445, "p3"): ["canon1445p3_signatura_additional_competence_is_enumerated"],
    (1445, "p3i1"): ["canon1445p3_signatura_additional_competence_is_enumerated"],
    (1445, "p3i2"): ["canon1445p3_signatura_additional_competence_is_enumerated"],
    (1445, "p3i3"): ["canon1445p3_signatura_additional_competence_is_enumerated"],


    (1446, "p1"): ["canon1446p1_settlement_effort_is_bounded_by_justice_and_feasibility"],
    (1446, "p2"): ["canon1446p2_judge_must_aid_equitable_common_settlement_when_hope_exists"],
    (1448, "p2"): ["canon1448p2_officials_in_conflict_must_abstain"],
    (1449, "p1"): ["canon1449p1_party_may_recuse_judge_when_canon1448_ground_and_no_abstention"],
    (1449, "p2"): [
        "canon1449p2_judicial_vicar_recusal_goes_to_presiding_bishop",
        "canon1449p2_recusal_of_judicial_vicar_is_decided_by_bishop",
    ],
    (1449, "p3"): ["canon1449p3_bishop_judge_recusal_requires_abstention"],
    (1449, "p4"): ["canon1449p4_official_recusal_decider_tracks_collegial_or_single_judge"],


    (1451, "p1"): ["canon1451_recusal_question_requires_prompt_hearing_and_disposition"],
    (1452, "p2"): ["canon1452_supplementing_party_omission_is_limited_by_necessity_and_serious_injustice"],
    (1454, "main"): ["canon1454_all_tribunal_members_and_assistants_owe_faithful_office_oath"],
    (1455, "p2"): ["canon1455p2_collegial_deliberation_and_votes_are_secret"],
    (1455, "p3"): ["canon1455p3_protective_secrecy_requires_risk_subject_and_judicial_order"],
    (1457, "p1"): [
        "canon1457p1_enumerated_judicial_misconduct_is_punishable_by_competent_authority",
        "canon1457p1_office_deprivation_is_not_excluded_for_enumerated_misconduct",
    ],
    (1457, "p2"): ["canon1457p2_judge_may_sanction_defaulting_ministers_and_helpers"],
    (1459, "p1"): ["canon1459p1_sentence_nullity_can_be_raised_at_any_stage_or_ex_officio"],
    (1459, "p2"): [
        "canon1459p2_dilatory_exception_precedes_joinder_unless_emerges_later",
        "canon1459p2_dilatory_exception_requires_prompt_resolution",
    ],
    (1460, "p1"): ["canon1460p1_challenged_judge_decides_competence_exception"],
    (1460, "p2"): [
        "canon1460p2_relative_incompetence_decision_is_not_appealable",
        "canon1460p2_nullity_and_restitution_remain_permitted",
    ],
    (1462, "p2"): ["canon1462p2_peremptory_exceptions_are_raised_at_joined_issue_and_handled_as_incidents"],
    (1463, "p2"): ["canon1463p2_counterclaim_heard_with_main_action_unless_separation_is_warranted"],
    (1465, "p2"): [
        "canon1465p2_extension_requires_just_cause_and_party_participation",
        "canon1465p2_shortening_requires_party_consent",
    ],
    (1465, "p3"): ["canon1465p3_judge_must_guard_against_excessive_extension"],


    (1468, "main"): ["canon1468_tribunal_has_stable_seat_and_set_hours"],
    (1469, "p1"): ["canon1469p1_expelled_or_impeded_judge_may_act_extraterritorially_with_notice"],
    (1469, "p2"): ["canon1469p2_evidence_acquisition_outside_territory_requires_cause_hearing_permission_and_place"],
    (1470, "p2"): ["canon1470p2_serious_disobedience_may_be_punished_and_advocates_suspended"],
    (1472, "p1"): ["canon1472p1_all_merits_and_procedural_acts_are_written"],
    (1474, "p2"): ["canon1474p2_unknown_language_requires_translation_and_fidelity_safeguards"],
    (1475, "p1"): ["canon1475p1_after_trial_private_documents_return_with_copy_retained"],
    (1478, "p2"): ["canon1478p2_conflicted_or_ineffectively_represented_minor_gets_judge_guardian"],
    (1478, "p3"): [
        "canon1478p3_minor_aged_fourteen_with_reason_may_appear_in_spiritual_case",
        "canon1478p3_minor_under_fourteen_requires_curator_in_spiritual_case",
    ],
    (1478, "p4"): [
        "canon1478p4_impaired_person_personal_appearance_is_limited",
        "canon1478p4_other_impaired_matters_require_curator",
    ],
    (1479, "main"): [
        "canon1479_civil_guardian_admitted_after_possible_bishop_hearing",
        "canon1479_judge_designates_if_no_civil_guardian",
    ],
    (1480, "p2"): ["canon1480p2_ordinary_may_appear_for_juridic_person_when_representative_fails"],
    (1481, "p1"): ["canon1481p1_party_may_act_personally_unless_exception_or_judge_requires_counsel"],
    (1481, "p3"): ["canon1481p3_missing_defender_in_nonmarital_minor_or_public_good_case_gets_ex_officio_defender"],


    (1482, "p2"): ["canon1482p2_multiple_procurators_require_cause_and_priority"],
    (1482, "p3"): ["canon1482p3_multiple_advocates_may_be_appointed_simultaneously"],
    (1484, "p2"): [
        "canon1484p2_provisional_admission_requires_rights_at_risk_and_applicable_caution",
        "canon1484p2_late_or_missing_mandate_leaves_procuratorial_act_without_force",
    ],
    (1486, "p2"): ["canon1486p2_procurator_retains_appeal_unless_mandant_renounces"],
    (1488, "p2"): ["canon1488p2_fraudulent_forum_shopping_by_counsel_is_sanctionable"],
    (1490, "main"): ["canon1490_stable_patron_paid_by_tribunal_serves_parties_who_choose"],
    (1492, "p2"): ["canon1492p2_exception_is_perpetual_and_always_available_outside_1462"],
    (1494, "p1"): ["canon1494p1_counterclaim_requires_respondent_same_judge_same_trial_and_qualifying_purpose"],
    (1496, "p2"): ["canon1496p2_restraint_remedy_reuses_analogous_probable_right_and_harm_threshold"],
    (1497, "p2"): ["canon1497p2_sequestration_may_reach_debtor_property_held_elsewhere_or_debtor_credits"],


    (1505, "p3"): ["canon1505p3_curable_libellus_may_be_resubmitted_to_same_judge"],
    (1508, "p3"): ["canon1508p3_restricted_respondent_citation_goes_to_representative"],
    (1512, "main"): ["canon1512_trigger_is_legitimate_citation_or_appearance"],
    (1512, "maini1"): ["canon1512p1_trigger_ends_res_integra"],
    (1512, "maini2"): ["canon1512p2_trigger_fixes_otherwise_competent_forum"],
    (1512, "maini3"): ["canon1512p3_delegated_jurisdiction_survives_delegator_expiry"],
    (1512, "maini4"): ["canon1512p4_citation_interrupts_prescription_unless_exception"],
    (1513, "p2"): [
        "canon1513p2_difficult_case_agreed_doubt_is_set_and_answered_in_sentence",
        "canon1513p2_petitions_and_answers_can_be_response_or_oral",
    ],
    (1513, "p3"): [
        "canon1513p3_party_may_seek_change_within_ten_days_if_not_consented",
        "canon1513p3_judge_resolves_timely_requested_doubt_change_promptly",
        "canon1513p3_day_ten_is_inside_change_window",
        "canon1513p3_day_eleven_is_outside_change_window",
    ],
    (1515, "main"): ["canon1515_after_joinder_sentence_for_restoration_includes_fruits_and_damages"],


    (1444, "p1"): [
        "canon1444p1_aggregate_is_exactly_its_two_listed_appeal_routes",
        "canon1444p1_no_appeal_blocks_first_listed_route",
        "canon1444p1_res_judicata_blocks_further_listed_route",
    ],
    (1504, "main"): [
        "canon1504main_aggregate_requires_all_four_exact_listed_requirements",
        "canon1504main_missing_any_listed_requirement_blocks_complete_libellus",
    ],
    (1505, "p2"): [
        "canon1505p2_aggregate_rejection_is_limited_to_four_exact_listed_grounds",
        "canon1505p2_no_listed_ground_prevents_rejection_under_exclusive_list",
    ],

}


def test_owned_clause_theorems_are_present_and_source_rows_are_exact():
    assignment = json.loads(ASSIGNMENT.read_text(encoding="utf-8"))
    source = MODULE.read_text(encoding="utf-8")
    declarations = set(re.findall(r"^theorem\s+(\w+)", source, re.M))
    assigned_ids = {(r["canon"], r["clause"]) for r in assignment["clauses"]}
    assert set(CLAUSE_DECLARATIONS) <= assigned_ids
    assert all(name in declarations for names in CLAUSE_DECLARATIONS.values() for name in names)
    for row in assignment["clauses"]:
        if (row["canon"], row["clause"]) in CLAUSE_DECLARATIONS:
            ref = row["source_reference"]
            if row["status"] == "unstarted" and row["source_or_mapping_blocker"] is None:
                assert ref["url"] and ref["sha256"] and ref["start"] < ref["end"]
                assert ref["clause_text_sha256"]


def test_owned_module_has_no_admitted_proofs_or_local_axioms():
    source = MODULE.read_text(encoding="utf-8")
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", source)


def test_recovered_parent_lists_match_unique_hash_checked_child_spans():
    from tools.stage4_book4_coverage import exact_span, pinned_page

    master = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in master["clauses"]}
    sources = {row["url"]: row for row in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))}
    child_ids = [
        "CIC:1444:p1i1@archive-7eb4bdf06c28", "CIC:1444:p1i2@archive-7eb4bdf06c28",
        "CIC:1504:maini1@archive-7eb4bdf06c28", "CIC:1504:maini2@archive-7eb4bdf06c28",
        "CIC:1504:maini3@archive-7eb4bdf06c28", "CIC:1504:maini4@archive-7eb4bdf06c28",
        "CIC:1505:p2i1@archive-7eb4bdf06c28", "CIC:1505:p2i2@archive-7eb4bdf06c28",
        "CIC:1505:p2i3@archive-7eb4bdf06c28", "CIC:1505:p2i4@archive-7eb4bdf06c28",
    ]
    pages = {}
    for stable_id in child_ids:
        row = rows[stable_id]
        ref = row["source_reference"]
        source = sources[ref["url"]]
        page = pages.setdefault(ref["url"], pinned_page(source))
        recovered = exact_span(row["latin_text"], {"start": 0, "end": len(page)}, page, source)
        assert recovered is not None
        assert recovered["start"] == ref["start"]
        assert recovered["end"] == ref["end"]
        assert recovered["clause_text_sha256"] == ref["clause_text_sha256"]
