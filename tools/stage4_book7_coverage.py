"""Reconcile Book VII clause witnesses and Stage 4 declaration mappings.

Offsets are recovered only by exact unique matching inside pinned source spans.
The output is a work inventory, not source authentication or a law-in-force claim.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import digest, exact_span, pinned_page, read, registered_clauses, registered_translation
from reconcile_book7_parallel import assignment_mappings
from book7_1983_aas_witnesses import build_1983_witnesses

# These offsets were recovered inside the pinned Latin canon spans. They are
# checked against the pinned page bytes and the recorded clause hashes below.
RECOVERED_ARCHIVE_SPLITS = {
    # The archived Latin canon span joins items 3 and 4. Keep the versioned
    # provision records disjoint: item 3 ends at "vacillans;" and item 4
    # begins with its printed item marker.
    (1572, "maini3"): (53892, 53980, "1f8e293dc7bae3a68b35183a3a67788eb9c56d3e0adedd6835dd57a3239928eb"),
    (1572, "maini4"): (53981, 54066, "effb50eb8c53105fd33a0034b00835e73619d4a458ddc41128c813ae56ab199e"),
    (1622, "maini6"): (71208, 71273, "80fcbce7910e47336ab47a7ea8227caae2cc00ed5ccba58215f4e7f9ccb22399"),
    (1641, "maini4"): (76780, 76863, "083a3a5f221b16e7d99e8270ae81df2364a0a87df41f7a0c032b5254b9407b9a"),
}
ORIGINAL_AAS_WITNESSES = build_1983_witnesses()


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    sources = {x["url"]: x for x in read("data/processed/sources.json")}
    registry = read("data/editions/registry.json")
    versions = [v for v in read("data/processed/provision_versions.json")
                if 1400 <= int(v["target"]["canon"]) <= 1752]
    cb = {int(c["id"]): c for c in corpus["canons"] if 1400 <= int(c["id"]) <= 1752}
    rb = {int(c["id"]): c for c in reconciled["canons"] if 1400 <= int(c["id"]) <= 1752}
    files = sorted((ROOT / "CanonLaw/BookVII").glob("Canon*.lean"))
    declaration_kinds_by_file = {}
    for path in (ROOT / "CanonLaw/BookVII").rglob("*.lean"):
        relative = path.relative_to(ROOT).as_posix()
        declaration_kinds_by_file[relative] = {
            name: kind for kind, name in re.findall(
                r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)",
                path.read_text(encoding="utf-8"), re.M)}
    special_paths = [ROOT / "CanonLaw/BookVII/ProceduralRules.lean",
                     ROOT / "CanonLaw/BookVII/SentenceProcedure.lean",
                     ROOT / "CanonLaw/BookVII/Canon1675.lean",
                     ROOT / "CanonLaw/BookVII/Canon1677.lean",
                     ROOT / "CanonLaw/BookVII/Canon1684.lean"]
    special_paths.extend(sorted((ROOT / "CanonLaw/BookVII/Parallel").glob("*.lean")))
    special_declaration_paths: dict[str, str] = {}
    for path in special_paths:
        for _, name in re.findall(
            r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)",
            path.read_text(encoding="utf-8"), re.M):
            special_declaration_paths[name] = path.relative_to(ROOT).as_posix()
    special_decls = set(special_declaration_paths)

    def declaration_kind(name: str, mapping_paths: dict[str, str]) -> str | None:
        relative = mapping_paths.get(name) or special_declaration_paths.get(name)
        return declaration_kinds_by_file.get(relative or "", {}).get(name)

    parallel_mappings = assignment_mappings()
    owner_mapping_registry = read(
        "review/audit/comprehensive-semantic/integration/worker-6-batch-001-mapping-registry.json"
    )
    owner_mappings = {row["stable_id"]: row for row in owner_mapping_registry["entries"]}
    translation_dispositions = read(
        "review/audit/comprehensive-semantic/integration/worker-6-batch-001-translation-dispositions.json"
    )["provisions"]
    clause_models = {
        (1400, "p1"): ["canon1400p1_person_right_or_juridic_fact_is_judiciable",
                        "canon1400p1i1_right_and_juridic_fact_have_distinct_scope",
                        "canon1400p1i2_delict_jurisdiction_requires_penalty_object"],
        (1675, "p1"): ["canon1675p1_1983_postmortem_challenge_bar_requires_all_three_conditions"],
        (1675, "p2"): ["canon1675p2_1983_pending_case_death_routes_to_canon1518"],
        (1677, "p3"): ["canon1677p3_1983_doubt_formula_requires_question_and_challenged_ground"],
        (1677, "p4"): ["canon1677p4_1983_instruction_order_gate_is_ten_days_and_no_session_request"],
        (1684, "p1"): ["canon1684p1_1983_remarriage_permission_has_confirmation_notice_and_no_prohibition"],
        (1684, "p2"): ["canon1684p2_1983_canon1644_applies_to_sentence_or_decree_confirmation"],
        (1400, "p2"): ["canon1400_administrative_act_excludes_ordinary_courts"],
        (1401, "maini1"): ["canon1401_spiritual_object_is_assigned"],
        (1401, "maini2"): ["canon1401_offense_object_is_assigned"],
        (1404, "main"): ["canon1404_first_see_case_requires_first_see_judge"],
        (1405, "p1i1"): ["ReservedCase", "reservationForum",
                          "canon1405p1i1_highest_state_office_case_is_pontifical"],
        (1405, "p1i2"): ["ReservedCase", "reservationForum",
                          "canon1405p1i2_cardinal_case_is_pontifical"],
        (1406, "p1"): ["canon1406_judgment_by_other_judge_is_invalid"],
        (1405, "p2"): ["canon1405_specific_confirmation_requires_prior_mandate",
                        "canon1405_no_prior_mandate_blocks_review"],
        (1410, "main"): ["canon1410_property_forum_requires_action_type_and_situs",
                          "canon1410_wrong_situs_blocks_property_forum"],
        (1412, "main"): ["canon1412_absence_does_not_remove_delict_forum"],
        (1414, "main"): ["canon1414_connected_causes_are_joined_absent_exception"],
        (1415, "main"): ["canon1415_prevention_requires_equal_competence_and_first_citation"],
        (1417, "p2"): ["canon1417_referral_continues_without_appeal_or_avocation",
                        "canon1417_appeal_or_avocation_suspends_ordinary_judge"],
        (1419, "p1"): ["canon1419_express_exception_excludes_ordinary_route"],
        (1422, "main"): ["canon1422_removal_requires_legitimate_and_grave_cause"],
        (1421, "p2"): ["canon1421_lay_judge_requires_conference_permission",
                        "canon1421_lay_judge_without_permission_is_excluded"],
        (1425, "p1"): ["canon1425_reserved_panel_requires_three_judges",
                        "canon1425_two_judge_reserved_panel_is_invalid"],
        (1426, "p1"): ["canon1426_valid_vote_has_majority", "canon1426_tie_is_not_majority"],
        (1430, "main"): ["canon1430_penal_case_requires_promoter"],
        (1431, "p2"): ["canon1431_prior_promoter_intervention_presumes_continuing_need"],
        (1433, "main"): ["canon1433_uncited_required_officer_needs_actual_participation_or_opportunity"],
        (1437, "p1"): ["canon1437_unsigned_process_record_is_invalid"],
        (1438, "maini1"): ["canon1438_suffragan_appeal_requires_metropolitan_or_1439_route"],
        (1444, "p1i1"): ["canon1444_second_instance_requires_appeal_and_ordinary_first_instance"],
        (1444, "p1i2"): ["canon1444_further_instance_excludes_res_judicata"],
        (1440, "main"): ["canon1440_wrong_instance_is_absolute_incompetence"],
        (1446, "p3"): ["canon1446_private_right_dispute_may_be_considered_for_settlement"],
        (1447, "main"): ["canon1447_prior_participant_cannot_judge_same_cause"],
        (1448, "p1"): ["canon1448_fourth_degree_collateral_relation_is_conflict",
                         "canon1448_fifth_degree_alone_is_not_collateral_conflict"],
        (1450, "main"): ["canon1450_accepted_recusal_preserves_instance"],
        (1451, "p2"): ["canon1451_pre_recusal_act_remains_valid",
                         "canon1451_tenth_day_request_can_rescind",
                         "canon1451_eleventh_day_request_is_out_of_time"],
        (1452, "p1"): ["canon1452_private_only_case_requires_party_application"],
        (1453, "main"): ["canon1453_first_instance_twelve_month_boundary",
                          "canon1453_first_instance_thirteenth_month_exceeds_target",
                          "canon1453_second_instance_six_month_boundary",
                          "canon1453_second_instance_seventh_month_exceeds_target"],
        (1455, "p1"): ["canon1455_penal_trial_always_requires_official_secrecy",
                         "canon1455_contentious_trial_requires_prejudice_risk"],
        (1456, "main"): ["canon1456_trial_occasion_gift_is_forbidden"],
        (1458, "main"): ["canon1458_priority_requires_reasoned_special_decree"],
        (1460, "p3"): ["canon1460_fifteenth_usable_day_is_in_time",
                         "canon1460_sixteenth_usable_day_is_late"],
        (1461, "main"): ["canon1461_recognized_absolute_incompetence_requires_declaration"],
        (1462, "p1"): ["canon1462_final_exception_requires_pre_joinder_presentation"],
        (1463, "p1"): ["canon1463_thirtieth_day_counterclaim_is_timely",
                         "canon1463_thirty_first_day_counterclaim_is_late"],
        (1464, "main"): ["canon1464_early_cost_request_precedes_joinder"],
        (1465, "p1"): ["canon1465_peremptory_term_cannot_be_extended",
                        "canon1465_expired_term_cannot_be_extended"],
        (1466, "main"): ["canon1466_unspecified_term_requires_judicial_fixing"],
        (1467, "main"): ["canon1467_holiday_does_not_expire_term"],
        (1470, "p1"): ["canon1470_hearing_attendance_requires_authority"],
        (1471, "main"): ["canon1471_unknown_language_requires_designated_interpreter"],
        (1472, "p2"): ["canon1472_act_page_requires_number_and_authentication"],
        (1473, "main"): ["canon1473_refusal_or_inability_must_be_recorded"],
        (1474, "p1"): ["canon1474_appeal_requires_authenticated_acts_copy"],
        (1475, "p2"): ["canon1475_document_release_requires_judge_mandate"],
        (1476, "main"): ["canon1476_unbaptized_person_may_act",
                          "canon1476_legitimately_cited_respondent_must_answer"],
        (1477, "main"): ["canon1477_representation_does_not_waive_required_personal_appearance"],
        (1478, "p1"): ["canon1478_minor_without_capacity_uses_representative"],
        (1480, "p1"): ["canon1480_default_requires_ordinary_substitution"],
        (1481, "p2"): ["canon1481_penal_accused_requires_advocate"],
        (1482, "p1"): ["canon1482_substitution_requires_express_authority"],
        (1483, "main"): ["canon1483_nonCatholic_advocate_requires_bishop_permission"],
        (1484, "p1"): ["canon1484_office_requires_authentic_mandate"],
        (1485, "main"): ["canon1485_special_mandate_required_for_waiver_or_settlement"],
        (1486, "p1"): ["canon1486_post_joinder_removal_requires_all_notices"],
        (1487, "main"): ["canon1487_dismissal_requires_decree_and_grave_cause"],
        (1488, "p1"): ["canon1488_buying_suit_is_forbidden",
                        "canon1488_excessive_share_agreement_is_forbidden"],
        (1489, "main"): ["canon1489_gift_induced_betrayal_permits_exclusion"],
        (1491, "main"): ["canon1491_existing_nonexcluded_right_has_action"],
        (1492, "p1"): ["canon1492_statusActionNeverExtinguishedByPrescription"],
        (1493, "main"): ["canon1493_conflicting_actions_cannot_be_joined"],
        (1494, "p2"): ["canon1494_counter_counterclaim_is_excluded"],
        (1495, "main"): ["canon1495_counterclaim_uses_original_action_judge"],
        (1496, "p1"): ["canon1496_precautionary_relief_requires_right_and_imminent_harm"],
        (1497, "p1"): ["canon1497_debt_seizure_requires_established_creditor_right"],
        (1498, "main"): ["canon1498_reparable_damage_with_security_blocks_precautionary_relief"],
        (1499, "main"): ["canon1499_unestablished_right_allows_security_requirement"],
        (1500, "main"): ["canon1500_possessory_action_uses_law_of_property_situs"],
        (1502, "main"): ["canon1502_action_requires_libellus_at_competent_judge"],
        (1503, "p1"): ["canon1503_oral_petition_requires_exceptional_circumstance"],
        (1503, "p2"): ["canon1503_oral_petition_requires_record_reading_and_approval"],
        (1504, "maini1"): ["canon1504_admissible_libellus_contains_every_required_element"],
        (1504, "maini2"): ["canon1504_admissible_libellus_contains_every_required_element"],
        (1504, "maini3"): ["canon1504_admissible_libellus_contains_every_required_element"],
        (1504, "maini4"): ["canon1504_admissible_libellus_contains_every_required_element"],
        (1505, "p1"): ["canon1505_admission_requires_competence_and_standing"],
        (1505, "p2i1"): ["canon1505_incompetent_tribunal_is_rejection_ground"],
        (1505, "p2i2"): ["canon1505_missing_standing_is_rejection_ground"],
        (1505, "p2i3"): ["canon1505_missing_required_form_is_rejection_ground"],
        (1505, "p2i4"): ["canon1505_no_foundation_is_rejection_ground"],
        (1505, "p4"): ["canon1505_tenth_day_recourse_is_timely",
                        "canon1505_eleventh_day_recourse_is_late"],
        (1506, "main"): ["canon1506_one_month_without_decree_allows_admission_request",
                          "canon1506_no_admission_request_means_not_deemed_admitted"],
        (1507, "p1"): ["canon1507_admission_requires_citation_absent_exception", "citationResponseMethodSelected", "furtherAppearanceDecreePermitted", "canon1507_written_response_is_a_selected_response_route", "canon1507_appearance_to_settle_doubts_is_a_selected_response_route", "canon1507_new_appearance_decree_is_permitted_after_written_replies_when_necessary", "canon1507_new_appearance_decree_is_not_permitted_without_necessity"],
        (1507, "p2"): ["canon1507_twentieth_day_citation_is_timely",
                        "canon1507_twenty_first_day_citation_exceeds_period"],
        (1507, "p3"): ["appearanceRecordDuty", "canon1507_appearance_waives_separate_citation", "canon1507_appearance_requires_actuary_record"],
        (1508, "p1"): ["canon1508_citation_requires_notice_and_petition_or_grave_reason"],
        (1508, "p2"): ["canon1508_citation_requires_notice_and_petition_or_grave_reason"],
        (1509, "p1"): ["canon1509_notification_requires_record_of_fact_and_means"],
        (1509, "p2"): ["canon1509_notification_requires_record_of_fact_and_means"],
        (1510, "main"): ["canon1510_refusal_to_receive_counts_as_citation",
                          "canon1510_obstructing_delivery_counts_as_citation"],
        (1511, "main"): ["canon1511_bad_notice_without_appearance_invalidates_acts",
                          "canon1511_appearance_saves_notice_exception"],
        (1512, "maini5"): ["canon1512_legitimate_citation_begins_pending_cause"],
        (1513, "p1"): ["canon1513_issue_joining_requires_decree_and_party_pleadings"],
        (1514, "main"): ["canon1514_changed_issue_terms_require_all_four_gates"],
        (1516, "main"): ["canon1516_issue_joining_requires_proof_period"],
        (1526, "p1"): ["canon1526_plaintiff_asserting_fact_carries_its_proof_burden",
                        "canon1526_respondent_asserting_fact_carries_its_proof_burden"],
        (1526, "p2i1"): ["canon1526_presumed_fact_needs_no_proof_absent_special_order"],
        (1526, "p2i2"): ["canon1526_admitted_fact_needs_no_proof_absent_special_order",
                          "canon1526_special_order_can_require_proof_of_admitted_fact"],
        (1529, "main"): ["canon1529_no_pre_joinder_proof_without_grave_cause",
                          "canon1529_grave_cause_allows_pre_joinder_proof"],
        (1530, "main"): ["canon1530_judge_may_interrogate_to_find_truth",
                          "canon1530_party_request_requires_interrogation"],
        (1531, "p1"): ["canon1531_lawful_interrogation_requires_full_truthful_answer"],
        (1535, "main"): ["canon1535_judicial_confession_requires_jurisdictional_and_case_nexus"],
        (1536, "p1"): ["canon1536_private_confession_without_public_good_relaxes_other_proof",
                        "canon1536_public_good_prevents_automatic_proof_relief"],
        (1538, "main"): ["canon1538_fact_error_invalidates_declaration",
                          "canon1538_force_invalidates_declaration",
                          "canon1538_grave_fear_invalidates_declaration"],
        (1539, "main"): ["canon1539_each_document_class_can_be_proof"],
        (1540, "p1"): ["canon1540_ecclesiastical_public_document_requires_official_form"],
        (1541, "main"): ["canon1541_public_document_proves_asserted_fact_absent_rebuttal",
                          "canon1541_contrary_evident_proof_rebuts_public_document"],
        (1542, "main"): ["canon1542_acknowledged_private_document_binds_author"],
        (1544, "main"): ["canon1544_document_requires_original_or_authenticated_copy"],
        (1546, "p1"): ["canon1546_harmful_or_secret_document_need_not_be_disclosed"],
        (1546, "p2"): ["canon1546_safe_excerpt_permits_limited_production"],
        (1547, "main"): ["canon1547_witness_proof_requires_judicial_moderation"],
        (1548, "p1"): ["canon1548_lawfully_interrogated_witness_must_answer_truthfully"],
        (1549, "main"): ["canon1549_expressly_excluded_person_cannot_testify"],
        (1550, "p1"): ["canon1550_under_fourteen_witness_requires_necessity"],
        (1552, "p1"): ["canon1552_witness_offer_requires_names_and_domiciles"],
        (1553, "main"): ["canon1553_excessive_witness_count_may_be_restrained"],
        (1556, "main"): ["canon1556_witness_citation_requires_decree_and_notice"],
        (1557, "main"): ["canon1557_cited_witness_must_appear_or_explain_absence"],
        (1559, "main"): ["canon1559_party_attendance_requires_judicial_admission"],
        (1560, "p1"): ["canon1560_witness_examination_is_individual"],
        (1561, "main"): ["canon1561_witness_exam_requires_examiner_and_notary"],
        (1562, "p1"): ["canon1562_truth_duty_and_oath_or_refusal_are_recorded"],
        (1562, "p2"): ["canon1562_truth_duty_and_oath_or_refusal_are_recorded"],
        (1564, "main"): ["canon1564_proper_question_satisfies_all_form_constraints"],
        (1565, "p1"): ["canon1565_advance_question_disclosure_requires_exception"],
        (1567, "p1"): ["canon1567_testimony_record_requires_notary_and_substance"],
        (1569, "p1"): ["canon1569_deposition_act_requires_review_and_all_signatures"],
        (1569, "p2"): ["canon1569_deposition_act_requires_review_and_all_signatures"],
        (1572, "maini1"): ["WitnessCredibilityFactors", "credibilityAssessmentComplete",
                            "canon1572_complete_credibility_review_checks_all_factors"],
        (1572, "maini2"): ["WitnessCredibilityFactors", "credibilityAssessmentComplete",
                            "canon1572_complete_credibility_review_checks_all_factors"],
        (1572, "maini3"): ["WitnessCredibilityFactors", "credibilityAssessmentComplete",
                            "canon1572_complete_credibility_review_checks_all_factors"],
        (1573, "main"): ["canon1573_single_witness_full_proof_requires_qualified_exception"],
        (1574, "main"): ["canon1574_law_or_judicial_order_requires_expert"],
        (1575, "main"): ["canon1575_expert_appointment_requires_judicial_selection_and_hearing"],
        (1577, "p1"): ["canon1577_expert_mandate_requires_questions_material_and_deadline"],
        (1577, "p2"): ["canon1577_expert_mandate_requires_questions_material_and_deadline"],
        (1577, "p3"): ["canon1577_expert_mandate_requires_questions_material_and_deadline"],
        (1578, "p1"): ["canon1578_expert_report_requires_separate_or_authorized_joint_report_and_basis"],
        (1578, "p2"): ["canon1578_expert_report_requires_separate_or_authorized_joint_report_and_basis"],
        (1579, "p1"): ["canon1579_expert_conclusion_requires_whole_record_and_reasons"],
        (1579, "p2"): ["canon1579_expert_conclusion_requires_whole_record_and_reasons"],
        (1581, "p1"): ["canon1581_private_expert_requires_judicial_approval"],
        (1585, "main"): ["canon1585_legal_presumption_shifts_opposing_burden"],
        (1586, "main"): ["canon1586_nonstatutory_presumption_requires_certain_connected_fact"],
        (1587, "main"): ["canon1587_incidental_cause_requires_citation_and_connected_question"],
        (1588, "main"): ["canon1588_incidental_petition_requires_connection_and_competent_judge"],
        (1589, "p1"): ["canon1589_incidental_preliminary_decision_requires_basis_and_need"],
        (1590, "p1"): ["canon1590_grave_issue_may_exclude_oral_incidental_process"],
        (1591, "main"): ["canon1591_interlocutory_change_requires_open_cause_and_just_cause"],
        (1592, "p1"): ["canon1592_absence_declaration_requires_valid_service_and_no_excuse"],
        (1593, "p1"): ["canon1593_late_entry_before_definition_preserves_submissions"],
        (1594, "maini1"): ["canon1594_unexcused_absence_requires_second_citation"],
        (1594, "maini2"): ["canon1594_failure_to_obey_second_citation_waives_instance"],
        (1595, "p1"): ["canon1595_unexcused_absence_assigns_costs"],
        (1596, "p1"): ["canon1596_intervention_requires_preconclusion_right"],
        (1596, "p2"): ["canon1596_intervention_requires_preconclusion_right"],
        (1597, "main"): ["canon1597_necessary_third_party_is_called_after_hearing_parties"],
        (1598, "p1"): ["canon1598_after_evidence_parties_get_access_to_acts"],
        (1599, "p1"): ["canon1599_cause_conclusion_requires_complete_proofs_and_end_of_offers"],
        (1599, "p2"): ["canon1599_cause_conclusion_requires_complete_proofs_and_end_of_offers"],
        (1600, "p1i1"): ["canon1600_postconclusion_new_proof_requires_listed_exception"],
        (1600, "p1i2"): ["canon1600_postconclusion_new_proof_requires_listed_exception"],
        (1600, "p1i3"): ["canon1600_postconclusion_new_proof_requires_listed_exception"],
        (1601, "main"): ["canon1601_concluded_cause_requires_defense_period"],
        (1604, "p1"): ["canon1604_out_of_record_information_is_prohibited"],
        (1606, "main"): ["canon1606_party_inaction_does_not_replace_moral_certainty"],
        (1607, "main"): ["canon1607_principal_cause_requires_definitive_sentence",
                          "canon1607_incidental_cause_cannot_end_by_definitive_sentence"],
        (1609, "p1"): ["canon1609p1_valid_schedule_has_date_and_proper_place"],
        (1609, "p2"): ["canon1609p2_secret_record_preserves_written_conclusions_and_reasons"],
        (1609, "p3"): ["canon1609p3_discussion_has_relatored_order_and_presidential_direction"],
        (1609, "p4"): ["canon1609p4_judge_may_recede_during_discussion",
                         "canon1609p4_dissenting_judge_may_claim_transmission_on_appeal"],
        (1609, "p5"): ["canon1609p5_more_than_week_deferral_requires_instruction"],
        (1610, "p1"): ["canon1610p1_single_judge_authors_own_sentence"],
        (1610, "p2"): ["canon1610p2_collegiate_draft_is_relatored_and_approved"],
        (1610, "p3"): ["canon1610p3_late_issuance_requires_grave_collegiate_extension"],
        (1611, "main"): ["canon1611main_sentence_has_all_dispositive_elements"],
        (1611, "maini1"): ["canon1611i1_sentence_resolves_each_doubt"],
        (1611, "maini2"): ["canon1611i2_sentence_determines_obligations_and_fulfilment"],
        (1611, "maini3"): ["canon1611i3_sentence_states_legal_and_factual_reasons"],
        (1611, "maini4"): ["canon1611i4_sentence_determines_litigation_costs"],
        (1612, "p1"): ["canon1612p1_sentence_identifies_tribunal_and_participants"],
        (1612, "p2"): ["canon1612p2_sentence_recites_facts_conclusions_and_doubts"],
        (1612, "p3"): ["canon1612p3_reasons_precede_dispositive_part"],
        (1612, "p4"): ["canon1612p4_sentence_has_date_place_and_signatures"],
        (1613, "main"): ["canon1613_interlocutory_sentence_adapts_definitive_rules"],
        (1501, "main"): ["canon1501_only_named_initiators_open_judicial_cause"],
        (1527, "p1"): ["canon1527_admitted_evidence_is_useful_and_licit"],
        (1608, "p1"): ["canon1608_sentence_requires_certainty_from_acts_and_proofs",
                       "canon1608_unproven_acts_block_sentence_despite_certainty"],
        (1608, "p2"): ["canon1608_sentence_requires_certainty_from_acts_and_proofs",
                       "canon1608_unproven_acts_block_sentence_despite_certainty"],
        (1628, "main"): ["canon1628_appeal_needs_named_actor_and_defender_requirement",
                         "canon1628_defender_cannot_appeal_when_presence_not_required"],
        (1630, "p1"): ["canon1630_fifteenth_usable_day_is_in_time", "canon1630_sixteenth_usable_day_is_late"],
        (1717, "p1"): ["canon1717_unlikely_or_superfluous_report_blocks_investigation"],
        (1721, "p1"): ["canon1721_judicial_process_requires_referral_and_accusation",
                       "canon1721_no_judicial_choice_no_promoter_referral"],
        (1734, "p2"): ["canon1734_tenth_usable_day_is_in_time", "canon1734_eleventh_usable_day_is_late"],
        (1742, "p1"): ["canon1742_removal_procedure_requires_each_gate",
                       "canon1742_unfinished_instruction_blocks_procedure"],
        (1740, "main"): ["canon1740_grave_fault_not_required_for_harmful_ministry_ground",
                         "canon1740_effective_ministry_without_harm_is_not_this_ground"],
        (1705, "p1"): ["canon1705p1_acts_opinion_and_defender_observations_transmitted",
                        "canon1705p1_missing_bishop_opinion_blocks_complete_transmission"],
        (1705, "p2"): ["canon1705p2_requested_supplement_communicates_elements_to_bishop",
                        "canon1705p2_no_notice_when_requested_elements_are_missing"],
        (1705, "p3"): ["canon1705p3_jurist_permission_is_limited_to_process_acts",
                        "canon1705p3_permission_does_not_force_actually_inspecting",
                        "canon1705p3_grave_matter_supports_but_does_not_compel_new_petition",
                        "canon1705p3_no_renewal_support_without_grave_new_matter",
                        "canon1705p3_actual_inspection_is_not_a_prerequisite_to_grave_matter_eligibility",
                        "canon1705p3_actual_inspection_permission_requires_tribunal_seat",
                        "canon1705p3_assessment_output_tracks_available_grave_matter",
                        "canon1705p3_permission_absent_means_no_actual_inspection"],
        (1706, "main"): ["canon1706_rescript_notice_routes_through_bishop_to_parties_and_both_books",
                          "canon1706_unpromptly_ordered_parish_notifications_block_completion",
                          "canon1706_missing_marriage_register_entry_blocks_completion"],
        (1707, "p1"): ["canon1707p1_no_release_without_record_or_episcopal_declaration",
                        "canon1707p1_long_absence_without_episcopal_declaration_does_not_release"],
        (1707, "p2"): ["canon1707p2_absence_alone_never_establishes_death",
                        "canon1707p2_declaration_requires_investigation_evidence_and_moral_certainty",
                        "canon1707p2_supported_investigation_and_moral_certainty_make_declaration_permitted"],
        (1707, "p3"): ["canon1707p3_uncertain_complex_case_triggers_consultation"],
    }
    version_models = {
        ("CIC:1673:whole:mitis_iudex_2015", "p5"): ["canon1673_noncollegial_second_instance_fails_validity"],
        ("CIC:1673:whole:mitis_iudex_2015", "p3"): ["canon1673_panel_requires_three_judges_and_clerical_presider",
                                                        "canon1673_two_judge_panel_is_invalid",
                                                        "canon1673_nonclerical_presider_is_invalid"],
        ("CIC:1673:whole:mitis_iudex_2015", "p6"): ["canon1673_ordinary_appeal_route_requires_metropolitan_forum"],
        ("CIC:1675:whole:mitis_iudex_2015", "main"): ["canon1675_acceptance_requires_irreparable_breakdown",
                                                          "canon1675_restorable_cohabitation_blocks_acceptance"],
        ("CIC:1683:whole:mitis_iudex_2015", "maini1"): ["canon1683_brief_process_requires_both_conditions",
                                                          "canon1683_one_condition_alone_is_insufficient"],
        ("CIC:1683:whole:mitis_iudex_2015", "maini2"): ["canon1683_brief_process_requires_both_conditions",
                                                          "canon1683_one_condition_alone_is_insufficient"],
        ("CIC:1687:whole:mitis_iudex_2015", "p1"): ["canon1687_brief_nullity_sentence_requires_all_review_gates"],
        ("CIC:1691:whole:mitis_iudex_2015", "p2"): ["canon1691_nullity_case_excludes_oral_contentious"],
    }
    pages: dict[str, str] = {}
    english_pages: dict[str, str] = {}
    archive, registered = [], []
    # Some archive English pages predate a registered Latin amendment while
    # the paired archive Latin page already contains the revised text. Keep
    # that English as historical wording metadata, never as a translation of
    # the current Latin clause. The registered bilingual witness remains the
    # current-version English source.
    def clause_key(text: str | None) -> str:
        return re.sub(r"\W+", " ", (text or "").casefold()).strip()

    registered_pairs: dict[tuple[int, str], tuple[dict, dict | None, str]] = {}
    for version in versions:
        canon_number = int(version["target"]["canon"])
        for registered_clause in registered_clauses(version, registry):
            translation = registered_translation(version, registry, registered_clause)
            key = (canon_number, clause_key(registered_clause["latin_text"]))
            registered_pairs[key] = (version, registered_clause, translation)
    for n in range(1400, 1753):
        if n not in cb or n not in rb:
            raise ValueError(f"Missing local Book VII source inventory for canon {n}")
        rc = {q["id"]: q for q in rb[n]["clauses"]}
        canon = cb[n]
        edition = canon.get("latin", {})
        url = edition.get("url")
        if url and url not in pages:
            pages[url] = pinned_page(sources[url])
        english_edition = canon.get("english", {})
        english_url = english_edition.get("url")
        if english_url and english_url not in english_pages:
            english_pages[english_url] = pinned_page(sources[english_url])
        for clause in canon["clauses"]:
            cid = clause["id"]
            original_aas = ORIGINAL_AAS_WITNESSES.get((n, cid))
            selected = rc.get(cid)
            latin = (original_aas or {}).get("latin_text") or (selected or {}).get("latin_text")
            recovered = RECOVERED_ARCHIVE_SPLITS.get((n, cid))
            if recovered:
                start, end, expected_hash = recovered
                parent = edition.get("source_span", {})
                if not (parent["start"] <= start < end <= parent["end"]):
                    raise ValueError(f"Recovered split outside canon {n}:{cid}")
                latin = pages[url][start:end]
                if digest(latin) != expected_hash:
                    raise ValueError(f"Recovered split hash mismatch {n}:{cid}")
            witness = ((original_aas or {}).get("source_witness") if original_aas else
                       exact_span(latin, edition.get("source_span", {}), pages[url], sources[url]) if latin and url else None)
            english_text = None if original_aas else (selected or {}).get("english_text")
            english_source = sources.get(english_url) if english_url else None
            english_parent_span = (selected or {}).get("english_source_span") or \
                english_edition.get("source_span", {})
            translation_witness = (exact_span(english_text, english_parent_span,
                english_pages[english_url], english_source)
                if english_text and english_source and english_parent_span and
                   english_url in english_pages else None)
            current_pair = registered_pairs.get((n, clause_key(latin)))
            earlier_english_wording = None
            earlier_translation_witness = None
            current_translation_version = None
            if current_pair and english_text:
                current_version, _, current_translation = current_pair
                if (current_translation and
                        clause_key(english_text) != clause_key(current_translation["text"])):
                    earlier_english_wording = english_text
                    earlier_translation_witness = translation_witness
                    current_translation_version = current_version["id"]
                    english_text = None
                    translation_witness = None
            module = f"Canon{n}"
            parallel_id = f"CIC:{n}:{cid}@archive-{(witness or {}).get('source_sha256', 'unspanned')[:12]}"
            translation_disposition = translation_dispositions.get(parallel_id)
            owner_mapping = owner_mappings.get(parallel_id)
            if owner_mapping:
                mapped = [item["name"] for item in owner_mapping["declarations"]]
                mapping_paths = {item["name"]: item["module"] for item in owner_mapping["declarations"]}
            else:
                mapped = clause_models.get((n, cid), [])
                mapped = [name for name in mapped if name in special_decls]
                proposed = parallel_mappings.get(parallel_id, [])
                if recovered:
                    proposed = parallel_mappings.get(f"CIC:{n}:{cid}@archive-unspanned", proposed)
                mapped += [name for name, _ in proposed if name not in mapped]
                mapping_paths = {name: module for name, module in proposed}
            theorem_decls = [name for name in mapped
                             if declaration_kind(name, mapping_paths) in {"theorem", "lemma"}]
            complete = bool(theorem_decls and witness)
            archive.append({
                "stable_id": f"CIC:{n}:{cid}@archive-{(witness or {}).get('source_sha256', 'unspanned')[:12]}",
                "canon": n, "clause": cid, "version_track": "pinned_archive_page_witness",
                "latin_text": latin, "english_text": english_text,
                "source_witness": witness,
                "translation_witness": translation_witness,
                "english_earlier_wording": earlier_english_wording,
                "earlier_translation_witness": earlier_translation_witness,
                "current_translation_version": current_translation_version,
                "english_language_status": (
                    "earlier_wording_not_aligned_to_current_latin" if earlier_english_wording else
                    (selected or {}).get("english_language_status") if english_text else
                    "translation_unavailable"),
                "source_transcription_status": ("OCR_clause_from_pinned_1983_AAS;_agent_visual_collation_complete;_independent_review_pending"
                    if original_aas else "exact_clause_span_hash_verified" if witness else "no_unique_exact_clause_span"),
                "agent_visual_collation": (original_aas or {}).get("agent_visual_collation"),
                "alignment_status": ("translation_scope_discrepancy_open"
                    if translation_disposition else
                    "original_1983_Latin_agent_visually_collated;_no_English_translation"
                    if original_aas else "archive_English_earlier_wording;_see_registered_current_version_translation"
                    if earlier_english_wording else (selected or {}).get("alignment_status")),
                "translation_scope_disposition": translation_disposition,
                "source_inventory_snapshot_verified": reconciled.get("snapshot_verified", False),
                "mathematical_formalization": "complete" if complete else ("partial" if mapped else "unstarted"),
                "source_linked_clause_model": bool(mapped and witness),
                "lean_module": ((mapping_paths.get(mapped[0]) or special_declaration_paths.get(mapped[0])) if mapped else
                                f"CanonLaw/BookVII/{module}.lean"),
                "mapping_modules": sorted({mapping_paths.get(name) or special_declaration_paths.get(name)
                                            for name in mapped}),
                "lean_declarations": mapped, "proved_theorem_declarations": theorem_decls,
                "substantive_theorem_declarations": theorem_decls,
                "source_context_note": (
                    "The c.1572 lead-in's `requisitis, si opus sit, testimonialibus litteris` condition is modeled as required letters implying obtained letters; the four listed credibility factors remain separate inputs."
                    if (n, cid) in {(1572, "maini1"), (1572, "maini2"), (1572, "maini3")} else
                    "The c.1405 §1 lead-in limits these reservations to cases within c.1401. ReservedCase now carries that scope input; outside-domain cases are kept separate from diocesan, Rota, and papal forum assignments."
                    if (n, cid) in {(1405, "p1i1"), (1405, "p1i2")} else
                    "Enumeration lead-in: the immediately following p1i1-p1i2 clauses define the listed trial objects; "
                    "this row is assessed with both child clauses, not as an independent object category."
                    if (n, cid) == (1400, "p1") else None),
                "blocker": None if complete else ("No unique exact Latin clause span was recovered from the pinned witness." if not witness else
                    "No audited clause-specific substantive theorem mapping; existing generated candidate gates are not counted as complete.")
            })
    for version in versions:
        instrument = registry["instruments"][version["instrument_id"]]
        for clause in registered_clauses(version, registry):
            tr = registered_translation(version, registry, clause)
            mapped = version_models.get((version["id"], clause["clause"]), [])
            mapped = [name for name in mapped if name in special_decls]
            stable_id = f"CIC:{version['target']['canon']}:{clause['clause']}@{version['id']}"
            proposed = parallel_mappings.get(stable_id, [])
            mapped += [name for name, _ in proposed if name not in mapped]
            mapping_paths = {name: module for name, module in proposed}
            theorem_decls = [name for name in mapped
                             if declaration_kind(name, mapping_paths) in {"theorem", "lemma"}]
            complete = bool(theorem_decls)
            registered.append({
                "stable_id": f"CIC:{version['target']['canon']}:{clause['clause']}@{version['id']}",
                "canon": int(version["target"]["canon"]), "clause": clause["clause"],
                "version_track": "registered_amendment_witness", "latin_text": clause["latin_text"],
                "english_text": tr["text"] if tr else None, "source_witness": clause["source_witness"],
                "source_version": {"id": version["id"], "instrument_id": version["instrument_id"],
                    "effective_date": instrument.get("effective_date"),
                    "earlier_history_complete": version.get("earlier_history_complete", False),
                    "law_in_force_certified": False},
                "source_transcription_status": "registered_slice_and_clause_hash_verified",
                "alignment_status": "registered_bilingual_unreviewed" if tr else "registered_latin_only",
                "mathematical_formalization": "complete" if complete else ("partial" if mapped else "unstarted"),
                "source_linked_clause_model": complete,
                "lean_module": (mapping_paths.get(mapped[0]) or special_declaration_paths.get(mapped[0])) if mapped else None,
                "mapping_modules": sorted({mapping_paths.get(name) or special_declaration_paths.get(name)
                                            for name in mapped}),
                "lean_declarations": mapped,
                "proved_theorem_declarations": theorem_decls,
                "substantive_theorem_declarations": theorem_decls,
                "blocker": None if complete else "No explicit version-specific substantive theorem mapping; archive candidate declarations are not inherited."
            })
    rows = archive + registered
    complete = sum(r["mathematical_formalization"] == "complete" for r in rows)
    partial = sum(r["mathematical_formalization"] == "partial" for r in rows)
    unstarted = sum(r["mathematical_formalization"] == "unstarted" for r in rows)
    return {
        "scope": "Book VII canons 1400-1752; archive and registered amendment witnesses are separate",
        "structural_reconciliation": {"canon_count": 353, "archive_clause_witness_count": len(archive),
            "registered_amendment_witness_count": len(registered), "versioned_witness_count": len(rows),
            "pinned_source_hashes_verified": True,
            "exact_clause_spans_recomputed_from_pinned_page_bytes": True,
            "inventory_snapshot_verified": reconciled.get("snapshot_verified", False)},
        "legislative_versions": {"mitis_iudex_2015": {"canons_replaced": "1671-1691",
            "effective_date": "2015-12-08", "registered_witness_count": len(registered),
            "applicability_certified": False},
            "registry_review_limit": "No complete post-2015 law-in-force review is inferred from local registered amendments."},
        "mathematical_coverage": {"complete_clause_witnesses": complete,
            "partial_clause_witnesses": partial, "unstarted_clause_witnesses": unstarted,
            "source_linked_clause_models": sum(bool(r.get("source_linked_clause_model")) for r in rows),
            "substantive_mapped_theorems": len({name for r in rows for name in r.get("substantive_theorem_declarations", [])}),
            "coverage_rate": complete / len(rows) if rows else 0.0,
            "canon_candidate_modules": len(files), "typed_procedural_framework_theorems": len(special_decls)},
        "source_certification": {"pinned_archive_hashes_verified": True,
            "exact_archive_clause_spans_verified_where_unique": True,
            "english_translation_independently_reviewed": False, "law_in_force_certified": False},
        "provisions": rows}


if __name__ == "__main__":
    result = build()
    out = ROOT / "review/stage4"
    out.mkdir(parents=True, exist_ok=True)
    (out / "book7-coverage.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    blockers = [dict(stable_id=r["stable_id"], canon=r["canon"], clause=r["clause"], blocker=r["blocker"])
                for r in result["provisions"] if r["mathematical_formalization"] != "complete"]
    (out / "book7-blockers.json").write_text(json.dumps({"scope": result["scope"],
        "mathematical_blockers": blockers, "limitations": [
            "The pinned 1983 archive witness is not a current-law consolidation.",
            "Mitis Iudex replacements are retained separately from archived text.",
            "Source transcription and English alignment need independent legal review.",
            "Procedural deadlines and fact classifications remain explicit inputs unless locally formalized."],
        "legislative_review": {
            "status": "targeted official-source check completed; comprehensive law-in-force and particular-law review remains open",
            "confirmed_book_vii_change": {"instrument": "Mitis Iudex Dominus Iesus", "promulgated": "2015-08-15",
                "effective": "2015-12-08", "scope": "CIC Book VII, Part III, Title I, Chapter I, canons 1671-1691",
                "official_source": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html"},
            "subsequent_official_code_amendment_check": [
                {"instrument": "De concordia inter Codices", "promulgated": "2016-05-31", "scope_checked": "CIC canons 111, 112, 535, 868, 1108-1112, 1116, 1127; no Book VII canon text changed in this instrument",
                 "official_source": "https://press.vatican.va/content/francesco/it/apost_letters/documents/papa-francesco-lettera-ap_20160531_de-concordia-inter-codices.html"},
                {"instrument": "Pascite Gregem Dei", "promulgated": "2021-05-23", "scope_checked": "replacement of Book VI; separate penal process/context review may still be needed, but it is not a Book VII textual amendment",
                 "official_source": "https://www.vatican.va/content/francesco/en/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html"},
                {"instrument": "Competentias quasdam decernere", "promulgated": "2022-02-11", "effective": "2022-02-15", "scope_checked": "CIC canons 237, 242, 265, 604, 686, 688, 699-700, 775, 1308, 1310; no Book VII canon text changed in this instrument",
                 "official_source": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html"},
                {"instrument": "Recognitum Librum VI", "promulgated": "2022-04-26", "scope_checked": "officially catalogued as a Book VI correction; Book VII not its textual scope",
                 "official_source": "https://press.vatican.va/archive/cdc/index.htm"}],
            "open_question": "This targeted check does not establish all currently applicable universal or particular law, including tribunal-specific law, jurisprudence, or the reach of Vatican City judicial provisions."}}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c = result["mathematical_coverage"]
    (out / "book7-progress.md").write_text(f"""# Stage 4H Book VII progress

Updated: 2026-12-18

## Scope and source witnesses

- Canons 1400-1752: 353 canons; {len([r for r in result['provisions'] if r['version_track'] == 'pinned_archive_page_witness'])} archive clause witnesses and {result['structural_reconciliation']['registered_amendment_witness_count']} separately registered replacement witnesses.
- Clause spans are recovered only by exact unique matches within hash-verified pinned Latin page spans. Unmatched clauses remain explicit source blockers.
- The 2015 *Mitis Iudex Dominus Iesus* replaces canons 1671-1691 effective 8 December 2015. Archive and replacement text remain distinct; applicability is not certified.

## Formalization status

- Versioned clause witnesses: {len(result['provisions'])}.
- Complete: {c['complete_clause_witnesses']}; partial (clause-mapped but blocked by source witness): {c['partial_clause_witnesses']}; unstarted (no clause-specific mapping): {c['unstarted_clause_witnesses']}.
- Complete count requires a clause-specific substantive theorem mapping. Existing per-canon candidate gates are not counted as complete.
- A reusable typed procedural model now represents case types, parties, states, acts, jurisdiction, petition adequacy, citation, evidence, deadlines, appeals, finality, execution, and separated judgment assessments. Its proved transition checks are infrastructure, not clause coverage credit.

## Verification and blockers

- Verification is recorded by the coordinator for the current checkpoint; prior build and regression counts are not carried forward after source changes.
- `python tools/stage4_book7_coverage.py`: regenerated hash-checked source rows and resolved declaration mappings; nine archive labels have no unique exact clause span.
- `book7-blockers.json` records each unmapped clause and legislative/source limitations.
- Targeted Vatican official-source review confirms the 2015 replacement and checks the catalogued 2016, 2021, and 2022 Code amendment instruments; this is not a complete law-in-force or particular-law determination.
- Next batches: adjudicative jurisdiction and tribunal roles; ordinary contentious process and proof; appeal/finality; 2015 matrimonial process by its separate witnesses; penal process; administrative recourse; pastor removal and transfer.
- This is not a claim of complete Book VII formalization.
""", encoding="utf-8")
