"""Source-version-specific audit for Agent 4's current five-row assignment."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WITNESS = "archive-7eb4bdf06c28"
IDS_TO_DECLS = {
    f"CIC:1654:p1@{WITNESS}": ["canon1654p1_executor_without_discretion_follows_obvious_text"],
    f"CIC:1654:p2@{WITNESS}": ["canon1654p2_executor_can_review_execution_exception_not_merits", "canon1654p2_known_null_or_manifestly_unjust_sentence_stops_execution", "canon1654p2_known_nullity_forces_abstention_and_referral"],
    f"CIC:1655:p1@{WITNESS}": ["canon1655p1_real_award_transfer_requires_res_judicata"],
    f"CIC:1655:p2@{WITNESS}": ["canon1655p2_personal_performance_deadline_has_statutory_bounds", "canon1655p2_fourteen_days_is_too_short", "canon1655p2_six_months_is_allowed", "canon1655p2_more_than_six_months_is_too_long"],
    f"CIC:1656:p1@{WITNESS}": ["canon1656p1_ordinary_process_request_displaces_oral_route", "canon1656p1_oral_route_requires_legal_permission"],
    f"CIC:1656:p2@{WITNESS}": ["canon1656p2_oral_process_in_excluded_case_invalidates_acts"],
    f"CIC:1657:main@{WITNESS}": ["canon1657_first_instance_oral_process_uses_one_judge"],
    f"CIC:1658:p1@{WITNESS}": ["canon1658p1_libellus_contains_every_additional_statutory_requirement"],
    f"CIC:1658:p1i1@{WITNESS}": ["canon1658p1i1_libellus_facts_are_brief_complete_and_clear"],
    f"CIC:1658:p1i2@{WITNESS}": ["canon1658p1i2_unavailable_proof_is_identified_for_prompt_collection"],
    f"CIC:1658:p2@{WITNESS}": ["canon1658p2_grounding_documents_are_attached_authentically"],
    f"CIC:1659:p1@{WITNESS}": ["canon1659p1_order_issues_within_three_days_after_conditions", "canon1659p1_fourth_day_is_late", "canon1659p1_respondent_has_up_to_fifteen_days", "canon1659p1_fifteen_days_allowed"],
    f"CIC:1659:p2@{WITNESS}": ["canon1659p2_proper_notification_carries_citation_effect", "canon1659p2_citation_effect_is_tied_to_proper_notice"],
    f"CIC:1660:main@{WITNESS}": ["canon1660_material_exception_requires_actor_response_period", "canon1660_required_answer_opportunity_precedes_exception_ruling"],
    f"CIC:1661:p1@{WITNESS}": ["canon1661p1_hearing_is_set_within_thirty_days_after_response_periods", "canon1661p1_thirty_day_hearing_limit_includes_boundary"],
    f"CIC:1661:p2@{WITNESS}": ["canon1661p2_written_statement_must_precede_hearing_by_three_days", "canon1661p2_two_days_is_insufficient"],
    f"CIC:1662:main@{WITNESS}": ["canon1662_preliminary_questions_precede_evidence_and_merits"],
    f"CIC:1663:p1@{WITNESS}": ["canon1663p1_proof_is_collected_at_hearing"],
    f"CIC:1663:p2@{WITNESS}": ["canon1663p2_party_or_advocate_can_attend_examination", "canon1663p2_party_and_advocate_may_attend_other_examinations", "canon1663p2_unrelated_observer_has_no_derived_access_right"],
    f"CIC:1664:main@{WITNESS}": ["canon1664_minutes_are_notarial_substantive_summary_signed_by_deponent"],
    f"CIC:1665:main@{WITNESS}": ["canon1665_after_first_witness_new_proof_requires_canon1600", "canon1665_before_witness_uses_canon1452"],
    f"CIC:1666:main@{WITNESS}": ["canon1666_incomplete_evidence_requires_another_hearing"],
    f"CIC:1667:main@{WITNESS}": ["canon1667_oral_discussion_occurs_in_hearing_after_proof_collection", "canon1667_discussion_follows_completion_of_proof_in_same_hearing"],
    f"CIC:1668:p1@{WITNESS}": ["canon1668p1_immediate_decision_requires_complete_unimpeded_instruction"],
    f"CIC:1668:p2@{WITNESS}": ["canon1668p2_deferral_requires_just_cause_and_at_most_five_useful_days", "canon1668p2_fifth_useful_day_is_within_limit"],
    f"CIC:1668:p3@{WITNESS}": ["canon1668p3_fifteen_day_ordinary_notification_target"],
    f"CIC:1669:main@{WITNESS}": ["canon1669_appeal_review_finds_excluded_oral_process_requires_nullity_and_remand", "canon1669_excluded_oral_route_on_appeal_nullifies_acts_and_remits", "canon1669_no_exclusion_does_not_trigger_procedural_nullity"],
    f"CIC:1699:p1@{WITNESS}": ["canon1699p1_bishop_of_domicile_receives_and_orders_instruction_on_foundation", "canon1699p1_instruction_order_requires_foundation", "canon1699p1_petition_from_other_territory_cannot_be_accepted", "canon1699p1_no_instruction_without_foundation"],
    f"CIC:1692:p1@{WITNESS}": ["canon1692p1_baptized_spouses_use_lawful_authority_route", "canon1692p1_unbaptized_case_not_in_this_special_route"],
    f"CIC:1692:p2@{WITNESS}": ["canon1692p2_civil_forum_needs_bishop_and_compatible_decision", "canon1692p2_absent_bishop_permission_blocks_civil_forum"],
    f"CIC:1692:p3@{WITNESS}": ["canon1692p3_civil_effects_case_is_referred_from_the_beginning", "canon1692p3_mere_civil_effects_do_not_bypass_permission_requirement"],
    f"CIC:1699:p2@{WITNESS}": ["canon1699p2_special_legal_or_moral_difficulty_triggers_consultation", "canon1699p2_unconsulted_special_difficulty_blocks_compliant_processing"],
    f"CIC:1699:p3@{WITNESS}": ["canon1699p3_bishop_rejection_allows_appeal_to_apostolic_see", "canon1699p3_unrejected_petition_has_no_rejection_recoursus"],
    f"CIC:1701:p1@{WITNESS}": ["canon1701p1_defender_of_bond_participation_is_mandatory", "canon1701p1_no_dispensation_instruction_valid_without_defender"],
    f"CIC:1701:p2@{WITNESS}": ["canon1701p2_patron_is_not_admitted", "canon1701p2_jurist_assistance_needs_difficulty_and_bishop_permission", "canon1701p2_no_jurist_assistance_when_bishop_did_not_permit"],
    f"CIC:1703:p2@{WITNESS}": ["canon1703p2_submission_party_may_inspect_filed_proof", "canon1703p2_judge_cannot_disclose_absent_party_submission"],
    f"CIC:1704:p2@{WITNESS}": ["canon1704p2_commissioning_bishop_retains_opinion_duty", "canon1704p2_remote_defender_observations_stay_at_instruction_forum"],
    f"CIC:1705:p3@{WITNESS}": ["canon1705p3_jurist_permission_is_limited_to_process_acts", "canon1705p3_permission_does_not_force_actually_inspecting", "canon1705p3_grave_matter_supports_but_does_not_compel_new_petition", "canon1705p3_no_renewal_support_without_grave_new_matter", "canon1705p3_actual_inspection_is_not_a_prerequisite_to_grave_matter_eligibility", "canon1705p3_actual_inspection_permission_requires_tribunal_seat", "canon1705p3_assessment_output_tracks_available_grave_matter"],
    f"CIC:1705:p1@{WITNESS}": ["canon1705p1_acts_opinion_and_defender_observations_transmitted", "canon1705p1_no_submission_omits_either_opinion_or_defender_observations", "canon1705p1_missing_bishop_opinion_blocks_complete_transmission"],
    f"CIC:1705:p2@{WITNESS}": ["canon1705p2_requested_supplement_communicates_elements_to_bishop", "canon1705p2_no_notice_when_requested_elements_are_missing"],
    f"CIC:1706:main@{WITNESS}": ["canon1706_rescript_notice_routes_through_bishop_to_parties_and_both_books", "canon1706_unpromptly_ordered_parish_notifications_block_completion", "canon1706_missing_marriage_register_entry_blocks_completion"],
    f"CIC:1716:p1@{WITNESS}": ["canon1716p1_required_judicial_confirmation_gives_canonical_force"],
    f"CIC:1716:p2@{WITNESS}": ["canon1716p2_civil_arbitral_challenge_available_in_canonical_forum", "canon1716p2_challenge_forum_is_first_instance_ecclesiastical_judge", "canon1716p2_no_civil_challenge_means_no_parallel_canonical_challenge"],
    f"CIC:1718:p1@{WITNESS}": ["canon1718p1_ordinarius_tests_processability_and_opportunity_and_route"],
    f"CIC:1718:p1i1@{WITNESS}": ["canon1718p1i1_processability_requires_sufficient_collected_elements"],
    f"CIC:1718:p1i2@{WITNESS}": ["canon1718p1i2_process_route_also_requires_pastoral_opportunity"],
    f"CIC:1718:p1i3@{WITNESS}": ["canon1718p1i3_extrajudicial_route_requires_law_permission", "canon1718p1i3_law_prohibition_blocks_extrajudicial_route"],
    f"CIC:1707:p2@{WITNESS}": ["canon1707p2_absence_alone_never_establishes_death", "canon1707p2_declaration_requires_investigation_evidence_and_moral_certainty", "canon1707p2_supported_investigation_and_moral_certainty_make_declaration_permitted"],
    f"CIC:1719:main@{WITNESS}": ["canon1719_unnecessary_inquiry_records_kept_in_secret_archive", "canon1719_unnecessary_record_outside_secret_archive_is_invalid"],
    f"CIC:1720:main@{WITNESS}": ["canon1720_entire_extrajudicial_route_requires_defense_review_and_merits_preconditions"],
    f"CIC:1720:maini1@{WITNESS}": ["canon1720i1_accusation_and_evidence_with_defense_opportunity"],
    f"CIC:1720:maini2@{WITNESS}": ["canon1720i2_all_evidence_and_arguments_reviewed_with_two_assessors", "canon1720i2_missing_review_invalidates_merits_prerequisites"],
    f"CIC:1720:maini3@{WITNESS}": ["canon1720i3_decree_requires_certain_live_delict_and_reasons"],
    f"CIC:1723:p2@{WITNESS}": ["canon1723p2_judge_appoints_if_accused_fails_before_litis_contestatio", "canon1723p2_litis_contestatio_requires_one_of_the_two_counsel_routes", "canon1723p2_court_appointment_is_a_separate_stage_before_litis", "canon1723p2_court_counsel_remains_until_accused_appoints"],
    f"CIC:1741:main@{WITNESS}": ["canon1740_removal_requires_harmful_ministry_and_a_ground", "canon1741_enumerated_ground_alone_does_not_eliminate_effectiveness_requirement"],
    f"CIC:1741:maini1@{WITNESS}": ["canon1741i1_grave_ecclesial_communion_disruption_is_ground"],
    f"CIC:1741:maini2@{WITNESS}": ["canon1741i2_permanent_incapacity_is_ground", "canon1741i2_nonDisabling_illness_is_not_this_ground"],
    f"CIC:1741:maini3@{WITNESS}": ["canon1741i3_durable_loss_of_esteem_or_aversion_is_ground"],
    f"CIC:1741:maini4@{WITNESS}": ["canon1741i4_persistent_neglect_after_warning_is_ground"],
    f"CIC:1741:maini5@{WITNESS}": ["canon1741i5_irremediable_grave_temporal_loss_is_ground"],
    f"CIC:1742:p2@{WITNESS}": ["canon1742p2_religious_pastor_removal_observes_canon682_notice", "canon1742p2_nonreligious_pastor_not_governed_by_this_special_rule"],
    f"CIC:1743:main@{WITNESS}": ["canon1743_conditional_resignation_effective_only_if_accepted", "canon1743_conditional_resignation_needs_both_legal_and_actual_acceptance"],
    f"CIC:1745:main@{WITNESS}": ["canon1745_full_defense_and_deliberation_sequence_precedes_removal_decision"],
    f"CIC:1745:maini1@{WITNESS}": ["canon1745i1_pastor_may_inspect_acts_and_submit_written_rebuttal_and_proof", "canon1745_missing_access_or_defense_opportunity_invalidates_sequence"],
    f"CIC:1745:maini2@{WITNESS}": ["canon1745i2_priest_consultation_after_sufficient_inquiry"],
    f"CIC:1745:maini3@{WITNESS}": ["canon1745i3_decision_and_decree_follow_defense_stages"],
    f"CIC:1748:main@{WITNESS}": ["canon1748_written_transfer_proposal_requires_qualified_reason_and_prior_useful_governance", "canon1748_no_proposal_for_unqualified_reason"],
    f"CIC:1749:main@{WITNESS}": ["canon1749_refusal_requires_written_reasons", "canon1749_written_reasons_not_required_without_refusal"],
    f"CIC:1750:main@{WITNESS}": ["canon1750_persistent_proposal_requires_two_consultors_and_reason_assessment", "canon1750_repeated_exhortation_if_transfer_still_judged_necessary", "canon1750_no_persistent_proposal_means_this_consultation_duty_not_triggered"],
    f"CIC:1751:p1@{WITNESS}": ["canon1751p1_transfer_decree_sets_vacancy_after_deadline"],
    f"CIC:1751:p2@{WITNESS}": ["canon1751p2_vacancy_declared_after_deadline_elapses", "canon1751p2_declaration_not_before_fixed_deadline", "canon1751p2_deadline_day_is_inclusive_boundary"],
    f"CIC:1752:main@{WITNESS}": ["canon1752_equity_and_salvation_of_souls_constrain_transfer_cases", "canon1752_souls_safety_is_not_dropped_when_equity_applies", "canon1752_pending_recourse_protections_remain_part_of_transfer_compliance"],
}
ASSIGNED_IDS = {
    f"CIC:1705:p1@{WITNESS}", f"CIC:1705:p2@{WITNESS}", f"CIC:1705:p3@{WITNESS}",
    f"CIC:1706:main@{WITNESS}", f"CIC:1707:p2@{WITNESS}",
}
# The historical source map is retained above; this branch now tests the five
# rows still assigned to Agent4 after coordinator redistribution.
IDS_TO_DECLS = {stable_id: declarations for stable_id, declarations in IDS_TO_DECLS.items()
                if stable_id in ASSIGNED_IDS}


def test_exact_assignment_ids_and_witness_versions():
    manifest = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-4.json").read_text(encoding="utf-8"))
    assert len(ASSIGNED_IDS) == 5
    assert ASSIGNED_IDS == set(IDS_TO_DECLS)
    assert ASSIGNED_IDS <= set(manifest["stable_ids"])
    coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in coverage["provisions"]}
    for stable_id in IDS_TO_DECLS:
        row = rows[stable_id]
        assert row["source_transcription_status"] == "exact_clause_span_hash_verified"
        assert row["source_witness"]["source_sha256"] == "7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688"
        assert row["source_witness"]["clause_text_sha256"]
        assert row["latin_text"].strip()


def test_all_mapped_declarations_are_present_and_axiom_free():
    source = (ROOT / "CanonLaw/BookVII/Parallel/Agent4.lean").read_text(encoding="utf-8")
    declared = set(re.findall(r"^theorem\s+(\w+)", source, flags=re.MULTILINE))
    assert set(sum(IDS_TO_DECLS.values(), [])) <= declared
    assert not re.search(r"\b(sorry|admit|axiom)\b", source)


def test_every_assigned_id_has_exact_local_latin_witness():
    manifest = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-4.json").read_text(encoding="utf-8"))
    coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in coverage["provisions"]}
    for stable_id in ASSIGNED_IDS:
        row = rows[stable_id]
        witness = row["source_witness"]
        assert stable_id.endswith("@archive-7eb4bdf06c28")
        assert witness["source_sha256"] == "7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688"
        assert witness["coordinate"] == "normalized_page_text"
        assert witness["start"] < witness["end"]
        assert witness["clause_text_sha256"]
        assert row["source_transcription_status"] == "exact_clause_span_hash_verified"
        assert row["latin_text"].strip()


def test_every_assigned_clause_has_a_clause_specific_declaration_mapping():
    manifest = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-4.json").read_text(encoding="utf-8"))
    source = (ROOT / "CanonLaw/BookVII/Parallel/Agent4.lean").read_text(encoding="utf-8")
    declared = set(re.findall(r"^theorem\s+(\w+)", source, flags=re.MULTILINE))
    for stable_id in ASSIGNED_IDS:
        _book, canon, clause_and_witness = stable_id.split(":")
        clause = clause_and_witness.split("@")[0]
        token = clause.replace("main", "")
        prefix = f"canon{canon}{token}_" if token else f"canon{canon}_"
        assert any(name.startswith(prefix) for name in declared), (stable_id, prefix)

