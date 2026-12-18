"""Source-version-specific audit for Agent 4's first Book VII tranche."""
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
}


def test_exact_assignment_ids_and_witness_versions():
    manifest = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-4.json").read_text(encoding="utf-8"))
    assert len(manifest["stable_ids"]) == 144
    assert set(IDS_TO_DECLS) <= set(manifest["stable_ids"])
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
    for stable_id in manifest["stable_ids"]:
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
    for stable_id in manifest["stable_ids"]:
        _book, canon, clause_and_witness = stable_id.split(":")
        clause = clause_and_witness.split("@")[0]
        token = clause.replace("main", "")
        prefix = f"canon{canon}{token}_" if token else f"canon{canon}_"
        assert any(name.startswith(prefix) for name in declared), (stable_id, prefix)

