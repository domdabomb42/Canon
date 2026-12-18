import json
import re
from pathlib import Path

import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import exact_span, pinned_page

WITNESS_SHA = "7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688"
CLAUSE_TEXTS = {
    "CIC:1572:maini4@archive-unspanned": (
        "4 utrum testimonii contestes habeat, aliisve probationis elementis confirmetur necne.",
        53981, 54066, "effb50eb8c53105fd33a0034b00835e73619d4a458ddc41128c813ae56ab199e",
    ),
    "CIC:1622:maini6@archive-unspanned": (
        "6 lata est contra partem legitime absentem, iuxta can. 1593, " + chr(0xA7) + " 2.",
        71208, 71273, "80fcbce7910e47336ab47a7ea8227caae2cc00ed5ccba58215f4e7f9ccb22399",
    ),
}
DECLARATIONS = {
    "CIC:1572:maini4@archive-unspanned": [
        "canon1572Item4ReviewComplies", "canon1572Item4EvaluationOmission",
        "canon1572Item4_compliance_iff_no_evaluation_or_factor_considered",
        "canon1572Item4_omitted_factors_fail_review",
        "canon1572Item4_no_evaluation_has_no_omission",
    ],
    "CIC:1622:maini6@archive-unspanned": [
        "canon1622Item6NullityGround", "canon1622Item6_ground_requires_both_facts",
        "canon1622Item6_no_sentence_against_party_no_ground",
        "canon1622Item6_no_legitimate_absence_no_ground",
    ],
}


def test_unspanned_rows_recover_unique_exact_hash_checked_source_spans():
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    for text, start, end, clause_hash in CLAUSE_TEXTS.values():
        assert page.count(text) == 1
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (start, end, clause_hash)


def test_each_recovered_id_maps_to_substantive_supplement_declarations():
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    for declarations in DECLARATIONS.values():
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem)\s+{re.escape(declaration)}\b", module)
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", module)


TRANSFERRED = {
    "CIC:1732:main@archive-7eb4bdf06c28": ["canon1732DecreeRulesApply", "canon1732_scope_requires_singular_external_act", "canon1732_pontifical_act_excluded", "canon1732_ecumenical_council_act_excluded"],
    "CIC:1733:p1@archive-7eb4bdf06c28": ["canon1733p1SettlementPath", "canon1733p1_mediation_is_not_a_precondition"],
    "CIC:1733:p2@archive-7eb4bdf06c28": ["canon1733p2BishopMayEstablishOffice", "canon1733p2_conference_direction_removes_only_fallback_permission", "canon1733p2_no_conference_direction_allows_bishop_establishment"],
    "CIC:1733:p3@archive-7eb4bdf06c28": ["canon1733p3OfficePriority", "canon1733p3SuperiorEncouragement", "canon1733p3_expired_term_removes_priority", "canon1733p3_no_hope_no_encouragement"],
    "CIC:1734:p1@archive-7eb4bdf06c28": ["canon1734p1RecoursePrecondition", "Canon1734PetitionSuspensionStatus", "canon1734p1SuspensionRequestStatus", "canon1734p1_absent_written_request_precludes_precondition", "canon1734p1_petition_also_requests_suspension", "canon1734p1_no_petition_no_suspension_request"],
    "CIC:1734:p3@archive-7eb4bdf06c28": ["Canon1734RequestSituation", "canon1734p3OrdinaryPriorRequestRulesApply", "canon1734p3_each_enumerated_exception_exempts_prior_request", "canon1734p3_ordinary_case_uses_prior_request_rule"],
    "CIC:1734:p3i1@archive-7eb4bdf06c28": ["canon1734p3_episcopal_appeal_exception"],
    "CIC:1734:p3i2@archive-7eb4bdf06c28": ["canon1734p3_hierarchical_decision_exception"],
    "CIC:1734:p3i3@archive-7eb4bdf06c28": ["canon1734p3_canon57_or_1735_exception"],
    "CIC:1735:main@archive-7eb4bdf06c28": ["Canon1735ClockStart", "canon1735ClockStart", "canon1735_timely_new_decree_starts_from_its_notification", "canon1735_no_decision_by_day_thirty_uses_day_thirty", "canon1735_day_thirty_is_in_timely_notification_window"],
    "CIC:1736:p1@archive-7eb4bdf06c28": ["canon1736p1PetitionSuspends", "canon1736p1_no_legal_suspensive_effect_no_petition_effect"],
    "CIC:1736:p2@archive-7eb4bdf06c28": ["canon1736p2InterimRequestAvailable", "canon1736p2SuperiorMayGrant", "canon1736p2_before_ten_days_no_interim_route", "canon1736p2_no_grave_cause_no_grant", "canon1736p2_safeguard_of_souls_is_required"],
    "CIC:1736:p3@archive-7eb4bdf06c28": ["canon1736p3RequiresReview", "canon1736p3_later_recourse_requires_review_when_suspension_under_p2", "canon1736p3_no_later_recourse_no_trigger"],
    "CIC:1736:p4@archive-7eb4bdf06c28": ["canon1736p4SuspensionCeases", "canon1736p4_timely_recourse_preserves_interim_suspension"],
    "CIC:1737:p1@archive-7eb4bdf06c28": ["canon1737p1RecoursePermitted", "canon1737p1TransmissionDuty", "canon1737p1_no_just_motive_no_permission", "canon1737p1_filing_with_author_requires_transmission"],
    "CIC:1737:p2@archive-7eb4bdf06c28": ["Canon1737DeadlineAnchor", "canon1737p2Timely", "canon1737p2Anchor", "canon1737p2_day_fifteen_in_time", "canon1737p2_day_sixteen_late", "canon1737p2_exception_case_uses_notification_anchor", "canon1737p2_other_case_uses_canon1735_anchor"],
    "CIC:1737:p3@archive-7eb4bdf06c28": ["canon1737p3DiscretionarySuspension", "canon1737p3_no_grave_cause_blocks_suspension", "canon1737p3_soul_safeguard_required"],
    "CIC:1738:main@archive-7eb4bdf06c28": ["canon1738CounselRight", "canon1738ExOfficioPatronDuty", "canon1738PersonalAppearanceOrder", "canon1738_no_patron_deficit_no_appointment", "canon1738_no_necessity_no_appointment", "canon1738_superior_may_order_personal_appearance"],
    "CIC:1739:main@archive-7eb4bdf06c28": ["Canon1739Remedy", "canon1739RemedyWithinAuthority", "canon1739_incompetent_superior_cannot_use_listed_remedy", "canon1739_case_must_warrant_listed_remedy", "canon1739_conditional_remedies_require_expediency", "canon1739_each_remedy_is_represented"],
}


def test_all_nineteen_transferred_rows_match_pinned_latin_and_hash():
    inventory = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in inventory["clauses"]}
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    assert len(TRANSFERRED) == 19
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    for stable_id, declarations in TRANSFERRED.items():
        row = rows[stable_id]
        text = row["latin_text"]
        source_ref = row["source_reference"]
        assert row["source_reference"]["sha256"] == WITNESS_SHA
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None and page.count(text) == 1
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (
            source_ref["start"], source_ref["end"], source_ref["clause_text_sha256"]
        )
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem|inductive)\s+{re.escape(declaration)}\b", module)
