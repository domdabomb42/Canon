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
