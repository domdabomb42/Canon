import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research" / "spot-check-v2"))

from e2e import source_rows_for_mapping


def sample_link():
    return {
        "canon": 535,
        "clause": "p2",
        "stable_id": "CIC:535:p2@archive-example",
        "declaration": "CanonLaw.Stage4.ParochialMinistry.canon535p2_source_rule",
        "source_url": "https://example.invalid/source.pdf",
        "source_sha256": "a" * 64,
        "source_clause_sha256": "b" * 64,
        "coordinate": "normalized_page_text",
    }


def sample_row():
    return {
        "canon": 535,
        "clause": "p2",
        "stable_id": "CIC:535:p2@archive-example",
        "proved_theorem_declarations": ["canon535p2_source_rule"],
        "source_witness": {
            "source_url": "https://example.invalid/source.pdf",
            "source_sha256": "a" * 64,
            "clause_text_sha256": "b" * 64,
            "coordinate": "normalized_page_text",
        },
    }


def test_stage7_to_stage8_handoff_checks_source_and_clause_hashes():
    link = sample_link()
    mapping = {"stage7_dependency_refs": [{
        "dependency_id": "dep-1", "source_canon": 535, "target_canon": 1133,
        "stage4_clause_links": [link],
    }]}
    accepted = source_rows_for_mapping(mapping, [sample_row()])
    assert accepted[0]["source_condition_links_complete"]
    assert accepted[0]["expected_stage4_links"][0]["status"] == "exact_unique_match"

    stale = sample_link()
    stale["source_clause_sha256"] = "c" * 64
    mapping["stage7_dependency_refs"][0]["stage4_clause_links"] = [stale]
    rejected = source_rows_for_mapping(mapping, [sample_row()])
    assert not rejected[0]["source_condition_links_complete"]
    assert rejected[0]["expected_stage4_links"][0]["status"] == \
        "unresolved_source_witness_mismatch"
