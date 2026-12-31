"""Central registration checks for the independently collated Book II witnesses."""
import copy
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import stage4_book2_coverage as coverage


def test_registered_corrections_and_errata_reach_archive_rows():
    rows = {row["stable_id"]: row for row in coverage.build()["provisions"]}
    for canon, clause in ((234, "p1"), (234, "p2"), (242, "p1")):
        row = rows[f"CIC:{canon}:{clause}@archive-be259afe3e25"]
        assert row["source_correction_id"] == f"WEB-{canon}-{clause.upper()}"
        assert row["latin_text"] != row["controlling_latin_text"]
        assert row["source_witness"]["source_sha256"] == (
            "be259afe3e25a6ec512eb88816a1adae496dccb7f03b176bde7f50c77951bdc0"
        )
    for canon, clause, suffix in ((222, "p1", "P1"), (236, "maini2", "MAINI2"),
                                  (241, "p2", "P2")):
        row = rows[f"CIC:{canon}:{clause}@archive-be259afe3e25"]
        assert row["official_erratum_witness"]["id"] == f"AAS-1983-ERRATUM-{canon}-{suffix}"
        assert row["official_erratum_witness"]["current_law_certified"] is False


def test_registered_c242_rejects_shifted_aas_span(monkeypatch):
    original_read = coverage.read

    def shifted_read(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data = copy.deepcopy(data)
            row = next(item for item in data["corrections"] if item["id"] == "WEB-242-P1")
            row["controlling_witness_coordinates"]["start"] += 1
        return data

    monkeypatch.setattr(coverage, "read", shifted_read)
    with pytest.raises(ValueError, match="WEB-242-P1: controlling AAS clause span mismatch"):
        coverage.build()


def test_c242_earlier_archive_english_is_not_attributed_to_1983_latin():
    rows = {row["stable_id"]: row for row in coverage.build()["provisions"]}
    row = rows["CIC:242:p1@archive-be259afe3e25"]
    assert row["english_text"] is None
    assert row["english_language_status"] == "translation_unavailable"
    assert row["translation_semantic_discrepancy"]["later_version_id"] == (
        "CIC:242:p1:competentias_2022"
    )


def test_c242_published_latin_variants_are_collated_without_precedence_selection():
    rows = {row["stable_id"]: row for row in coverage.build()["provisions"]}
    stable_id = "CIC:242:p1@CIC:242:p1:competentias_2022"
    variant = rows[stable_id]["published_latin_variant"]
    assert variant["status"] == "source_collation_complete_no_precedence_selected"
    assert variant["source_review_pending"] is False
    assert variant["registered_text_sha256"] != variant["later_aas_witness"]["raw_span_sha256"]
    assert variant["witness_precedence"] == (
        "unselected_pending_qualified_canonical_review_if_needed_for_case"
    )
    assert variant["law_in_force_certified"] is False
    stage5 = coverage.read("review/stage5/progress.json")
    saved = next(p for v in stage5["records"] for p in v["provisions"]
                 if p["stable_id"] == stable_id)
    assert saved["published_latin_variant"] == variant
    assert saved["fully_integrated"] is False


def test_c230_2001_application_maps_separately_from_1992_interpretation():
    rows = {row["stable_id"]: row for row in coverage.build()["provisions"]}
    row = rows["CIC:230:p2@archive-be259afe3e25"]
    interpretation = row["supplementary_authentic_interpretations"][0]
    application = row["supplementary_application_effects"][0]
    assert interpretation["effect_id"] == "authentic_interpretation_230p2_1992"
    assert application["application_id"] != interpretation["effect_id"]
    assert application["distinct_from_authentic_interpretation_id"] == interpretation["effect_id"]
    assert application["source_spans_verified"] == 7
    assert "altar_service_letter_2001_forbids_compulsion_and_exclusion" in application["declarations"]
    assert application["individual_applicability"] == "qualified_review_pending"
    assert application["law_in_force_certified"] is False
    stage5 = coverage.read("review/stage5/progress.json")
    saved = next(p for p in stage5["records"][229]["provisions"]
                 if p["stable_id"] == row["stable_id"])
    assert saved["supplementary_application_effects"][0]["application_id"] == (
        application["application_id"]
    )
    assert saved["fully_integrated"] is False
