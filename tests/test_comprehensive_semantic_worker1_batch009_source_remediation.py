"""Source-only regression tests for the Worker 1 Batch 009 supplemental handoff."""
import copy
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from book2_source_supplements import (
    FOLDER,
    PROPOSAL,
    attach_book2_source_supplements,
    verify_historical_230p1,
    verify_published_application_letter,
    verify_pub_html,
    verify_raw_aas_article2,
)
from stage4_book2_coverage import build


def load(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def proposal():
    return load(PROPOSAL)


@pytest.fixture(scope="module")
def rows():
    return {row["stable_id"]: row for row in build()["provisions"]}


def test_alternate_english_witnesses_only_apply_to_matching_provisions(rows):
    for canon, clause in ((231, "p2"), (234, "p1")):
        sid = f"CIC:{canon}:{clause}@archive-be259afe3e25"
        row = rows[sid]
        assert row["alternate_english_witness"]["stable_id"] == sid
        assert row["translation_semantic_discrepancy"]["status"] == "exact_translation_scope_discrepancy"
        assert row["translation_witness"] and row["english_text"]
        assert not row["alternate_english_witness"]["law_in_force_certified"]
    assert "alternate_english_witness" not in rows["CIC:231:p1@archive-be259afe3e25"]
    assert "alternate_english_witness" not in rows["CIC:234:p2@archive-be259afe3e25"]
    assert "Latin" in rows["CIC:234:p1@archive-be259afe3e25"]["translation_semantic_discrepancy"]["qualification"]


def test_exact_historical_c230p1_source_does_not_increase_frozen_credit(proposal, rows):
    original = load(FOLDER / proposal["historical_1983_c230p1"]["path"])
    verify_historical_230p1(ROOT, original)
    assert original["proposed_stable_id"] not in rows
    row = rows[original["archive_identity"]]
    assert row["historical_source_inventory_candidate"]["proposed_stable_id"] == original["proposed_stable_id"]
    provenance = row["historical_source_inventory_candidate"]
    assert provenance["historical_official_english_status"] == "translation_unavailable"
    verification = provenance["supplemental_model_verification"]
    assert verification["scope"] == "separate_historical_assignment"
    assert verification["assignment_generation"] == "six-worker-v2-20261220-supplement-1"
    assert verification["verified_regression_count"] == 14
    assert len(verification["verified_declarations"]) == 6
    assert verification["primary_credit"] == 0
    assert verification["coordinator_acceptance_pending"] is False
    assert provenance["status"] == "accepted_zero_credit_historical_source_and_model"
    assert row["latin_text"].startswith("Laici")
    assert rows[original["registered_replacement_identity"]]["latin_text"].startswith("Laici")
    assert original["controlling_witness"]["coordinate_variants"][1]["text"].startswith("Viri laici")
    changed = copy.deepcopy(original)
    changed["controlling_witness"]["coordinate_variants"][0]["start"] -= 1
    with pytest.raises(ValueError, match="slice hash"):
        verify_historical_230p1(ROOT, changed)


def test_later_application_letter_exact_and_separate_from_authentic_response(proposal):
    effect = proposal["authentic_interpretation"]
    letter = effect["subsequent_application"]
    assert effect["id"] != letter["id"] and effect["effective_date"] is None
    assert effect["effect_kind"] == "authentic_interpretation"
    assert letter["kind"] == "published_congregation_application_letter"
    assert verify_published_application_letter(ROOT, letter) == 7
    assert not effect["textual_replacement"] and not letter["textual_replacement"]
    assert not effect["law_in_force_certified"] and not letter["law_in_force_certified"]
    changed = copy.deepcopy(letter)
    changed["source_witnesses"][1]["coordinates"]["slices"][1]["end"] -= 1
    with pytest.raises(ValueError, match="slice hash"):
        verify_published_application_letter(ROOT, changed)


def test_instrument_dates_are_distinct_from_later_aas_publication(rows, proposal):
    publication = proposal["competentias_2022"]
    for canon, clause in ((237, "p2"), (242, "p1")):
        row = rows[f"CIC:{canon}:{clause}@CIC:{canon}:{clause}:competentias_2022"]
        evidence = row["instrument_publication_witnesses"]
        assert evidence["signed_date"] == "2022-02-11"
        assert evidence["named_publication_date"] == evidence["express_effective_date"] == "2022-02-15"
        assert evidence["later_aas_issue_date"] == "2022-03-04"
        assert not evidence["law_in_force_certified"]
        assert "instrument_publication_witnesses" not in rows[f"CIC:{canon}:{clause}@archive-be259afe3e25"]
    newspaper, press = [verify_pub_html(ROOT, w) for w in publication["source_witnesses"]]
    assert "15 febbraio 2022" == newspaper["publication_date"]
    assert "L’Osservatore Romano" in press["promulgation_publisher_and_effect_clause"]
    shifted = copy.deepcopy(publication["source_witnesses"][0])
    shifted["slices"][0]["start"] += 1
    with pytest.raises(ValueError, match="slice hash"):
        verify_pub_html(ROOT, shifted)


def test_distinct_2022_article2_latin_witnesses_preserved(rows):
    archive = rows["CIC:242:p1@archive-be259afe3e25"]
    registered = rows["CIC:242:p1@CIC:242:p1:competentias_2022"]
    variant = registered["published_latin_variant"]
    assert variant["source_review_pending"] is False
    assert variant["status"] == "source_collation_complete_no_precedence_selected"
    assert variant["witness_precedence"] == "unselected_pending_qualified_canonical_review_if_needed_for_case"
    assert "published_latin_variant" not in archive
    assert "Ratio ," in registered["latin_text"] and "provinciale," in registered["latin_text"]
    aas = verify_raw_aas_article2(ROOT, variant["later_aas_witness"])
    assert "Ratio," in aas and "provinciae," in aas
    assert registered["latin_text"].replace("Ratio ,", "Ratio,").replace("provinciale,", "provinciae,") == aas
    assert "confirmed by the Holy See" in registered["english_text"]
    assert registered["legislative_applicability"] == "not_certified"


def test_version_scoped_source_annotation_rejects_english_from_other_version(rows):
    working = copy.deepcopy(list(rows.values()))
    target = next(row for row in working if row["stable_id"] == "CIC:242:p1@CIC:242:p1:competentias_2022")
    target["english_text"] = target["english_text"].replace("confirmed", "approved")
    with pytest.raises(ValueError, match="registered bilingual witness mismatch"):
        attach_book2_source_supplements(ROOT, working)
