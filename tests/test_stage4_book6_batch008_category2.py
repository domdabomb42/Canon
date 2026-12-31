"""Exact evidence for the 15 source dispositions carried from worker 3 batch 8."""

from copy import deepcopy
import inspect
import json
from pathlib import Path
import sys

import pymupdf
import pytest

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "review/audit/comprehensive-semantic/worker-3"
sys.path.insert(0, str(ROOT / "tools"))

from book6_1983_witnesses import normalize_fragment
from book6_translation_witness import (
    digest,
    normalize_historical_translation,
    verify_historical_translation,
    verify_normalized_source_spans,
)

PROPOSAL = json.loads((AUDIT / "batch-008-category2-remediation.json").read_bytes())
HISTORICAL = PROPOSAL["historical_registry_additions"]
REVISED = PROPOSAL["revised_translation_qualifications"]


def test_all_and_only_the_open_batch_source_issues_are_addressed_without_credit():
    report = json.loads((AUDIT / "batch-008-report.json").read_bytes())
    issues = {(item["stable_id"], item["issue_id"]) for item in report["triage_open_issues"]
              if item["category"] == "CATEGORY_2"}
    assert len(HISTORICAL) == 10 and len(REVISED) == 5
    assert {(entry["stable_id"], entry["issue_id"]) for entry in HISTORICAL + REVISED} == issues
    assert PROPOSAL["primary_credit_delta"] == 0
    assert PROPOSAL["checkpoint_unchanged"] == 400
    assert PROPOSAL["page_normalization_function_sha256"] == digest(inspect.getsource(normalize_fragment))


@pytest.mark.parametrize("entry", HISTORICAL, ids=lambda entry: entry["stable_id"])
def test_historical_translation_reproduces_exact_comparative_clip(entry):
    assert verify_historical_translation(ROOT, entry) == entry["text"]
    assert entry["stable_id"].endswith("@1983-aas-85cd71a9fcf1")
    prior = entry["prior_worker_collation"]["first_english_clip"]
    if prior:
        with pymupdf.open(ROOT / entry["source_path"]) as pdf:
            original = pdf[entry["page_zero_based"]].get_text(clip=pymupdf.Rect(prior["clause_bbox"]), sort=False)
        assert original == prior["raw_text"] and digest(original) == prior["raw_text_sha256"]
        assert original.startswith("§")
        assert entry["clause_bbox"][0] > prior["clause_bbox"][0]


@pytest.mark.parametrize("entry", HISTORICAL, ids=lambda entry: entry["stable_id"])
def test_shifted_historical_clip_is_rejected(entry):
    wrong = deepcopy(entry)
    wrong["clause_bbox"][1] += 16
    with pytest.raises(ValueError, match="raw clip changed"):
        verify_historical_translation(ROOT, wrong)


def test_item_markers_are_raw_source_but_not_clause_text():
    numbered = [entry for entry in HISTORICAL if "structural_prefix" in entry]
    assert len(numbered) == 2
    for entry in numbered:
        marker = entry["structural_prefix"]
        assert normalize_fragment(entry["raw_text"]).startswith(marker + " ")
        assert not entry["text"].startswith(marker + " ")
        assert normalize_historical_translation(entry["raw_text"], entry["stable_id"], marker) == entry["text"]
        with pytest.raises(ValueError, match="marker absent"):
            normalize_historical_translation(entry["text"], entry["stable_id"], marker)
        with pytest.raises(ValueError, match="Unexpected"):
            normalize_historical_translation(entry["raw_text"], entry["stable_id"], "2°" if marker == "1°" else "1°")
        with pytest.raises(ValueError, match="Unexpected"):
            normalize_historical_translation(entry["raw_text"], "CIC:1378:p2@1983-aas-85cd71a9fcf1", marker)


def test_historical_source_hash_rejects_another_locked_edition():
    wrong = {**HISTORICAL[0], "source_path": "data/raw/instruments/pascite_2021_en.pdf"}
    with pytest.raises(ValueError, match="PDF hash changed"):
        verify_historical_translation(ROOT, wrong)


def test_historical_residual_translation_keeps_scope_difference():
    entry = next(entry for entry in HISTORICAL if entry["stable_id"].startswith("CIC:1379:"))
    diff = entry["translation_difference"]
    assert "praeter casus de quibus in can. 1378" in diff["latin_phrases"]
    assert "In addition to the cases mentioned in can. 1378" in diff["english_phrases"]
    assert entry["source_comparison"]["editorial_correction"]["original_print_verified"] is False


@pytest.mark.parametrize("row", REVISED, ids=lambda row: row["stable_id"])
def test_revised_scope_qualification_replays_latin_translation_and_guide(row):
    latin = verify_normalized_source_spans(ROOT, row["latin_source"])
    english = verify_normalized_source_spans(ROOT, row["english_source"])
    assert verify_normalized_source_spans(ROOT, row["promulgated_latin_corroboration"]) == latin
    assert latin.count(row["latin_phrase"]) == 1
    assert english.count(row["english_phrase"]) == 1
    assert row["revised_official_English_replacement"] is None
    for guide in row["guide_spans"]:
        assert verify_normalized_source_spans(ROOT, guide) == guide["text"]


@pytest.mark.parametrize("row", REVISED, ids=lambda row: row["stable_id"])
def test_shifted_revised_source_spans_are_rejected(row):
    for name in ("latin_source", "english_source", "promulgated_latin_corroboration"):
        evidence = deepcopy(row[name])
        for index, _ in enumerate(evidence["spans"]):
            shifted = deepcopy(evidence)
            shifted["spans"][index]["start"] += 1
            with pytest.raises(ValueError, match="page or source slice hash changed"):
                verify_normalized_source_spans(ROOT, shifted)


def test_reported_omission_and_power_scope_are_preserved_as_source_distinctions():
    by_canon = {row["stable_id"].partition("@")[0]: row for row in REVISED}
    for canon in ("CIC:1376:p2", "CIC:1377:p1", "CIC:1378:p2"):
        row = by_canon[canon]
        assert "iusta poena" in row["latin_phrase"].lower()
        assert "just penalty" not in row["english_source"]["text"].lower()
    capacity = by_canon["CIC:1378:p1"]
    assert "power, office, or function" in capacity["english_source"]["text"]
    assert "function" not in capacity["english_phrase"]
    assert capacity["latin_phrase"] == "non exclusa eorundem privatione"
    assert [span["page_zero_based"] for span in by_canon["CIC:1378:p2"]["promulgated_latin_corroboration"]["spans"]] == [30, 31]
    assert by_canon["CIC:1376:p2"]["separate_category1_disposition"]["git_blob_sha256"]
