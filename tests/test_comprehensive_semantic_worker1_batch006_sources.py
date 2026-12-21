"""Worker 1 batch 006 source provenance regressions."""
import copy
import hashlib
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from alternate_english_witness import REGISTRY_PATH, metadata_for, verify_witness
from book6_1983_witnesses import normalize_fragment
from stage4_coverage import controlling_witness_metadata

AUDIT = ROOT / "review/audit/comprehensive-semantic/worker-1"
DELTA_PATH = AUDIT / "supplemental-sources/batch-006-proposed-source-registry-delta.json"


def digest(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


@pytest.fixture(scope="module")
def delta():
    return json.loads(DELTA_PATH.read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def coverage():
    rows = json.loads((ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))["provisions"]
    inventory = json.loads((ROOT / "data/processed/reconciled-candidate-inventory.json").read_text(encoding="utf-8"))["canons"]
    raw = {f"CIC:{canon['id']}:{clause['id']}@reconciled": clause
           for canon in inventory for clause in canon["clauses"]}
    return {identity: {**raw.get(identity, {}), **r}
            for r in rows for identity in [f"CIC:{r['canon']}:{r['clause']}@reconciled"]}


@pytest.fixture(scope="module")
def archive_records():
    return {r["stable_id"]: r for r in map(json.loads, (AUDIT / "assessments.jsonl").read_text(encoding="utf-8").splitlines())}


def test_all_four_corrections_keep_archived_text_and_exact_coordinates(delta, coverage, archive_records):
    for correction in delta["corrections"]:
        identity = f"CIC:{correction['canon']}:{correction['provision']}@reconciled"
        raw = archive_records[identity]["latin_evidence"]["text"]
        expected = correction["controlling_witness_latin_text"]
        coordinates = correction["controlling_witness_coordinates"]
        assert correction["observed"] in raw
        assert correction["editorial_reading"] in expected
        assert digest(expected) == coordinates["clause_text_sha256"]
        row = coverage[identity]
        assert row["latin_text"] == expected
        assert row["source_correction_id"] == correction["id"]
        assert row["source_anomaly"]["archive_latin_text"] == raw
        assert row["source_witness"] == coordinates
        reconciled = controlling_witness_metadata(correction, {
            "latin_text": expected, "raw_latin_text": raw,
            "source_witness": coordinates, "raw_source_witness": {"source_url": correction["web_source"]},
        })
        assert reconciled["source_anomaly"]["archive_latin_text"] == raw
        assert reconciled["source_anomaly"]["archive_source_witness"]["source_url"] == correction["web_source"]


def test_actual_locked_aas_substrings(delta):
    # The AAS original PDF is an ignored, pinned source cache.
    path = ROOT / "data/editions/book6_1983_aas.pdf"
    if not path.exists():
        pytest.skip("locked AAS source cache unavailable")
    import pymupdf
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == delta["corrections"][0]["controlling_witness_sha256"]
    with pymupdf.open(stream=raw, filetype="pdf") as pdf:
        for row in delta["corrections"]:
            span = row["controlling_witness_coordinates"]
            text = normalize_fragment(pdf[span["page_zero_based"]].get_text())
            assert digest(text) == span["page_text_sha256"]
            assert text[span["start"]:span["end"]] == row["controlling_witness_latin_text"]
        for row in delta["official_errata_witnesses"]:
            for key in ("original_text", "erratum"):
                span = row[key]
                text = pdf[span["page_zero_based"]].get_text()
                if span["coordinate"] == "normalized_pdf_page_text":
                    text = normalize_fragment(text)
                assert digest(text) == span["page_text_sha256"]
                assert text[span["start"]:span["end"]] == span["text"]
                assert digest(span["text"]) == span["clause_text_sha256"]


def test_erratum_metadata_distinct_from_already_corrected_archive(delta, coverage, archive_records):
    for erratum in delta["official_errata_witnesses"]:
        identity = f"CIC:{erratum['canon']}:{erratum['provision']}@reconciled"
        row = coverage[identity]
        assert row["official_erratum_witness"]["id"] == erratum["id"]
        assert row["official_erratum_witness"]["current_law_certified"] is False
        assert row["latin_text"] == archive_records[identity]["latin_evidence"]["text"]
        assert "source_correction_id" not in row


@pytest.mark.parametrize("identity", [
    "CIC:10:main@reconciled",
    "CIC:147:main@reconciled", "CIC:158:p1@reconciled", "CIC:161:p2@reconciled",
    "CIC:162:main@reconciled", "CIC:163:main@reconciled", "CIC:171:p1@reconciled",
    "CIC:172:p1i1@reconciled",
])
def test_exact_alternate_professional_translation(identity, coverage, archive_records):
    source = json.loads((ROOT / REGISTRY_PATH).read_text(encoding="utf-8"))
    row = coverage[identity]
    witness = row["alternate_english_witness"]
    assert witness == metadata_for(source, identity)
    assert row["english_text"] == archive_records[identity]["english_evidence"]["text"]
    assert witness["law_in_force_certified"] is False
    assert row["translation_semantic_discrepancy"]["controlling_witness"] == "Latin"
    if not (ROOT / source["cache_path"]).exists():
        pytest.skip("locked professional English PDF unavailable")
    assert verify_witness(ROOT, identity, witness) == (True, "alternate_english_exact_pinned_pdf_slice_verified")
    tampered = copy.deepcopy(witness)
    tampered["slices"][0]["start"] += 1
    assert verify_witness(ROOT, identity, tampered)[0] is False
    assert verify_witness(ROOT, identity + "-other-version", witness)[0] is False


def test_precise_translation_statuses_and_archive_joining(coverage):
    assert coverage["CIC:171:p1@reconciled"]["english_language_status"] == "english_wording_unusable_for_voting_incapacity"
    assert coverage["CIC:172:p1i1@reconciled"]["english_language_status"] == "english_malice_vs_deceit"
    for identity in ("CIC:163:main@reconciled", "CIC:172:p1i1@reconciled"):
        assert coverage[identity]["source_provenance"]["alignment_status"] == "latin_archive_word_spacing_corrected_aas_ocr"
