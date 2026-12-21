"""Source witness regressions for worker 1 batch 007."""
import copy
import hashlib
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from alternate_english_witness import metadata_for, REGISTRY_PATH, verify_witness
from book6_1983_witnesses import normalize_fragment

SOURCES = ROOT / "review/audit/comprehensive-semantic/worker-1/supplemental-sources"

def digest(value):
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()

def read(path):
    return json.loads(path.read_text(encoding="utf-8"))

@pytest.fixture(scope="module")
def coverage():
    return {r.get("stable_id") or f'CIC:{r["canon"]}:{r["clause"]}@reconciled': r
            for r in read(ROOT / "review/stage4/coverage.json")["provisions"]}

def test_archive_and_exact_aas_ocr_corrections(coverage):
    rows = read(SOURCES / "batch-007-proposed-source-registry-delta.json")["corrections"]
    import pymupdf
    path = ROOT / "data/editions/book6_1983_aas.pdf"
    if not path.exists():
        pytest.skip("locked AAS cache unavailable")
    with pymupdf.open(path) as pdf:
        for correction in rows:
            coordinates = correction["controlling_witness_coordinates"]
            assert digest(path.read_bytes()) == coordinates["source_sha256"]
            identity = f'CIC:{correction["canon"]}:{correction["provision"]}@reconciled'
            row = coverage[identity]
            assert row["source_correction_id"] == correction["id"]
            assert correction["observed"] in row["source_anomaly"]["archive_latin_text"]
            assert row["source_witness"] == coordinates
            assert digest(row["latin_text"]) == coordinates["clause_text_sha256"]
            if coordinates["coordinate"] == "normalized_pdf_page_text_slices":
                assert coordinates["join_rule"] == "single_space"
                parts = []
                for span in coordinates["slices"]:
                    text = normalize_fragment(pdf[span["page_zero_based"]].get_text())
                    assert digest(text) == span["page_text_sha256"]
                    actual = text[span["start"]:span["end"]]
                    assert actual == span["text"]
                    assert digest(actual) == span["text_sha256"]
                    parts.append(actual)
                assert " ".join(parts) == row["latin_text"]
                assert digest(row["latin_text"].replace("auctori- tate", "auctoritate")) == correction["editorial_pdf_dehyphenation"]["dehyphenated_text_sha256"]
            else:
                text = normalize_fragment(pdf[coordinates["page_zero_based"]].get_text())
                assert digest(text) == coordinates["page_text_sha256"]
                assert text[coordinates["start"]:coordinates["end"]] == row["latin_text"]
    assert "officium" in coverage["CIC:178:main@reconciled"]["source_anomaly"]["archive_latin_text"]
    assert "oflicium" in coverage["CIC:178:main@reconciled"]["latin_text"]

def test_official_erratum_174_p3(coverage):
    row = coverage["CIC:174:p3@reconciled"]
    erratum = read(SOURCES / "batch-007-proposed-source-registry-delta.json")["official_errata_witnesses"][0]
    assert row["official_erratum_witness"] == erratum
    assert not erratum["current_law_certified"]
    path = ROOT / "data/editions/book6_1983_aas.pdf"
    if not path.exists():
        pytest.skip("locked AAS cache unavailable")
    import pymupdf
    with pymupdf.open(path) as pdf:
        for field in ("original_text", "erratum"):
            span = erratum[field]
            raw = pdf[span["page_zero_based"]].get_text()
            text = normalize_fragment(raw) if span["coordinate"] == "normalized_pdf_page_text" else raw
            assert digest(text) == span["page_text_sha256"]
            assert text[span["start"]:span["end"]] == span["text"]
            assert digest(span["text"]) == span["clause_text_sha256"]
    assert erratum["original_reading"] in erratum["original_text"]["text"]
    assert erratum["corrected_reading"] == erratum["erratum"]["text"]

@pytest.mark.parametrize("identity", ["CIC:177:p2@reconciled", "CIC:182:p2@reconciled", "CIC:188:main@reconciled"])
def test_professional_translation_exact_slice_and_tamper(coverage, identity):
    source = read(ROOT / REGISTRY_PATH)
    row = coverage[identity]
    witness = row["alternate_english_witness"]
    assert witness == metadata_for(source, identity)
    assert row["translation_semantic_discrepancy"]["controlling_witness"] == "Latin"
    if not (ROOT / source["cache_path"]).exists():
        pytest.skip("locked professional English cache unavailable")
    assert verify_witness(ROOT, identity, witness)[0]
    bad = copy.deepcopy(witness)
    bad["slices"][0]["start"] += 1
    assert not verify_witness(ROOT, identity, bad)[0]

def test_french_173_scope_witness(coverage):
    from bs4 import BeautifulSoup
    source = read(SOURCES / "vatican-french-canon173.json")
    identity = "CIC:173:p3@reconciled"
    assert coverage[identity]["translation_semantic_discrepancy"]["corroborating_translation_witness"] == source
    path = ROOT / source["cache_path"]
    if not path.exists():
        pytest.skip("locked Vatican French cache unavailable")
    raw = path.read_bytes()
    assert digest(raw) == source["source_sha256"]
    text = " ".join(BeautifulSoup(raw.decode(source["encoding"]), "html.parser").get_text(" ", strip=True).split())
    assert digest(text) == source["page_text_sha256"]
    span = source["slices_by_stable_id"][identity][0]
    excerpt = text[span["start"]:span["end"]]
    assert digest(excerpt) == span["clause_text_sha256"]
    assert "votants" in excerpt

def test_ofm_particular_counting_evidence_lock():
    source = read(SOURCES / "ofm-c181-counting.json")
    path = ROOT / source["cache_path"]
    assert "particular" in source["classification"]
    if not path.exists():
        pytest.skip("locked OFM particular statute PDF unavailable")
    import pymupdf
    assert digest(path.read_bytes()) == source["source_sha256"]
    with pymupdf.open(path) as pdf:
        text = " ".join(pdf[source["page_index"]].get_text(sort=True).split())
    assert digest(text) == source["page_sha256"]
    for span in source["slices"]:
        assert digest(text[span["start"]:span["end"]]) == span["sha256"]
    assert "two thirds of the valid votes" in text

def test_archived_triage_row_schema_correction():
    root = SOURCES.parent
    note = read(root / "unresolved_triage.schema-corrections.json")
    original = (root / note["original_archive"]).read_bytes()
    current = (root / "unresolved_triage.jsonl").read_bytes().splitlines(keepends=True)[note["history_line_one_based"] - 1]
    assert digest(original) == note["original_line_sha256"]
    assert digest(current) == note["corrected_history_line_sha256"]
    before, after = json.loads(original), json.loads(current)
    next(item for item in before["issues"] if item["category"] == "CATEGORY_2")["issue_id"] = note["new_issue_id"]
    assert before == after
    assert len({i["issue_id"] for i in after["issues"]}) == len(after["issues"])


def test_c189_historical_and_professional_timing_witnesses():
    source = read(SOURCES / "c189-acceptance-effect-evidence.json")
    import pymupdf
    for entry in (source["historical"], source["morrisey"]):
        path = ROOT / entry["cache_path"]
        if not path.exists():
            pytest.skip("locked supplemental source cache unavailable")
        assert digest(path.read_bytes()) == entry["sha256"]
        sort = entry["coordinate"] == "normalized_pymupdf_sorted_page_text"
        with pymupdf.open(path) as pdf:
            text = " ".join(pdf[entry["page_index"]].get_text(sort=sort).split())
        assert digest(text) == entry["page_sha256"]
        assert digest(text[entry["start"]:entry["end"]]) == entry["slice_sha256"]
    assert source["classification"] == "historical_and_professional_interpretive_evidence_not_applicability_certification"
