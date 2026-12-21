"""Hash-locked clause and interpretation witnesses for worker 1 batch 008."""
import copy
import hashlib
import json
from pathlib import Path
import sys

import pymupdf
import pytest
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from alternate_english_witness import metadata_for, REGISTRY_PATH, verify_witness
from book6_1983_witnesses import normalize_fragment

SOURCES = ROOT / "review/audit/comprehensive-semantic/worker-1/supplemental-sources"
AAS = ROOT / "data/editions/book6_1983_aas.pdf"


def digest(value):
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def receipts():
    path = SOURCES.parent / "assessments.jsonl"
    return {(str(r["canon"]), r["clause"]): r for r in
            (json.loads(line) for line in path.read_text(encoding="utf-8").splitlines())}


def require_cache(path):
    if not path.exists():
        pytest.skip(f"Locked source unavailable: {path.name}")
    return path.read_bytes()


def verify_pdf_span(pdf, span, expected=None):
    text = pdf[span["page_zero_based"]].get_text()
    if span["coordinate"] == "normalized_pdf_page_text":
        text = normalize_fragment(text)
    assert digest(text) == span["page_text_sha256"]
    excerpt = text[span["start"]:span["end"]]
    assert digest(excerpt) == span.get("clause_text_sha256", span.get("slice_sha256"))
    if expected is not None:
        assert excerpt == expected


def test_source_registry_proposal_exact_spans():
    delta = read(SOURCES / "batch-008-proposed-source-registry-delta.json")
    raw = require_cache(AAS)
    rows = receipts()
    with pymupdf.open(AAS) as pdf:
        for correction in delta["corrections"]:
            scope = (str(correction["canon"]), correction["provision"])
            row = rows[scope]
            assert correction["observed"] in row["latin_evidence"]["exact_span"]
            assert correction["editorial_reading"] in correction["controlling_witness_latin_text"]
            assert digest(raw) == correction["controlling_witness_sha256"]
            verify_pdf_span(pdf, correction["controlling_witness_coordinates"],
                            correction["controlling_witness_latin_text"])
        for erratum in delta["official_errata_witnesses"]:
            assert digest(raw) == erratum["source_sha256"]
            assert not erratum["current_law_certified"]
            verify_pdf_span(pdf, erratum["original_text"], erratum["original_text"]["text"])
            verify_pdf_span(pdf, erratum["erratum"], erratum["corrected_reading"])
            assert erratum["original_reading"] in erratum["original_text"]["text"]
            scope = (str(erratum["canon"]), erratum["provision"])
            assert erratum["corrected_reading"] in rows[scope]["latin_evidence"]["exact_span"]


def check_supplemental(source):
    path = ROOT / source["cache_path"]
    raw = require_cache(path)
    assert digest(raw) == source["source_sha256"]
    if source["coordinate"] == "normalized_pymupdf_sorted_page_text":
        with pymupdf.open(path) as pdf:
            text = " ".join(pdf[source["page_index"]].get_text(sort=True).split())
    else:
        text = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
    assert digest(text) == source["page_text_sha256"]
    for span in source.get("slices", [source]):
        assert digest(text[span["start"]:span["end"]]) == span["slice_sha256"]


@pytest.mark.parametrize("key", ["bianchi", "marchetti", "historical_1917", "historical_1922_reply"])
def test_c203_calendar_interpretive_source_lock(key):
    meta = read(SOURCES / "c203p2-interpretive-evidence.json")
    check_supplemental(meta[key])


def test_c203_controlling_aas():
    meta = read(SOURCES / "c203p2-interpretive-evidence.json")["controlling_aas"]
    assert digest(require_cache(AAS)) == meta["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        verify_pdf_span(pdf, meta)


@pytest.mark.parametrize("key", ["commission", "professional_commentary"])
def test_c199n7_interpretive_source_lock(key):
    meta = read(SOURCES / "c199n7-interpretive-evidence.json")
    check_supplemental(meta[key])


def test_c199n7_controlling_latin_and_english_conjunctions():
    meta = read(SOURCES / "c199n7-interpretive-evidence.json")
    for key, relative in (("controlling_latin", "data/raw/2c8c22997ae76945.html"),
                          ("vatican_english", "data/raw/6ead1c122ade7ab2.html")):
        source = meta[key]
        raw = require_cache(ROOT / relative)
        assert digest(raw) == source["source_sha256"]
        text = " ".join(BeautifulSoup(raw.decode("windows-1252", errors="replace"),
                                     "html.parser").get_text(" ", strip=True).split())
        assert digest(text[source["start"]:source["end"]]) == source["slice_sha256"]
    assert meta["controlling_latin"]["conjunction"] == "et"
    assert meta["vatican_english"]["conjunction"] == "or"
    assert digest(require_cache(AAS)) == meta["aas"]["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        verify_pdf_span(pdf, meta["aas"])
    assert meta["aas"]["slice_sha256"] == meta["controlling_latin"]["slice_sha256"]
    registry = read(ROOT / REGISTRY_PATH)
    require_cache(ROOT / registry["cache_path"])
    witness = metadata_for(registry, meta["stable_id"])
    assert verify_witness(ROOT, meta["stable_id"], witness)[0]
    assert meta["cls_gbi_english"]["conjunction"] == "and"
    altered = copy.deepcopy(witness)
    altered["slices"][0]["start"] += 1
    assert not verify_witness(ROOT, meta["stable_id"], altered)[0]
