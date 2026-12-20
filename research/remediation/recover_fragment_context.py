#!/usr/bin/env python3
"""Recover exact surrounding source context for the original Stage 4 fragment rows.

The output is a source-evidence aid. It does not assign PASS or certify legal
meaning, translation alignment, or law-in-force status.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

import pymupdf
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from tools.source_parser import normalize

OUT = ROOT / "research/remediation/fragment-context-review.json"
AAS_PATH = ROOT / "data/editions/book6_1983_aas.pdf"
AAS_RANGE = range(257, 273)
SAMPLE_IDS = {
    "CIC:463:p1@archive-be259afe3e25",
    "CIC:1400:p1@archive-7eb4bdf06c28",
    "CIC:1333:p1@1983-aas-85cd71a9fcf1",
    "CIC:1672:maini1@archive-7eb4bdf06c28",
    "CIC:1405:p1i2@archive-7eb4bdf06c28",
    "CIC:1405:p1i1@archive-7eb4bdf06c28",
    "CIC:1512:maini1@archive-7eb4bdf06c28",
    "CIC:443:p1i3@archive-be259afe3e25",
    "CIC:1572:maini1@archive-7eb4bdf06c28",
    "CIC:1331:p1@1983-aas-85cd71a9fcf1",
    "CIC:1125:maini3@archive-853b93dd0ad7",
    "CIC:1144:p1i1@archive-853b93dd0ad7",
    "CIC:1324:p1i10@1983-aas-85cd71a9fcf1",
    "CIC:1355:p1i1@1983-aas-85cd71a9fcf1",
}


def digest(value: bytes | str) -> str:
    if isinstance(value, str):
        value = value.encode("utf-8")
    return hashlib.sha256(value).hexdigest()


def coverage_rows() -> dict[str, dict]:
    rows: dict[str, dict] = {}
    paths = ["review/stage4/coverage.json"] + [
        f"review/stage4/book{book}-coverage.json" for book in range(2, 8)
    ]
    for relative in paths:
        data = json.loads((ROOT / relative).read_text(encoding="utf-8"))
        for row in data.get("provisions", []):
            stable_id = row.get("stable_id")
            if stable_id:
                rows[stable_id] = row
    return rows


def html_context(row: dict, source: dict) -> dict:
    witness = row["source_witness"]
    raw_path = ROOT / source["cache"]
    raw = raw_path.read_bytes()
    if digest(raw) != witness["source_sha256"]:
        raise ValueError(f"Locked HTML source hash mismatch: {row['sample_id']}")
    page = normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"),
                                  "html.parser").get_text(" ", strip=True))
    start, end = witness["start"], witness["end"]
    clause = page[start:end]
    clause_hash = digest(clause)
    if clause_hash != witness["clause_text_sha256"]:
        raise ValueError(f"Exact HTML clause hash mismatch: {row['sample_id']}")
    parent = witness.get("containing_canon_span", {})
    context_start, context_end = parent.get("start"), parent.get("end")
    if not isinstance(context_start, int) or not isinstance(context_end, int):
        raise ValueError(f"Missing containing canon span: {row['sample_id']}")
    context = page[context_start:context_end]
    if not context_start <= start < end <= context_end:
        raise ValueError(f"Clause falls outside parent span: {row['sample_id']}")
    return {
        "source_format": "locked_normalized_vatican_html",
        "source_cache": source["cache"],
        "source_url": witness["source_url"],
        "source_sha256": witness["source_sha256"],
        "clause_coordinate": witness["coordinate"],
        "clause_start": start,
        "clause_end": end,
        "clause_sha256": clause_hash,
        "context_coordinate": witness["coordinate"],
        "context_start": context_start,
        "context_end": context_end,
        "context_sha256": digest(context),
        "context_text": context,
    }


def pdf_context(row: dict) -> dict:
    witness = row["source_witness"]
    raw = AAS_PATH.read_bytes()
    if digest(raw) != witness["source_sha256"]:
        raise ValueError(f"Locked AAS source hash mismatch: {row['sample_id']}")
    pdf = pymupdf.open(stream=raw, filetype="pdf")
    text = "".join(pdf[page].get_text() + "\n" for page in AAS_RANGE)
    start, end = witness["ocr_clause_start"], witness["ocr_clause_end"]
    clause = text[start:end]
    if digest(clause) != witness["ocr_clause_fragment_sha256"]:
        raise ValueError(f"AAS OCR slice hash mismatch: {row['sample_id']}")
    if digest(row["latin_text"]) != witness["clause_text_sha256"]:
        raise ValueError(f"Normalized AAS clause hash mismatch: {row['sample_id']}")
    padding = 350
    context_start, context_end = max(0, start - padding), min(len(text), end + padding)
    context = text[context_start:context_end]
    return {
        "source_format": "locked_1983_AAS_PyMuPDF_OCR",
        "source_cache": "data/editions/book6_1983_aas.pdf",
        "source_url": witness["source_url"],
        "source_sha256": witness["source_sha256"],
        "pdf_page_start_zero_based": witness["pdf_page_start_zero_based"],
        "clause_coordinate": witness["ocr_text_coordinate"],
        "clause_start": start,
        "clause_end": end,
        "ocr_clause_fragment_sha256": digest(clause),
        "normalized_clause_sha256": witness["clause_text_sha256"],
        "context_coordinate": witness["ocr_text_coordinate"],
        "context_start": context_start,
        "context_end": context_end,
        "context_sha256": digest(context),
        "context_text": context,
        "independent_visual_transcription": False,
    }


def build() -> dict:
    register = json.loads((ROOT / "research/remediation/registry.json").read_text(encoding="utf-8"))
    sample_rows = {row["sample_id"]: row for row in register["items"]
                   if row.get("stage") == 4 and row.get("sample_id") in SAMPLE_IDS}
    if set(sample_rows) != SAMPLE_IDS:
        raise ValueError(f"Fragment sample mismatch: missing={sorted(SAMPLE_IDS - set(sample_rows))}")
    sources = {row["sha256"]: row for row in json.loads(
        (ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))}
    coverage = coverage_rows()
    records = []
    for stable_id in sorted(SAMPLE_IDS):
        sample = sample_rows[stable_id]
        witness = sample["source_witness"]
        clause = coverage.get(stable_id)
        if not clause:
            raise ValueError(f"No current exact Stage 4 row for {stable_id}")
        if "pdf_page_start_zero_based" in witness:
            context = pdf_context(clause)
            evidence_status = "locked_pdf_ocr_clause_and_context_hashes_verified"
        else:
            source = sources.get(witness["source_sha256"])
            if not source:
                raise ValueError(f"No locked HTML source record for {stable_id}")
            context = html_context({**sample, "source_witness": witness}, source)
            evidence_status = "locked_html_clause_and_containing_canon_hashes_verified"
        records.append({
            "registry_id": sample["registry_id"],
            "stable_id": stable_id,
            "canon": sample["canon"],
            "clause": sample["provision"],
            "prior_baseline_score": sample["baseline_score"],
            "prior_root_cause_class": sample["root_cause_class"],
            "source_context_evidence_status": evidence_status,
            "exact_clause_text": clause.get("latin_text"),
            "exact_clause_hash": witness.get("clause_text_sha256"),
            "lean_module": clause.get("lean_module"),
            "lean_declarations": clause.get("lean_declarations", []),
            "proved_theorem_declarations": clause.get("proved_theorem_declarations", []),
            **context,
            "legal_interpretation_certified": False,
            "law_in_force_certified": False,
        })
    return {
        "schema_version": 1,
        "generated_by": "research/remediation/recover_fragment_context.py",
        "scope": "14 original Stage 4 sample rows previously marked source_fragment_context_missing",
        "immutable_baseline_path": "research/spot-check/",
        "contextual_review_is_not_legal_certification": True,
        "record_count": len(records),
        "records": records,
    }


if __name__ == "__main__":
    result = build()
    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"records": result["record_count"],
                      "html": sum(x["source_format"] == "locked_normalized_vatican_html"
                                  for x in result["records"]),
                      "aas": sum(x["source_format"] == "locked_1983_AAS_PyMuPDF_OCR"
                                 for x in result["records"]),
                      "legal_interpretation_certified": False,
                      "law_in_force_certified": False}, indent=2))
