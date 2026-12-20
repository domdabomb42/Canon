"""Register a coordinator-visually-reviewed AAS OCR correction to a pinned web clause."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

import pymupdf

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from book6_1983_witnesses import normalize_fragment


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("canon", type=int)
    parser.add_argument("clause")
    parser.add_argument("page", type=int, help="zero-based page of locked AAS OCR PDF")
    parser.add_argument("observed")
    parser.add_argument("editorial_reading")
    parser.add_argument("--note", required=True, help="Coordinator's visual/source comparison and precise limits")
    args = parser.parse_args()
    inventory = json.loads((HERE / "inventory.json").read_text(encoding="utf-8"))
    rows = [r for r in inventory["provisions"] if r["canon"] == args.canon and r["clause"] == args.clause
            and (r["stable_id"].endswith("@reconciled") or "@archive-" in r["stable_id"])]
    if len(rows) != 1:
        raise ValueError("Expected a unique frozen archived web clause")
    row = rows[0]
    raw = row["latin_text"]
    if raw.count(args.observed) != 1:
        raise ValueError("Observed text does not occur exactly once in the frozen raw clause")
    amended = raw.replace(args.observed, args.editorial_reading, 1)
    pdf_path = ROOT / "data/editions/book6_1983_aas.pdf"
    pdf_hash = digest(pdf_path.read_bytes())
    if pdf_hash != "85cd71a9fcf1086ec348e345201f2541cb47289ce5e7ff4a63b9da0b8a2543e3":
        raise ValueError("Unexpected AAS PDF bytes")
    with pymupdf.open(pdf_path) as pdf:
        page = normalize_fragment(pdf[args.page].get_text())
    # Print spacing before punctuation can differ from the normalized HTML.
    # Require a unique exact-word reading while retaining actual PDF spacing.
    pattern = re.escape(amended)
    pattern = re.sub(r"(\\ )?([;:,])", lambda m: r"\s*" + m[2], pattern)
    matches = list(re.finditer(pattern, page))
    if len(matches) != 1:
        raise ValueError(f"Expected one amended clause on PDF page; found {len(matches)}")
    match = matches[0]
    latin = match.group()
    source = row.get("source_witness") or {}
    translation = row.get("translation_witness") or {}
    book = "I II III IV V VI VII".split()[row["book"] - 1]
    web_url = source.get("source_url") or f"https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liber{book}_la.html"
    english_url = translation.get("source_url")
    if not english_url:
        index = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        for record in index:
            interval = re.search(r"cann(\d+)-(\d+)_en\.html", record["url"])
            if interval and int(interval[1]) <= args.canon <= int(interval[2]):
                english_url = record["url"]
                break
    correction_id = f"WEB-{args.canon}-{args.clause.upper()}"
    aas_url = "https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf"
    coordinates = {
        "source_url": aas_url, "source_sha256": pdf_hash, "coordinate": "normalized_pdf_page_text",
        "page_zero_based": args.page, "page_text_sha256": digest(page.encode()),
        "start": match.start(), "end": match.end(), "clause_text_sha256": digest(latin.encode()),
    }
    record = {
        "id": correction_id, "canon": str(args.canon), "provision": args.clause, "language": "latin",
        "observed": args.observed, "editorial_reading": args.editorial_reading,
        "web_source": web_url, "controlling_witness": aas_url,
        "controlling_witness_location": f"printed page {args.page - 30}, PDF page index {args.page}",
        "controlling_witness_sha256": pdf_hash, "corroborating_witness": english_url,
        "status": "vatican_aas_ocr_pdf_rendered_text_agent_collated_twice_raw_html_preserved",
        "review_limit": args.note + " Physical print transcription, current applicability and qualified interpretation remain unresolved.",
        "controlling_witness_latin_text": latin, "controlling_witness_coordinates": coordinates,
    }
    registry_path = ROOT / "data/source_corrections.json"
    registry = json.loads(registry_path.read_text(encoding="utf-8"))
    if any(existing["id"] == correction_id for existing in registry["corrections"]):
        raise ValueError("Correction already registered")
    registry["corrections"].append(record)
    registry_path.write_text(json.dumps(registry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
