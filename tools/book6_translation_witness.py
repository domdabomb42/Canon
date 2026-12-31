"""Reproduce hash-guarded historical clips and exact revised source spans."""

from __future__ import annotations

import hashlib
from pathlib import Path

import pymupdf

from book6_1983_witnesses import normalize_fragment


HISTORICAL_ITEM_MARKERS = {
    "CIC:1378:p2i1@1983-aas-85cd71a9fcf1": "1°",
    "CIC:1378:p2i2@1983-aas-85cd71a9fcf1": "2°",
}


def digest(value: str | bytes) -> str:
    if isinstance(value, str):
        value = value.encode("utf-8")
    return hashlib.sha256(value).hexdigest()


def normalize_historical_translation(raw_text: str, stable_id: str, marker: str | None = None) -> str:
    """Remove a verified printed enumeration marker from its item's clause text."""
    expected_marker = HISTORICAL_ITEM_MARKERS.get(stable_id)
    if marker != expected_marker:
        raise ValueError(f"Unexpected historical translation marker for {stable_id}")
    text = normalize_fragment(raw_text)
    if marker is None:
        return text
    prefix = marker + " "
    if not text.startswith(prefix):
        raise ValueError(f"Historical translation marker absent from exact clip for {stable_id}")
    return text.removeprefix(prefix)


def _checked_pdf(root: Path, witness: dict) -> pymupdf.Document:
    source = (root / witness["source_path"]).read_bytes()
    if digest(source) != witness["source_sha256"]:
        raise ValueError(f"Translation source PDF hash changed: {witness['source_path']}")
    return pymupdf.open(stream=source, filetype="pdf")


def verify_historical_translation(root: Path, entry: dict) -> str:
    """Verify a candidate registry entry against the locked historical English PDF."""
    stable_id = entry["stable_id"]
    with _checked_pdf(root, entry) as pdf:
        page = pdf[entry["page_zero_based"]]
        clip = pymupdf.Rect(entry["clause_bbox"])
        if not page.rect.contains(clip) or clip.x0 < page.rect.width / 2:
            raise ValueError(f"Historical translation clip leaves the 1983 comparison column for {stable_id}")
        raw = page.get_text(clip=clip, sort=False)
    if raw != entry["raw_text"] or digest(raw) != entry["raw_text_sha256"]:
        raise ValueError(f"Historical translation raw clip changed for {stable_id}")
    text = normalize_historical_translation(raw, stable_id, entry.get("structural_prefix"))
    if text != entry["text"] or digest(text) != entry["text_sha256"]:
        raise ValueError(f"Historical translation normalized text changed for {stable_id}")
    return text


def verify_normalized_source_spans(root: Path, witness: dict) -> str:
    """Verify and join consecutive source slices after the registered page transformation."""
    parts = []
    with _checked_pdf(root, witness) as pdf:
        for span in witness["spans"]:
            page = pdf[span["page_zero_based"]]
            page_text = normalize_fragment(page.get_text(sort=False))
            start, end = span["start"], span["end"]
            if not (0 <= start < end <= len(page_text)):
                raise ValueError("Source span outside normalized PDF page")
            text = page_text[start:end]
            if digest(page_text) != span["page_text_sha256"] or digest(text) != span["text_sha256"]:
                raise ValueError("Normalized PDF page or source slice hash changed")
            parts.append(text)
    text = " ".join(parts)
    if text != witness["text"] or digest(text) != witness["text_sha256"]:
        raise ValueError("Joined normalized source text changed")
    return text
