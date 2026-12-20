"""Verify a clause crossing PDF pages against exact, separately hashed slices."""
from __future__ import annotations

import hashlib
from pathlib import Path

import pymupdf

from book6_1983_witnesses import normalize_fragment

COORDINATE = "normalized_pdf_page_text_slices"


def digest(value: str | bytes) -> str:
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def verify_pdf_slices(witness: dict, latin: str, pdf_path: Path) -> bool:
    if (witness.get("coordinate") != COORDINATE or witness.get("join_rule") != "single_space"
            or not pdf_path.is_file() or digest(pdf_path.read_bytes()) != witness.get("source_sha256")
            or witness.get("clause_text_sha256") != digest(latin)):
        return False
    slices = witness.get("slices")
    if not isinstance(slices, list) or len(slices) < 2:
        return False
    parts = []
    with pymupdf.open(pdf_path) as pdf:
        previous_page = -1
        for item in slices:
            page, start, end = item.get("page_zero_based"), item.get("start"), item.get("end")
            if (not isinstance(page, int) or not previous_page < page < len(pdf)
                    or not isinstance(start, int) or not isinstance(end, int)):
                return False
            previous_page = page
            page_text = normalize_fragment(pdf[page].get_text())
            if (digest(page_text) != item.get("page_text_sha256")
                    or not 0 <= start < end <= len(page_text)):
                return False
            part = page_text[start:end]
            if part != item.get("text") or digest(part) != item.get("text_sha256"):
                return False
            parts.append(part)
    return " ".join(parts) == latin
