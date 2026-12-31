"""Verify a clause that continues over two consecutive normalized AAS pages."""
from __future__ import annotations

import hashlib
from pathlib import Path

import pymupdf

from book6_1983_witnesses import SOURCE_SHA256, SOURCE_URL, normalize_fragment


COORDINATE = "normalized_pdf_page_text_joined"
JOIN_RULE = "join_ordered_adjacent_page_slices_with_single_space"


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_joined_aas_witness(witness: dict, latin: str, pdf_path: Path) -> bool:
    """Check exact consecutive slices, the recorded header exclusion and joined text."""
    if (witness.get("coordinate") != COORDINATE or witness.get("join_rule") != JOIN_RULE
            or witness.get("source_url") != SOURCE_URL or witness.get("source_sha256") != SOURCE_SHA256
            or witness.get("clause_text_sha256") != digest(latin)):
        return False
    if not pdf_path.is_file() or hashlib.sha256(pdf_path.read_bytes()).hexdigest() != SOURCE_SHA256:
        return False
    slices = witness.get("slices")
    if not isinstance(slices, list) or len(slices) != 2 or any(not isinstance(item, dict) for item in slices):
        return False
    first, second = slices
    first_page = first.get("page_zero_based")
    second_page = second.get("page_zero_based")
    if (not isinstance(first_page, int) or not isinstance(second_page, int)
            or second_page != first_page + 1):
        return False

    parts = []
    with pymupdf.open(pdf_path) as pdf:
        for item in slices:
            page, start, end = item.get("page_zero_based"), item.get("start"), item.get("end")
            if (item.get("coordinate") != "normalized_pdf_page_text" or not 0 <= page < len(pdf)
                    or not isinstance(start, int) or not isinstance(end, int)):
                return False
            page_text = normalize_fragment(pdf[page].get_text())
            if (not 0 <= start < end <= len(page_text) or digest(page_text) != item.get("page_text_sha256")
                    or page_text[start:end] != item.get("text")
                    or digest(page_text[start:end]) != item.get("clause_text_sha256")):
                return False
            if item is first and end != len(page_text):
                return False
            if item is second and page_text[:start] != item.get("excluded_page_header"):
                return False
            parts.append(page_text[start:end])
    return " ".join(parts) == latin
