"""Verify an exact clause assembled from adjacent normalized AAS page slices."""
from __future__ import annotations

import hashlib
from pathlib import Path

import pymupdf

try:
    from book6_1983_witnesses import normalize_fragment
except ModuleNotFoundError:
    from tools.book6_1983_witnesses import normalize_fragment

COORDINATE = "normalized_pdf_page_text_joined"
JOIN_RULE = "join_ordered_adjacent_page_slices_with_single_space"
SOURCE_URL = "https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf"


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_joined_page_texts(witness: dict, clause: str, page_texts: dict[int, str]) -> bool:
    """Verify every exact slice, adjacency, order, join rule and combined hash."""
    if (witness.get("coordinate") != COORDINATE
            or witness.get("join_rule") != JOIN_RULE
            or witness.get("source_url") != SOURCE_URL
            or witness.get("clause_text_sha256") != digest(clause)):
        return False
    slices = witness.get("slices")
    if not isinstance(slices, list) or len(slices) < 2:
        return False
    selected = []
    previous_page = None
    for item in slices:
        if not isinstance(item, dict) or item.get("coordinate") != "normalized_pdf_page_text":
            return False
        page = item.get("page_zero_based")
        start, end = item.get("start"), item.get("end")
        if (type(page) is not int or type(start) is not int or type(end) is not int
                or page not in page_texts or not 0 <= start < end <= len(page_texts[page])):
            return False
        if previous_page is not None and page != previous_page + 1:
            return False
        previous_page = page
        text = page_texts[page]
        part = text[start:end]
        excluded_prefix = item.get("excluded_page_header")
        if excluded_prefix is not None and text[:start] != excluded_prefix:
            return False
        if (digest(text) != item.get("page_text_sha256")
                or part != item.get("text")
                or digest(part) != item.get("clause_text_sha256")):
            return False
        selected.append(part)
    return " ".join(selected) == clause and digest(" ".join(selected)) == witness.get("clause_text_sha256")


def verify_joined_aas_witness(witness: dict, clause: str, pdf_path: Path) -> bool:
    """Verify the PDF byte lock and each referenced normalized page slice."""
    if (witness.get("source_url") != SOURCE_URL or not pdf_path.is_file()
            or hashlib.sha256(pdf_path.read_bytes()).hexdigest() != witness.get("source_sha256")):
        return False
    slices = witness.get("slices")
    if not isinstance(slices, list):
        return False
    pages_needed = {item.get("page_zero_based") for item in slices if isinstance(item, dict)}
    if len(pages_needed) != len(slices) or any(type(p) is not int for p in pages_needed):
        return False
    with pymupdf.open(pdf_path) as document:
        if any(page < 0 or page >= len(document) for page in pages_needed):
            return False
        page_texts = {page: normalize_fragment(document[page].get_text()) for page in pages_needed}
    return verify_joined_page_texts(witness, clause, page_texts)
