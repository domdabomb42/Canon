"""Verify a clause reconstructed from exact AAS text and a published erratum."""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

import pymupdf

from book6_1983_witnesses import SOURCE_SHA256, SOURCE_URL, normalize_fragment


COORDINATE = "official_erratum_composite"
JOIN_RULE = "replace_original_reading_with_official_erratum_and_normalize_punctuation_spacing"


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_composite_aas_witness(witness: dict, latin: str, pdf_path: Path) -> bool:
    """Check both component slices, the explicit substitution and composed hash."""
    if (witness.get("coordinate") != COORDINATE or witness.get("join_rule") != JOIN_RULE
            or witness.get("source_url") != SOURCE_URL or witness.get("source_sha256") != SOURCE_SHA256
            or witness.get("clause_text_sha256") != digest(latin)):
        return False
    if not pdf_path.is_file() or hashlib.sha256(pdf_path.read_bytes()).hexdigest() != SOURCE_SHA256:
        return False
    slices = witness.get("slices")
    if not isinstance(slices, list) or len(slices) != 2:
        return False
    original, erratum = slices
    if (original.get("role") != "original_clause" or erratum.get("role") != "published_erratum"
            or original.get("coordinate") != "normalized_pdf_page_text"
            or erratum.get("coordinate") != "raw_sorted_PyMuPDF_page_text"):
        return False
    with pymupdf.open(pdf_path) as pdf:
        for item in slices:
            page, start, end = item.get("page_zero_based"), item.get("start"), item.get("end")
            if not isinstance(page, int) or not 0 <= page < len(pdf):
                return False
            page_text = (normalize_fragment(pdf[page].get_text()) if item is original
                         else pdf[page].get_text(sort=True))
            if (not isinstance(start, int) or not isinstance(end, int) or not 0 <= start < end <= len(page_text)
                    or digest(page_text) != item.get("page_text_sha256")
                    or page_text[start:end] != item.get("text")
                    or digest(page_text[start:end]) != item.get("clause_text_sha256")):
                return False
    replacements = witness.get("replacements")
    if replacements is None:
        replacements = [{
            "replacement_from": witness.get("replacement_from"),
            "replacement_to": witness.get("replacement_to"),
        }]
    elif "replacement_from" in witness or "replacement_to" in witness:
        return False
    if not isinstance(replacements, list) or not replacements:
        return False

    # A published ellipsis can identify several disjoint replacement fragments.
    # Match each exact fragment in order after only line-wrap/space normalization,
    # retaining and hashing the unmodified original and erratum slices above.
    original_text = original["text"]
    normalized_erratum = normalize_fragment(erratum["text"])
    original_cursor = 0
    erratum_cursor = 0
    composed_parts = []
    for replacement in replacements:
        if not isinstance(replacement, dict):
            return False
        old = replacement.get("replacement_from")
        new = replacement.get("replacement_to")
        if not isinstance(old, str) or not old or not isinstance(new, str) or not new:
            return False
        if original_text.count(old) != 1:
            return False
        old_start = original_text.find(old, original_cursor)
        new_start = normalized_erratum.find(new, erratum_cursor)
        if old_start < 0 or new_start < 0:
            return False
        composed_parts.extend((original_text[original_cursor:old_start], new))
        original_cursor = old_start + len(old)
        erratum_cursor = new_start + len(new)
    composed_parts.append(original_text[original_cursor:])
    composed = re.sub(r" +(?=[;:,])", "", "".join(composed_parts))
    return composed == latin
