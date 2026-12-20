"""Exact coordinate checks for a separately identified professional translation."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

REGISTRY_PATH = Path(
    "review/audit/comprehensive-semantic/worker-1/supplemental-sources/"
    "canon-law-society-english-edition.json"
)


def metadata_for(source: dict, stable_id: str) -> dict:
    """Select only the exact provision/version's independently indexed slices."""
    slices = source.get("slices_by_stable_id", {}).get(stable_id)
    if not slices:
        return {}
    return {
        "stable_id": stable_id,
        "source_id": source["source_id"],
        "classification": source["classification"],
        "edition": source["edition"],
        "source_url": source["source_url"],
        "retrieval_date": source["retrieval_date"],
        "source_sha256": source["source_sha256"],
        "cache_path": source["cache_path"],
        "coordinate": source["coordinate"],
        "slices": slices,
        "law_in_force_certified": False,
        "limits": source["limits"],
    }


def verify_witness(root: Path, stable_id: str, witness: dict) -> tuple[bool, str]:
    """Verify identity, locked PDF bytes, normalized page and each exact slice.

    An unavailable PDF or altered metadata never verifies. The result says
    nothing about legal effect or whether a translation is authoritative.
    """
    registry = root / REGISTRY_PATH
    if not registry.is_file():
        return False, "alternate_english_registry_unavailable"
    source = json.loads(registry.read_text(encoding="utf-8"))
    expected = metadata_for(source, stable_id)
    if not expected or witness != expected:
        return False, "alternate_english_identity_or_metadata_mismatch"
    pdf_path = root / source["cache_path"]
    if not pdf_path.is_file():
        return False, "alternate_english_pdf_unavailable"
    raw = pdf_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != source["source_sha256"]:
        return False, "alternate_english_pdf_hash_mismatch"
    if source["coordinate"] != "normalized_pymupdf_sorted_page_text":
        return False, "alternate_english_coordinate_unsupported"
    import pymupdf

    with pymupdf.open(stream=raw, filetype="pdf") as pdf:
        for coordinates in expected["slices"]:
            page = coordinates["page_index"]
            start, end = coordinates["start"], coordinates["end"]
            if not 0 <= page < len(pdf):
                return False, "alternate_english_page_out_of_range"
            text = " ".join(pdf[page].get_text(sort=True).split())
            if hashlib.sha256(text.encode("utf-8")).hexdigest() != coordinates["page_text_sha256"]:
                return False, "alternate_english_page_hash_mismatch"
            if not 0 <= start < end <= len(text):
                return False, "alternate_english_slice_out_of_range"
            if hashlib.sha256(text[start:end].encode("utf-8")).hexdigest() != coordinates["slice_sha256"]:
                return False, "alternate_english_slice_hash_mismatch"
    return True, "alternate_english_exact_pinned_pdf_slice_verified"
