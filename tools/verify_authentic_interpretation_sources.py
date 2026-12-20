"""Verify individually collated authentic-interpretation source witnesses.

The source records establish correspondence to locked official bytes. They do
not establish effective dates or present canonical applicability.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "data/amendments/authentic_interpretation_effects.json"


def digest(value: str | bytes) -> str:
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def normalized_html_page(raw: bytes) -> str:
    return " ".join(BeautifulSoup(raw.decode("utf-8"), "html.parser").get_text(" ", strip=True).split())


def normalized_pdf_page(pdf, page_index: int) -> str:
    if type(page_index) is not int or not 0 <= page_index < len(pdf):
        raise ValueError("Invalid PDF page coordinate")
    return " ".join(pdf[page_index].get_text().split())


def verify_effect_registry(path: Path = REGISTRY) -> dict:
    registry = json.loads(path.read_text(encoding="utf-8"))
    if registry.get("schema_version") != 1:
        raise ValueError("Unsupported authentic-interpretation source registry")
    effects = registry.get("effects")
    if not isinstance(effects, list) or not effects:
        raise ValueError("Authentic-interpretation source registry has no effects")
    seen = set()
    checked = 0
    for effect in effects:
        identifier = effect.get("id")
        if not identifier or identifier in seen:
            raise ValueError("Missing or duplicate authentic-interpretation effect ID")
        seen.add(identifier)
        if effect.get("textual_replacement") is not False or effect.get("law_in_force_certified") is not False:
            raise ValueError(f"Effect must remain separate from replacement/current-law claims: {identifier}")
        witnesses = effect.get("source_witnesses")
        if not isinstance(witnesses, list) or len(witnesses) < 2:
            raise ValueError(f"Effect lacks corroborating source witnesses: {identifier}")
        for witness in witnesses:
            relative = witness.get("cache_path")
            source_path = ROOT / relative
            if not source_path.is_file() or digest(source_path.read_bytes()) != witness.get("source_sha256"):
                raise ValueError(f"Locked source bytes missing or changed: {identifier}: {relative}")
            coordinates = witness.get("coordinates", {})
            coordinate = coordinates.get("coordinate")
            if coordinate == "normalized_page_text":
                page = normalized_html_page(source_path.read_bytes())
                if digest(page) != coordinates.get("page_text_sha256"):
                    raise ValueError(f"Normalized HTML page hash mismatch: {identifier}")
                start, end = coordinates.get("start"), coordinates.get("end")
                selected = page[start:end] if type(start) is int and type(end) is int else ""
                if (not selected or selected != coordinates.get("slice_text")
                        or digest(selected) != coordinates.get("slice_sha256")):
                    raise ValueError(f"HTML source span mismatch: {identifier}")
            elif coordinate == "normalized_pdf_page_text":
                import pymupdf
                with pymupdf.open(source_path) as pdf:
                    page_index = coordinates.get("page_index")
                    page = normalized_pdf_page(pdf, page_index)
                    if digest(page) != coordinates.get("page_text_sha256"):
                        raise ValueError(f"Normalized PDF page hash mismatch: {identifier}")
                    spans = coordinates.get("slices") or [coordinates]
                    for span in spans:
                        start, end = span.get("start"), span.get("end")
                        selected = page[start:end] if type(start) is int and type(end) is int else ""
                        if (not selected or selected != span.get("slice_text")
                                or digest(selected) != span.get("slice_sha256")):
                            raise ValueError(f"PDF source span mismatch: {identifier}")
                for context_key in ("publication_context", "additional_page_context"):
                    context = witness.get(context_key)
                    if not context:
                        continue
                    context_index = context.get("issue_pdf_index", context.get("page_index"))
                    with pymupdf.open(source_path) as pdf:
                        context_page = normalized_pdf_page(pdf, context_index)
                    expected_page_hash = context.get("issue_page_sha256", context.get("page_text_sha256"))
                    if digest(context_page) != expected_page_hash:
                        raise ValueError(f"PDF context page hash mismatch: {identifier}:{context_key}")
                    excerpt = context.get("issue_header_excerpt")
                    if excerpt and excerpt not in context_page:
                        raise ValueError(f"PDF publication header not found: {identifier}")
                    if context_key == "additional_page_context":
                        start, end = context.get("start"), context.get("end")
                        selected = context_page[start:end] if type(start) is int and type(end) is int else ""
                        if (not selected or selected != context.get("slice_text")
                                or digest(selected) != context.get("slice_sha256")):
                            raise ValueError(f"Additional PDF context span mismatch: {identifier}")
            else:
                raise ValueError(f"Unsupported source coordinate kind: {identifier}: {coordinate}")
            checked += 1
        original = effect.get("original_statutory_witness")
        if original:
            source_path = ROOT / "review/audit/comprehensive-semantic/AAS-75-1983-II-press-witness.pdf"
            if not source_path.is_file() or digest(source_path.read_bytes()) != original.get("source_sha256"):
                raise ValueError("Historical c.700 original AAS source bytes missing or changed")
            import pymupdf
            from book6_1983_witnesses import normalize_fragment
            with pymupdf.open(source_path) as pdf:
                page = normalize_fragment(pdf[original["pdf_page_index"]].get_text())
            if digest(page) != original.get("page_sha256_normalized"):
                raise ValueError("Historical c.700 original AAS page hash mismatch")
            start, end = original["span"]
            selected = page[start:end]
            if digest(selected) != original.get("clause_sha256"):
                raise ValueError("Historical c.700 original AAS clause hash mismatch")
    return {"effects": len(effects), "source_witnesses_verified": checked}


if __name__ == "__main__":
    print(json.dumps(verify_effect_registry(), indent=2))
