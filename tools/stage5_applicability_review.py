"""Checkpointed, provision-by-provision Stage 5 applicability screening.

This is an evidence inventory, not canonical interpretation or law-in-force
certification. Every provision is inspected for its own textual conditions;
absence of a lexical cue is never treated as proof of no condition.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path

from bs4 import BeautifulSoup
from alternate_english_witness import verify_witness
from edition_registry import normalize as normalize_registered_text
from edition_registry import split_registered_witness
from source_parser import normalize as normalize_source_text

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review" / "stage5"
JSON_PATH = OUT / "progress.json"
MD_PATH = OUT / "progress.md"
SOURCE = ROOT / "data" / "processed" / "reconciled-candidate-inventory.json"
ROSTER = ROOT / "review" / "all-canons.json"
VERSIONS = ROOT / "data" / "processed" / "provision_versions.json"
EDITION_REGISTRY = ROOT / "data" / "editions" / "registry.json"
SOURCE_INDEX = ROOT / "data" / "processed" / "sources.json"
SOURCE_IDENTITY_REPLACEMENTS = {
    # The archive HTML c.877 §2 has unrelated OCR text embedded in the clause.
    # Stage 4 now links it to the visually collated promulgated AAS witness.
    "CIC:877:p2@archive-853b93dd0ad7": "CIC:877:p2@archive-85cd71a9fcf1",
}

CENTRAL_SOURCE_REPAIRS = {
    "CIC:1376:p2@CIC:1376:whole:pascite_gregem_dei_2021": {
        "previous_clause_sha256": "058ba2fffd65b2294df405859eb90434e176d9eed3149fb65cc629ad99a807ed",
        "corrected_clause_sha256": "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553",
        "review_record": "review/audit/comprehensive-semantic/integration/central-c1376p2-source-review.json",
    },
}
BOUNDARIES = ((1, 203), (204, 746), (747, 833), (834, 1253),
              (1254, 1310), (1311, 1399), (1400, 1752))
PATTERNS = {
    "temporal": r"\b(?:ante|post|intra|expleto|tempore|temporis|die|dies|mense|mensis|annum|annis|statim|donec|quandocumque|before|after|within|until|immediately|months?|years?|days?|effective|notification)\b",
    "jurisdiction": r"\b(?:territorio|territorii|dioecesi|dioecesan[io]|domicili[io]|quasi.domicili[io]|peregrin[io]|incola|loci|locorum|territory|diocesan|diocese|domicile|traveler|transient|residence)\b",
    "authority": r"\b(?:competent[ei]|episcop[io]|ordinari[io]|superior[ei]|apostolicae?\s+sedis|potestat[ei]|facultat[ei]|licentia|consens[ui]|legislator[ei]|competent|bishop|ordinary|superior|apostolic\s+see|authority|faculty|license|consent|legislator)\b",
    "exception_or_dispensation": r"\b(?:nisi|except[io]|dispensat\w*|salvo|salvis|unless|except|dispens\w*|without\s+prejudice)\b",
    "precedence_or_conflict": r"\b(?:abrogat\w*|derogat\w*|revocat\w*|contrari\w*|non\s+obstante|praeter|abrogat\w*|derogat\w*|revok\w*|repeal\w*|contrary|notwithstanding|special\s+law|particular\s+law)\b",
}
COMPILED = {key: re.compile(pattern, re.I) for key, pattern in PATTERNS.items()}
FOCUSED_PROOFS = {
    (604, "p3", "CIC:604:p3:competentias_2022"): [
        "BooksIVVIIApplicability: recorded 2022 effective-day boundary and conditional territorial competence"],
    (1071, "p1", None): [
        "BooksIVVIIApplicability: restricted marriage assistance requires license or necessity on a reviewed route"],
    (1630, "p1", None): [
        "BooksIVVIIApplicability: appeal route excluded after the fifteenth usable day"],
    (1675, "main", "CIC:1675:whole:mitis_iudex_2015"): [
        "BooksIVVIIApplicability: recorded 2015 replacement effective-day boundary"],
}
REVIEWED_SOURCE_TEXT_CHANGES = {
    "CIC:1685:main@archive-7eb4bdf06c28": {
        "previous_english_sha256": "f7ba54c43bff6727f97f0dd7651737662dafbaddb2e4c96aad9b4f6c19e62732",
        "current_english_sha256": "92cf216d9ca2cd88d1a85275192309d7b68e27d6a878a4d45d7d77c06fe9318c",
        "reason": "The earlier embedded c.1685 notification/register text was replaced by the translation under the revised Briefer Process heading.",
    },
}
LATIN_GAP_REVIEW = {
    (604, "p3"): ("amendment_not_on_archive_page",
        "The archived Latin Code page stops at section 2; the Latin of section 3 is in the separately registered 2022 amendment.",
        "https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html"),
    **{(canon, clause): ("unmarked_number_joined_to_previous_item",
        "The Latin page prints this numbered item without the usual degree sign; the parser joined its words to the preceding item.",
        f"https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liber{book}_la.html")
       for canon, clause, book in [(1047, "p2i3", "IV"), (1071, "p1i7", "IV"),
                                   (1202, "maini4", "IV"), (1572, "maini4", "VII"),
                                   (1622, "maini6", "VII"), (1641, "maini4", "VII")]},
    **{(canon, clause): ("different_paragraph_structure_in_latin_archive",
        "The Latin archive page displays all three English paragraph contents under section 1, without separate section 2 or 3 markers.",
        "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html")
       for canon in (1176, 1177, 1183) for clause in ("p2", "p3")},
    **{(canon, clause): ("subdivision_absent_from_2015_replacement",
        "This subdivision label occurs only in a legacy candidate inventory; the 2015 Latin replacement has a different structure.",
        "https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html")
       for canon, clause in [(1675, "p1"), (1675, "p2"), (1677, "p3"),
                             (1677, "p4"), (1684, "p1"), (1684, "p2")]},
}


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def atomic_write(path: Path, content: str) -> None:
    tmp = path.with_name(path.name + ".stage5-tmp")
    tmp.write_text(content, encoding="utf-8")
    for attempt in range(8):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            if attempt == 7:
                # Some Windows readers briefly hold the destination open.
                # A direct write still leaves the JSON resume point intact.
                path.write_text(content, encoding="utf-8")
                tmp.unlink(missing_ok=True)
                return
            time.sleep(0.1 * (attempt + 1))


def book_of(canon: int) -> int:
    return next(i for i, (lo, hi) in enumerate(BOUNDARIES, 1)
                if lo <= canon <= hi)


def coverage_rows(reconciled: list[dict] | None = None) -> dict[int, list[dict]]:
    rows: dict[int, list[dict]] = {}
    if reconciled is not None:
        book1 = load(ROOT / "review" / "stage4" / "coverage.json").get("provisions", [])
        book1_by_clause = {(int(row["canon"]), str(row["clause"])): row for row in book1
                           if not row.get("stable_id")}
        theorem_names = {row["name"] for row in load(ROOT / "results/proof_dependencies.json")["declarations"]
                         if row["kind"] in ("theorem", "lemma")}
        for canon in range(1, 204):
            for source_row in reconciled[canon - 1]["clauses"]:
                clause = str(source_row.get("id") or source_row.get("clause") or "main")
                proof_row = book1_by_clause.get((canon, clause), {})
                mapped_proofs = [name for name in proof_row.get("lean_declarations", [])
                                 if name in theorem_names]
                rows.setdefault(canon, []).append({
                    **source_row,
                    **proof_row,
                    "proved_theorem_declarations": mapped_proofs,
                    "canon": canon, "clause": clause,
                })
    for book in range(2, 8):
        path = ROOT / "review" / "stage4" / f"book{book}-coverage.json"
        if not path.exists():
            continue
        for row in load(path).get("provisions", []):
            rows.setdefault(int(row["canon"]), []).append(row)
    return rows


def _literal_assignment(path: Path, name: str) -> dict:
    """Read a test's static clause map as data without executing test code."""
    for node in ast.parse(path.read_text(encoding="utf-8")).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name
                                              for t in node.targets):
            return ast.literal_eval(node.value)
    raise ValueError(f"Missing static clause map {name} in {path}")


def merged_book7_proofs() -> dict[str, dict]:
    """Inventory compiled-on-main parallel declarations by exact assigned ID.

    This records a proof witness, not Step 5 applicability certification. The
    central Stage 4 source-span and legal review status remains independent.
    """
    test_dir = ROOT / "tests/book7_parallel"
    explicit = _literal_assignment(test_dir / "test_agent1.py", "CLAUSE_DECLARATIONS")
    supplemental = {}
    for name in ("DECLARATIONS", "TRANSFERRED"):
        supplemental.update(_literal_assignment(test_dir / "test_agent1_supplement.py", name))
    modules = {}
    theorem_names = set()
    for path in sorted((ROOT / "CanonLaw/BookVII/Parallel").glob("*.lean")):
        source = path.read_text(encoding="utf-8")
        names = set(re.findall(r"^\s*(?:theorem|lemma|def)\s+([\w'!?]+)",
            source, re.M))
        theorem_names.update(re.findall(r"^\s*(?:theorem|lemma)\s+([\w'!?]+)",
            source, re.M))
        for name in names:
            modules.setdefault(name, []).append(path.relative_to(ROOT).as_posix())
    result = {}
    for agent in range(1, 5):
        assignment = load(ROOT / "review/stage4/book7-parallel" / f"book7-agent-{agent}.json")
        for row in assignment["clauses"]:
            canon, clause, stable = row["canon"], row["clause"], row["stable_id"]
            if clause == "main":
                prefixes = (f"canon{canon}_", f"canon{canon}main_")
            elif clause.startswith("maini"):
                prefixes = (f"canon{canon}{clause}_", f"canon{canon}i{clause[5:]}_")
            elif canon == 1645 and clause.startswith("p2i"):
                prefixes = (f"canon1645i{clause[3:]}_",)
            else:
                prefixes = (f"canon{canon}{clause}_",)
            names = {name for name in modules if name.startswith(prefixes)}
            if agent == 1:
                names.update(explicit.get((canon, clause), []))
                names.update(supplemental.get(stable, []))
            if canon == 1674 and clause == "p1i1":
                names.add("canon1674p1_spouse_has_challenge_standing")
            names = sorted(name for name in names if name in modules)
            recovered_in_tests = (canon, clause) in {
                (1572, "maini4"), (1622, "maini6"), (1641, "maini4")}
            if agent == 4:
                status = "merged_candidate_adequacy_review_pending"
            elif any(name in theorem_names for name in names) and \
                    (row.get("latin_text") or recovered_in_tests):
                status = "merged_locally_reviewed_pending_central_mapping"
            else:
                status = "merged_source_or_proof_blocked"
            if stable in result:
                raise ValueError(f"Duplicate Book VII assignment {stable}")
            result[stable] = {
                "status": status, "agent": agent, "theorems": names,
                "modules": sorted({module for name in names for module in modules[name]}),
                "source_span_recovered_in_focused_test": recovered_in_tests,
                "stage5_applicability_certified": False,
            }
    return result


def registered_version_rows() -> dict[int, list[dict]]:
    """Preserve registered provision witnesses without whole/clause ID collisions."""
    source_map = edition_registry_data()["sources"]
    rows: dict[int, list[dict]] = {}
    for version in load(VERSIONS):
        canon = int(version["target"]["canon"])
        rows.setdefault(canon, [])
        p = version["target"].get("paragraph")
        i = version["target"].get("item")
        clause = (f"p{p}" if p else "main") + (f"i{i}" if i else "")
        witnesses = {w["language"]: w for w in version.get("witnesses", [])}
        latin = witnesses.get("la")
        english = witnesses.get("en")
        latin_source = source_map.get(latin["source_id"], {}) if latin else {}
        english_source = source_map.get(english["source_id"], {}) if english else {}
        whole_row = {
            "canon": canon, "clause": clause,
            "stable_id": f"CIC:{canon}:{clause}@{version['id']}",
            "version_track": "registered_amendment_witness",
            "latin_text": normalize_registered_text(latin["text"]) if latin else None,
            "english_text": normalize_registered_text(english["text"]) if english else None,
            "source_witness": ({"source_url": latin_source.get("url"),
                "source_sha256": latin_source.get("sha256"),
                "clause_text_sha256": hashlib.sha256(
                    normalize_registered_text(latin["text"]).encode("utf-8")).hexdigest()}
                if latin else None),
            "translation_witness": ({"source_url": english_source.get("url"),
                "source_sha256": english_source.get("sha256")}
                if english else None),
            "english_language_status": "versioned_translation_available" if english
                else "translation_unavailable",
            "source_version": {"id": version["id"],
                "instrument_id": version.get("instrument_id"),
                "effective_date": version.get("effective_date"),
                "effective_day": version.get("effective_day"),
                "supersedes": version.get("supersedes", []),
                "earlier_history_complete": version.get("earlier_history_complete", False),
                "law_in_force_certified": False},
        }
        clauses = split_registered_witness(latin["text"], canon, "la") if p is None and latin else []
        # A whole-canon witness can itself parse to a `main` clause plus children.
        # Both formerly received the same stable ID, conflating the whole text
        # with only its main clause. Keep the clause row when it exists; child
        # rows collectively preserve the full witness. If no main clause exists,
        # retain the whole witness as the `main` row (for example c.112).
        if not clauses or len(clauses) == 1 or not any(part["id"] == "main" for part in clauses):
            rows.setdefault(canon, []).append(whole_row)
        if p is None and latin:
            if len(clauses) > 1:
                english_clauses = ({c["id"]: c["text"] for c in
                    split_registered_witness(english["text"], canon, "en")}
                    if english else {})
                for part in clauses:
                    child = {**whole_row,
                        "clause": part["id"],
                        "stable_id": f"CIC:{canon}:{part['id']}@{version['id']}",
                        "latin_text": part["text"],
                        "english_text": english_clauses.get(part["id"]),
                        "source_witness": {**whole_row["source_witness"],
                            "clause_text_sha256": hashlib.sha256(
                                part["text"].encode("utf-8")).hexdigest()},
                        "english_language_status": "versioned_translation_available"
                            if part["id"] in english_clauses else "translation_unavailable"}
                    rows[canon].append(child)
    identities = [row["stable_id"] for canon_rows in rows.values() for row in canon_rows]
    if len(identities) != len(set(identities)):
        duplicates = sorted(identity for identity, count in Counter(identities).items() if count > 1)
        raise ValueError(f"Registered amendment rows have duplicate stable identities: {duplicates[:10]}")
    return rows


def source_ref(row: dict, roster: dict) -> dict:
    witness = row.get("source_witness") or {}
    translation = row.get("translation_witness") or {}
    return {
        "latin_url": witness.get("source_url") or roster.get("latin_url"),
        "latin_sha256": witness.get("source_sha256"),
        "source_text_sha256": witness.get("clause_text_sha256"),
        "english_url": None if row.get("english_language_status") == "translation_unavailable"
                       else translation.get("source_url") or roster.get("english_url"),
        "english_sha256": translation.get("source_sha256"),
        "english_text_sha256": (translation.get("clause_text_sha256")
                                or translation.get("text_sha256")),
        "version_track": row.get("version_track", "reconciled_archive_witness"),
    }


def translation_metadata(row: dict) -> dict:
    """Preserve an exact Stage 4 translation witness without promoting it to law."""
    witness = row.get("translation_witness")
    span = None
    if isinstance(witness, dict):
        span = {key: witness[key] for key in
                ("coordinate", "start", "end", "containing_canon_span", "slices", "join_rule")
                if key in witness}
        for key in ("source_id", "source_url", "source_sha256", "text_sha256", "language_status"):
            if key in witness:
                span[key] = witness[key]
    result = {"translation_span": span}
    for key in ("instrument_publication_witnesses", "published_latin_variant",
                "historical_source_inventory_candidate", "supplementary_authentic_interpretations",
                "supplementary_application_effects"):
        if row.get(key):
            result[key] = row[key]
    discrepancy = row.get("translation_semantic_discrepancy")
    if discrepancy:
        result["translation_semantic_discrepancy"] = discrepancy
    alternate = row.get("alternate_english_witness")
    if alternate:
        stable_id = row_stable_id(row, row.get("canon", 0))
        verified, status = verify_witness(ROOT, stable_id, alternate)
        result.update({
            "alternate_english_witness": alternate,
            "alternate_english_span_verified": verified,
            "alternate_english_witness_status": status,
        })
    return result


def sync_translation_metadata(provision: dict, row: dict) -> dict:
    """Refresh only translation provenance from the exact Stage 4 identity."""
    updated = dict(provision)
    metadata = translation_metadata(row)
    # A Stage 4 row may carry translated text without a structured witness.
    # Retain a previously pinned Stage 5 source span in that case.
    if metadata["translation_span"] is None and updated.get("translation_span"):
        metadata.pop("translation_span")
    updated.update(metadata)
    for key in ("translation_semantic_discrepancy", "alternate_english_witness",
                "alternate_english_span_verified", "alternate_english_witness_status",
                "instrument_publication_witnesses", "published_latin_variant",
                "historical_source_inventory_candidate", "supplementary_authentic_interpretations",
                "supplementary_application_effects"):
        if key not in metadata:
            updated.pop(key, None)
    issues = set(updated.get("unresolved_applicability", []))
    issues.discard("alternate_english_witness_verification_pending")
    issues.discard("published_latin_variant_review_pending")
    if row.get("published_latin_variant", {}).get("source_review_pending"):
        issues.add("published_latin_variant_review_pending")
    if metadata.get("alternate_english_witness") and not metadata.get("alternate_english_span_verified"):
        issues.add("alternate_english_witness_verification_pending")
    updated["unresolved_applicability"] = sorted(issues)
    return updated


@lru_cache(maxsize=1)
def edition_registry_data() -> dict:
    return load(EDITION_REGISTRY)


@lru_cache(maxsize=1)
def source_records_by_url() -> dict[str, dict]:
    """Map source URLs to their locally pinned cache records when available."""
    records: dict[str, dict] = {}
    if SOURCE_INDEX.exists():
        for source in load(SOURCE_INDEX):
            if source.get("url"):
                records[source["url"]] = {
                    **source,
                    "cache_path": source.get("cache_path") or source.get("cache"),
                }
    if EDITION_REGISTRY.exists():
        for source in edition_registry_data().get("sources", {}).values():
            if source.get("url"):
                records[source["url"]] = {**records.get(source["url"], {}), **source}
    return records


@lru_cache(maxsize=1)
def source_records_by_sha256() -> dict[str, dict]:
    return {record.get("sha256") or record.get("lock_sha256"): record
            for record in source_records_by_url().values()
            if record.get("sha256") or record.get("lock_sha256")}


@lru_cache(maxsize=64)
def normalized_source_page(url: str) -> dict | None:
    """Read normalized page text only after the cached bytes match their lock."""
    record = source_records_by_url().get(url)
    if not record or record.get("format") == "pdf":
        return None
    relative = record.get("cache_path") or record.get("cache")
    if not relative:
        return None
    path = ROOT / relative
    if not path.is_file():
        return None
    raw = path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    expected_sha = record.get("sha256") or record.get("lock_sha256")
    if expected_sha and actual_sha != expected_sha:
        return {"integrity_error": True, "sha256": actual_sha}
    encoding = record.get("encoding") or "windows-1252"
    text = normalize_source_text(
        BeautifulSoup(raw.decode(encoding, errors="replace"), "html.parser").get_text(" ", strip=True))
    return {"text": text, "sha256": actual_sha,
            "lock_sha256": record.get("lock_sha256") or expected_sha or actual_sha}


@lru_cache(maxsize=16)
def pinned_pdf_text(url: str, expected_sha256: str) -> dict | None:
    """Extract only from a PDF whose cached bytes match the registered lock."""
    record = source_records_by_url().get(url)
    if not record or record.get("format") != "pdf":
        return None
    relative = record.get("cache_path") or record.get("cache")
    if not relative:
        return None
    path = ROOT / relative
    if not path.is_file():
        return None
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    locked = record.get("sha256") or record.get("lock_sha256")
    if actual != expected_sha256 or (locked and actual != locked):
        return {"integrity_error": True, "sha256": actual}
    # Historical Book VI coordinates are relative to this exact 16-page range.
    import pymupdf
    from book6_1983_witnesses import PAGE_RANGE
    pdf = pymupdf.open(path)
    pages = [pdf[index].get_text() for index in PAGE_RANGE]
    starts = []
    text = ""
    page_starts = {}
    for index, page in zip(PAGE_RANGE, pages):
        starts.append(len(text))
        page_starts[index] = len(text)
        text += page + "\n"
    return {"text": text, "page_starts": page_starts, "sha256": actual}


def exact_historical_pdf_witness(row: dict, latin: str) -> tuple[dict | None, str | None]:
    """Verify Book VI OCR coordinates against the locked AAS PDF extraction."""
    supplied = row.get("source_witness") or {}
    if supplied.get("ocr_text_coordinate") != "concatenated_PyMuPDF_page_text":
        return None, None
    source_url = supplied.get("source_url")
    source_hash = supplied.get("source_sha256")
    if not source_url or not source_hash:
        return None, "historical_pdf_lock_missing"
    pdf = pinned_pdf_text(source_url, source_hash)
    if not pdf or pdf.get("integrity_error"):
        return None, "historical_pdf_bytes_missing_or_changed"
    start, end = supplied.get("ocr_clause_start"), supplied.get("ocr_clause_end")
    if not isinstance(start, int) or not isinstance(end, int) or not (0 <= start < end <= len(pdf["text"])):
        return None, "historical_pdf_coordinates_invalid"
    raw_clause = pdf["text"][start:end]
    raw_hash = hashlib.sha256(raw_clause.encode("utf-8")).hexdigest()
    if raw_hash != supplied.get("ocr_clause_fragment_sha256"):
        return None, "historical_pdf_ocr_fragment_hash_mismatch"
    import book6_1983_witnesses as historical
    expected = historical.normalize_fragment(raw_clause)
    correction_key = (int(row["canon"]), str(row.get("clause") or row.get("id")))
    editorial_correction = getattr(historical, "EDITORIALLY_NORMALIZED_TEXT", {}).get(correction_key)
    if supplied.get("editorial_correction") and not editorial_correction:
        return None, "historical_pdf_editorial_correction_provenance_mismatch"
    correction = editorial_correction or historical.VISUALLY_CORRECTED_TEXT.get(correction_key)
    if correction:
        old_hash, old, new = correction
        if hashlib.sha256(expected.encode("utf-8")).hexdigest() != old_hash or expected.count(old) != 1:
            return None, ("historical_pdf_editorial_correction_anchor_mismatch" if editorial_correction
                          else "historical_pdf_visual_correction_anchor_mismatch")
        if editorial_correction:
            provenance = supplied.get("editorial_correction") or {}
            corroboration = historical.EDITORIAL_CORROBORATION[correction_key]
            if (supplied.get("visual_correction") is not None or
                    provenance.get("ocr_normalized_clause_sha256") != old_hash or
                    provenance.get("replacement_from") != old or
                    provenance.get("replacement_to") != new or
                    any(provenance.get(key) != value for key, value in corroboration.items()) or
                    provenance.get("original_print_verified") is not False):
                return None, "historical_pdf_editorial_correction_provenance_mismatch"
        expected = expected.replace(old, new)
    expected_hash = hashlib.sha256(expected.encode("utf-8")).hexdigest()
    if editorial_correction and expected_hash != historical.EDITORIALLY_NORMALIZED_HASHES[correction_key]:
        return None, "historical_pdf_editorial_correction_anchor_mismatch"
    if (expected != latin or expected_hash != supplied.get("normalized_clause_sha256") or
            expected_hash != supplied.get("clause_text_sha256")):
        return None, "historical_pdf_normalized_clause_mismatch"
    page_start, page_end = supplied.get("pdf_page_start_zero_based"), supplied.get("pdf_page_end_zero_based")
    if not isinstance(page_start, int) or not isinstance(page_end, int) or page_end < page_start:
        return None, "historical_pdf_page_coordinates_invalid"
    from book6_1983_witnesses import PAGE_RANGE
    if page_start not in PAGE_RANGE or page_end not in PAGE_RANGE:
        return None, "historical_pdf_page_outside_locked_range"
    start_page = max(index for index, offset in pdf["page_starts"].items() if offset <= start)
    end_page = max(index for index, offset in pdf["page_starts"].items() if offset < end)
    if (start_page, end_page) != (page_start, page_end):
        return None, "historical_pdf_page_coordinate_mismatch"
    return ({**supplied, "coordinate": "concatenated_PyMuPDF_page_text",
             "start": start, "end": end, "source_url": source_url,
             "source_sha256": source_hash, "clause_text_sha256": expected_hash},
            "editorially_normalized_clause_derived_from_locked_pdf_ocr" if editorial_correction else
            "exact_clause_span_verified_in_locked_pdf_ocr")


def exact_other_pdf_witness(row: dict, latin: str) -> tuple[dict | None, str | None]:
    """Verify other recorded PyMuPDF page coordinates against pinned PDF bytes."""
    supplied = row.get("source_witness") or {}
    coordinate = supplied.get("coordinate")
    if coordinate not in {"normalized_pdf_page_text", "normalized_pymupdf_page_text",
                          "normalized_concatenated_page_text", "raw_PyMuPDF_page_text",
                          "raw_sorted_PyMuPDF_page_text", "normalized_raw_sorted_PyMuPDF_page_text",
                          "normalized_pdf_page_text_slices"}:
        return None, None
    source_hash = supplied.get("source_sha256") or supplied.get("source_lock_sha256")
    source_url = supplied.get("source_url")
    record = source_records_by_url().get(source_url) if source_url else None
    if record is None and source_hash:
        record = source_records_by_sha256().get(source_hash)
    if not record or record.get("format") != "pdf":
        return None, "pinned_pdf_source_record_missing"
    path = ROOT / (record.get("cache_path") or record.get("cache") or "")
    if not path.is_file():
        return None, "pinned_pdf_bytes_missing"
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    locked = record.get("sha256") or record.get("lock_sha256")
    if actual != source_hash or (locked and actual != locked):
        return None, "pinned_pdf_bytes_changed"
    import pymupdf
    pdf = pymupdf.open(path)
    if coordinate == "normalized_pdf_page_text_slices":
        from source_witness_slices import verify_pdf_slices
        if not verify_pdf_slices(supplied, latin, path):
            return None, "pinned_pdf_clause_slices_mismatch"
        extracted = latin
    elif coordinate in {"normalized_pdf_page_text", "normalized_pymupdf_page_text", "raw_PyMuPDF_page_text",
                        "raw_sorted_PyMuPDF_page_text", "normalized_raw_sorted_PyMuPDF_page_text"}:
        page_index = supplied.get("page_zero_based")
        if not isinstance(page_index, int) or not 0 <= page_index < len(pdf):
            return None, "pinned_pdf_page_coordinate_invalid"
        from book6_1983_witnesses import normalize_fragment
        sorted_page = coordinate in {"raw_sorted_PyMuPDF_page_text", "normalized_raw_sorted_PyMuPDF_page_text"}
        page_text = pdf[page_index].get_text(sort=sorted_page)
        if coordinate not in {"raw_PyMuPDF_page_text", "raw_sorted_PyMuPDF_page_text"}:
            page_text = normalize_fragment(page_text)
        if hashlib.sha256(page_text.encode("utf-8")).hexdigest() != supplied.get("page_text_sha256"):
            return None, "pinned_pdf_page_text_hash_mismatch"
        start, end = supplied.get("start"), supplied.get("end")
        if not isinstance(start, int) or not isinstance(end, int) or not (0 <= start < end <= len(page_text)):
            return None, "pinned_pdf_clause_coordinates_invalid"
        extracted = page_text[start:end]
    else:
        first_page = supplied.get("pdf_page_start_zero_based")
        last_page = supplied.get("pdf_page_end_zero_based")
        start, end = supplied.get("start"), supplied.get("end")
        if (not isinstance(first_page, int) or not isinstance(last_page, int) or
                not 0 <= first_page <= last_page < len(pdf) or
                not isinstance(start, int) or not isinstance(end, int) or start < 0 or end <= start):
            return None, "pinned_pdf_concatenated_coordinates_invalid"
        from book7_1983_aas_witnesses import normalize as normalize_book7_aas
        page_text = normalize_book7_aas("\n".join(
            pdf[index].get_text() for index in range(first_page, last_page + 1)))
        if end > len(page_text):
            return None, "pinned_pdf_concatenated_coordinates_out_of_range"
        extracted = page_text[start:end]
    clause_hash = hashlib.sha256(extracted.encode("utf-8")).hexdigest()
    latin_hash = hashlib.sha256(latin.encode("utf-8")).hexdigest()
    if extracted != latin or clause_hash != latin_hash or supplied.get("clause_text_sha256") != latin_hash:
        return None, "pinned_pdf_clause_text_mismatch"
    return ({**supplied, "source_url": source_url or record.get("url"),
             "source_sha256": actual, "clause_text_sha256": clause_hash},
            "exact_clause_span_verified_in_locked_pdf")


def verify_official_erratum(record: dict, canon: int, clause: str, latin: str,
                            source_witness: dict | None = None) -> bool:
    """Verify both original publication and erratum without changing the archive identity."""
    registry = load(ROOT / "data/source_corrections.json").get("official_errata_witnesses", [])
    if record not in registry or record.get("canon") != canon or record.get("provision") != clause:
        return False
    original = record["original_text"]
    erratum = record["erratum"]
    old, new = record["original_reading"], record["corrected_reading"]
    if record.get("visual_evidence"):
        proposal_path = record.get("proposal_path")
        if not proposal_path:
            return False
        visual_root = (ROOT / proposal_path).parent
        for visual in record["visual_evidence"]:
            visual_path = visual_root / visual.get("path", "")
            if (not visual_path.is_file() or
                    hashlib.sha256(visual_path.read_bytes()).hexdigest() != visual.get("sha256")):
                return False
    exact_erratum_text = " ".join(erratum["text"].split())
    if record.get("erratum_normalization") == "dehyphenate_printed_linebreak_after_exact_raw_span":
        visual_path = ROOT / record.get("erratum_visual_evidence", "")
        if (not visual_path.is_file() or
                hashlib.sha256(visual_path.read_bytes()).hexdigest() !=
                    record.get("erratum_visual_evidence_sha256")):
            return False
        from book6_1983_witnesses import normalize_fragment
        exact_erratum_text = normalize_fragment(erratum["text"])
    normalized_reading = " ".join(new.split())
    if (original["text"].count(old) != 1 or normalized_reading not in exact_erratum_text
            or record.get("current_law_certified") is not False):
        return False
    # The AAS typesetting can leave a space before punctuation that the
    # pinned web edition collapses. Exact source slices remain checked below.
    punctuation = lambda text: re.sub(r" +(?=[;:,])", "", normalize_source_text(text))
    composed = original["text"].replace(old, new, 1)
    # Exact raw OCR spans are checked below. A separately recorded glyph
    # reading may reconcile extraction artifacts with the pinned archive;
    # this does not establish physical-print transcription or applicability.
    for reading in record.get("ocr_reading_normalizations", []):
        before, after = reading.get("from"), reading.get("to")
        if (reading.get("classification") != "ocr_glyph_normalization_corroborated_by_pinned_archive"
                or reading.get("independent_physical_transcription_pending") is not True
                or not isinstance(before, str) or not isinstance(after, str) or not before or not after
                or new.count(before) != 1 or composed.count(before) != 1):
            return False
        composed = composed.replace(before, after, 1)
    for normalization in record.get("composition_normalizations", []):
        if normalization.get("operation") != "join_split_word_at_printed_linebreak":
            return False
        before, after = normalization.get("from"), normalization.get("to")
        if (not isinstance(before, str) or not isinstance(after, str) or not before or not after
                or composed.count(before) != 1 or not normalization.get("visual_review_evidence")):
            return False
        composed = composed.replace(before, after, 1)
    printed_composition = record.get("printed_composed_latin_text")
    if printed_composition is not None and composed != printed_composition:
        return False
    for change in record.get("archive_only_punctuation_changes", []):
        before, after = change.get("from"), change.get("to")
        if (not isinstance(before, str) or not isinstance(after, str) or not before
                or composed.count(before) != 1
                or re.sub(r"[^\w]", "", before) != re.sub(r"[^\w]", "", after)):
            return False
        composed = composed.replace(before, after, 1)
    expected_composition = record.get("composed_latin_text")
    if expected_composition is not None and composed != expected_composition:
        return False
    archive = record.get("pinned_archive_source")
    if archive:
        archive_latin = record.get("pinned_archive_latin") or composed
        allowed_stage5_texts = {archive_latin}
        if record.get("printed_composed_latin_text"):
            allowed_stage5_texts.add(record["printed_composed_latin_text"])
        if composed != archive_latin or latin not in allowed_stage5_texts:
            return False
        page = normalized_source_page(archive.get("source_url", ""))
        start, end = archive.get("start"), archive.get("end")
        if (not page or page.get("integrity_error") or
                page.get("sha256") != archive.get("source_sha256") or
                archive.get("coordinate") != "normalized_page_text" or
                not isinstance(start, int) or not isinstance(end, int) or
                not (0 <= start < end <= len(page.get("text", ""))) or
                page["text"][start:end] != archive_latin or
                hashlib.sha256(page["text"][start:end].encode("utf-8")).hexdigest() !=
                    archive.get("clause_text_sha256")):
            return False
    for coordinates in (original, erratum):
        witness = {**coordinates, "source_url": record["source_url"], "source_sha256": record["source_sha256"]}
        checked, _ = exact_other_pdf_witness({"source_witness": witness}, coordinates["text"])
        if checked is None:
            return False
    return True


@lru_cache(maxsize=32)
def registered_source_blocks(source_id: str) -> tuple[dict, list[str]] | None:
    """Read one registered source and verify its byte lock before slicing it."""
    registry = edition_registry_data()
    source = registry.get("sources", {}).get(source_id)
    if not source:
        return None
    path = ROOT / source["cache_path"]
    if not path.is_file():
        return None
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if actual != source["sha256"]:
        return {**source, "integrity_error": True, "actual_sha256": actual}, []
    if source.get("format") == "pdf":
        from io import BytesIO
        from pypdf import PdfReader
        blocks = [page.extract_text() for page in PdfReader(BytesIO(raw)).pages]
        if source.get("strip_latin_page_numbers"):
            blocks = [re.sub(r"^\s*___\s*\d+\s*", "", block) for block in blocks]
    else:
        soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
        blocks = [block.get_text(" ", strip=True)
                  for block in soup.select(source.get("block_selector", "p"))]
    return {**source, "actual_sha256": actual}, [normalize_registered_text(x) for x in blocks]


def exact_registered_clause_witness(row: dict, latin: str) -> tuple[dict | None, str | None]:
    """Map a unique clause substring to the registered provision's hashed source slices."""
    stable = row.get("stable_id", "")
    version_id = (row.get("source_version") or {}).get("id") or (
        stable.rsplit("@", 1)[1] if "@" in stable else None)
    if not version_id:
        return None, None
    registry = edition_registry_data()
    versions = [v for v in registry.get("versions", []) if v.get("id") == version_id]
    if not versions:
        return None, None
    if len(versions) != 1:
        return None, "registered_version_identity_not_unique"
    version = versions[0]
    if int(version["target"]["canon"]) != int(row["canon"]):
        return None, "registered_version_canon_mismatch"
    witnesses = [w for w in version.get("witnesses", []) if w.get("language") == "la"]
    if len(witnesses) != 1:
        return None, "registered_latin_witness_missing_or_ambiguous"
    witness = witnesses[0]
    witness_source_id = witness.get("source_id")
    if not witness_source_id:
        return None, "registered_source_identity_missing"
    segments = []
    for source_slice in witness.get("slices", []):
        loaded = registered_source_blocks(witness_source_id)
        if not loaded:
            return None, "registered_source_bytes_unavailable"
        source, blocks = loaded
        if source.get("integrity_error"):
            return None, "registered_source_bytes_changed"
        index, start, end = (source_slice.get(k) for k in ("paragraph_index", "start", "end"))
        if not all(isinstance(v, int) for v in (index, start, end)) or not (
                0 <= index < len(blocks) and 0 <= start < end <= len(blocks[index])):
            return None, "registered_slice_coordinates_invalid"
        piece = blocks[index][start:end]
        piece_hash = hashlib.sha256(piece.encode("utf-8")).hexdigest()
        if piece_hash != source_slice.get("sha256"):
            return None, "registered_slice_hash_mismatch"
        segments.append({**source_slice, "source_id": witness_source_id,
                         "text": piece, "source_url": source["url"],
                         "source_sha256": source["actual_sha256"]})
    full_text = " ".join(segment["text"] for segment in segments)
    full_hash = hashlib.sha256(full_text.encode("utf-8")).hexdigest()
    if full_hash != witness.get("text_sha256"):
        return None, "registered_provision_hash_mismatch"
    hits, search_from = [], 0
    while True:
        hit = full_text.find(latin, search_from)
        if hit < 0:
            break
        hits.append(hit)
        search_from = hit + 1
    if not hits:
        return None, "registered_clause_not_uniquely_located"
    first = hits[0]
    if len(hits) > 1:
        clause_id = str(row.get("clause") or row.get("provision") or row.get("id") or "main")
        parsed = split_registered_witness(full_text, int(row["canon"]), "la")
        target = [(index, item) for index, item in enumerate(parsed) if item["id"] == clause_id]
        if len(target) != 1 or target[0][1]["text"] != latin:
            return None, "registered_clause_not_uniquely_located"
        index = target[0][0]
        same_text_count = sum(item["text"] == latin for item in parsed)
        ordinal = sum(item["text"] == latin for item in parsed[:index])
        if len(hits) != same_text_count or ordinal >= len(hits):
            return None, "registered_clause_not_uniquely_located"
        first = hits[ordinal]
    last = first + len(latin)
    mapped, offset = [], 0
    for segment in segments:
        segment_start, segment_end = offset, offset + len(segment["text"])
        intersect_start, intersect_end = max(first, segment_start), min(last, segment_end)
        if intersect_start < intersect_end:
            source_start = segment["start"] + intersect_start - segment_start
            source_end = segment["start"] + intersect_end - segment_start
            piece = segment["text"][intersect_start - segment_start:intersect_end - segment_start]
            mapped.append({"source_id": segment["source_id"], "source_url": segment["source_url"],
                "source_sha256": segment["source_sha256"],
                "paragraph_index": segment["paragraph_index"], "start": source_start,
                "end": source_end, "slice_sha256": hashlib.sha256(piece.encode("utf-8")).hexdigest()})
        offset = segment_end + 1  # registered reconstruction joins exact slices with one ASCII space
    if not mapped:
        return None, "registered_clause_span_empty"
    return ({"source_url": segments[0]["source_url"],
             "source_sha256": segments[0]["source_sha256"],
             "source_lock_sha256": segments[0]["source_sha256"],
             "coordinate": "normalized_registered_block_text_slices",
             "slices": mapped, "join_rule": "single_ASCII_space_between_registered_slices",
             "clause_text_sha256": hashlib.sha256(latin.encode("utf-8")).hexdigest(),
             "registered_provision_text_sha256": full_hash},
            "exact_clause_span_recovered_from_registered_witness")


def exact_latin_source_witness(row: dict, roster: dict, latin: str) -> tuple[dict | None, str]:
    """Require a clause hash or recover an exact child span from pinned bytes."""
    if not latin:
        return None, "latin_text_missing"
    latin_hash = hashlib.sha256(latin.encode("utf-8")).hexdigest()
    supplied = row.get("source_witness") or {}
    if supplied.get("coordinate") == "official_erratum_composite":
        from aas_erratum_witness import verify_composite_aas_witness
        registered = next((correction for correction in load(ROOT / "data/source_corrections.json")["corrections"]
                           if correction["id"] == row.get("source_correction_id")), None)
        if (not registered or registered["controlling_witness_coordinates"] != supplied
                or registered["controlling_witness_latin_text"] != latin
                or not verify_composite_aas_witness(supplied, latin, ROOT / "data/editions/book6_1983_aas.pdf")):
            return None, "official_erratum_composite_witness_mismatch"
        return supplied, "original_and_official_erratum_composite_verified_in_locked_pdf"
    if supplied.get("coordinate") == "normalized_pdf_page_text_joined":
        from aas_joined_page_witness import verify_joined_aas_witness
        registered = next((correction for correction in load(ROOT / "data/source_corrections.json")["corrections"]
                           if correction["id"] == row.get("source_correction_id")), None)
        pdf_path = ROOT / "data/editions/book6_1983_aas.pdf"
        if (not registered or registered.get("controlling_witness_coordinates") != supplied
                or registered.get("controlling_witness_latin_text") != latin
                or not verify_joined_aas_witness(supplied, latin, pdf_path)):
            return None, "joined_aas_page_witness_mismatch"
        return supplied, "exact_joined_aas_page_slices_and_hash_verified"
    source_url = supplied.get("source_url") or roster.get("latin_url")
    source_hash = supplied.get("source_sha256") or supplied.get("source_lock_sha256")
    clause_hash = supplied.get("clause_text_sha256")
    pdf_witness, pdf_status = exact_historical_pdf_witness(row, latin)
    if pdf_status is not None:
        return pdf_witness, pdf_status
    if row.get("source_anomaly"):
        pdf_witness, pdf_status = exact_other_pdf_witness(row, latin)
        if pdf_status is not None:
            return pdf_witness, pdf_status
    registered_witness, registered_status = exact_registered_clause_witness(row, latin)
    if registered_status is not None:
        if registered_witness is None:
            return None, registered_status
        if (source_url and registered_witness["source_url"] != source_url or
                source_hash and registered_witness["source_sha256"] != source_hash):
            return None, "registered_witness_identity_or_source_lock_mismatch"
        return registered_witness, registered_status
    pdf_witness, pdf_status = exact_other_pdf_witness(row, latin)
    if pdf_status is not None:
        return pdf_witness, pdf_status
    if (re.fullmatch(r"[0-9a-fA-F]{64}", str(source_hash or "")) and
            clause_hash == latin_hash):
        lock_hash = supplied.get("source_lock_sha256")
        if lock_hash and source_hash != lock_hash:
            return None, "source_lock_hash_mismatch"
        page = normalized_source_page(source_url) if source_url else None
        if page and page.get("integrity_error"):
            return None, "cached_source_hash_mismatch"
        if page and page.get("sha256") != source_hash:
            return None, "source_page_hash_mismatch"
        coordinate = supplied.get("coordinate")
        start, end = supplied.get("start"), supplied.get("end")
        if coordinate and isinstance(start, int) and isinstance(end, int):
            if not (0 <= start < end):
                return None, "invalid_source_coordinates"
            if coordinate == "normalized_page_text" and end - start != len(latin):
                return None, "clause_span_length_mismatch"
            if page and coordinate == "normalized_page_text":
                if page["text"][start:end] != latin:
                    return None, "source_span_text_mismatch"
        return ({**supplied, "source_url": source_url,
                 "source_sha256": source_hash,
                 "clause_text_sha256": latin_hash},
                "exact_clause_hash_verified" if not coordinate or start is None or end is None
                else "exact_clause_span_and_hash_verified")

    # Older ingestion rows carry only a containing-canon span. Recover the
    # clause span from the pinned normalized page, requiring a unique exact hit.
    parent = row.get("latin_source_span") or supplied.get("containing_canon_span")
    if not parent or not source_url:
        return None, "exact_clause_hash_or_span_missing"
    page = normalized_source_page(source_url)
    if not page or page.get("integrity_error"):
        return None, "pinned_source_page_unavailable_or_changed"
    if source_hash and source_hash != page["sha256"]:
        return None, "source_page_hash_mismatch"
    start, end = parent.get("start"), parent.get("end")
    if not isinstance(start, int) or not isinstance(end, int) or not (0 <= start < end <= len(page["text"])):
        return None, "invalid_containing_source_span"
    parent_text = page["text"][start:end]
    first = parent_text.find(latin)
    if first < 0 or parent_text.find(latin, first + 1) >= 0:
        return None, "clause_not_uniquely_located_in_containing_span"
    clause_start = start + first
    clause_end = clause_start + len(latin)
    recovered = {
        "source_url": source_url,
        "source_sha256": page["sha256"],
        "source_lock_sha256": page["lock_sha256"],
        "coordinate": "normalized_page_text",
        "start": clause_start,
        "end": clause_end,
        "clause_text_sha256": latin_hash,
        "containing_canon_span": {"start": start, "end": end},
    }
    return recovered, "exact_clause_span_recovered_from_pinned_parent"


@lru_cache(maxsize=None)
def verified_source_correction_review(correction_id: str | None) -> dict | None:
    """Accept a coordinator review only for the exact registered correction."""
    if not correction_id:
        return None
    registry = load(ROOT / "data/source_corrections.json")
    correction = next((entry for entry in registry["corrections"]
                       if entry.get("id") == correction_id and entry.get("active") is not False), None)
    if not correction:
        return None
    review = correction.get("central_source_review")
    if not isinstance(review, dict) or review.get("decision") != "accepted":
        return None
    proposal = {key: value for key, value in correction.items() if key != "central_source_review"}
    serialized = json.dumps(proposal, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    proposal_hash = hashlib.sha256(serialized.encode("utf-8")).hexdigest()
    if review.get("source_record_sha256") != proposal_hash:
        return None
    return review


def registered_prior_extraction_verified(row: dict, alternate: dict | None) -> bool:
    """Verify the retained registered slices before crediting an alternate extraction."""
    anomaly = row.get("source_anomaly")
    if not alternate or not isinstance(anomaly, dict):
        return False
    previous = anomaly.get("previous_extraction_witness") or {}
    text = anomaly.get("previous_extraction_text")
    if not isinstance(text, str) or not text or previous.get("coordinate") != "normalized_registered_block_text_slices":
        return False
    registered, _ = exact_registered_clause_witness(row, text)
    if (registered is None or any(previous.get(key) != registered.get(key) for key in
            ("source_url", "source_sha256", "clause_text_sha256"))
            or alternate.get("source_sha256") != registered.get("source_sha256")):
        return False
    raw_slices = [(p.get("paragraph_index"), p.get("start"), p.get("end"),
                   p.get("text_sha256") or p.get("slice_sha256")) for p in previous.get("slices", [])]
    registered_slices = [(p["paragraph_index"], p["start"], p["end"], p["slice_sha256"])
                         for p in registered["slices"]]
    return raw_slices == registered_slices


def row_stable_id(row: dict, canon: int | None = None) -> str:
    canon = int(row.get("canon", canon))
    clause = str(row.get("clause") or row.get("id") or "main")
    return row.get("stable_id") or f"CIC:{canon}:{clause}@reconciled"


def has_exact_source_coordinates(witness: dict | None) -> bool:
    if not witness or not witness.get("coordinate"):
        return False
    if isinstance(witness.get("start"), int) and isinstance(witness.get("end"), int):
        return witness["start"] < witness["end"]
    slices = witness.get("slices")
    if witness.get("coordinate") == "official_erratum_composite":
        return (isinstance(slices, list) and len(slices) == 2 and all(
            isinstance(item.get("page_zero_based"), int) and isinstance(item.get("start"), int)
            and isinstance(item.get("end"), int) and item["start"] < item["end"]
            and re.fullmatch(r"[0-9a-f]{64}", str(item.get("clause_text_sha256", ""))) for item in slices))
    if witness.get("coordinate") == "normalized_pdf_page_text_slices":
        return (witness.get("join_rule") == "single_space" and isinstance(slices, list)
                and len(slices) >= 2 and all(
                    isinstance(item.get("page_zero_based"), int)
                    and isinstance(item.get("start"), int)
                    and isinstance(item.get("end"), int) and item["start"] < item["end"]
                    and re.fullmatch(r"[0-9a-f]{64}", str(item.get("text_sha256", "")))
                    for item in slices))
    if witness.get("coordinate") == "normalized_pdf_page_text_joined":
        return (witness.get("join_rule") == "join_ordered_adjacent_page_slices_with_single_space"
                and isinstance(slices, list) and len(slices) >= 2 and all(
                    isinstance(item.get("page_zero_based"), int)
                    and isinstance(item.get("start"), int)
                    and isinstance(item.get("end"), int) and item["start"] < item["end"]
                    and re.fullmatch(r"[0-9a-f]{64}", str(item.get("page_text_sha256", "")))
                    and re.fullmatch(r"[0-9a-f]{64}", str(item.get("clause_text_sha256", "")))
                    for item in slices))
    return (witness.get("coordinate") == "normalized_registered_block_text_slices" and
            witness.get("join_rule") == "single_ASCII_space_between_registered_slices" and
            isinstance(slices, list) and bool(slices) and all(
                isinstance(item.get("paragraph_index"), int) and
                isinstance(item.get("start"), int) and
                isinstance(item.get("end"), int) and item["start"] < item["end"] and
                re.fullmatch(r"[0-9a-f]{64}", str(item.get("slice_sha256", "")))
                for item in slices))


def assess_clause(row: dict, roster: dict, book: int) -> dict:
    if row.get("source_correction_id") and ("controlling_latin_text" in row or "controlling_source_witness" in row):
        # Preserve the pinned HTML witness while screening the independently
        # identified corrective PDF passage. The ordinary exact-witness checks
        # below must validate the alternate text against its own coordinates.
        original_witness = row.get("source_witness") or {}
        controlling_witness = row.get("controlling_source_witness") or {}
        raw_provenance = dict(row.get("source_provenance") or {})
        if row.get("raw_source_witness"):
            raw_provenance["raw_web_witness"] = row["raw_source_witness"]
        elif original_witness and original_witness != controlling_witness:
            raw_provenance["raw_web_witness"] = original_witness
        anomaly = row.get("source_anomaly") or {}
        raw_latin = row.get("raw_latin_text")
        if raw_latin is None and isinstance(anomaly, dict):
            raw_latin = anomaly.get("archive_latin_text")
        if raw_latin is None and original_witness != controlling_witness:
            raw_latin = row.get("latin_text")
        if isinstance(raw_latin, str):
            raw_provenance["raw_web_latin_sha256"] = hashlib.sha256(raw_latin.encode("utf-8")).hexdigest()
        row = {
            **row,
            "source_provenance": raw_provenance,
            "latin_text": row.get("controlling_latin_text"),
            "source_witness": controlling_witness,
        }
    latin = row.get("latin_text") if isinstance(row.get("latin_text"), str) else ""
    english = row.get("english_text") or ""
    clause = str(row.get("clause") or row.get("id") or "main")
    witness, witness_status = exact_latin_source_witness(row, roster, latin)
    assessed_row = {**row, "source_witness": witness or {}}
    # Latin is the primary lexical screen. English is preserved for review but
    # may reflect earlier wording; it is not used to override the Latin cue.
    cues = {name: [m.group(0) for m in regex.finditer(latin)][:8]
            for name, regex in COMPILED.items()}
    cues = {name: hits for name, hits in cues.items() if hits}
    issues = ["legislative_history_and_effective_scope_unverified"]
    issues.extend(f"{name}_requires_case_review" for name in cues)
    english_language_status = row.get("english_language_status")
    if english_language_status not in (None, "reviewed_current"):
        issues.append("english_witness_status_requires_review")
    english_translation_present = bool(english) and english_language_status not in {
        "translation_unavailable", "unavailable", "latin_in_english_page", "latin_text_in_english_witness_unusable"}
    if not english_translation_present:
        issues.append("english_translation_unavailable")
    if english_language_status in {"latin_in_english_page", "latin_text_in_english_witness_unusable"}:
        issues.append("english_page_contains_latin_not_english_translation")
    translation_discrepancy = row.get("translation_semantic_discrepancy")
    if translation_discrepancy:
        issues.append("translation_semantic_discrepancy_requires_review")
    translation_evidence = translation_metadata(row)
    if row.get("published_latin_variant"):
        issues.append("published_latin_variant_review_pending")
    if translation_evidence.get("alternate_english_witness") and not translation_evidence.get("alternate_english_span_verified"):
        issues.append("alternate_english_witness_verification_pending")
    if row.get("registered_version_comparison"):
        issues.append("registered_version_comparison_requires_review")
    source_correction_review = verified_source_correction_review(row.get("source_correction_id"))
    if row.get("source_correction_id") and not source_correction_review:
        # A separate documentary witness may verify the corrected clause
        # bytes without resolving the discrepancy in the original web page.
        issues.append("source_transcription_review_pending")
        issues.append("source_witness_conflict_review_pending")
    if witness and witness.get("coordinate") == "official_erratum_composite":
        issues.append("official_erratum_applicability_review_pending")
    if (witness and witness.get("editorial_correction") and
            witness["editorial_correction"].get("independent_review_pending") is True):
        issues.append("source_transcription_review_pending")
        issues.append("source_witness_conflict_review_pending")
    erratum = row.get("official_erratum_witness")
    erratum_verified = bool(erratum and witness and
                            verify_official_erratum(erratum, roster["canon"], clause, latin, witness))
    if erratum:
        issues.append("official_erratum_applicability_review_pending" if erratum_verified
                      else "official_erratum_witness_verification_pending")
    source_anomaly = row.get("source_anomaly")
    has_prior_extraction = isinstance(source_anomaly, dict) and "previous_extraction_witness" in source_anomaly
    prior_extraction_verified = bool(has_prior_extraction and registered_prior_extraction_verified(row, witness))
    if has_prior_extraction:
        issues.append("source_transcription_review_pending")
        if not prior_extraction_verified:
            issues.append("registered_prior_extraction_witness_verification_pending")
    supplementary_effect_id = row.get("supplementary_authority_effect_id")
    supplementary_authority = None
    if supplementary_effect_id:
        from build_ledger import verify_nontextual_source_witnesses
        effects = load(ROOT / "data/amendments/nontextual_effects.json")["effects"]
        effect = next((entry for entry in effects if entry["id"] == supplementary_effect_id), None)
        verified = False
        if effect and f"{roster['canon']}:{clause}" in effect["affected_subdivisions"]:
            try:
                verified = verify_nontextual_source_witnesses(effect)
            except (ValueError, FileNotFoundError):
                pass
        supplementary_authority = {
            "effect_id": supplementary_effect_id, "source_record": effect,
            "source_slices_verified": verified,
            "model_declarations": row.get("supplementary_authority_declarations", []),
            "mapping_anchor": row.get("supplementary_authority_mapping_anchor") is True,
            "legal_applicability_certified": False,
        }
        issues.append("supplementary_authority_effective_scope_review_pending" if verified
                      else "supplementary_authority_source_verification_pending")
    if row.get("source_version") and not row["source_version"].get("earlier_history_complete"):
        issues.append("earlier_version_history_incomplete")
    witness_present = witness is not None
    if not witness_present:
        issues.append("exact_latin_clause_witness_missing")
    elif not has_exact_source_coordinates(witness):
        issues.append("clause_hash_verified_without_source_coordinates")
    gap = LATIN_GAP_REVIEW.get((roster["canon"], clause)) if not witness_present else None
    theorem_names = row.get("proved_theorem_declarations") or []
    stage4_formalization = row.get("mathematical_formalization")
    if book in (4, 7) and stage4_formalization != "complete":
        issues.append("stage4_coverage_mapping_pending")
    recorded_c700 = (row.get("source_version") or {}).get("id") in {
        "CIC:700:whole:competentias_2022",
        "CIC:700:whole:expedit_2023",
    }
    focused_proofs = FOCUSED_PROOFS.get((roster["canon"], clause,
        (row.get("source_version") or {}).get("id")), [])
    # Stage 4 proofs are useful foundations, never Step 5 completion by
    # inheritance. No canon is certified by this mechanical screen.
    return {
        "provision": clause,
        "stable_id": row_stable_id(row, roster["canon"]),
        "source": source_ref(assessed_row, roster),
        "source_witness_status": witness_status,
        **translation_evidence,
        **({"official_erratum_witness": erratum, "official_erratum_span_verified": erratum_verified}
           if erratum else {}),
        **({"registered_alternate_extraction": source_anomaly,
            "registered_prior_extraction_span_verified": prior_extraction_verified} if has_prior_extraction else {}),
        **({"supplementary_authority": supplementary_authority} if supplementary_authority else {}),
        **({"historical_editorial_source_correction": witness["editorial_correction"]}
           if witness and witness.get("editorial_correction") else {}),
        **({"editorial_source_correction": {
            "correction_id": row["source_correction_id"],
            "raw_web_provenance": row.get("source_provenance"),
            "source_anomaly": row.get("source_anomaly"),
            "independent_transcription_review_pending": source_correction_review is None,
            **({"central_source_review": source_correction_review}
               if source_correction_review else {}),
        }} if row.get("source_correction_id") else {}),
        "source_span": ({key: witness[key] for key in
            ("coordinate", "start", "end", "containing_canon_span", "slices", "join_rule", "replacement_from", "replacement_to")
            if key in witness} if has_exact_source_coordinates(witness) else None),
        "legislative_version": row.get("source_version"),
        "latin_excerpt_sha256": hashlib.sha256(latin.encode()).hexdigest() if latin else None,
        "latin_text_present": bool(latin),
        "english_witness_text_present": bool(english),
        "english_text_present": english_translation_present,
        "source_span_present": has_exact_source_coordinates(witness),
        "alignment_status": row.get("alignment_status", "unreviewed"),
        "english_language_status": row.get("english_language_status", "unreviewed"),
        "specific_condition_cues_latin": cues,
        "condition_screen": "candidate_cues_found" if cues else "no_cue_identified_not_proof_of_absence",
        "stage4_module": row.get("lean_module"),
        "stage4_theorems": theorem_names,
        "stage4_formalization_status": stage4_formalization,
        "stage5_status": ("partially_integrated_focused_rule" if focused_proofs
                          else "partially_integrated_recorded_version_only" if recorded_c700
                          else "assessed_pending_integration"),
        "stage5_proof_scope": (focused_proofs or
            (["ApplicabilityTests: generated canon 700 recorded version boundary"]
             if recorded_c700 else [])),
        "mechanically_assessed": witness_present,
        "latin_gap_review": ({"reason": gap[0], "finding": gap[1],
            "authoritative_latin_url": gap[2], "exact_clause_span_certified": False}
            if gap else None),
        "individual_applicability_screen_complete": True,
        "independent_legal_review": False,
        "fully_integrated": False,
        "unresolved_applicability": sorted(set(issues)),
    }


def summarize(records: list[dict]) -> dict:
    per_book = {}
    for book, (lo, hi) in enumerate(BOUNDARIES, 1):
        group = [r for r in records if r["book"] == book]
        assessed = sum(r["mechanically_assessed"] for r in group)
        screened = sum(r.get("individually_assessed", False) for r in group)
        integrated = sum(r["fully_integrated"] for r in group)
        provisions = [p for r in group for p in r["provisions"]]
        per_book[str(book)] = {
            "range": [lo, hi], "total_canons": hi - lo + 1,
            "assessed_canons": assessed,
            "individually_assessed_canons": screened,
            "assessment_percentage": round(100 * screened / (hi - lo + 1), 2),
            "latin_source_supported_percentage": round(100 * assessed / (hi - lo + 1), 2),
            "fully_integrated_canons": integrated,
            "full_integration_percentage": round(100 * integrated / (hi - lo + 1), 2),
            "assessed_provisions": sum(p["mechanically_assessed"] for p in provisions),
            "fully_integrated_provisions": sum(p["fully_integrated"] for p in provisions),
            "partial_provisions": sum(p["stage5_status"].startswith("partially")
                                      for p in provisions),
        }
    return per_book


def markdown(state: dict) -> str:
    records = state["records"]
    clauses = [p for r in records for p in r["provisions"]]
    issue_counts = Counter(i for p in clauses for i in p["unresolved_applicability"])
    exact_spans = sum(p["source_span_present"] for p in clauses)
    hash_only = sum(p["mechanically_assessed"] and not p["source_span_present"] for p in clauses)
    lines = ["# Stage 5 canon applicability progress", "",
        "This is a mechanical provision-by-provision assessment of pinned source witnesses. "
        "It is not independent legal interpretation or law-in-force certification.", "",
        f"Current canon: **{state['current_canon']}**; book: **{state['current_book']}**.",
        f"Canons individually screened: **{sum(r.get('individually_assessed', False) for r in records)}/1752**. "
        f"Provisions screened: **{sum(p.get('individual_applicability_screen_complete', False) for p in clauses)}/{len(clauses)}**.",
        f"Verified clause-level Latin evidence: **{sum(r['mechanically_assessed'] for r in records)} canons, "
        f"{sum(p['mechanically_assessed'] for p in clauses)} provisions**; "
        f"**{exact_spans}** have exact coordinates and **{hash_only}** have a matching clause hash without coordinates. "
        "Source gaps remain unresolved.",
        f"Fully integrated: **{sum(r['fully_integrated'] for r in records)} canons, "
        f"{sum(p['fully_integrated'] for p in clauses)} provisions**. "
        f"Partially integrated provisions: **{sum(p['stage5_status'].startswith('partially') for p in clauses)}**.",
        "", "| Book | Canons screened | Screening | Latin supported canons | Fully integrated | Integration | Latin supported provisions |",
        "|---|---:|---:|---:|---:|---:|---:|"]
    for book, b in state["books"].items():
        lines.append(f"| {book} | {b['individually_assessed_canons']}/{b['total_canons']} | "
            f"{b['assessment_percentage']:.2f}% | {b['assessed_canons']} | {b['fully_integrated_canons']} | "
            f"{b['full_integration_percentage']:.2f}% | {b['assessed_provisions']} |")
    reconciliation = state.get("source_witness_reconciliation")
    if reconciliation:
        lines += ["", "## Registered source text reconciliation", "",
            f"Stage 5 reconciles exact pinned registered-instrument Latin slices for "
            f"{reconciliation['registered_instrument_rows_with_exact_identity']} amendment identities. "
            f"{reconciliation['text_mismatches_with_stage4_coverage']} identities have a different Latin text hash "
            f"in Stage 4 coverage; {reconciliation['unresolved_stage4_proof_to_text_mappings']} proof-to-text mappings "
            "remain pending, and known alternate-extractor cases are separately identified. "
            "Identity-level hashes, source URLs, and prior Stage 4 source witnesses are in `progress.json`. "
            "No interpretive or law-in-force conclusion is recorded."]
    lines += ["", "## Unresolved applicability issues", ""]
    lines += [f"- {name}: {count} provision witnesses" for name, count in issue_counts.most_common()]
    if state.get("book4_7_revisit"):
        lines += ["", "## Book IV and VII Step 5 revisit", "",
            "Source and theorem status is taken from the current main-branch Stage 4 coverage files. "
            "The Book VII coverage generator now maps reviewed parallel declarations to their source witnesses. "
            "Five adequacy candidates remain uncredited.", ""]
        for book in ("4", "7"):
            row = state["book4_7_revisit"][book]
            lines.append(f"- Book {book}: {row['provisions']} versioned witnesses; "
                f"{row['stage4_complete']} source-linked Stage 4 mappings on main; "
                f"{row['stage4_pending']} pending there; "
                f"{row['exact_latin_gaps']} exact Latin span gaps. "
                f"Coverage SHA-256: `{row['coverage_sha256']}`.")
        merged = state["book4_7_revisit"]["7"].get("merged_parallel_modules", [])
        lines.append(f"- Book VII merged parallel modules imported by `CanonLaw.lean`: "
            f"{len(merged)}; central proof-to-witness mapping has been regenerated.")
        proof_counts = state["book4_7_revisit"]["7"].get("merged_proof_evidence", {})
        lines.append("- Merged assignment evidence: "
            f"{proof_counts.get('merged_locally_reviewed_pending_central_mapping', 0)} "
            "locally reviewed proof rows; "
            f"{proof_counts.get('merged_source_or_proof_blocked', 0)} source-blocked rows; "
            f"{proof_counts.get('merged_candidate_adequacy_review_pending', 0)} "
            "adequacy-review candidates. Three source spans recovered in focused tests "
            "are now reconciled in the central Book VII inventory.")
    reassessment = state.get("source_inventory_reassessment")
    if reassessment:
        lines += ["", "## Source inventory change review", "",
            f"Source inventory SHA-256 changed from `{reassessment['previous_source_inventory_sha256']}` "
            f"to `{reassessment['current_source_inventory_sha256']}` after source reconciliation.",
            f"All {reassessment['saved_identities_reassessed']} saved identities were reassessed; "
            f"Latin text hash changes: {reassessment['latin_text_hash_changes']}; "
            f"Latin source page hash changes: {reassessment['latin_source_page_hash_changes']}.",
            "English witness changes are recorded separately and do not certify translation quality or law in force."]
        for change in reassessment["english_translation_realignments"]:
            lines.append(f"- {change['stable_id']}: English text hash "
                f"`{change['previous_english_sha256']}` to `{change['current_english_sha256']}`; "
                f"{change['reason']}")
    gaps = [(r["canon"], p["provision"], p.get("latin_gap_review"))
            for r in records for p in r["provisions"] if not p["mechanically_assessed"]]
    if gaps:
        lines += ["", "## Exact Latin clause-span gaps", "",
            "These records lack a verified clause-level hash or exact span. "
            "No fallback to English wording or a page-level witness is counted as Latin evidence.", "",
            "Whole-corpus follow-up: `review/stage5/latin-gap-review.md`.", "",
            "| Canon | Provision | Why the exact label has no Latin span |", "|---:|---|---|"]
        for canon, clause, gap in gaps:
            if gap and gap.get("authoritative_latin_url"):
                reason = f"[{gap['reason']}]({gap['authoritative_latin_url']})"
            elif gap:
                reason = gap["reason"]
            else:
                reason = "No exact clause-level hash or span was available."
            lines.append(f"| {canon} | {clause} | {reason} |")
    lines += ["", "## New theorems and verification", ""]
    lines += [f"- {item}" for item in state["theorems_and_verification"]]
    lines += ["", "## 25-canon checkpoints", ""]
    lines += [f"- Canons {c['start']}–{c['end']} (Book {c['book']} at end): "
              f"{c['assessed']} mechanically assessed; {c['provisions']} provisions; "
              f"{c['flagged']} with specific condition cues; "
              f"{c['fully_integrated']} fully integrated."
              for c in state["checkpoints"]]
    lines += ["", "Detailed canon and provision records, cue evidence, pending issues, "
              "source identifiers, and resume point are in `progress.json`.", ""]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--batch-size", type=int, default=25)
    parser.add_argument("--max-batches", type=int)
    parser.add_argument("--refresh-summary", action="store_true",
                        help="Reassess saved source evidence and rebuild summaries from current inventories")
    parser.add_argument("--accept-reviewed-source-change", action="store_true",
                        help="Accept a source inventory hash change after per-identity Latin hash review")
    parser.add_argument("--accept-reviewed-version-change", action="store_true",
                        help="Accept a registered version inventory hash change after exact version-delta review")
    parser.add_argument("--revisit-books-4-7", action="store_true",
                        help="Reassess Books IV and VII against current main-branch Stage 4 coverage")
    parser.add_argument("--sync-stage4", action="store_true",
                        help="Refresh Stage 4 proof metadata for all saved provision identities")
    args = parser.parse_args()
    if args.batch_size != 25:
        raise SystemExit("Stage 5 checkpoint size is fixed at 25 canons")
    roster = load(ROSTER)
    reconciled = load(SOURCE)["canons"]
    if len(roster) != 1752 or len(reconciled) != 1752:
        raise SystemExit("Expected contiguous canons 1-1752")
    coverage = coverage_rows(reconciled)
    registered = registered_version_rows()
    source_hash = sha(SOURCE)
    roster_hash = sha(ROSTER)
    state = load(JSON_PATH) if JSON_PATH.exists() else {
        "schema_version": 1, "method": "per-provision Latin cue assessment with explicit pending legal review",
        "source_inventory_sha256": source_hash, "canon_roster_sha256": roster_hash,
        "current_canon": 0, "current_book": None, "records": [], "checkpoints": [],
        "books": {}, "theorems_and_verification": [
            "LegislativeApplicability.lean: confirmation requires every gate; unknown selection abstains; reviewed-case result requires explicit source/fact soundness premises.",
            "ApplicabilityTests.lean: synthetic and generated version boundary, negative, unresolved, and contested cases checked by decide.",
            "lake build and tools/audit.py passed; see review/stage5/report.md and verification-logs/stage5-proof-audit.log."
        ]}
    source_inventory_changed = state["source_inventory_sha256"] != source_hash
    if state["canon_roster_sha256"] != roster_hash:
        raise SystemExit("Canon roster changed since checkpoint; review before resuming")
    if source_inventory_changed and not (args.refresh_summary and args.accept_reviewed_source_change):
        raise SystemExit("Source inventory changed since checkpoint; review before resuming")
    if (state.get("version_inventory_sha256") and
            state["version_inventory_sha256"] != sha(VERSIONS) and
            not (args.refresh_summary and args.accept_reviewed_version_change)):
        raise SystemExit("Registered version inventory changed since checkpoint; review before resuming")
    if len(state["records"]) != state["current_canon"]:
        raise SystemExit("Checkpoint count and resume canon disagree")
    if args.sync_stage4:
        book1 = load(ROOT / "review/stage4/coverage.json")["provisions"]
        central = {}
        # `coverage_rows` already contains Book I rows derived from the
        # reconciled inventory. Add only Book I's separately registered
        # amendment witnesses from the generated coverage file.
        central_rows = [row for rows in coverage.values() for row in rows]
        central_rows.extend(row for row in book1 if row.get("stable_id"))
        for row in central_rows:
            stable = row.get("stable_id") or f"CIC:{row['canon']}:{row['clause']}@reconciled"
            if stable in central:
                raise SystemExit(f"Duplicate Stage 4 identity {stable}")
            central[stable] = row
        # The live Vatican Code page had been mistaken for the original 1983
        # Book VI. Replace those saved pseudo-historical identities only after
        # verifying their exact pinned page hash; retain the genuine 2021 rows.
        superseded_page_sha = "8a85a5ec741dbc051f8f23b29a8bec86a9e96cbbba621d83064ab48be2e17d51"
        mistaken = [p for record in state["records"] for p in record["provisions"]
                    if 1311 <= record["canon"] <= 1399 and
                    p["source"]["version_track"] == "pinned_1983_archive_witness" and
                    p["source"]["latin_sha256"] == superseded_page_sha]
        authentic = [row for row in central.values() if 1311 <= row["canon"] <= 1399 and
                     row.get("version_track") == "pinned_1983_archive_witness"]
        if mistaken:
            if len(mistaken) != 261 or len(authentic) != 201:
                raise SystemExit("Book VI 1983 source migration count changed; review manually")
            mistaken_ids = {p["stable_id"] for p in mistaken}
            for record in state["records"][1310:1399]:
                record["provisions"] = [p for p in record["provisions"]
                                        if p["stable_id"] not in mistaken_ids]
            for row in authentic:
                record = state["records"][row["canon"] - 1]
                record["provisions"].append(assess_clause(row, roster[row["canon"] - 1], record["book"]))
            state["book6_historical_source_migration"] = {
                "misidentified_live_page_identities_removed": len(mistaken),
                "original_1983_AAS_OCR_identities_added": len(authentic),
                "old_page_sha256": superseded_page_sha,
                "visual_transcription_collation_complete": False,
                "legal_applicability_certified": False,
            }
        source_identity_migrations = []
        for record in state["records"]:
            for index, provision in enumerate(record["provisions"]):
                replacement_id = SOURCE_IDENTITY_REPLACEMENTS.get(provision["stable_id"])
                if replacement_id is None:
                    continue
                replacement = central.get(replacement_id)
                if (record["canon"] != 877 or provision["provision"] != "p2" or
                        replacement is None or replacement.get("source_version") is not None or
                        not replacement.get("source_anomaly")):
                    raise SystemExit("c.877 source identity migration no longer matches the collated witness")
                record["provisions"][index] = assess_clause(
                    replacement, roster[record["canon"] - 1], record["book"])
                source_identity_migrations.append({
                    "prior_stable_id": provision["stable_id"],
                    "replacement_stable_id": replacement_id,
                    "source_url": replacement["source_witness"]["source_url"],
                    "source_sha256": replacement["source_witness"]["source_sha256"],
                    "clause_text_sha256": replacement["source_witness"]["clause_text_sha256"],
                    "independent_transcription_review_pending": True,
                    "law_in_force_certified": False,
                })
        if source_identity_migrations:
            state["stage4_source_identity_migrations"] = source_identity_migrations
        # The English consolidation's c.604 p3 text is the registered 2022
        # insertion. The pinned Latin archive has no p3, so its old English-only
        # record is an alias, not a separate historical provision witness.
        alias = "CIC:604:p3@archive-unspanned"
        amendment = "CIC:604:p3@CIC:604:p3:competentias_2022"
        record604 = state["records"][603]
        aliases = [p for p in record604["provisions"] if p["stable_id"] == alias]
        if aliases:
            if len(aliases) != 1 or amendment not in central or not any(
                p["stable_id"] == amendment for p in record604["provisions"]):
                raise SystemExit("c.604 p3 alias identity cannot be reconciled")
            record604["provisions"] = [p for p in record604["provisions"]
                if p["stable_id"] != alias]
        saved = {p["stable_id"] for record in state["records"] for p in record["provisions"]}
        saved_by_id = {p["stable_id"]: p for record in state["records"]
                       for p in record["provisions"]}
        supplemental_historical_candidates = []
        for stable, row in central.items():
            if stable in saved:
                stage5_row = saved_by_id[stable]
                repair = CENTRAL_SOURCE_REPAIRS.get(stable)
                if repair:
                    central_witness = row.get("source_witness") or {}
                    review_path = ROOT / repair["review_record"]
                    review_record = json.loads(review_path.read_text(encoding="utf-8"))
                    if (central_witness.get("clause_text_sha256") != repair["corrected_clause_sha256"] or
                            review_record.get("stable_id") != stable or
                            review_record.get("decision") != "source punctuation normalized against exact same-byte PyMuPDF page extraction; translation omission documented separately; no replacement English translation invented" or
                            stage5_row["source"].get("source_text_sha256") not in {
                                repair["previous_clause_sha256"], repair["corrected_clause_sha256"]}):
                        raise SystemExit(f"Central source repair evidence no longer matches {stable}")
                    stage5_row["source"]["source_text_sha256"] = repair["corrected_clause_sha256"]
                    stage5_row["source"]["source_repair_review"] = {
                        "review_record": repair["review_record"],
                        "review_record_sha256": hashlib.sha256(review_path.read_bytes()).hexdigest(),
                        "status": "central_exact_source_recovery_reviewed",
                    }
                if (row.get("english_language_status") == "verified_historical_comparative_translation"
                        and row.get("translation_witness")):
                    translation = row["translation_witness"]
                    stage5_row["english_language_status"] = row["english_language_status"]
                    stage5_row["source"]["english_url"] = translation.get("source_url")
                    stage5_row["source"]["english_sha256"] = translation.get("source_sha256")
                    stage5_row["source"]["english_text_sha256"] = translation.get("text_sha256")
                continue
            if row.get("version_track") == "registered_1998_intermediate_witness":
                review_path = ROOT / "review/audit/comprehensive-semantic/integration/worker-3-batch-007-1998-version-inventory-review.json"
                review = json.loads(review_path.read_text(encoding="utf-8"))
                version = row.get("source_version") or {}
                witness = row.get("source_witness") or {}
                if (not args.accept_reviewed_version_change or
                        stable != "CIC:1371:maini1@CIC:1371:whole:ad_tuendam_fidem_1998" or
                        review.get("added_version_id") != version.get("id") or
                        review.get("new_version_inventory_sha256") != sha(VERSIONS) or
                        witness.get("clause_text_sha256") != hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest() or
                        version.get("effective_date") is not None or
                        version.get("law_in_force_certified") is not False):
                    raise SystemExit(f"Historical candidate source review does not authorize Stage 5 reconciliation: {stable}")
                supplemental_historical_candidates.append({
                    "stable_id": stable,
                    "version_id": version["id"],
                    "latin_source_sha256": witness["source_sha256"],
                    "latin_clause_sha256": witness["clause_text_sha256"],
                    "english_source_sha256": (row.get("translation_witness") or {}).get("source_sha256"),
                    "english_clause_sha256": (row.get("translation_witness") or {}).get("text_sha256"),
                    "review_record": str(review_path.relative_to(ROOT)).replace("\\", "/"),
                    "review_record_sha256": hashlib.sha256(review_path.read_bytes()).hexdigest(),
                    "primary_credit": 0,
                    "primary_assessment_status": "pending_assignment_manifest_review",
                    "law_in_force_certified": False,
                })
                continue
            version_id = (row.get("source_version") or {}).get("id")
            parent = f"CIC:{row['canon']}:main@{version_id}"
            if (row.get("version_track") != "registered_amendment_witness" or
                    parent not in saved or row.get("source_transcription_status") !=
                    "registered_slice_and_clause_hash_verified"):
                raise SystemExit(f"New Stage 4 identity requires manual Stage 5 reconciliation: {stable}")
            record = state["records"][row["canon"] - 1]
            record["provisions"].append(assess_clause(row, roster[row["canon"] - 1], record["book"]))
            saved.add(stable)
        if supplemental_historical_candidates:
            state["supplemental_historical_candidates"] = supplemental_historical_candidates
        theorem_declarations = [d for d in load(ROOT / "results/proof_dependencies.json")["declarations"]
                                if d["kind"] in ("theorem", "lemma")]
        theorem_by_name = {d["name"]: d for d in theorem_declarations}
        theorem_by_short = {}
        for declaration in theorem_declarations:
            theorem_by_short.setdefault(declaration["name"].rsplit(".", 1)[-1], []).append(declaration)
        seen = set()
        historical_source_corrections = []
        historical_editorial_corrections = []
        published_erratum_source_revisions = []
        for record in state["records"]:
            for provision in record["provisions"]:
                stable = provision["stable_id"]
                if stable not in central:
                    raise SystemExit(f"Stage 5 identity absent from Stage 4: {stable}")
                seen.add(stable)
                row = central[stable]
                translation_provenance = sync_translation_metadata(provision, row)
                provision.update(translation_provenance)
                if "translation_semantic_discrepancy" not in translation_provenance:
                    provision.pop("translation_semantic_discrepancy", None)
                else:
                    provision["unresolved_applicability"] = sorted(
                        set(provision["unresolved_applicability"]) |
                        {"translation_semantic_discrepancy_requires_review"})
                if stable == "CIC:835:p4@archive-853b93dd0ad7":
                    registry = load(ROOT / "data/source_corrections.json")
                    withdrawn = next((entry for entry in registry["corrections"]
                                      if entry["id"] == "WEB-835-P4"), None)
                    erratum = row.get("official_erratum_witness")
                    prior_editorial = provision.get("editorial_source_correction") or {}
                    if (not withdrawn or withdrawn.get("active") is not False or
                            withdrawn.get("withdrawal_evidence_id") != "AAS-1983-ERRATUM-835-P4" or
                            not erratum or erratum.get("id") != "AAS-1983-ERRATUM-835-P4" or
                            row.get("source_correction_id") or
                            row.get("source_witness", {}).get("clause_text_sha256") !=
                                hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest() or
                            not verify_official_erratum(erratum, 835, "p4", row["latin_text"],
                                                        row.get("source_witness")) or
                            (prior_editorial and prior_editorial.get("correction_id") != "WEB-835-P4")):
                        raise SystemExit("c835 p4 original publication and erratum review is incomplete")
                    reassessed = assess_clause(row, roster[record["canon"] - 1], record["book"])
                    if not reassessed.get("official_erratum_span_verified"):
                        raise SystemExit("c835 p4 erratum was not verified during Stage 5 assessment")
                    prior_hash = (provision.get("withdrawn_editorial_source_correction") or {}).get(
                        "prior_controlling_latin_sha256") or provision["latin_excerpt_sha256"]
                    for field in ("source", "source_witness_status", "source_span", "source_span_present",
                                  "latin_excerpt_sha256", "mechanically_assessed",
                                  "official_erratum_witness", "official_erratum_span_verified"):
                        provision[field] = reassessed[field]
                    if prior_hash != provision["latin_excerpt_sha256"]:
                        published_erratum_source_revisions.append({
                            "stable_id": stable,
                            "prior_latin_excerpt_sha256": prior_hash,
                            "corrected_latin_excerpt_sha256": provision["latin_excerpt_sha256"],
                            "official_erratum_id": erratum["id"],
                        })
                    provision.pop("editorial_source_correction", None)
                    provision["withdrawn_editorial_source_correction"] = {
                        "correction_id": withdrawn["id"],
                        "status": withdrawn["status"],
                        "withdrawal_evidence_id": withdrawn["withdrawal_evidence_id"],
                        "prior_controlling_latin_sha256": prior_hash,
                    }
                    provision["unresolved_applicability"] = sorted(
                        (set(provision["unresolved_applicability"]) - {
                            "source_transcription_review_pending",
                            "source_witness_conflict_review_pending",
                        }) | set(reassessed["unresolved_applicability"]))
                if stable in {
                        "CIC:881:main@archive-853b93dd0ad7",
                        "CIC:882:main@archive-853b93dd0ad7"}:
                    erratum = row.get("official_erratum_witness")
                    if (not erratum or
                            erratum.get("id") != f"AAS-1983-ERRATUM-{record['canon']}-MAIN" or
                            row.get("source_witness", {}).get("clause_text_sha256") !=
                                hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest() or
                            not verify_official_erratum(erratum, record["canon"], "main",
                                                        row["latin_text"], row.get("source_witness"))):
                        raise SystemExit(f"c{record['canon']} exact published erratum review is incomplete")
                    reassessed = assess_clause(row, roster[record["canon"] - 1], record["book"])
                    if (not reassessed.get("official_erratum_span_verified") or
                            provision["latin_excerpt_sha256"] != reassessed["latin_excerpt_sha256"]):
                        raise SystemExit(f"c{record['canon']} Stage 5 archive source changed unexpectedly")
                    for field in ("source", "source_witness_status", "source_span", "source_span_present",
                                  "official_erratum_witness", "official_erratum_span_verified"):
                        provision[field] = reassessed[field]
                    provision["unresolved_applicability"] = sorted(
                        set(provision["unresolved_applicability"]) |
                        set(reassessed["unresolved_applicability"]))
                if stable == "CIC:861:p2@archive-853b93dd0ad7":
                    supplement = row.get("article11_supplementary_source_provenance") or {}
                    witnesses = supplement.get("source_witnesses") or {}
                    original = witnesses.get("promulgated_aas_latin_original") or {}
                    english = witnesses.get("official_conflicting_english_translation") or {}
                    if (row.get("source_correction_id") != "WEB-861-P2" or
                            row.get("source_transcription_status") != "exact_clause_span_hash_verified" or
                            row.get("source_witness", {}).get("clause_text_sha256") != hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest() or
                            row.get("controlling_source_witness", {}).get("clause_text_sha256") != provision["latin_excerpt_sha256"] or
                            original.get("verification") != "exact_document_and_slices_verified" or
                            english.get("verification") != "exact_document_and_slices_verified" or
                            supplement.get("example_translation_usable_for_model") is not False or
                            supplement.get("example_paragraph_model_declarations") != []):
                        raise SystemExit("c861 p2 exact statutory and Article 11 source review is incomplete")
                    provision["supplementary_authority_source_conflict"] = {
                        "instrument": supplement["instrument"],
                        "article": supplement["article"],
                        "evidence_path": supplement["evidence_path"],
                        "raw_archive_latin_clause_sha256": row["source_witness"]["clause_text_sha256"],
                        "controlling_aas_latin_clause_sha256": row["controlling_source_witness"]["clause_text_sha256"],
                        "original_latin_sha256": original["sha256"],
                        "conflicting_english_sha256": english["sha256"],
                        "minister_role_translation_status": supplement["minister_role_translation_status"],
                        "opening_paragraph_model_declarations": supplement["opening_paragraph_model_declarations"],
                        "example_paragraph_model_declarations": [],
                        "example_translation_usable_for_model": False,
                        "law_in_force_certified": False,
                    }
                    provision["unresolved_applicability"] = sorted(
                        set(provision["unresolved_applicability"]) - {
                            "source_transcription_review_pending",
                            "source_witness_conflict_review_pending",
                        })
                if "@1983-aas-" in stable and record["book"] == 6:
                    new_source = source_ref(row, roster[record["canon"] - 1])
                    new_text_hash = hashlib.sha256(row["latin_text"].encode()).hexdigest()
                    if provision["latin_excerpt_sha256"] != new_text_hash:
                        historical_source_corrections.append({
                            "stable_id": stable,
                            "prior_latin_excerpt_sha256": provision["latin_excerpt_sha256"],
                            "corrected_latin_excerpt_sha256": new_text_hash,
                        })
                    if (provision["source"] != new_source or
                            provision["latin_excerpt_sha256"] != new_text_hash):
                        provision["source"] = new_source
                        provision["latin_excerpt_sha256"] = new_text_hash
                    if (row.get("source_witness") or {}).get("editorial_correction"):
                        reassessed = assess_clause(row, roster[record["canon"] - 1], record["book"])
                        for field in ("source", "source_witness_status", "source_span", "source_span_present",
                                      "latin_excerpt_sha256", "mechanically_assessed",
                                      "historical_editorial_source_correction"):
                            if field in reassessed:
                                provision[field] = reassessed[field]
                        residual = set(provision.get("unresolved_applicability", []))
                        correction = row["source_witness"]["editorial_correction"]
                        if correction.get("independent_review_pending") is False:
                            residual -= {"source_transcription_review_pending",
                                         "source_witness_conflict_review_pending"}
                        provision["unresolved_applicability"] = sorted(
                            residual | set(reassessed["unresolved_applicability"]))
                        historical_editorial_corrections.append({
                            "stable_id": stable,
                            "source_witness_status": reassessed["source_witness_status"],
                            "editorial_correction": (row["source_witness"]["editorial_correction"]),
                            "independent_review_pending": correction.get("independent_review_pending") is True,
                        })
                status = row.get("mathematical_formalization")
                provision["stage4_module"] = row.get("lean_module")
                modules = row.get("mapping_modules") or []
                if row.get("lean_module"):
                    modules = modules + [row["lean_module"]]
                paths = {m.replace(".", "/") + ".lean" if not m.endswith(".lean") else m
                         for m in modules}
                resolved = []
                for name in row.get("proved_theorem_declarations") or row.get("lean_declarations") or []:
                    exact = theorem_by_name.get(name)
                    candidates = ([exact] if exact and exact["file"] in paths else
                        [d for d in theorem_by_short.get(name.rsplit(".", 1)[-1], [])
                         if d["file"] in paths])
                    if not candidates:
                        candidates = theorem_by_short.get(name.rsplit(".", 1)[-1], [])
                    if len(candidates) == 1:
                        resolved.append(candidates[0]["name"])
                refreshed = list(dict.fromkeys(resolved))
                prior = provision.get("stage4_theorems") or []
                provision["stage4_theorems"] = (
                    prior if len(prior) == len(refreshed) and set(prior) == set(refreshed)
                    else refreshed
                )
                provision["stage4_formalization_status"] = (
                    "mapping_pending" if status in ("complete", "complete_relative_to_local_witness")
                    and not provision["stage4_theorems"] else status)
            record["unresolved_applicability"] = sorted({issue for provision in record["provisions"]
                for issue in provision["unresolved_applicability"]})
            record["mechanically_assessed"] = all(p["mechanically_assessed"]
                for p in record["provisions"])
        supplemental_ids = {item["stable_id"] for item in supplemental_historical_candidates}
        if seen != set(central) - supplemental_ids:
            raise SystemExit(f"Stage 4 identities absent from Stage 5: {sorted(set(central) - seen - supplemental_ids)[:10]}")
        state["stage4_coverage_sync"] = {
            "identities": len(seen),
            "supplemental_historical_candidates_without_primary_credit": len(supplemental_ids),
            "status_source": "central_stage4_inventory",
            "deduplicated_stage5_aliases": [alias],
            "legal_applicability_certified": False}
        prior_corrections = [r for r in state.get("book6_historical_OCR_corrections", [])
                             if r["prior_latin_excerpt_sha256"] != r["corrected_latin_excerpt_sha256"]
                             and "@1983-aas-" in r["stable_id"]]
        state["book6_historical_OCR_corrections"] = list({r["stable_id"]: r for r in
            prior_corrections + historical_source_corrections}.values())
        state["published_erratum_source_revisions"] = list({r["stable_id"]: r for r in
            state.get("published_erratum_source_revisions", []) +
            published_erratum_source_revisions}.values())
        state["book6_historical_editorial_corrections"] = historical_editorial_corrections
        state["books"] = summarize(state["records"])
        for checkpoint in state["checkpoints"]:
            group = state["records"][checkpoint["start"] - 1:checkpoint["end"]]
            checkpoint["assessed"] = sum(r["mechanically_assessed"] for r in group)
            checkpoint["provisions"] = sum(len(r["provisions"]) for r in group)
        atomic_write(JSON_PATH, json.dumps(state, indent=2, ensure_ascii=False) + "\n")
        atomic_write(MD_PATH, markdown(state))
        print(f"synced Stage 4 metadata for {len(seen)} saved identities", flush=True)
        return
    if args.revisit_books_4_7:
        revisit = {}
        merged7 = merged_book7_proofs()
        for book in (4, 7):
            coverage_path = ROOT / "review" / "stage4" / f"book{book}-coverage.json"
            for record in state["records"]:
                if record["book"] != book:
                    continue
                canon = record["canon"]
                rows = list(coverage.get(canon, []))
                if not rows:
                    raise SystemExit(f"Book {book} coverage missing canon {canon}")
                known = {row.get("stable_id", "") for row in rows}
                rows += [row for row in registered.get(canon, [])
                    if not any(row["source_version"]["id"] in stable for stable in known)]
                actual = {str(row.get("clause") or row.get("id")) for row in rows}
                prior = {p["provision"] for p in record["provisions"]}
                if actual != prior:
                    raise SystemExit(f"Book {book} provision identity changed at canon {canon}: "
                                     f"missing={prior - actual}, added={actual - prior}")
                record["provisions"] = [assess_clause(row, roster[canon - 1], book)
                                        for row in rows]
                if book == 7:
                    for provision in record["provisions"]:
                        proof = merged7.get(provision["stable_id"])
                        if proof:
                            provision["merged_stage4_proof"] = proof
                            if proof["status"] == "merged_locally_reviewed_pending_central_mapping" and \
                                    provision["stage4_formalization_status"] != "complete":
                                provision["unresolved_applicability"].append(
                                    "merged_proof_witness_reconciliation_pending")
                record["mechanically_assessed"] = all(p["mechanically_assessed"]
                    for p in record["provisions"])
                record["individually_assessed"] = True
                record["fully_integrated"] = False
                record["partial_provisions"] = sum(p["stage5_status"].startswith("partially")
                    for p in record["provisions"])
                record["unresolved_applicability"] = sorted({issue
                    for p in record["provisions"]
                    for issue in p["unresolved_applicability"]})
            provisions = [p for r in state["records"] if r["book"] == book
                          for p in r["provisions"]]
            revisit[str(book)] = {
                "provisions": len(provisions),
                "stage4_complete": sum(p["stage4_formalization_status"] == "complete"
                                       for p in provisions),
                "stage4_pending": sum(p["stage4_formalization_status"] != "complete"
                                      for p in provisions),
                "exact_latin_gaps": sum(not p["mechanically_assessed"] for p in provisions),
                "coverage_sha256": sha(coverage_path),
                "stage5_law_in_force_certified": False,
            }
            if book == 7:
                root_imports = (ROOT / "CanonLaw.lean").read_text(encoding="utf-8")
                merged = sorted((ROOT / "CanonLaw/BookVII/Parallel").glob("*.lean"))
                revisit[str(book)]["merged_parallel_modules"] = [
                    path.relative_to(ROOT).as_posix() for path in merged
                    if f"import CanonLaw.BookVII.Parallel.{path.stem}" in root_imports]
                revisit[str(book)]["parallel_checkpoint"] = (
                    "review/stage4/book7-parallel/progress.md")
                statuses = Counter(p["status"] for p in merged7.values())
                revisit[str(book)]["merged_proof_evidence"] = dict(statuses)
        state["book4_7_revisit"] = revisit
        state["books"] = summarize(state["records"])
        for checkpoint in state["checkpoints"]:
            group = state["records"][checkpoint["start"] - 1:checkpoint["end"]]
            checkpoint["assessed"] = sum(r["mechanically_assessed"] for r in group)
            checkpoint["provisions"] = sum(len(r["provisions"]) for r in group)
            checkpoint["flagged"] = sum(any(p["specific_condition_cues_latin"]
                for p in r["provisions"]) for r in group)
        atomic_write(JSON_PATH, json.dumps(state, indent=2, ensure_ascii=False) + "\n")
        atomic_write(MD_PATH, markdown(state))
        print("revisited Books IV and VII against current main-branch coverage", flush=True)
        return
    if args.refresh_summary:
        source_reassessment = {
            "previous_source_inventory_sha256": state["source_inventory_sha256"],
            "current_source_inventory_sha256": source_hash,
            "saved_identities_reassessed": 0,
            "latin_text_hash_changes": 0,
            "latin_text_changes": [],
            "latin_source_page_hash_changes": 0,
            "latin_source_page_changes": [],
            "english_translation_realignments": [],
            "law_in_force_certified": False,
        }
        registered_by_id = {row["stable_id"]: row
                            for rows in registered.values() for row in rows}
        book1_registered_stage4 = {
            row["stable_id"]: row
            for row in load(ROOT / "review/stage4/coverage.json")["provisions"]
            if row.get("stable_id") and row["canon"] <= 203
        }
        source_text_reconciliations = []
        for record in state["records"]:
            canon = record["canon"]
            record["individually_assessed"] = True
            raw_rows = list(coverage.get(canon) or reconciled[canon - 1]["clauses"])
            existing = {row_stable_id(row, canon) for row in raw_rows}
            raw_rows += [row for row in registered.get(canon, [])
                         if row_stable_id(row, canon) not in existing]
            raw_by_id = {row_stable_id(row, canon): row for row in raw_rows}
            refreshed = []
            for previous in record["provisions"]:
                stage4_raw = raw_by_id.get(previous["stable_id"])
                registered_raw = registered_by_id.get(previous["stable_id"])
                if registered_raw and previous["stable_id"] in book1_registered_stage4:
                    stage4_raw = book1_registered_stage4[previous["stable_id"]]
                    if ((stage4_raw.get("source_version") or {}).get("id") !=
                            (registered_raw.get("source_version") or {}).get("id") or
                            stage4_raw.get("latin_text") != registered_raw.get("latin_text")):
                        raise SystemExit(f"Book I registered Stage 4 source changed: {previous['stable_id']}")
                raw = stage4_raw
                alignment = None
                if registered_raw and stage4_raw:
                    stage4_latin = stage4_raw.get("latin_text") or ""
                    registered_latin = registered_raw.get("latin_text") or ""
                    stage4_hash = hashlib.sha256(stage4_latin.encode("utf-8")).hexdigest()
                    registered_hash = hashlib.sha256(registered_latin.encode("utf-8")).hexdigest()
                    raw = {**stage4_raw, **registered_raw}
                    # Keep the source translation/status already reviewed in Stage 4;
                    # Latin source text and its exact witness come from the registered instrument.
                    for key in ("english_text", "translation_witness", "english_language_status"):
                        if key in stage4_raw:
                            raw[key] = stage4_raw[key]
                    if stage4_hash != registered_hash:
                        alignment = {
                            "status": "registered_instrument_text_differs_from_stage4_coverage",
                            "stage4_latin_text_sha256": stage4_hash,
                            "registered_latin_text_sha256": registered_hash,
                            "stage4_source_witness": stage4_raw.get("source_witness"),
                            "registered_source_url": (registered_raw.get("source_witness") or {}).get("source_url"),
                            "registered_source_sha256": (registered_raw.get("source_witness") or {}).get("source_sha256"),
                            "legal_or_effective_date_conclusion": False,
                        }
                        alternate, _ = exact_other_pdf_witness(stage4_raw, stage4_latin)
                        if registered_prior_extraction_verified(stage4_raw, alternate):
                            alignment.update({
                                "resolution_status": "stage4_alternate_extraction_selected_from_same_locked_pdf",
                                "method": "Stage 4 records a PyMuPDF alternate extraction for the exact page; the registered pypdf slice contains the documented internal-space artifact",
                                "stage4_source_anomaly": stage4_raw["source_anomaly"],
                                "independent_visual_transcription_review_pending": True,
                            })
                            # Keep the alternate extraction and its page coordinates;
                            # it was recovered from the same locked official PDF.
                            raw = stage4_raw
                        else:
                            alignment.update({
                                "resolution_status": "stage4_proof_to_text_alignment_pending",
                                "method": "Stage 5 Latin screening uses the exact pinned registered instrument slices until the Stage 4 text and proof mapping are reconciled",
                            })
                        source_text_reconciliations.append({
                            "stable_id": previous["stable_id"], **alignment,
                        })
                if raw is None:
                    provision = {**previous,
                        "mechanically_assessed": False,
                        "source_span_present": False,
                        "source_span": None,
                        "source_witness_status": "source_identity_not_found_during_refresh",
                        "fully_integrated": False,
                    }
                    issues = set(provision.get("unresolved_applicability", []))
                    issues.add("exact_latin_clause_witness_missing")
                    provision["unresolved_applicability"] = sorted(issues)
                else:
                    provision = assess_clause(raw, roster[canon - 1], record["book"])
                    repair = CENTRAL_SOURCE_REPAIRS.get(previous["stable_id"])
                    if repair:
                        review_path = ROOT / repair["review_record"]
                        review_record = json.loads(review_path.read_text(encoding="utf-8"))
                        if (review_record.get("stable_id") != previous["stable_id"] or
                                review_record.get("decision") !=
                                "source punctuation normalized against exact same-byte PyMuPDF page extraction; translation omission documented separately; no replacement English translation invented" or
                                (raw.get("source_witness") or {}).get("clause_text_sha256") !=
                                repair["corrected_clause_sha256"] or
                                provision["source"].get("source_text_sha256") !=
                                repair["corrected_clause_sha256"] or
                                provision.get("source_witness_status") !=
                                "exact_clause_span_verified_in_locked_pdf"):
                            raise SystemExit(f"Central source repair evidence no longer matches {previous['stable_id']}")
                        provision["source"]["source_repair_review"] = {
                            "review_record": repair["review_record"],
                            "review_record_sha256": hashlib.sha256(review_path.read_bytes()).hexdigest(),
                            "status": "central_exact_source_recovery_reviewed",
                        }
                    if alignment:
                        provision["stage4_source_text_reconciliation"] = alignment
                        if alignment["resolution_status"] == "stage4_proof_to_text_alignment_pending":
                            provision["stage4_formalization_status"] = "source_text_reconciliation_pending"
                            issue = "stage4_source_text_reconciliation_pending"
                        else:
                            issue = "source_transcription_review_pending"
                        if issue not in provision["unresolved_applicability"]:
                            provision["unresolved_applicability"].append(issue)
                    if source_inventory_changed:
                        if previous.get("latin_excerpt_sha256") != provision.get("latin_excerpt_sha256"):
                            source_reassessment["latin_text_hash_changes"] += 1
                            source_reassessment["latin_text_changes"].append({
                                "stable_id": previous["stable_id"],
                                "previous_latin_excerpt_sha256": previous.get("latin_excerpt_sha256"),
                                "current_latin_excerpt_sha256": provision.get("latin_excerpt_sha256"),
                                "source_correction_id": provision.get("source_correction_id"),
                                "source_witness_status": provision.get("source_witness_status"),
                                "source_sha256": (provision.get("source") or {}).get("source_sha256"),
                                "exact_source_verified": provision.get("mechanically_assessed") is True and
                                    provision.get("source_witness_status") in {
                                        "exact_clause_span_verified_in_locked_pdf",
                                        "original_and_official_erratum_composite_verified_in_locked_pdf",
                                        "exact_clause_span_recovered_from_registered_witness",
                                        "exact_clause_span_and_hash_verified",
                                    },
                            })
                        old_latin_source = (previous.get("source") or {}).get("latin_sha256")
                        new_latin_source = (provision.get("source") or {}).get("latin_sha256")
                        if old_latin_source and new_latin_source and old_latin_source != new_latin_source:
                            source_reassessment["latin_source_page_hash_changes"] += 1
                            source_reassessment["latin_source_page_changes"].append({
                                "stable_id": previous["stable_id"],
                                "previous_source_sha256": old_latin_source,
                                "current_source_sha256": new_latin_source,
                                "source_correction_id": provision.get("source_correction_id"),
                                "source_witness_status": provision.get("source_witness_status"),
                                "exact_source_verified": provision.get("mechanically_assessed") is True and
                                    provision.get("source_witness_status") in {
                                        "exact_clause_span_verified_in_locked_pdf",
                                        "original_and_official_erratum_composite_verified_in_locked_pdf",
                                        "exact_clause_span_recovered_from_registered_witness",
                                        "exact_clause_span_and_hash_verified",
                                    },
                            })
                        source_reassessment["saved_identities_reassessed"] += 1
                    # Preserve separately recorded Stage 7 merge evidence; the
                    # Stage 5 source assessment itself is rebuilt from witnesses.
                    if "merged_stage4_proof" in previous:
                        provision["merged_stage4_proof"] = previous["merged_stage4_proof"]
                if source_inventory_changed and previous["stable_id"] in REVIEWED_SOURCE_TEXT_CHANGES:
                    reviewed_change = REVIEWED_SOURCE_TEXT_CHANGES[previous["stable_id"]]
                    observed = (raw or {}).get("translation_witness", {}).get("clause_text_sha256")
                    if observed != reviewed_change["current_english_sha256"]:
                        raise SystemExit(f"Reviewed English correction hash mismatch: {previous['stable_id']}")
                    source_reassessment["english_translation_realignments"].append({
                        "stable_id": previous["stable_id"], **reviewed_change,
                    })
                provision["individual_applicability_screen_complete"] = True
                if not provision["mechanically_assessed"]:
                    gap = LATIN_GAP_REVIEW.get((record["canon"], provision["provision"]))
                    if gap:
                        provision["latin_gap_review"] = {"reason": gap[0],
                            "finding": gap[1], "authoritative_latin_url": gap[2],
                            "exact_clause_span_certified": False}
                if not provision["mechanically_assessed"]:
                    issue = "exact_latin_clause_witness_missing"
                    if issue not in provision["unresolved_applicability"]:
                        provision["unresolved_applicability"].append(issue)
                refreshed.append(provision)
            record["provisions"] = refreshed
            record["unresolved_applicability"] = sorted({issue
                for provision in record["provisions"]
                for issue in provision["unresolved_applicability"]})
            record["mechanically_assessed"] = all(p["mechanically_assessed"]
                for p in record["provisions"])
            record["partial_provisions"] = sum(p["stage5_status"].startswith("partially")
                for p in record["provisions"])
        state["source_witness_reconciliation"] = {
            "registered_instrument_rows_with_exact_identity": len(registered_by_id),
            "text_mismatches_with_stage4_coverage": len(source_text_reconciliations),
            "unresolved_stage4_proof_to_text_mappings": sum(
                item["resolution_status"] == "stage4_proof_to_text_alignment_pending"
                for item in source_text_reconciliations),
            "alternate_extractor_disagreements_with_source_coordinates": sum(
                item["resolution_status"] == "stage4_alternate_extraction_selected_from_same_locked_pdf"
                for item in source_text_reconciliations),
            "mismatches": source_text_reconciliations,
            "interpretive_or_law_in_force_conclusions": 0,
        }
        for checkpoint in state["checkpoints"]:
            group = state["records"][checkpoint["start"]-1:checkpoint["end"]]
            checkpoint["assessed"] = sum(r["mechanically_assessed"] for r in group)
            checkpoint["provisions"] = sum(len(r["provisions"]) for r in group)
            checkpoint["flagged"] = sum(any(p["specific_condition_cues_latin"]
                for p in r["provisions"]) for r in group)
        state["version_inventory_sha256"] = sha(VERSIONS)
        if source_inventory_changed:
            if (source_reassessment["saved_identities_reassessed"] != sum(
                    len(record["provisions"]) for record in state["records"]) or
                    source_reassessment["latin_source_page_hash_changes"] != len(
                        source_reassessment["latin_source_page_changes"]) or
                    any(not item["exact_source_verified"]
                        for item in source_reassessment["latin_source_page_changes"]) or
                    source_reassessment["latin_text_hash_changes"] != len(
                        source_reassessment["latin_text_changes"]) or
                    any(not item["exact_source_verified"]
                        for item in source_reassessment["latin_text_changes"])):
                raise SystemExit("Reviewed source change lacks complete identity or exact-witness reconciliation")
            state["source_inventory_sha256"] = source_hash
            state["source_inventory_reassessment"] = source_reassessment
        verification = [
            "Prior repository-wide regression checkpoint: 94 tests passed before exact-source-witness hardening; verification-logs/stage5-regression.log.",
            "Current source-witness regression run: 10 tests passed (9 Stage 5 evidence-gate tests and 1 source-parser test); verification-logs/stage5-source-witness-regression.log.",
            "All 71 checkpoint ranges cover canons 1-1752 without gaps; 18 additional registered amendment witnesses were screened.",
        ]
        state["theorems_and_verification"] = [item for item in state["theorems_and_verification"]
            if not item.startswith("Stage 5 tracker regression suite passed:")]
        for item in verification:
            if item not in state["theorems_and_verification"]:
                state["theorems_and_verification"].append(item)
        state["books"] = summarize(state["records"])
        atomic_write(JSON_PATH, json.dumps(state, indent=2, ensure_ascii=False) + "\n")
        atomic_write(MD_PATH, markdown(state))
        print(f"refreshed {len(state['records'])} saved canon assessments", flush=True)
        return
    batches = 0
    while state["current_canon"] < 1752:
        start = state["current_canon"] + 1
        end = min(start + 24, 1752)
        new_records = []
        for canon in range(start, end + 1):
            roster_row = roster[canon - 1]
            source_row = reconciled[canon - 1]
            if int(roster_row["canon"]) != canon or int(source_row["id"]) != canon:
                raise SystemExit(f"Canon inventory mismatch at {canon}")
            book = book_of(canon)
            rows = list(coverage.get(canon) or source_row["clauses"])
            known = {row.get("stable_id", "") for row in rows}
            rows += [row for row in registered.get(canon, [])
                     if not any(row["source_version"]["id"] in stable
                                for stable in known)]
            provisions = [assess_clause(row, roster_row, book) for row in rows]
            assessed = bool(provisions) and all(p["mechanically_assessed"] for p in provisions)
            new_records.append({
                "canon": canon, "book": book,
                "provisions": provisions,
                "mechanically_assessed": assessed,
                "individually_assessed": True,
                "independent_legal_review": False,
                "fully_integrated": False,
                "partial_provisions": sum(p["stage5_status"].startswith("partially") for p in provisions),
                "unresolved_applicability": sorted({issue for p in provisions
                    for issue in p["unresolved_applicability"]}),
            })
        state["records"].extend(new_records)
        state["current_canon"] = end
        state["current_book"] = book_of(end)
        state["books"] = summarize(state["records"])
        state["checkpoints"].append({
            "start": start, "end": end, "book": book_of(end),
            "assessed": sum(r["mechanically_assessed"] for r in new_records),
            "provisions": sum(len(r["provisions"]) for r in new_records),
            "flagged": sum(any(p["specific_condition_cues_latin"] for p in r["provisions"])
                           for r in new_records),
            "fully_integrated": sum(r["fully_integrated"] for r in new_records),
        })
        OUT.mkdir(parents=True, exist_ok=True)
        atomic_write(JSON_PATH, json.dumps(state, indent=2, ensure_ascii=False) + "\n")
        atomic_write(MD_PATH, markdown(state))
        print(f"checkpoint {start}-{end}: {state['checkpoints'][-1]['assessed']} assessed, "
              f"{state['checkpoints'][-1]['provisions']} provisions, "
              f"{state['checkpoints'][-1]['flagged']} flagged", flush=True)
        batches += 1
        if args.max_batches is not None and batches >= args.max_batches:
            break


if __name__ == "__main__":
    main()
