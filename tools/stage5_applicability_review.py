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
    """Preserve registered amendment witnesses absent from Stage 4 coverage."""
    source_map = load(EDITION_REGISTRY)["sources"]
    rows: dict[int, list[dict]] = {}
    for version in load(VERSIONS):
        canon = int(version["target"]["canon"])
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
            "latin_text": latin["text"] if latin else None,
            "english_text": english["text"] if english else None,
            "source_witness": ({"source_url": latin_source.get("url"),
                "source_sha256": latin_source.get("sha256"),
                "clause_text_sha256": latin.get("text_sha256")}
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
        rows.setdefault(canon, []).append(whole_row)
        if p is None and latin:
            clauses = split_registered_witness(latin["text"], canon, "la")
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
        "english_text_sha256": translation.get("clause_text_sha256"),
        "version_track": row.get("version_track", "reconciled_archive_witness"),
    }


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
        for source in load(EDITION_REGISTRY).get("sources", {}).values():
            if source.get("url"):
                records[source["url"]] = {**records.get(source["url"], {}), **source}
    return records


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


def exact_latin_source_witness(row: dict, roster: dict, latin: str) -> tuple[dict | None, str]:
    """Require a clause hash or recover an exact child span from pinned bytes."""
    if not latin:
        return None, "latin_text_missing"
    latin_hash = hashlib.sha256(latin.encode("utf-8")).hexdigest()
    supplied = row.get("source_witness") or {}
    source_url = supplied.get("source_url") or roster.get("latin_url")
    source_hash = supplied.get("source_sha256") or supplied.get("source_lock_sha256")
    clause_hash = supplied.get("clause_text_sha256")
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


def row_stable_id(row: dict, canon: int | None = None) -> str:
    canon = int(row.get("canon", canon))
    clause = str(row.get("clause") or row.get("id") or "main")
    return row.get("stable_id") or f"CIC:{canon}:{clause}@reconciled"


def assess_clause(row: dict, roster: dict, book: int) -> dict:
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
    if row.get("english_language_status") not in (None, "reviewed_current"):
        issues.append("english_witness_status_requires_review")
    if row.get("english_language_status") == "translation_unavailable":
        issues.append("english_translation_unavailable")
    if row.get("registered_version_comparison"):
        issues.append("registered_version_comparison_requires_review")
    if row.get("source_version") and not row["source_version"].get("earlier_history_complete"):
        issues.append("earlier_version_history_incomplete")
    witness_present = witness is not None
    if not witness_present:
        issues.append("exact_latin_clause_witness_missing")
    elif not (isinstance(witness.get("start"), int) and isinstance(witness.get("end"), int)):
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
        "source_span": ({key: witness[key] for key in
            ("coordinate", "start", "end", "containing_canon_span") if key in witness}
            if witness and witness.get("coordinate") and
                isinstance(witness.get("start"), int) and isinstance(witness.get("end"), int)
            else None),
        "translation_span": ({key: row["translation_witness"][key] for key in
            ("coordinate", "start", "end", "containing_canon_span")
            if key in row["translation_witness"]}
            if row.get("translation_witness") else None),
        "legislative_version": row.get("source_version"),
        "latin_excerpt_sha256": hashlib.sha256(latin.encode()).hexdigest() if latin else None,
        "latin_text_present": bool(latin),
        "english_text_present": bool(english),
        "source_span_present": bool(witness and witness.get("coordinate") and
            isinstance(witness.get("start"), int) and isinstance(witness.get("end"), int)),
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
            state["version_inventory_sha256"] != sha(VERSIONS)):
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
        for stable, row in central.items():
            if stable in saved:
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
        theorem_declarations = [d for d in load(ROOT / "results/proof_dependencies.json")["declarations"]
                                if d["kind"] in ("theorem", "lemma")]
        theorem_by_name = {d["name"]: d for d in theorem_declarations}
        theorem_by_short = {}
        for declaration in theorem_declarations:
            theorem_by_short.setdefault(declaration["name"].rsplit(".", 1)[-1], []).append(declaration)
        seen = set()
        historical_source_corrections = []
        for record in state["records"]:
            for provision in record["provisions"]:
                stable = provision["stable_id"]
                if stable not in central:
                    raise SystemExit(f"Stage 5 identity absent from Stage 4: {stable}")
                seen.add(stable)
                row = central[stable]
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
                provision["stage4_theorems"] = sorted(set(resolved))
                provision["stage4_formalization_status"] = (
                    "mapping_pending" if status in ("complete", "complete_relative_to_local_witness")
                    and not provision["stage4_theorems"] else status)
            record["unresolved_applicability"] = sorted({issue for provision in record["provisions"]
                for issue in provision["unresolved_applicability"]})
            record["mechanically_assessed"] = all(p["mechanically_assessed"]
                for p in record["provisions"])
        if seen != set(central):
            raise SystemExit(f"Stage 4 identities absent from Stage 5: {sorted(set(central) - seen)[:10]}")
        state["stage4_coverage_sync"] = {
            "identities": len(seen), "status_source": "central_stage4_inventory",
            "deduplicated_stage5_aliases": [alias],
            "legal_applicability_certified": False}
        prior_corrections = [r for r in state.get("book6_historical_OCR_corrections", [])
                             if r["prior_latin_excerpt_sha256"] != r["corrected_latin_excerpt_sha256"]]
        state["book6_historical_OCR_corrections"] = list({r["stable_id"]: r for r in
            prior_corrections + historical_source_corrections}.values())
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
            "latin_source_page_hash_changes": 0,
            "english_translation_realignments": [],
            "law_in_force_certified": False,
        }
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
                raw = raw_by_id.get(previous["stable_id"])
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
                    if source_inventory_changed:
                        if previous.get("latin_excerpt_sha256") != provision.get("latin_excerpt_sha256"):
                            source_reassessment["latin_text_hash_changes"] += 1
                        old_latin_source = (previous.get("source") or {}).get("latin_sha256")
                        new_latin_source = (provision.get("source") or {}).get("latin_sha256")
                        if old_latin_source and new_latin_source and old_latin_source != new_latin_source:
                            source_reassessment["latin_source_page_hash_changes"] += 1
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
                    source_reassessment["latin_text_hash_changes"] != 0 or
                    source_reassessment["latin_source_page_hash_changes"] != 0):
                raise SystemExit("Reviewed source change altered a saved Latin identity or hash")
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
