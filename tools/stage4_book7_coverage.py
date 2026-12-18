"""Reconcile Book VII clause witnesses and Stage 4 declaration mappings.

Offsets are recovered only by exact unique matching inside pinned source spans.
The output is a work inventory, not source authentication or a law-in-force claim.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import digest, exact_span, pinned_page, read, registered_clauses, registered_translation


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    sources = {x["url"]: x for x in read("data/processed/sources.json")}
    registry = read("data/editions/registry.json")
    versions = [v for v in read("data/processed/provision_versions.json")
                if 1400 <= int(v["target"]["canon"]) <= 1752]
    cb = {int(c["id"]): c for c in corpus["canons"] if 1400 <= int(c["id"]) <= 1752}
    rb = {int(c["id"]): c for c in reconciled["canons"] if 1400 <= int(c["id"]) <= 1752}
    files = sorted((ROOT / "CanonLaw/BookVII").glob("Canon*.lean"))
    declarations: dict[str, set[str]] = {}
    for path in files:
        declarations[path.stem] = {name for _, name in re.findall(
            r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)",
            path.read_text(encoding="utf-8"), re.M)}
    special = (ROOT / "CanonLaw/BookVII/ProceduralRules.lean").read_text(encoding="utf-8")
    special_decls = {name for _, name in re.findall(
        r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)", special, re.M)}
    pages: dict[str, str] = {}
    archive, registered = [], []
    for n in range(1400, 1753):
        if n not in cb or n not in rb:
            raise ValueError(f"Missing local Book VII source inventory for canon {n}")
        rc = {q["id"]: q for q in rb[n]["clauses"]}
        canon = cb[n]
        edition = canon.get("latin", {})
        url = edition.get("url")
        if url and url not in pages:
            pages[url] = pinned_page(sources[url])
        for clause in canon["clauses"]:
            cid = clause["id"]
            selected = rc.get(cid)
            latin = (selected or {}).get("latin_text")
            witness = exact_span(latin, edition.get("source_span", {}), pages[url], sources[url]) if latin and url else None
            module = f"Canon{n}"
            archive.append({
                "stable_id": f"CIC:{n}:{cid}@archive-{(witness or {}).get('source_sha256', 'unspanned')[:12]}",
                "canon": n, "clause": cid, "version_track": "pinned_archive_page_witness",
                "latin_text": latin, "english_text": (selected or {}).get("english_text"),
                "source_witness": witness,
                "source_transcription_status": "exact_clause_span_hash_verified" if witness else "no_unique_exact_clause_span",
                "alignment_status": (selected or {}).get("alignment_status"),
                "source_inventory_snapshot_verified": reconciled.get("snapshot_verified", False),
                "mathematical_formalization": "partial", "source_linked_clause_model": False,
                "lean_module": f"CanonLaw/BookVII/{module}.lean", "lean_declarations": [],
                "proved_theorem_declarations": [], "substantive_theorem_declarations": [],
                "blocker": "No audited clause-specific substantive theorem mapping; existing generated candidate gates are not counted as complete."
            })
    for version in versions:
        instrument = registry["instruments"][version["instrument_id"]]
        for clause in registered_clauses(version, registry):
            tr = registered_translation(version, registry, clause)
            registered.append({
                "stable_id": f"CIC:{version['target']['canon']}:{clause['clause']}@{version['id']}",
                "canon": int(version["target"]["canon"]), "clause": clause["clause"],
                "version_track": "registered_amendment_witness", "latin_text": clause["latin_text"],
                "english_text": tr["text"] if tr else None, "source_witness": clause["source_witness"],
                "source_version": {"id": version["id"], "instrument_id": version["instrument_id"],
                    "effective_date": instrument.get("effective_date"),
                    "earlier_history_complete": version.get("earlier_history_complete", False),
                    "law_in_force_certified": False},
                "source_transcription_status": "registered_slice_and_clause_hash_verified",
                "alignment_status": "registered_bilingual_unreviewed" if tr else "registered_latin_only",
                "mathematical_formalization": "partial", "source_linked_clause_model": False,
                "lean_module": "CanonLaw/BookVII/ProceduralRules.lean", "lean_declarations": [],
                "proved_theorem_declarations": [], "substantive_theorem_declarations": [],
                "blocker": "No explicit version-specific substantive theorem mapping; archive candidate declarations are not inherited."
            })
    rows = archive + registered
    complete = sum(r["mathematical_formalization"] == "complete" for r in rows)
    return {
        "scope": "Book VII canons 1400-1752; archive and registered amendment witnesses are separate",
        "structural_reconciliation": {"canon_count": 353, "archive_clause_witness_count": len(archive),
            "registered_amendment_witness_count": len(registered), "versioned_witness_count": len(rows),
            "pinned_source_hashes_verified": True,
            "exact_clause_spans_recomputed_from_pinned_page_bytes": True,
            "inventory_snapshot_verified": reconciled.get("snapshot_verified", False)},
        "legislative_versions": {"mitis_iudex_2015": {"canons_replaced": "1671-1691",
            "effective_date": "2015-12-08", "registered_witness_count": len(registered),
            "applicability_certified": False},
            "registry_review_limit": "No complete post-2015 law-in-force review is inferred from local registered amendments."},
        "mathematical_coverage": {"complete_clause_witnesses": complete,
            "partial_clause_witnesses": len(rows)-complete,
            "source_linked_clause_models": sum(bool(r.get("source_linked_clause_model")) for r in rows),
            "substantive_mapped_theorems": 0, "coverage_rate": complete / len(rows) if rows else 0.0,
            "canon_candidate_modules": len(files), "typed_procedural_framework_theorems": len(special_decls)},
        "source_certification": {"pinned_archive_hashes_verified": True,
            "exact_archive_clause_spans_verified_where_unique": True,
            "english_translation_independently_reviewed": False, "law_in_force_certified": False},
        "provisions": rows}


if __name__ == "__main__":
    result = build()
    out = ROOT / "review/stage4"
    out.mkdir(parents=True, exist_ok=True)
    (out / "book7-coverage.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    blockers = [dict(stable_id=r["stable_id"], canon=r["canon"], clause=r["clause"], blocker=r["blocker"])
                for r in result["provisions"] if r["mathematical_formalization"] != "complete"]
    (out / "book7-blockers.json").write_text(json.dumps({"scope": result["scope"],
        "mathematical_blockers": blockers, "limitations": [
            "The pinned 1983 archive witness is not a current-law consolidation.",
            "Mitis Iudex replacements are retained separately from archived text.",
            "Source transcription and English alignment need independent legal review.",
            "Procedural deadlines and fact classifications remain explicit inputs unless locally formalized."]}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c = result["mathematical_coverage"]
    (out / "book7-progress.md").write_text(f"""# Stage 4H Book VII progress

Updated: 2026-12-18

## Scope and source witnesses

- Canons 1400-1752: 353 canons; {len([r for r in result['provisions'] if r['version_track'] == 'pinned_archive_page_witness'])} archive clause witnesses and {result['structural_reconciliation']['registered_amendment_witness_count']} separately registered replacement witnesses.
- Clause spans are recovered only by exact unique matches within hash-verified pinned Latin page spans. Unmatched clauses remain explicit source blockers.
- The 2015 *Mitis Iudex Dominus Iesus* replaces canons 1671-1691 effective 8 December 2015. Archive and replacement text remain distinct; applicability is not certified.

## Formalization status

- Versioned clause witnesses: {len(result['provisions'])}.
- Complete: {c['complete_clause_witnesses']}; partial: {c['partial_clause_witnesses']}.
- Complete count requires a clause-specific substantive theorem mapping. Existing per-canon candidate gates are not counted as complete.
- A reusable typed procedural model now represents case types, parties, states, acts, jurisdiction, petition adequacy, citation, evidence, deadlines, appeals, finality, execution, and separated judgment assessments. Its proved transition checks are infrastructure, not clause coverage credit.

## Verification and blockers

- `book7-blockers.json` records each unmapped clause and legislative/source limitations.
- Next batches: adjudicative jurisdiction and tribunal roles; ordinary contentious process and proof; appeal/finality; 2015 matrimonial process by its separate witnesses; penal process; administrative recourse; pastor removal and transfer.
- This is not a claim of complete Book VII formalization.
""", encoding="utf-8")
