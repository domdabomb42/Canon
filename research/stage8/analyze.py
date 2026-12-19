"""Seven-book Stage 8 coverage and typed-rule analysis.

Run: python -X utf8 research/stage8/analyze.py
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
OUT = HERE / "results"
sys.path.insert(0, str(HERE))
from engine import (boundary_sweep, dependency_analysis, detect_deontic_conflicts,
                    implies, redundancy_and_implications, solve)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def load_book_inputs():
    sources = {}
    for book in range(1, 8):
        path = (ROOT / "review/stage4/coverage.json" if book == 1 else
                ROOT / f"review/stage4/book{book}-coverage.json")
        data = read(path)
        rows = data.get("provisions", [])
        if not rows:
            raise ValueError(f"Book {book}: no provision records in {path}")
        sources[str(book)] = {"path": path.relative_to(ROOT).as_posix(),
            "sha256": sha(path), "record_count": len(rows), "records": rows,
            "source_certification": data.get("source_certification", "unreviewed_or_unspecified")}
    return sources


def adapt_registries():
    """Read Stage 7 and Stage 5 metadata without promoting it to solver facts."""
    stage7_path = ROOT / "review/stage7/integration-registry.json"
    legacy_path = ROOT / "results/unified_formalization_registry.json"
    stage5_path = ROOT / "review/stage5/progress.json"
    stage7 = read(stage7_path) if stage7_path.is_file() else None
    legacy = read(legacy_path) if legacy_path.is_file() else None
    stage5 = read(stage5_path) if stage5_path.is_file() else None
    deps = stage7.get("dependencies", []) if stage7 else []
    counts = stage7.get("dependency_counts", {}) if stage7 else {}
    statuses = {}
    for row in deps: statuses[row.get("status", "unknown")] = statuses.get(row.get("status", "unknown"), 0) + 1
    stage5_rows = []
    if stage5:
        for record in stage5.get("records", []):
            for provision in record.get("provisions", []):
                stage5_rows.append({"canon": record.get("canon"), "book": record.get("book"),
                    "provision": provision.get("provision"), "stable_id": provision.get("stable_id"),
                    "stage5_status": provision.get("stage5_status"),
                    "legislative_version": provision.get("legislative_version"),
                    "source_witness": {k: v for k, v in (provision.get("source") or {}).items()
                                       if k in {"version_track", "latin_sha256", "source_text_sha256",
                                                "registered_version_id", "registered_version_comparison",
                                                "known_amendment_instruments", "version_certified"}},
                    "registered_version_id": provision.get("registered_version_id"),
                    "latin_excerpt_sha256": provision.get("latin_excerpt_sha256"),
                    "condition_screen": provision.get("condition_screen"),
                    "alignment_status": provision.get("alignment_status"),
                    "english_language_status": provision.get("english_language_status"),
                    "unresolved_applicability": provision.get("unresolved_applicability"),
                    "independent_legal_review": provision.get("independent_legal_review"),
                    "fully_integrated": provision.get("fully_integrated"),
                    "evidence_field_presence": {key: key in provision for key in [
                        "unresolved_applicability", "independent_legal_review", "fully_integrated"]}})
    registry = {"stage7": {"status": "available_registry_metadata_only" if stage7 else "unavailable",
        "path": stage7_path.relative_to(ROOT).as_posix() if stage7 else None,
        "sha256": sha(stage7_path) if stage7 else None,
        "schema_version": stage7.get("schema_version") if stage7 else None,
        "scope": stage7.get("scope", {}) if stage7 else {},
        "dependency_counts": counts, "observed_dependency_statuses": statuses,
        "integrated_theorem_links": sum(x.get("status") == "integrated" for x in deps),
        "external_premises": len(stage7.get("external_premises", [])) if stage7 else 0,
        "solver_rules_from_registry": 0,
        "legacy_unified_registry": {"path": legacy_path.relative_to(ROOT).as_posix() if legacy else None,
            "sha256": sha(legacy_path) if legacy else None,
            "status": "legacy_formalization_metadata_only" if legacy else "unavailable"}},
        "stage5": {"status": "available_metadata_only" if stage5 else "unavailable",
        "path": stage5_path.relative_to(ROOT).as_posix() if stage5 else None,
        "sha256": sha(stage5_path) if stage5 else None,
        "records": len(stage5.get("records", [])) if stage5 else 0,
        "provisions": len(stage5_rows),
        "fully_integrated_provisions": sum(bool(x.get("fully_integrated")) for x in stage5_rows),
        "provision_statuses": {s: sum(p.get("stage5_status") == s for p in stage5_rows)
                                for s in sorted({p.get("stage5_status") for p in stage5_rows})}}}
    adapters = {"stage7_dependencies": deps,
        "stage7_integrations": stage7.get("existing_cross_canon_integrations", []) if stage7 else [],
        "stage7_external_premises": stage7.get("external_premises", []) if stage7 else [],
        "stage5_provisions": stage5_rows,
        "interpretation": "Registry theorem links and Stage 5 status are preserved as metadata; neither becomes a solver premise or legal prerequisite automatically."}
    return registry, adapters


def book1_snapshot(inputs):
    """Copy exact Book I analysis inputs into a hash-pinned read-only-by-convention snapshot."""
    snap = HERE / "snapshots/book1"
    snap.mkdir(parents=True, exist_ok=True)
    files = {"stage4_coverage.json": ROOT / "review/stage4/coverage.json",
             "latin_witness.json": ROOT / "data/processed/reconciled-candidate-inventory.json"}
    manifest = {"snapshot_id": "book1-stage8-baseline-2026-12-18",
                "source_certification": "unreviewed; exact local byte snapshot only", "files": {}}
    for name, source in files.items():
        target = snap / name
        if not target.exists(): target.write_bytes(source.read_bytes())
        manifest["files"][name] = {"source": source.relative_to(ROOT).as_posix(),
            "sha256": sha(target), "matches_current_source": sha(target) == sha(source)}
    (snap / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return manifest


def build_examples():
    # A finite count rule is derived from the existing Book I formalized majority predicate.
    # Concrete fact values here are explicit research assumptions, never event evidence.
    majority_formula = {"gt": [{"mul": [2, {"var": "votes"}]}, {"var": "electorate"}]}
    scenario = {"id": "book1-majority-boundary", "book": 1, "variables": {
        "votes": {"type": "int"}, "electorate": {"type": "int"}, "winner": {"type": "bool"}},
        "evidence": [
            {"id": "nonnegative-votes", "status": "assumed", "formula": {"ge": [{"var": "votes"}, 0]}, "provenance": "typed finite boundary fixture"},
            {"id": "electorate-positive", "status": "assumed", "formula": {"gt": [{"var": "electorate"}, 0]}, "provenance": "typed finite boundary fixture"},
            {"id": "votes-bounded", "status": "assumed", "formula": {"le": [{"var": "votes"}, {"var": "electorate"}]}, "provenance": "typed finite boundary fixture"}],
        "rules": [{"id": "winner-requires-majority", "source": "research adapter; not a legal rule", "verification": "research_assumption",
                   "formula": {"implies": [majority_formula, {"var": "winner"}]}}]}
    return scenario


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    books = load_book_inputs()
    snapshot = book1_snapshot(books)
    adapters, adapter_records = adapt_registries()
    mapping_path = OUT / "mapping-coverage.json"
    mapping_coverage = read(mapping_path) if mapping_path.is_file() else None
    formula_path = OUT / "definition-mappings.json"
    formula_records = read(formula_path).get("definition_mappings", []) if formula_path.is_file() else []
    coverage = {}
    for b, source in books.items():
        rows = source["records"]
        canons = sorted({int(r["canon"]) for r in rows})
        versions = {}
        for row in rows: versions[row.get("version_track", "unversioned")] = versions.get(row.get("version_track", "unversioned"), 0) + 1
        coverage[b] = {"provisions": len(rows), "canons": len(canons), "first_canon": canons[0], "last_canon": canons[-1],
            "version_tracks": versions, "source_inventory_sha256": source["sha256"],
            "synthetic_fixture_rules": 1 if b == "1" else 0,
            "source_mapping_coverage": (mapping_coverage or {}).get("per_book", {}).get(b),
            "typed_solver_rules": sum(m.get("solver_check", {}).get("status") in {"sat", "unsat"} and
                any(str(ref["book"]) == b for ref in m.get("provision_refs", [])) for m in formula_records),
            "rule_coverage": "cached source-mapping checkpoint; inspect separate mapping, solver and Lean statuses" if mapping_coverage else
                             "source-mapping artifact unavailable; no source rules claimed"}
    scenario = build_examples()
    majority = {"gt": [{"mul": [2, {"var": "votes"}]}, {"var": "electorate"}]}
    results = {"scenario": solve(scenario, {"var": "winner"}),
        "majority_boundary": {"votes": 2, "electorate": 3,
            "query": solve({**scenario, "evidence": scenario["evidence"] + [
                {"id": "fixed-counts", "status": "assumed", "formula": {"and": [
                    {"eq": [{"var": "votes"}, 2]}, {"eq": [{"var": "electorate"}, 3]}]}, "provenance": "finite Book I boundary case"}]}, majority)},
        "contradictory_deontic_demo": detect_deontic_conflicts({"id": "explicit-fragment-fixture", "variables": {"act": {"type": "bool"}},
            "evidence": [], "rules": [
                {"id": "fixture-obligation", "source": "synthetic fixture", "verification": "research_assumption", "deontic": "obligation", "act": "X", "formula": {"var": "act"}},
                {"id": "fixture-prohibition", "source": "synthetic fixture", "verification": "research_assumption", "deontic": "prohibition", "act": "X", "formula": {"var": "act"}}]}),
        "conditional_implication": implies(scenario, majority, {"var": "winner"}),
        "redundancy_implications": redundancy_and_implications(scenario),
        "dependency_diagnostic": dependency_analysis([
            {"from": "A", "to": "B", "kind": "prerequisite", "evidence_status": "reviewed_assumption"},
            {"from": "B", "to": "A", "kind": "prerequisite", "evidence_status": "reviewed_assumption"},
            {"from": "C", "to": "D", "kind": "citation", "evidence_status": "lean_verified"}], starts=["A"]),
        "boundary_sweep": boundary_sweep("votes", [0, 1, 2, 3], majority, scenario)}
    payload = {"snapshot": snapshot, "book_coverage": coverage, "adapters": adapters,
        "source_mapping_checkpoint": {"path": mapping_path.relative_to(ROOT).as_posix() if mapping_coverage else None,
            "sha256": sha(mapping_path) if mapping_coverage else None,
            "formula_artifact_sha256": sha(formula_path) if formula_path.is_file() else None,
            "coverage": mapping_coverage,
            "limitation": "cached mapping evidence; rerun extraction and mapping after source changes; certificates remain conditional and do not certify legislation"},
        "supported_fragment_layer": "typed scenario IR; Lean source translation has its own supported fragment and abstentions",
        "supported_fragment": ["typed Bool, Int, finite enum tags", "Boolean and/or/not/implies/iff", "equality/inequality and integer order", "addition/subtraction and multiplication by a literal constant", "if-then-else"],
        "solver_findings": results,
        "abstentions": ["Lean structures outside the proved source-mapping templates, quantifiers, higher-order functions, dependent types, unsupported coercions and quotient/subtype semantics", "automatic legal interpretation of natural-language source", "legislative-version choice, exceptions without explicit IR, deontic architecture without reviewed tags", "unknown/external/applicability-unresolved evidence is not asserted", "no legal conclusion or current-law certification"],
        "verification_boundary": {"solver": "Z3 model finding only", "lean": "separate finite certificates under proofs/", "legal": "not established"}}
    (OUT / "analysis.json").write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (OUT / "coverage.json").write_text(json.dumps(coverage, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (OUT / "adapters.json").write_text(json.dumps(adapter_records, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"books": len(coverage), "provisions": sum(x["provisions"] for x in coverage.values()),
                      "snapshot": "research/stage8/snapshots/book1", "results": "research/stage8/results/analysis.json"}))


if __name__ == "__main__": run()
