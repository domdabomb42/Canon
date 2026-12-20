"""Render bounded source-first review packets from the frozen v3 sample."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def read(rel: str):
    return json.loads((ROOT / rel).read_text(encoding="utf-8-sig"))


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=("4", "5", "7", "8"))
    parser.add_argument("category", choices=("random", "high_risk"))
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--limit", type=int, default=20)
    parser.add_argument("--detail", action="store_true")
    parser.add_argument("--linked-only", action="store_true")
    args = parser.parse_args()
    manifest = read("research/spot-check-v3/sample-manifest.json")
    rows = manifest[f"stage{args.stage}"][args.category][args.offset:args.offset + args.limit]

    if args.stage == "4":
        theorem_types = (read("research/stage8/results/stage4-linked-theorems.json") +
                         read("research/stage8/results/book7-lean-theorems.json"))
        by_short = {}
        for item in theorem_types:
            if item.get("kind") == "theorem_type":
                by_short.setdefault(item.get("name", "").rsplit(".", 1)[-1], []).append(item)
        current = {}
        for book in range(1, 8):
            rel = "review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json"
            for item in read(rel).get("provisions", []):
                key = item.get("stable_id") or f"CIC:{item['canon']}:{item.get('clause','main')}@stage4-book{book}-coverage"
                current[key] = item
        for index, row in enumerate(rows, args.offset + 1):
            source_row = current.get(row.get("audit_id"), {})
            declarations = (source_row.get("lean_declarations") or row.get("substantive_theorem_declarations") or
                            row.get("proved_theorem_declarations") or [])
            modules = [str(source_row.get("lean_module") or "").replace("\\", "/")]
            modules += [str(m).replace("\\", "/") for m in source_row.get("supporting_lean_modules", [])]
            modules += [str(d.get("module") or "").replace("\\", "/")
                        for d in source_row.get("declaration_locations", []) if isinstance(d, dict)]
            linked = []
            for name in declarations:
                candidates = by_short.get(str(name).rsplit(".", 1)[-1], [])
                in_module = [item for item in candidates if any(
                    str(item.get("module", "")).replace("\\", "/").endswith(
                        module.rsplit("/", 1)[-1].removesuffix(".lean")) for module in modules if module)]
                item = in_module[0] if len(in_module) == 1 else (candidates[0] if len(candidates) == 1 else {})
                linked.append({"short_name": name, "full_name": item.get("name"),
                               "type": item.get("type_text"), "module": item.get("module")})
            print(json.dumps({"index": index, "audit_id": row.get("audit_id"),
                              "book": row.get("book"), "canon": row.get("canon"),
                              "clause": row.get("clause"), "latin": row.get("latin_text"),
                              "english": row.get("english_text"), "module": source_row.get("lean_module"),
                              "all_declarations": declarations,
                              "theorems": linked}, ensure_ascii=False))
    elif args.stage == "5":
        progress = read("review/stage5/progress.json")
        current = {p.get("stable_id"): p for record in progress.get("records", [])
                   for p in record.get("provisions", [])}
        for index, sample in enumerate(rows, args.offset + 1):
            row = current.get(sample.get("stable_id") or sample.get("audit_id"), {})
            print(json.dumps({"index": index, **sample,
                              "current_latin_text": row.get("latin_text"),
                              "current_source_span": row.get("source_span"),
                              "condition_screen": row.get("condition_screen"),
                              "unresolved_applicability": row.get("unresolved_applicability"),
                              "stage4_theorems": row.get("stage4_theorems")}, ensure_ascii=False))
    else:
        rel = "research/stage8/results/stage7-mappings.json" if args.stage == "7" else "research/stage8/results/definition-mappings.json"
        data = read(rel)
        key = "mappings" if args.stage == "7" else "definition_mappings"
        current = {row.get("mapping_id"): row for row in data.get(key, [])}
        for index, sample in enumerate(rows, args.offset + 1):
            row = current.get(sample.get("mapping_id"), {})
            refs = row.get("stage7_dependency_refs") or []
            if args.linked_only and not any(isinstance(ref, dict) and ref.get("stage4_clause_links") for ref in refs):
                continue
            report = {"index": index, "audit_id": sample.get("audit_id"),
                      "mapping_id": sample.get("mapping_id"), "declaration": sample.get("declaration"),
                      "category": sample.get("selection_category"),
                      "features": row.get("logical_features"),
                      "formula": row.get("formula"),
                      "premises": row.get("solver_premises"),
                      "conclusion": row.get("solver_conclusion"),
                      "variables": row.get("solver_variables"),
                      "atoms": row.get("atoms"),
                      "dependency_refs": [{"dependency_id": ref.get("dependency_id"),
                                            "source_canon": ref.get("source_canon"),
                                            "target_canon": ref.get("target_canon"),
                                            "links": [{"canon": link.get("canon"), "clause": link.get("clause"),
                                                       "declaration": link.get("declaration"),
                                                       "stable_id": link.get("stable_id")}
                                                      for link in ref.get("stage4_clause_links", [])]}
                                           for ref in refs if isinstance(ref, dict)],
                      "proof_correspondence": row.get("proof_correspondence"),
                      "solver_status": (row.get("solver_check") or {}).get("status")}
            if args.detail:
                report.update(certificate=row.get("lean_certificate"),
                              declaration_inventory=row.get("declaration_inventory"))
            print(json.dumps(report, ensure_ascii=False))


if __name__ == "__main__":
    main()
