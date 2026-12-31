"""Deduplicate Stage 4/5 witnesses and verify mapped Lean declaration identity.

This checks mapping and provenance metadata, not transcription, mathematical
adequacy, legal interpretation, or law-in-force status.
"""
from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STAGE = ROOT / "review/stage4"
FILES = ["coverage.json"] + [f"book{i}-coverage.json" for i in range(2, 8)]


def inventory() -> dict:
    proof = json.loads((ROOT / "results/proof_dependencies.json").read_text(encoding="utf-8"))
    allowed_axioms = set(proof["allowed_foundational_axioms"])
    declarations = {d["name"]: d for d in proof["declarations"]}
    by_file_name: dict[tuple[str, str], list[dict]] = {}
    by_short_name: dict[str, list[dict]] = {}
    for declaration in proof["declarations"]:
        by_file_name.setdefault((declaration["file"], declaration["name"].rsplit(".", 1)[-1]), []).append(declaration)
        by_short_name.setdefault(declaration["name"].rsplit(".", 1)[-1], []).append(declaration)
    rows: dict[str, dict] = {}
    for book, filename in enumerate(FILES, 1):
        data = json.loads((STAGE / filename).read_text(encoding="utf-8"))
        for row in data["provisions"]:
            stable_id = row.get("stable_id") or f"CIC:{row['canon']}:{row['clause']}@reconciled"
            if stable_id in rows:
                raise ValueError(f"Duplicate Stage 4 stable ID: {stable_id}")
            names = row.get("proved_theorem_declarations") or row.get("lean_declarations") or []
            modules = row.get("mapping_modules") or []
            module = row.get("lean_module")
            if module:
                modules.append(module)
            paths = {m.replace(".", "/") + ".lean" if not m.endswith(".lean") else m for m in modules}
            verified = []
            unresolved = []
            module_mismatches = []
            for name in names:
                exact = declarations.get(name)
                if exact and exact["file"] in paths:
                    candidates = [exact]
                else:
                    candidates = [d for path in paths for d in by_file_name.get((path, name), [])]
                if not candidates:
                    candidates = by_short_name.get(name.rsplit(".", 1)[-1], [])
                candidates = [d for d in candidates if d["kind"] in ("theorem", "lemma")
                              and set(d["axiom_dependencies"]) <= allowed_axioms]
                if len(candidates) == 1:
                    verified.append(candidates[0]["name"])
                    if candidates[0]["file"] not in paths:
                        module_mismatches.append({"mapped_name": name, "actual_file": candidates[0]["file"]})
                else:
                    unresolved.append(name)
            witness = row.get("source_witness") or row.get("source_provenance") or {}
            source_anchor = bool(witness.get("clause_text_sha256") or witness.get("latin_source_span"))
            status = row.get("mathematical_formalization", "unstarted")
            rows[stable_id] = {"stable_id": stable_id, "book": book, "canon": row["canon"],
                "clause": row["clause"], "version_track": row.get("version_track", "reconciled_archive_witness"),
                "tracked_status": status, "source_anchor_present": source_anchor,
                "source_transcription_status": row.get("source_transcription_status"),
                "registered_addition": bool(row.get("stage5_registered_addition")),
                "verified_theorems": sorted(set(verified)), "unresolved_declarations": unresolved,
                "module_mismatches": module_mismatches,
                "mapping_verified": bool(verified) and source_anchor,
                "source_scope_status": row.get("source_scope_status"),
                "blocker": row.get("blocker") or row.get("interpretive_blocker"),
                "source_version": row.get("source_version")}
    stage5 = json.loads((ROOT / "review/stage5/progress.json").read_text(encoding="utf-8"))
    recovered_aliases = {(1572, "maini4"), (1622, "maini6"), (1641, "maini4")}
    missing = []
    for canon_record in stage5["records"]:
        for provision in canon_record["provisions"]:
            stable_id = provision["stable_id"]
            if stable_id.endswith("@archive-unspanned") and (canon_record["canon"], provision["provision"]) in recovered_aliases:
                matches = [r for r in rows.values() if r["canon"] == canon_record["canon"]
                           and r["clause"] == provision["provision"] and r["version_track"] == "pinned_archive_page_witness"
                           and r["source_anchor_present"]]
                if len(matches) != 1:
                    raise ValueError(f"Recovered Stage 5 alias unresolved: {stable_id}")
                continue
            if stable_id not in rows:
                if stable_id in missing:
                    raise ValueError(f"Duplicate Stage 5 stable ID: {stable_id}")
                missing.append(stable_id)
                rows[stable_id] = {"stable_id": stable_id, "book": canon_record["book"],
                    "canon": canon_record["canon"], "clause": provision["provision"],
                    "version_track": provision["source"]["version_track"],
                    "tracked_status": "absent_from_stage4", "source_anchor_present": bool(provision.get("latin_text_present")),
                    "source_transcription_status": None,
                    "verified_theorems": [], "unresolved_declarations": [], "mapping_verified": False,
                    "source_scope_status": None,
                    "blocker": "Registered Stage 5 witness absent from Stage 4 coverage",
                    "source_version": provision.get("legislative_version")}
    stage5_primary_ids = {provision["stable_id"] for canon_record in stage5["records"]
                          for provision in canon_record["provisions"]}
    supplemental = stage5.get("supplemental_historical_candidates", [])
    supplemental_ids = {item["stable_id"] for item in supplemental
                        if item.get("primary_credit") == 0 and item.get("law_in_force_certified") is False}
    if (len(supplemental_ids) != len(supplemental) or
            set(rows) - stage5_primary_ids != supplemental_ids or
            stage5_primary_ids - set(rows)):
        raise ValueError("Stage 4/5 primary and supplemental identities do not reconcile")
    primary_rows = {stable_id: row for stable_id, row in rows.items()
                    if stable_id in stage5_primary_ids}
    context_only = [r for r in primary_rows.values()
                    if r.get("source_scope_status") == "heading_context_only"]
    unfinished = [r for r in primary_rows.values() if r.get("source_scope_status") != "heading_context_only"
                  and (r["tracked_status"] not in
                       ("complete", "complete_relative_to_local_witness") or not r["mapping_verified"])]
    for row in unfinished:
        canon, book = row["canon"], row["book"]
        categories = set()
        if not row["source_anchor_present"] or row.get("source_transcription_status") == \
                "registered_text_hash_recorded_span_not_independently_verified":
            categories.add("missing_source_evidence")
        if str(row.get("source_transcription_status") or "").startswith("OCR_clause_from_pinned_1983_AAS"):
            categories.add("source_transcription_review")
        if row["tracked_status"] in ("complete", "complete_relative_to_local_witness") and \
                not row["mapping_verified"]:
            categories.add("mapping_gap")
        else:
            categories.add("unfinished_implementation")
        if (canon == 158 and book == 1) or (book == 2 and canon in (729, 746)):
            categories.add("external_legal_dependency")
        qualified_review = (book == 6 or (book == 1 and (
            7 <= canon <= 34 or canon in (111, 112, 132, 158)))
            or (book == 2 and canon in (686, 688))
            or (book == 2 and 694 <= canon <= 703)
            or (book == 2 and canon in (729, 746))
            or (book == 7 and 1675 <= canon <= 1707))
        if qualified_review:
            categories.add("interpretive_uncertainty")
        row["blocker_categories"] = sorted(categories)
        row["qualified_canonical_review_required"] = qualified_review
    unfinished.sort(key=lambda r: (r["book"], r["canon"], r["clause"], r["stable_id"]))
    context_only.sort(key=lambda r: (r["book"], r["canon"], r["clause"], r["stable_id"]))
    category_counts = dict(sorted(Counter(category for row in unfinished
        for category in row["blocker_categories"]).items()))
    by_book = []
    for book in range(1, 8):
        subset = [r for r in primary_rows.values() if r["book"] == book]
        by_book.append({"book": book, "witnesses": len(subset),
            "tracked_complete": sum(r["tracked_status"] in ("complete", "complete_relative_to_local_witness") for r in subset),
            "complete_with_verified_mapping": sum(r["tracked_status"] in ("complete", "complete_relative_to_local_witness") and r["mapping_verified"] for r in subset),
            "context_only": sum(r in context_only for r in subset),
            "unfinished_or_mapping_gap": sum(r in unfinished for r in subset)})
    return {"scope": "Stage 4 plus Stage 5 frozen primary witness identities; historical supplements separately reported",
        "verification_limit": "Declaration identity and local source anchors only; substantive adequacy and legal meaning not certified",
        "witnesses": len(primary_rows),
        "stage4_total_witnesses_including_supplements": len(rows),
        "supplemental_historical_candidates_without_primary_credit": [rows[stable_id] for stable_id in sorted(supplemental_ids)],
        "stage5_witnesses_absent_from_stage4": missing,
        "stage5_registered_additions_in_stage4": sum(r.get("registered_addition", False) for r in primary_rows.values()),
        "by_book": by_book, "context_only_count": len(context_only), "context_only": context_only,
        "unfinished_count": len(unfinished),
        "blocker_category_counts_nonexclusive": category_counts, "unfinished": unfinished}


def main() -> None:
    result = inventory()
    (STAGE / "reconciled-unfinished.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lines = ["# Reconciled unfinished witnesses", "", result["verification_limit"], "",
             f"Frozen primary total: {result['witnesses']}; separate zero-credit historical candidates: {len(result['supplemental_historical_candidates_without_primary_credit'])}; context-only primary identities: {result['context_only_count']}; unfinished primary operative witnesses or mapping gaps: {result['unfinished_count']}; previously missing Stage 5 versions now registered: {result['stage5_registered_additions_in_stage4']}; still absent: {len(result['stage5_witnesses_absent_from_stage4'])}.", "",
             "Context-only source identities are reported separately and are not counted as operative rule implementations.", "",
             "| Book | Witnesses | Tracked complete | Complete with verified mapping | Context-only | Unfinished or mapping gap |",
             "|---:|---:|---:|---:|---:|---:|"]
    for row in result["by_book"]:
        lines.append(f"| {row['book']} | {row['witnesses']} | {row['tracked_complete']} | {row['complete_with_verified_mapping']} | {row['context_only']} | {row['unfinished_or_mapping_gap']} |")
    lines += ["", "See `reconciled-unfinished.json` for every stable ID and blocker.", ""]
    lines += ["## Blocker triage (nonexclusive)", "",
              "Categories are mechanical work queues, not legal determinations. A source anchor or theorem link does not establish transcription or interpretation.", ""]
    lines += [f"- {category}: {count}" for category, count in
              result["blocker_category_counts_nonexclusive"].items()]
    lines += ["", "Every unfinished stable ID has its own category list and review flag in the JSON file.", ""]
    (STAGE / "reconciled-unfinished.md").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
