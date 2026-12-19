"""Reproduce the Stage 4/5/7/8 audit samples (Python 3.10+)."""
from __future__ import annotations

import hashlib
import json
import random
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "sample-manifest.json"
SEED = 42
SNAPSHOT_ROOT = Path(__file__).resolve().parent / "snapshots" / "current-baseline"


def input_path(rel: str) -> Path:
    frozen = SNAPSHOT_ROOT / rel
    return frozen if frozen.exists() else ROOT / rel


def read_json(rel: str) -> Any:
    return json.loads(input_path(rel).read_text(encoding="utf-8-sig"))


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def key_order(rows: list[dict]) -> list[dict]:
    return sorted(rows, key=lambda r: r["audit_id"])


def sample_without_replacement(rows: list[dict], n: int, rng: random.Random) -> list[dict]:
    ordered = key_order(rows)
    if len(ordered) < n:
        raise ValueError(f"sample size {n} exceeds population {len(ordered)}")
    return rng.sample(ordered, n)


def cues_text(row: dict) -> str:
    return " ".join(str(row.get(k) or "") for k in ("latin_text", "english_text", "text")).lower()


def stable_stage4_id(row: dict, book: int) -> str:
    return row.get("stable_id") or f"CIC:{row['canon']}:{row.get('clause','main')}@stage4-book{book}-coverage"


def build_stage4() -> tuple[list[dict], list[dict], list[dict], dict]:
    inventory = read_json("data/processed/reconciled-candidate-inventory.json")
    inv = {(int(c["id"]), p["id"]): p for c in inventory["canons"] for p in c["clauses"]}
    paths = [(1, "review/stage4/coverage.json")] + [(b, f"review/stage4/book{b}-coverage.json") for b in range(2, 8)]
    rows = []
    per_book = {}
    for book, rel in paths:
        data = read_json(rel)
        local = []
        for raw in data.get("provisions", []):
            row = dict(raw)
            row["book"] = book
            row["audit_id"] = stable_stage4_id(row, book)
            source_clause = inv.get((int(row["canon"]), row.get("clause", "main")), {})
            for field in ("latin_text", "english_text", "text", "latin_source_span", "english_source_span"):
                if not row.get(field):
                    row[field] = source_clause.get(field)
            row["inventory_file"] = rel
            local.append(row)
        rows.extend(local)
        per_book[str(book)] = {
            "inventory": rel,
            "rows": len(local),
            "row_statuses": dict(Counter(str(r.get("mathematical_formalization")) for r in local)),
            "summary_complete": (data.get("mathematical_coverage") or data.get("counts") or {}).get("complete_clause_witnesses", (data.get("counts") or {}).get("complete_relative_to_local_witness")),
            "inventory_sha256": sha256(input_path(rel)),
        }
    complete = [r for r in rows if r.get("mathematical_formalization") in ("complete", "complete_relative_to_local_witness")]
    rng = random.Random(SEED)
    rnd = sample_without_replacement(complete, 100, rng)
    excluded = {r["audit_id"] for r in rnd}

    def risk4(r: dict) -> tuple[int, list[str]]:
        t = cues_text(r)
        cues = []
        points = 0
        tests = [
            ("exception_or_dispensation", ("nisi", "praeter", "except", "dispensat", "salvo", "unless", "except"), 6),
            ("deadline_or_time", ("intra", "infra", "ante", "post", "tempore", "dies", "within", "before", "after", "day", "deadline"), 4),
            ("quantifier", ("omnis", "omnes", "quicumque", "quisque", "nullus", "all", "every", "any person", "whoever"), 4),
            ("necessary_or_sufficient", ("necess", "requiritur", "tantum", "dummodo", "condition", "only if", "provided that", "necessary", "sufficient"), 4),
            ("legislative_revision", ("registered_amendment", "registered_2021_replacement", "2021_replacement", "2022", "2023", "amendment"), 5),
        ]
        for name, needles, weight in tests:
            if any(x in t for x in needles) or (name == "legislative_revision" and "amendment" in str(r.get("version_track", "")).lower()):
                cues.append(name); points += weight
        if r["book"] in (6, 7):
            cues.append("Book_VI_or_VII"); points += 2
        if not r.get("latin_text") and r["book"] == 1:
            # Book I source text is retrieved from the reconciled candidate inventory.
            cues.append("source_text_not_embedded_in_coverage_row")
        return points, cues

    candidates = []
    for r in complete:
        if r["audit_id"] in excluded:
            continue
        points, cues = risk4(r)
        if points:
            candidates.append((points, r, cues))
    # Weighted risk strata: highest-risk items first; seed controls ties.
    strata: dict[int, list[tuple[dict, list[str]]]] = {}
    for pts, row, cues in candidates:
        strata.setdefault(pts, []).append((row, cues))
    high = []
    for pts in sorted(strata, reverse=True):
        group = strata[pts]
        rng.shuffle(group)
        for row, cues in group:
            if len(high) == 30:
                break
            high.append((row, pts, cues))
        if len(high) == 30:
            break
    excluded.update(r[0]["audit_id"] for r in high)

    recent_pool = [r for r in complete if (r.get("agent_visual_collation") or {}).get("date") == "2026-12-19" and r["audit_id"] not in excluded]
    recent = sample_without_replacement(recent_pool, 20, rng)

    def record(r: dict, category: str, score: int | None = None, cues: list[str] | None = None) -> dict:
        source = r.get("source_witness") or r.get("source_provenance") or {}
        return {
            "audit_id": r["audit_id"], "book": r["book"], "canon": r["canon"], "clause": r.get("clause"),
            "version_track": r.get("version_track"), "mathematical_formalization": r.get("mathematical_formalization"),
            "lean_module": r.get("lean_module"), "lean_declarations": r.get("lean_declarations", []),
            "proved_theorem_declarations": r.get("proved_theorem_declarations", []),
            "substantive_theorem_declarations": r.get("substantive_theorem_declarations", []),
            "source_linked_clause_model": r.get("source_linked_clause_model"),
            "independent_legal_interpretation": r.get("independent_legal_interpretation"),
            "source_inventory_snapshot_verified": r.get("source_inventory_snapshot_verified"),
            "blocker": r.get("blocker"),
            "source_witness": source, "latin_text": r.get("latin_text"), "english_text": r.get("english_text"),
            "source_transcription_status": r.get("source_transcription_status"),
            "alignment_status": r.get("alignment_status"), "english_language_status": r.get("english_language_status"),
            "selection_category": category, "risk_score": score, "risk_cues": cues or [],
            "recent_completion_date": (r.get("agent_visual_collation") or {}).get("date"),
        }

    random_records = [record(r, "random") for r in rnd]
    high_records = [record(r, "high_risk", pts, cues) for r, pts, cues in high]
    recent_records = [record(r, "recently_completed") for r in recent]
    stats = {"inventory_rows": len(rows), "completed_row_population": len(complete), "per_book": per_book,
             "risk_candidates_excluding_random": len(candidates), "recent_pool_before_exclusions": sum(1 for r in complete if (r.get("agent_visual_collation") or {}).get("date") == "2026-12-19"),
             "recent_pool_after_exclusions": len(recent_pool)}
    return random_records, high_records, recent_records, stats


def flatten_stage5() -> list[dict]:
    data = read_json("review/stage5/progress.json")
    rows = []
    for rec in data["records"]:
        for p in rec.get("provisions", []):
            rows.append({**p, "book": rec.get("book"), "canon": rec.get("canon"),
                         "audit_id": p.get("stable_id") or f"CIC:{rec.get('canon')}:{p.get('provision')}@stage5-progress"})
    return rows


def build_stage5() -> tuple[list[dict], list[dict], dict]:
    rows = flatten_stage5()
    rng = random.Random(SEED)
    rnd = sample_without_replacement(rows, 60, rng)
    used = {r["audit_id"] for r in rnd}
    risk = []
    for r in rows:
        if r["audit_id"] in used: continue
        cues = r.get("specific_condition_cues_latin") or {}
        version = r.get("legislative_version")
        names = sorted(cues)
        pts = sum({"exception_or_dispensation": 8, "temporal_or_deadline": 7, "quantifier": 5,
                   "precedence_or_conflict": 7, "jurisdiction_or_personal_scope": 6}.get(n, 2) for n in names)
        if version: pts += 5
        if r.get("stage5_status") != "assessed_pending_integration": pts += 4
        if pts: risk.append((pts, r, names))
    grouped: dict[int, list[tuple[dict, list[str]]]] = {}
    for pts, row, cues in risk: grouped.setdefault(pts, []).append((row, cues))
    high = []
    for pts in sorted(grouped, reverse=True):
        group = grouped[pts]; rng.shuffle(group)
        for row, cues in group:
            if len(high) == 20: break
            high.append((row, pts, cues))
        if len(high) == 20: break
    def project(r: dict, cat: str, pts=None, cues=None) -> dict:
        return ({k: r.get(k) for k in ("audit_id", "book", "canon", "provision", "stable_id", "source", "latin_excerpt_sha256",
            "latin_text_present", "source_span_present", "alignment_status", "english_language_status", "specific_condition_cues_latin",
            "condition_screen", "stage5_status", "unresolved_applicability", "legislative_version", "stage4_formalization_status")}
        | {"selection_category": cat, "risk_score": pts, "risk_cues": cues or []})
    counts = Counter(str(r.get("stage5_status")) for r in rows)
    return [project(r, "random") for r in rnd], [project(r, "high_risk", pts, cues) for r, pts, cues in high], {"population": len(rows), "statuses": dict(counts), "risk_candidates_excluding_random": len(risk)}


def build_stage7() -> tuple[list[dict], list[dict], dict]:
    data = read_json("review/stage7/integration-registry.json")
    rows = []
    for raw in data["dependencies"]:
        r = dict(raw)
        r["audit_id"] = r["dependency_id"]
        rows.append(r)
    rng = random.Random(SEED)
    rnd = sample_without_replacement(rows, 60, rng)
    used = {r["audit_id"] for r in rnd}
    risks = []
    for r in rows:
        if r["audit_id"] in used: continue
        pts = 0; cues = []
        if r.get("cross_book"): pts += 3; cues.append("cross_book")
        if 6 in (r.get("source_book"), r.get("target_book")): pts += 5; cues.append("Book_VI")
        if 7 in (r.get("source_book"), r.get("target_book")): pts += 5; cues.append("Book_VII")
        if r.get("status") == "integrated": pts += 3; cues.append("implemented_bridge")
        if r.get("status") == "blocked": pts += 4; cues.append("blocked_abstention")
        if r.get("target_canon", 0) >= 1095 or r.get("source_canon", 0) >= 1095: pts += 4; cues.append("matrimonial_law")
        if r.get("target_canon", 0) >= 1311 or r.get("source_canon", 0) >= 1311: pts += 4; cues.append("penal_procedure")
        if pts: risks.append((pts, r, cues))
    grouped: dict[int, list[tuple[dict, list[str]]]] = {}
    for pts,row,cues in risks: grouped.setdefault(pts, []).append((row,cues))
    high=[]
    for pts in sorted(grouped, reverse=True):
        group=grouped[pts];rng.shuffle(group)
        for row,cues in group:
            if len(high)==20:break
            high.append((row,pts,cues))
        if len(high)==20:break
    def project(r,cat,pts=None,cues=None):
        return {**r,"selection_category":cat,"risk_score":pts,"risk_cues":cues or []}
    return [project(r,"random") for r in rnd],[project(r,"high_risk",pts,cues) for r,pts,cues in high],{
        "population":len(rows),"statuses":dict(Counter(r.get("status") for r in rows)),
        "records_with_integration_theorem":sum(bool(r.get("integrating_theorems")) for r in rows),
        "risk_candidates_excluding_random":len(risks)}


def build_stage8() -> tuple[list[dict], list[dict], dict]:
    data = read_json("research/stage8/results/definition-mappings.json")
    rows = []
    for raw in data["definition_mappings"]:
        r = dict(raw); r["audit_id"] = r["mapping_id"]; rows.append(r)
    rng = random.Random(SEED)
    rnd = sample_without_replacement(rows, 60, rng)
    used={r["audit_id"] for r in rnd}
    features=Counter(f for r in rows for f in r.get("logical_features",[]))
    candidates=[]
    for r in rows:
        if r["audit_id"] in used: continue
        fs=set(r.get("logical_features",[])); pts=0; cues=[]
        for f,w in (("numeric_threshold",8),("conditional_requirement",4),("exception_name_signal",9),
                    ("prohibition_or_negation_candidate",5),("propositional_abstraction",4),
                    ("scenario_instance_of_data_universal",3)):
            if f in fs: pts+=w;cues.append(f)
        if any(a.get("status")=="opaque_unknown_proposition" for a in r.get("atoms",[])):
            pts+=2;cues.append("opaque_unknown_proposition")
        if pts: candidates.append((pts,r,cues))
    grouped: dict[int,list[tuple[dict,list[str]]]]={}
    for pts,row,cues in candidates:grouped.setdefault(pts,[]).append((row,cues))
    high=[]
    for pts in sorted(grouped,reverse=True):
        group=grouped[pts];rng.shuffle(group)
        for row,cues in group:
            if len(high)==20:break
            high.append((row,pts,cues))
        if len(high)==20:break
    def project(r,cat,pts=None,cues=None):
        return ({k:r.get(k) for k in ("audit_id","mapping_id","declaration","role","source","declaration_inventory","provision_refs","logical_features","atoms","formula","abstraction","conditional_source_guards","solver_check","proof_correspondence","lean_certificate","lean_skeleton","lean_params","solver_variables")} | {"selection_category":cat,"risk_score":pts,"risk_cues":cues or []})
    return [project(r,"random") for r in rnd],[project(r,"high_risk",pts,cues) for r,pts,cues in high],{
        "population":len(rows),"roles":dict(Counter(r.get("role") for r in rows)),
        "logical_feature_counts":dict(features),"risk_candidates_excluding_random":len(candidates),
        "solver_checked_count":sum(bool(r.get("solver_check")) for r in rows)}


def main() -> None:
    inputs = [
        "review/stage4/coverage.json", *[f"review/stage4/book{i}-coverage.json" for i in range(2,8)],
        "data/processed/reconciled-candidate-inventory.json", "review/stage5/progress.json",
        "review/stage7/integration-registry.json", "research/stage8/results/definition-mappings.json",
        "data/source_lock.json", "data/amendments/ledger.json", "data/editions/registry.json",
    ]
    s4r,s4h,s4n,s4stats=build_stage4()
    s5r,s5h,s5stats=build_stage5()
    s7r,s7h,s7stats=build_stage7()
    s8r,s8h,s8stats=build_stage8()
    try:
        import subprocess
        head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()
        status=subprocess.check_output(["git","status","--porcelain=v1","--untracked-files=all"],cwd=ROOT,text=True).splitlines()
    except Exception as e:
        head=None;status=[f"unavailable: {e}"]
    manifest={
      "schema_version":1,"seed":SEED,"sampling_algorithm":"Python random.Random(42).sample over populations sorted by stable audit_id; high-risk ties shuffled with the same seeded RNG; without replacement within and across categories.",
      "repository":{"head":head,"status_line_count":len(status),"status_sha256":hashlib.sha256("\n".join(status).encode()).hexdigest()},
      "inventory_hashes":{p:sha256(input_path(p)) for p in inputs},
      "frozen_input_manifest":"research/spot-check/snapshots/frozen-input-manifest.json",
      "stage4":{"population_definition":"All row-level Stage 4 coverage witnesses labeled complete or complete_relative_to_local_witness across Book I coverage plus Books II-VII coverage files; item rows govern frame despite summary discrepancies.","population_stats":s4stats,"random":s4r,"high_risk":s4h,"recently_completed":{"definition":"Rows whose pinned visual-collation record is dated 2026-12-19, after exclusion of IDs already selected in random/high-risk categories.","population_size_before_exclusion":s4stats["recent_pool_before_exclusions"],"selected":s4n}},
      "stage5":{"population_definition":"Flattened provision-witness records in review/stage5/progress.json (one row per provision), including records whose applicability remains unresolved.","population_stats":s5stats,"random":s5r,"high_risk":s5h},
      "stage7":{"population_definition":"All dependency/integration records in review/stage7/integration-registry.json; partial, external, integrated, and blocked records retained.","population_stats":s7stats,"random":s7r,"high_risk":s7h},
      "stage8":{"population_definition":"Distinct definition_mappings in research/stage8/results/definition-mappings.json, each mapping_id a solver translation with a correspondence certificate; abstained mappings are outside this supported-mapping frame.","population_stats":s8stats,"random":s8r,"high_risk":s8h},
      "initial_git_status":status,
      "end_to_end_sampling":{"status":"pending selection after reviewing sampled stage records","target_n":20}
    }
    OUT.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"output":str(OUT),"stage4":s4stats,"stage5":s5stats,"stage7":s7stats,"stage8":s8stats},ensure_ascii=False,indent=2))


if __name__=="__main__": main()
