"""Reproducible post-remediation 390-item sample (seed 20261220).

The seed-42 audit, adaptive screening, and prior v2/v3 reviews are excluded
where the remaining frame allows it. Stage 7 is sampled from the full current
dependency registry because prior audits already covered the small exact-
endpoint frame. This script selects items only; it does not assess outcomes.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import random
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
OUT = ROOT / "research/spot-check-v4/sample-manifest.json"
SEED = 20261220
BASELINE = ROOT / "research/spot-check/sample-manifest.json"
SCREENING = ROOT / "research/remediation/fresh-audit-sample-manifest.json"
PRIOR_V2 = ROOT / "research/spot-check-v2/sample-manifest.json"
PRIOR_V3 = ROOT / "research/spot-check-v3/sample-manifest.json"


def load_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_baseline_helpers():
    source = ROOT / "research/spot-check/sample.py"
    spec = importlib.util.spec_from_file_location("baseline_sample_helpers", source)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot import sampler helpers: {source}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.SEED = SEED
    module.SNAPSHOT_ROOT = ROOT / "research/spot-check-v4/nonexistent-current-input-snapshot"
    return module


def prior_items(stage: str) -> list[dict]:
    items = []
    for source in (BASELINE, SCREENING, PRIOR_V2, PRIOR_V3):
        manifest = load_json(source)
        block = manifest[stage]
        if stage == "stage4":
            items.extend(block["random"] + block["high_risk"] + block["recently_completed"]["selected"])
        else:
            items.extend(block["random"] + block["high_risk"])
    return items


def row_key(row: dict) -> str:
    return str(row.get("audit_id") or row.get("mapping_id") or row.get("dependency_id"))


def draw(rows: list[dict], n: int, rng: random.Random) -> list[dict]:
    ordered = sorted(rows, key=row_key)
    if len(ordered) < n:
        raise ValueError(f"need {n} rows; eligible population has {len(ordered)}")
    return rng.sample(ordered, n)


def weighted_high_risk(rows: list[dict], n: int, score, rng: random.Random):
    groups: dict[int, list[tuple[dict, list[str]]]] = {}
    for row in rows:
        points, cues = score(row)
        if points:
            groups.setdefault(points, []).append((row, cues))
    selected = []
    for points in sorted(groups, reverse=True):
        group = sorted(groups[points], key=lambda pair: row_key(pair[0]))
        rng.shuffle(group)
        for row, cues in group:
            selected.append({**row, "risk_score": points, "risk_cues": cues})
            if len(selected) == n:
                return selected, sum(map(len, groups.values()))
    raise ValueError(f"high-risk pool has fewer than {n} candidates")


def sample_stage4(base, rng):
    inventory = base.read_json("data/processed/reconciled-candidate-inventory.json")
    inv = {(int(c["id"]), p["id"]): p for c in inventory["canons"] for p in c["clauses"]}
    paths = [(1, "review/stage4/coverage.json")] + [(b, f"review/stage4/book{b}-coverage.json") for b in range(2, 8)]
    rows = []
    for book, rel in paths:
        data = base.read_json(rel)
        for raw in data.get("provisions", []):
            row = dict(raw)
            row["book"] = book
            row["audit_id"] = base.stable_stage4_id(row, book)
            source = inv.get((int(row["canon"]), row.get("clause", "main")), {})
            for field in ("latin_text", "english_text", "text", "latin_source_span", "english_source_span"):
                if not row.get(field):
                    row[field] = source.get(field)
            row["inventory_file"] = rel
            rows.append(row)
    complete = [r for r in rows if r.get("mathematical_formalization") in
                ("complete", "complete_relative_to_local_witness")]
    prior = prior_items("stage4")
    prior_ids = {row_key(x) for x in prior}
    prior_clauses = {(int(x["canon"]), str(x.get("clause") or "main")) for x in prior}
    excluded = [r for r in complete if r["audit_id"] in prior_ids or
                (int(r["canon"]), str(r.get("clause") or "main")) in prior_clauses]
    eligible = [r for r in complete if r not in excluded]

    random_rows = draw(eligible, 100, rng)
    selected = {r["audit_id"] for r in random_rows}
    remain = [r for r in eligible if r["audit_id"] not in selected]

    def risk(row):
        text = " ".join(str(row.get(k) or "") for k in ("latin_text", "english_text", "text")).lower()
        tests = [
            ("exception_or_dispensation", ("nisi", "praeter", "except", "dispensat", "salvo", "unless"), 6),
            ("deadline_or_time", ("intra", "infra", "ante", "post", "tempore", "dies", "within", "before", "after", "deadline"), 4),
            ("quantifier", ("omnis", "omnes", "quicumque", "quisque", "nullus", "all", "every", "whoever"), 4),
            ("necessary_or_sufficient", ("necess", "requiritur", "tantum", "dummodo", "condition", "only if", "provided that"), 4),
            ("legislative_revision", ("registered_amendment", "2021_replacement", "2022", "2023", "amendment"), 5),
        ]
        points, cues = 0, []
        for name, needles, weight in tests:
            if any(word in text for word in needles) or (name == "legislative_revision" and "amendment" in str(row.get("version_track", "")).lower()):
                points += weight; cues.append(name)
        if row["book"] in (6, 7):
            points += 2; cues.append("Book_VI_or_VII")
        return points, cues

    high_rows, risk_pool = weighted_high_risk(remain, 50, risk, rng)
    selected.update(row["audit_id"] for row in high_rows)
    recent_pool = [r for r in remain if r["audit_id"] not in selected and
                   (r.get("agent_visual_collation") or {}).get("date") == "2026-12-19"]
    recent_rows = []

    def project(row, category):
        fields = ("audit_id", "book", "canon", "clause", "version_track", "mathematical_formalization",
                  "lean_module", "lean_declarations", "proved_theorem_declarations",
                  "substantive_theorem_declarations", "source_linked_clause_model",
                  "independent_legal_interpretation", "source_inventory_snapshot_verified",
                  "blocker", "source_witness", "latin_text", "english_text",
                  "source_transcription_status", "alignment_status", "english_language_status",
                  "declaration_locations", "source_anomaly", "agent_visual_collation")
        result = {key: row.get(key) for key in fields}
        result["selection_category"] = category
        if "risk_score" in row:
            result["risk_score"] = row["risk_score"]
            result["risk_cues"] = row["risk_cues"]
        return result

    return ([project(x, "random") for x in random_rows],
            [project(x, "high_risk") for x in high_rows],
            [project(x, "recently_completed") for x in recent_rows],
            {"full_complete_population": len(complete), "prior_inspected_exact_ids": len(prior_ids),
             "prior_inspected_canon_clause_pairs": len(prior_clauses),
             "excluded_rows_union": len(excluded), "eligible_uninspected_population": len(eligible),
             "high_risk_candidates_after_random": risk_pool,
             "recent_pool_before_prior_exclusion": sum((r.get("agent_visual_collation") or {}).get("date") == "2026-12-19" for r in complete),
             "recent_pool_eligible_after_exclusion": len(recent_pool),
             "per_book_complete": dict(Counter(str(r["book"]) for r in complete))})


def sample_stage5(base, rng):
    rows = base.flatten_stage5()
    prior = prior_items("stage5")
    prior_ids = {row_key(x) for x in prior}
    prior_clauses = {(int(x["canon"]), str(x.get("provision") or "main")) for x in prior}
    excluded = [r for r in rows if row_key(r) in prior_ids or
                (int(r["canon"]), str(r.get("provision") or "main")) in prior_clauses]
    eligible = [r for r in rows if r not in excluded]
    random_rows = draw(eligible, 60, rng)
    selected = {row_key(r) for r in random_rows}
    remaining = [r for r in eligible if row_key(r) not in selected]

    def score(row):
        cues = row.get("specific_condition_cues_latin") or {}
        names = sorted(cues)
        points = sum({"exception_or_dispensation": 8, "temporal_or_deadline": 7,
                      "quantifier": 5, "precedence_or_conflict": 7,
                      "jurisdiction_or_personal_scope": 6}.get(name, 2) for name in names)
        if row.get("legislative_version"): points += 5
        if row.get("stage5_status") != "assessed_pending_integration": points += 4
        return points, names

    high_rows, risk_pool = weighted_high_risk(remaining, 20, score, rng)
    def project(row, category):
        keep = ("audit_id", "book", "canon", "provision", "stable_id", "source",
                "latin_excerpt_sha256", "latin_text_present", "source_span_present",
                "source_witness_status", "alignment_status", "english_language_status",
                "specific_condition_cues_latin", "condition_screen", "stage5_status",
                "unresolved_applicability", "legislative_version", "stage4_formalization_status",
                "stage4_theorems", "source_span")
        result = {key: row.get(key) for key in keep}
        result["selection_category"] = category
        if "risk_score" in row:
            result.update(risk_score=row["risk_score"], risk_cues=row["risk_cues"])
        return result
    counts = Counter(str(r.get("stage5_status")) for r in rows)
    return ([project(x, "random") for x in random_rows], [project(x, "high_risk") for x in high_rows],
            {"full_population": len(rows), "eligible_uninspected_population": len(eligible),
             "prior_inspected_exact_ids": len(prior_ids), "prior_inspected_canon_clause_pairs": len(prior_clauses),
             "excluded_rows_union": len(excluded), "statuses": dict(counts),
             "high_risk_candidates_after_random": risk_pool})


def sample_stage7(rng):
    registry = load_json(ROOT / "review/stage7/integration-registry.json")
    rows = [dict(row, audit_id=row["dependency_id"]) for row in registry["dependencies"]]
    prior = prior_items("stage7")
    prior_ids = set()
    for item in prior:
        for key in ("dependency_id", "sampled_stage7_dependency_id"):
            if item.get(key):
                prior_ids.add(item[key])
        for ref in item.get("stage7_dependency_refs", []):
            if isinstance(ref, dict) and ref.get("dependency_id"):
                prior_ids.add(ref["dependency_id"])
        for ref in item.get("dependency_records", []):
            if isinstance(ref, dict) and ref.get("dependency_id"):
                prior_ids.add(ref["dependency_id"])
    excluded = [r for r in rows if r["dependency_id"] in prior_ids]
    eligible = [r for r in rows if r not in excluded]
    random_rows = draw(eligible, 60, rng)
    selected = {row_key(r) for r in random_rows}
    remaining = [r for r in eligible if row_key(r) not in selected]

    def score(row):
        cues, points = [], 0
        if row.get("cross_book"): points += 8; cues.append("cross_book")
        if 6 in (row.get("source_book"), row.get("target_book")): points += 5; cues.append("Book_VI")
        if 7 in (row.get("source_book"), row.get("target_book")): points += 5; cues.append("Book_VII")
        if max(row.get("source_canon") or 0, row.get("target_canon") or 0) >= 1095: points += 4; cues.append("matrimonial_law")
        if max(row.get("source_canon") or 0, row.get("target_canon") or 0) >= 1311: points += 4; cues.append("penal_procedure")
        if row.get("status") == "integrated": points += 4; cues.append("integrated_claim_requires_endpoint_check")
        if not row.get("source_rule_availability", {}).get("declared"): points += 6; cues.append("source_rule_missing")
        if not row.get("declared_candidate_target_rules"): points += 5; cues.append("target_rule_missing")
        if row.get("status") == "partial" and row.get("integrating_theorems"): points += 6; cues.append("partial_with_theorem_claim")
        if row.get("status") == "blocked": points += 3; cues.append("blocked_dependency")
        return points, cues

    high_rows, risk_pool = weighted_high_risk(remaining, 20, score, rng)
    def project(row, category):
        result = {key: value for key, value in row.items() if key != "audit_id"}
        result["audit_id"] = row["audit_id"]
        result["selection_category"] = category
        if "risk_score" in row:
            result.update(risk_score=row["risk_score"], risk_cues=row["risk_cues"])
        return result
    return ([project(x, "random") for x in random_rows], [project(x, "high_risk") for x in high_rows],
            {"full_dependency_registry_population": len(rows), "eligible_uninspected_population": len(eligible),
             "prior_dependency_ids": len(prior_ids), "excluded_prior_dependency_rows": len(excluded),
             "status_counts": dict(Counter(r.get("status") for r in rows)),
             "eligible_status_counts": dict(Counter(r.get("status") for r in eligible)),
             "high_risk_candidates_after_random": risk_pool})


def sample_stage8(rng):
    data = load_json(ROOT / "research/stage8/results/definition-mappings.json")
    rows = [dict(row, audit_id=row["mapping_id"]) for row in data["definition_mappings"]]
    prior = prior_items("stage8")
    prior_ids = {row_key(x) for x in prior}
    eligible = [r for r in rows if row_key(r) not in prior_ids]
    random_rows = draw(eligible, 60, rng)
    selected = {row_key(r) for r in random_rows}
    remaining = [r for r in eligible if row_key(r) not in selected]

    def score(row):
        features = set(row.get("logical_features", []))
        points, cues = 0, []
        for feature, weight in (("numeric_threshold", 8), ("conditional_requirement", 4),
                                ("exception_name_signal", 9),
                                ("prohibition_or_negation_candidate", 5),
                                ("propositional_abstraction", 4),
                                ("scenario_instance_of_data_universal", 3)):
            if feature in features: points += weight; cues.append(feature)
        if any(a.get("status") == "opaque_unknown_proposition" for a in row.get("atoms", [])):
            points += 2; cues.append("opaque_unknown_proposition")
        return points, cues

    high_rows, risk_pool = weighted_high_risk(remaining, 20, score, rng)
    def project(row, category):
        keep = ("audit_id", "mapping_id", "declaration", "role", "source", "declaration_inventory",
                "provision_refs", "logical_features", "atoms", "formula", "abstraction",
                "conditional_source_guards", "solver_check", "proof_correspondence",
                "lean_certificate", "solver_variables", "stage7_dependency_refs")
        result = {key: row.get(key) for key in keep}
        result["selection_category"] = category
        if "risk_score" in row: result.update(risk_score=row["risk_score"], risk_cues=row["risk_cues"])
        return result
    features = Counter(f for r in rows for f in r.get("logical_features", []))
    return ([project(x, "random") for x in random_rows], [project(x, "high_risk") for x in high_rows],
            {"full_supported_mapping_population": len(rows), "eligible_uninspected_population": len(eligible),
             "prior_mapping_ids": len(prior_ids), "excluded_prior_mapping_rows": len(rows) - len(eligible),
             "risk_candidates_after_random": risk_pool, "logical_feature_counts": dict(features),
             "solver_checked_count": sum(bool(r.get("solver_check")) for r in rows)})


def main():
    base = load_baseline_helpers()
    rng = random.Random(SEED)
    s4r, s4h, s4n, s4stats = sample_stage4(base, rng)
    s5r, s5h, s5stats = sample_stage5(base, rng)
    s7r, s7h, s7stats = sample_stage7(rng)
    s8r, s8h, s8stats = sample_stage8(rng)
    inputs = [
        BASELINE, SCREENING, PRIOR_V2, PRIOR_V3,
        ROOT / "research/spot-check/summary.json",
        ROOT / "research/spot-check/report.md",
        ROOT / "research/spot-check/findings.csv",
        ROOT / "research/spot-check/stage4-results.json",
        ROOT / "research/spot-check/stage5-results.json",
        ROOT / "research/spot-check/stage7-results.json",
        ROOT / "research/spot-check/stage8-results.json",
        ROOT / "research/spot-check/end-to-end-results.json",
        ROOT / "review/stage4/coverage.json",
        *[ROOT / f"review/stage4/book{b}-coverage.json" for b in range(2, 8)],
        ROOT / "data/processed/reconciled-candidate-inventory.json",
        ROOT / "review/stage5/progress.json", ROOT / "review/stage7/integration-registry.json",
        ROOT / "research/stage8/results/definition-mappings.json",
        ROOT / "research/stage8/results/stage7-mappings.json",
        ROOT / "research/stage8/results/lean-correspondence-axioms.json",
        ROOT / "research/stage8/results/mapping-scenario-checks.json",
        ROOT / "research/stage8/generated/LeanCorrespondenceCertificates.lean",
        ROOT / "research/stage8/generated/Stage7CorrespondenceCertificates.lean",
        ROOT / "research/stage8/engine.py",
        ROOT / "research/stage8/run_mapping_scenarios.py",
        ROOT / "research/stage8/map_stage7.py",
        ROOT / "research/stage8/legislative_certification.py",
        ROOT / "results/proof_dependencies.json",
        ROOT / "tools/audit.py",
        ROOT / "tools/stage5_applicability_review.py",
        ROOT / "tools/stage7_integration.py",
        ROOT / "tools/reconcile_stage4_witnesses.py",
        ROOT / "data/source_lock.json", ROOT / "data/amendments/ledger.json", ROOT / "data/editions/registry.json",
    ]
    inputs.extend(sorted((ROOT / "CanonLaw").rglob("*.lean")))
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    status = subprocess.check_output(["git", "status", "--porcelain=v1", "--untracked-files=all"], cwd=ROOT, text=True).splitlines()
    manifest = {
        "schema_version": 2,
        "audit_id": "papam-leanum-post-remediation-spot-check-v4-2026-12-20",
        "seed": SEED,
        "sampling_algorithm": "One Python random.Random(20261220) stream; random draws from lexicographically sorted eligible stable IDs; high-risk strata ranked by recorded cue scores with seeded tie shuffles; sample without replacement. Previously inspected seed-42, adaptive screening, v2, and v3 identities are excluded where the current frame allows.",
        "prior_sample_exclusion": {
            "baseline_manifest": BASELINE.relative_to(ROOT).as_posix(),
            "screening_manifest": SCREENING.relative_to(ROOT).as_posix(),
            "prior_v2_manifest": PRIOR_V2.relative_to(ROOT).as_posix(),
            "prior_v3_manifest": PRIOR_V3.relative_to(ROOT).as_posix(),
            "prior_stage7_to_stage8_scenario_results": [
                "research/spot-check/end-to-end-results.json",
                "research/spot-check-v2/end-to-end-results.json",
                "research/spot-check-v3/end-to-end-results.json",
            ],
            "stage4_and_stage5_exclude_exact_ids_and_canon_provision_pairs": True,
            "stage7_excludes_dependency_ids_referenced_by_prior_stage7_samples": True,
            "stage8_excludes_exact_mapping_ids": True,
        },
        "repository": {"head": head, "worktree_status_line_count": len(status),
                       "worktree_status_sha256": hashlib.sha256("\n".join(status).encode()).hexdigest()},
        "input_sha256": {p.relative_to(ROOT).as_posix(): sha(p) for p in inputs},
        "audit_code_sha256": {
            "sampler": sha(Path(__file__)),
            "assessor": sha(HERE / "audit.py"),
            "end_to_end_runner": sha(HERE / "e2e.py"),
        },
        "stage4": {
            "population_definition": "Row-level Stage 4 coverage records labeled complete or complete_relative_to_local_witness across Book I and Books II-VII; source/version variants are separate rows, while prior inspected canon-provision pairs are excluded from this post-remediation estimand.",
            "population_stats": s4stats, "random": s4r, "high_risk": s4h,
            "recently_completed": {"definition": "No separate recent-completion stratum in v4; 50 risk-ranked rows supplement 100 probability-sampled rows.", "selected": s4n}},
        "stage5": {"population_definition": "Current flattened provision-witness rows in Stage 5 progress, including unresolved applicability; prior inspected canon-provision pairs are excluded.", "population_stats": s5stats, "random": s5r, "high_risk": s5h},
        "stage7": {"population_definition": "All current Stage 7 cross-canon dependency registry rows, including integrated, partial, external, and blocked dispositions. Each selected row is cross-checked against current Stage 7-to-Stage 8 theorem endpoints and certificates.", "population_stats": s7stats, "random": s7r, "high_risk": s7h},
        "stage8": {"population_definition": "Current supported Stage 8 definition mappings; unsupported/unexported declarations are outside this frame and reported separately.", "population_stats": s8stats, "random": s8r, "high_risk": s8h},
        "fresh_end_to_end": {"target": 20, "status": "to be designed and run after this frame is frozen", "excluded_from_population_estimates": True},
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    counts = {"stage4": len(s4r)+len(s4h)+len(s4n), "stage5": len(s5r)+len(s5h),
              "stage7": len(s7r)+len(s7h), "stage8": len(s8r)+len(s8h)}
    print(json.dumps({"output": OUT.relative_to(ROOT).as_posix(), "seed": SEED,
                      "counts": counts, "total": sum(counts.values()),
                      "populations": {"stage4": s4stats, "stage5": s5stats,
                                      "stage7": s7stats, "stage8": s8stats}},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
