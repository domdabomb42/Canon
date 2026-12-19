#!/usr/bin/env python3
"""Reproduce core input, provenance, theorem-link, and Stage 8 math checks."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research" / "stage8"))


def load(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8-sig"))


def check_sample_manifest() -> dict:
    manifest = load("research/spot-check/sample-manifest.json")
    expected = {"stage4": 150, "stage5": 80, "stage7": 80, "stage8": 80}
    actual = {}
    for stage in expected:
        if stage == "stage4":
            count = len(manifest[stage]["random"]) + len(manifest[stage]["high_risk"]) + len(manifest[stage]["recently_completed"]["selected"])
        else:
            count = len(manifest[stage]["random"]) + len(manifest[stage]["high_risk"])
        actual[stage] = count
        assert count == expected[stage], (stage, count)
    assert sum(actual.values()) == 390
    assert manifest["seed"] == 42
    return {"sample_counts": actual, "seed": manifest["seed"], "passed": True}


def check_frozen_input_hashes() -> dict:
    frozen = load("research/spot-check/snapshots/frozen-input-manifest.json")
    checked = 0
    failures = []
    for row in frozen.get("files", []):
        rel = row.get("path") or row.get("relative_path")
        expected = row.get("sha256") or row.get("hash")
        if not rel or not expected:
            continue
        path = HERE / "snapshots" / "current-baseline" / rel
        if not path.exists():
            failures.append({"path": rel, "reason": "missing frozen copy"})
            continue
        observed = hashlib.sha256(path.read_bytes()).hexdigest()
        checked += 1
        if observed != expected:
            failures.append({"path": rel, "reason": "sha256 mismatch", "expected": expected, "observed": observed})
    return {"checked": checked, "failures": failures, "passed": not failures}


def check_stage5_source_fallback() -> dict:
    inventory = load("research/spot-check/snapshots/current-baseline/data/processed/reconciled-candidate-inventory.json")
    progress = load("research/spot-check/snapshots/current-baseline/review/stage5/progress.json")
    saved = {(int(r["canon"]), p["provision"]): p for r in progress["records"] for p in r.get("provisions", [])}
    candidates = []
    for canon in inventory["canons"]:
        for clause in canon["clauses"]:
            if not clause.get("latin_text") and clause.get("text") and clause.get("alignment_status") == "english_only":
                p = saved.get((int(canon["id"]), clause["id"]))
                candidates.append({
                    "canon": int(canon["id"]), "provision": clause["id"],
                    "candidate_has_final_english_only_alignment": bool(p and p.get("alignment_status") == "english_only"),
                    "stable_id": p.get("stable_id") if p else None,
                    "final_alignment_status": p.get("alignment_status") if p else None,
                    "stage5_mechanically_assessed": p.get("mechanically_assessed") if p else None,
                    "stage5_source_span_present": p.get("source_span_present") if p else None,
                    "stage5_gap_review": p.get("latin_gap_review") if p else None,
                })
    assert len(candidates) == 15
    confirmed = [x for x in candidates if x["candidate_has_final_english_only_alignment"]]
    assert len(confirmed) == 13
    assert all(x["stage5_mechanically_assessed"] is True for x in confirmed)
    assert all(x["stage5_source_span_present"] is True for x in confirmed)
    assert all(x["stage5_gap_review"] is None for x in confirmed)
    sampled_ids = {r["audit_id"] for r in load("research/spot-check/source-first-stage5.json")["items"]}
    sampled_targets = {"CIC:1177:p3@archive-853b93dd0ad7", "CIC:1183:p3@archive-853b93dd0ad7"}
    return {
        "english_only_fallback_candidates": candidates,
        "raw_inventory_candidate_count": len(candidates),
        "confirmed_final_progress_count": len(confirmed),
        "excluded_from_confirmed_scope": [x for x in candidates if not x["candidate_has_final_english_only_alignment"]],
        "sample_contains_c1177p3_and_c1183p3": sampled_targets <= sampled_ids,
        "passed": True,
    }


def check_stage7_registry_sample() -> dict:
    from collections import Counter
    manifest = load("research/spot-check/sample-manifest.json")
    registry = load("research/spot-check/snapshots/current-baseline/review/stage7/integration-registry.json")
    selected = manifest["stage7"]["random"] + manifest["stage7"]["high_risk"]
    rows = {x["dependency_id"]: x for x in registry["dependencies"]}
    status_counts = Counter()
    theorem_names = set()
    for item in selected:
        row = rows[item["dependency_id"]]
        status_counts[row["status"]] += 1
        if row["status"] == "integrated":
            assert row["integrating_theorems"]
            assert row.get("source_rule_availability", {}).get("declared") is True
            for target in row.get("target_rule_availability", []):
                assert target.get("declared") is True
            theorem_names.update(row["integrating_theorems"])
        else:
            assert not row.get("integrating_theorems")
    lean_files = list((ROOT / "CanonLaw").rglob("*.lean"))
    sources = [p.read_text(encoding="utf-8", errors="replace") for p in lean_files]
    missing = []
    for full in sorted(theorem_names):
        short = full.rsplit(".", 1)[-1]
        if not any(re.search(r"^\s*(?:theorem|lemma)\s+" + re.escape(short) + r"\b", src, re.M) for src in sources):
            missing.append(full)
    assert not missing, missing
    return {"status_counts": dict(status_counts), "integrating_theorems_checked": len(theorem_names), "missing_theorems": missing, "passed": True}


def check_stage8_sample_math() -> dict:
    from research.stage8 import engine
    from research.stage8.run_mapping_scenarios import evaluate, valuations

    manifest = load("research/spot-check/sample-manifest.json")
    artifact = load("research/spot-check/snapshots/current-baseline/research/stage8/results/definition-mappings.json")
    selected_ids = {x["mapping_id"] for c in ("random", "high_risk") for x in manifest["stage8"][c]}
    records = {m["mapping_id"]: m for m in artifact["definition_mappings"]}
    assert len(selected_ids) == 80
    mappings = [records[x] for x in sorted(selected_ids)]

    # The Stage 8 mapping artifact is frozen, but its contemporaneous Lean
    # exports are not in the snapshot. Do not compare it to the post-finalization
    # current exports or claim current-source correspondence from that match.
    frozen = load("research/spot-check/snapshots/frozen-input-manifest.json")
    manifest_row = next(x for x in frozen["files"] if x["path"] == "research/stage8/results/definition-mappings.json")
    observed_artifact_hash = hashlib.sha256((HERE / "snapshots/current-baseline/research/stage8/results/definition-mappings.json").read_bytes()).hexdigest()
    assert observed_artifact_hash == manifest_row["sha256"]
    assert all(m["source"].get("lean_ast_sha256") or m["source"].get("ast_sha256") for m in mappings)

    cases = 0
    for m in mappings:
        assert m["proof_correspondence"] == "lean_kernel_verified"
        assert m.get("lean_certificate")
        assert "sorry" not in m["lean_certificate"] and "admit" not in m["lean_certificate"]
        assert m["solver_check"]["status"] in {"sat", "unsat"}
        assert "not evidence" in m["solver_check"]["epistemic_status"]
        assert all(a["fact_asserted"] is False for a in m.get("atoms", []))
        for label, values in valuations(m):
            expected = evaluate(m["formula"], values)
            evidence = [{"id": k, "status": "assumed", "formula": {"eq": [{"var": k}, v]}, "provenance": "synthetic audit valuation; no factual/legal claim"} for k, v in sorted(values.items())]
            result = engine.solve({"id": m["mapping_id"] + ":" + label, "variables": m["solver_variables"], "evidence": evidence, "rules": []}, m["formula"])
            assert result["solver_status"] == "sat"
            assert result["query"]["satisfiable"] == ("sat" if expected else "unsat")
            assert result["query"]["negation_satisfiable"] == ("unsat" if expected else "sat")
            cases += 1
    return {
        "mappings": len(mappings),
        "frozen_mapping_artifact_sha256_verified": observed_artifact_hash,
        "frozen_contemporaneous_lean_exports_available": False,
        "current_source_correspondence_recertified": False,
        "synthetic_z3_comparisons": cases,
        "all_opaque_atoms_unasserted": True,
        "passed": True,
    }


def check_cross_stage_handoff() -> dict:
    analysis = load("research/stage8/results/analysis.json")
    s7 = analysis["adapters"]["stage7"]
    assert s7["solver_rules_from_registry"] == 0
    assert s7["status"] == "available_registry_metadata_only"
    return {"stage7_registry_status": s7["status"], "solver_rules_from_registry": 0, "passed": True}


def main():
    results = {
        "sample_manifest": check_sample_manifest(),
        "frozen_input_hashes": check_frozen_input_hashes(),
        "stage5_source_fallback": check_stage5_source_fallback(),
        "stage7_registry": check_stage7_registry_sample(),
        "stage8_mapping_math": check_stage8_sample_math(),
        "stage7_to_stage8_handoff": check_cross_stage_handoff(),
    }
    results["overall_passed"] = all(v.get("passed") for v in results.values())
    path = HERE / "verification-results.json"
    path.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, ensure_ascii=False, indent=2))
    if not results["overall_passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
