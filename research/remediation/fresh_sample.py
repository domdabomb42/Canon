"""Reproduce the post-remediation seed-20261220 audit sample.

This reads current inventories and writes only under research/remediation.
The immutable seed-42 audit under research/spot-check is never changed.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20261220
OUT = ROOT / "research/remediation/fresh-audit-sample-manifest.json"
INPUTS = [
    "review/stage4/coverage.json",
    *[f"review/stage4/book{i}-coverage.json" for i in range(2, 8)],
    "data/processed/reconciled-candidate-inventory.json",
    "review/stage5/progress.json",
    "review/stage7/integration-registry.json",
    "research/stage8/results/definition-mappings.json",
    "research/stage8/results/stage7-mappings.json",
    "data/source_lock.json",
    "data/amendments/ledger.json",
    "data/editions/registry.json",
]


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def load_baseline_sampler():
    source = ROOT / "research/spot-check/sample.py"
    spec = importlib.util.spec_from_file_location("baseline_sample_helpers", source)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"could not load sampler helpers from {source}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.SEED = SEED
    # Force reads from the current tree, never the frozen seed-42 snapshot.
    module.SNAPSHOT_ROOT = ROOT / "research/remediation/nonexistent-current-input-snapshot"
    return module


def main() -> dict:
    sampler = load_baseline_sampler()
    s4r, s4h, s4n, s4stats = sampler.build_stage4()
    s5r, s5h, s5stats = sampler.build_stage5()
    s7r, s7h, s7stats = sampler.build_stage7()
    s8r, s8h, s8stats = sampler.build_stage8()
    status = subprocess.check_output(
        ["git", "status", "--porcelain=v1", "--untracked-files=all"],
        cwd=ROOT,
        text=True,
    ).splitlines()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    manifest = {
        "schema_version": 1,
        "audit_id": "papam-leanum-post-remediation-spot-check-2026-12-20",
        "created_local": "2026-12-19",
        "seed": SEED,
        "sampling_algorithm": (
            "Python random.Random(seed).sample over rows sorted by stable audit_id; "
            "high-risk ties shuffled with the same seeded RNG; without replacement "
            "within and across categories, separately per stage."
        ),
        "repository": {
            "head": head,
            "worktree_status_line_count": len(status),
            "worktree_status_sha256": hashlib.sha256("\n".join(status).encode()).hexdigest(),
        },
        "input_sha256": {rel: sha256(ROOT / rel) for rel in INPUTS},
        "stage4": {
            "population_definition": "Current row-level Stage 4 coverage records labeled complete or complete_relative_to_local_witness across Book I and Books II-VII.",
            "population_stats": s4stats,
            "random": s4r,
            "high_risk": s4h,
            "recently_completed": {
                "definition": "Rows whose pinned visual-collation record has date 2026-12-19 after excluding IDs already selected in random/high-risk categories.",
                "selected": s4n,
            },
        },
        "stage5": {"population_definition": "Current flattened provision-witness rows in Stage 5 progress, including unresolved applicability records.", "population_stats": s5stats, "random": s5r, "high_risk": s5h},
        "stage7": {"population_definition": "All current dependency/integration rows; partial, external, integrated, and blocked records retained.", "population_stats": s7stats, "random": s7r, "high_risk": s7h},
        "stage8": {"population_definition": "Current supported solver mappings from definition-mappings.json; unsupported or unexported declarations remain outside this supported-mapping frame and are reported separately.", "population_stats": s8stats, "random": s8r, "high_risk": s8h},
        "fresh_end_to_end": {"target": 20, "status": "separately designed after the sample frame was frozen", "excluded_from_population_estimates": True},
    }
    OUT.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "output": str(OUT.relative_to(ROOT)),
        "seed": SEED,
        "stage4": {"random": len(s4r), "high_risk": len(s4h), "recent": len(s4n), **s4stats},
        "stage5": {"random": len(s5r), "high_risk": len(s5h), **s5stats},
        "stage7": {"random": len(s7r), "high_risk": len(s7h), **s7stats},
        "stage8": {"random": len(s8r), "high_risk": len(s8h), **s8stats},
        "sample_total": len(s4r) + len(s4h) + len(s4n) + len(s5r) + len(s5h) + len(s7r) + len(s7h) + len(s8r) + len(s8h),
    }, ensure_ascii=False, indent=2))
    return manifest


if __name__ == "__main__":
    main()
