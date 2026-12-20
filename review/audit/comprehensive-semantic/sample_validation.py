"""Select the independent final 390-item sample from the rebuilt artifacts."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import random
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRIOR = HERE.parent / "semantic-post-remediation"
VALIDATION = HERE / "validation"
SEED = 2026122001


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def import_sampler():
    spec = importlib.util.spec_from_file_location("prior_sampling_method", PRIOR / "sample.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.HERE = VALIDATION
    module.SEED = SEED
    # Every primary-review clause will already have been assessed. Sampling
    # the entire rebuilt frame, independently, also preserves the chance of
    # selecting an integrated Stage 7 theorem that earlier audits inspected.
    module.prior_items = lambda stage: []
    return module


def main():
    summary = load(HERE / "summary.json")
    if summary["individually_compile_verified_receipts"] != summary["inventory_total"]:
        raise RuntimeError("The independent final sample must be drawn after exhaustive primary review and integration")
    if summary["integrated_provisions"] != summary["inventory_total"]:
        raise RuntimeError("The independently sampled artifacts must include every verified worker batch")
    pipeline = load(HERE / "final-verification/checkpoint.json")
    if not pipeline["rebuild_and_regression_passed"]:
        raise RuntimeError("Rebuild the affected artifacts before selecting the independent sample")
    VALIDATION.mkdir(exist_ok=True)
    target = VALIDATION / "sample-manifest.json"
    if target.exists():
        raise FileExistsError("Preserve the existing final sample manifest")
    sampler = import_sampler()
    base = sampler.load_baseline_helpers()
    original_read = base.read_json

    def operative_coverage(relative):
        data = original_read(relative)
        if str(relative).startswith("review/stage4/") and str(relative).endswith("coverage.json"):
            data = dict(data)
            data["provisions"] = [row for row in data["provisions"] if row.get("source_scope_status") != "heading_context_only"]
        return data

    base.read_json = operative_coverage
    rng = random.Random(SEED)
    s4r, s4high50, _, s4stats = sampler.sample_stage4(base, rng)
    s4h = s4high50[:30]
    selected = {row["audit_id"] for row in s4r + s4h}
    corrected = set()
    for worker in range(1, 4):
        for line in (HERE / f"worker-{worker}/assessments.jsonl").read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            if row["corrected"]:
                corrected.add(row["stable_id"])
    inventory = {(int(c["id"]), p["id"]): p for c in base.read_json("data/processed/reconciled-candidate-inventory.json")["canons"] for p in c["clauses"]}
    repaired_pool = []
    for book in range(1, 8):
        relative = "review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json"
        for raw in base.read_json(relative)["provisions"]:
            stable = raw.get("stable_id") or f"CIC:{raw['canon']}:{raw['clause']}@reconciled"
            audit_id = base.stable_stage4_id(raw, book)
            if stable not in corrected or audit_id in selected:
                continue
            row = dict(raw, audit_id=audit_id, book=book, selection_category="recently_remediated")
            if not row.get("latin_text"):
                source = inventory[(int(row["canon"]), row["clause"])]
                row.update(latin_text=source.get("latin_text"), english_text=source.get("english_text"))
            repaired_pool.append(row)
    s4recent = sampler.draw(repaired_pool, min(20, len(repaired_pool)), rng)
    used = selected | {row["audit_id"] for row in s4recent}
    fallback = [row for row in s4high50 if row["audit_id"] not in used][:20-len(s4recent)]
    s4h += fallback
    s4stats["recently_remediated_pool"] = len(repaired_pool)
    s4stats["recently_remediated_selected"] = len(s4recent)
    s5r, s5h, s5stats = sampler.sample_stage5(base, rng)
    s7r, s7h, s7stats = sampler.sample_stage7(rng)
    s8r, s8h, s8stats = sampler.sample_stage8(rng)
    manifest = {
        "seed": SEED,
        "sampling_method": "One new deterministic random stream over the rebuilt stage-specific frames. Older sample identities may recur by random selection; this retains integrated theorem endpoints in the Stage 7 random frame. Stage 4 has 100 random, 30 risk-targeted and 20 newly remediated targeted selections (additional high-risk selections fill any shortfall). Its random/risk frame follows the original complete-row gate and excludes context-only headings. Stages 5, 7 and 8 each have 60 random and 20 risk-targeted items. The remediated stratum uses the correction flag for selection only; assessments are independently sourced.",
        "independence": "Coordinator reassessment on rebuilt artifacts, without using worker final grades as its assessment evidence. This is an agent audit with no qualified human canonical reviewer.",
        "stage4": {"random": s4r, "high_risk": s4h, "recently_completed": {"selected": s4recent}, "population_stats": s4stats},
        "stage5": {"random": s5r, "high_risk": s5h, "population_stats": s5stats},
        "stage7": {"random": s7r, "high_risk": s7h, "population_stats": s7stats},
        "stage8": {"random": s8r, "high_risk": s8h, "population_stats": s8stats},
        "repository_head": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
    }
    counts = {}
    for stage in (4, 5, 7, 8):
        block = manifest[f"stage{stage}"]
        rows = block["random"] + block["high_risk"] + block.get("recently_completed", {}).get("selected", [])
        if len({row["audit_id"] for row in rows}) != len(rows):
            raise ValueError(f"Stage {stage} duplicate sample identity")
        counts[stage] = len(rows)
    assert counts == {4: 150, 5: 80, 7: 80, 8: 80}
    paths = list((ROOT / "CanonLaw").rglob("*.lean"))
    paths += list((ROOT / "review/stage4").glob("*coverage.json"))
    paths += [ROOT / relative for relative in (
        "data/processed/reconciled-candidate-inventory.json", "data/source_lock.json",
        "review/stage5/progress.json", "review/stage7/integration-registry.json",
        "research/stage8/results/definition-mappings.json", "research/stage8/results/stage7-mappings.json",
        "research/stage8/results/lean-correspondence-axioms.json", "results/proof_dependencies.json",
        "research/stage8/engine.py", "research/spot-check/methodology.md",
        "review/audit/semantic-post-remediation/sample-manifest.json",
    )]
    manifest["input_sha256"] = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    manifest["counts"] = counts
    target.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Frozen independent sample of {sum(counts.values())} items, seed {SEED}")


if __name__ == "__main__":
    main()
