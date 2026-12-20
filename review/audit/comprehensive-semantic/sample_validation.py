"""Select the independent final 390-item sample from the rebuilt artifacts."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import random
import subprocess
from collections import Counter
from pathlib import Path
from assignment_support import workers as assigned_workers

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


def stage4_frame(base):
    """Use rebuilt version-specific witnesses, filling only reconciled Book I rows."""
    archive = {(int(c["id"]), p["id"]): p for c in base.read_json(
        "data/processed/reconciled-candidate-inventory.json")["canons"] for p in c["clauses"]}
    rows = []
    for book in range(1, 8):
        relative = "review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json"
        for raw in base.read_json(relative)["provisions"]:
            if raw.get("source_scope_status") == "heading_context_only":
                continue
            row = dict(raw, book=book, audit_id=base.stable_stage4_id(raw, book))
            if book == 1 and not raw.get("stable_id"):
                source = archive[(int(raw["canon"]), raw["clause"])]
                row = {**source, **row}
            # Historical and amended rows retain their own text and translation
            # status. Never borrow an archive-page translation for those rows.
            rows.append(row)
    if len({row["audit_id"] for row in rows}) != len(rows):
        raise ValueError("Stage 4 sampling frame has duplicate identities")
    return rows


def stage4_risk(row):
    """Use the original post-remediation risk cues on the actual source witness."""
    text = " ".join(str(row.get(key) or "") for key in ("latin_text", "english_text", "text")).lower()
    tests = [
        ("exception_or_dispensation", ("nisi", "praeter", "except", "dispensat", "salvo", "unless"), 6),
        ("deadline_or_time", ("intra", "infra", "ante", "post", "tempore", "dies", "within", "before", "after", "deadline"), 4),
        ("quantifier", ("omnis", "omnes", "quicumque", "quisque", "nullus", "all", "every", "whoever"), 4),
        ("necessary_or_sufficient", ("necess", "requiritur", "tantum", "dummodo", "condition", "only if", "provided that"), 4),
        ("legislative_revision", ("registered_amendment", "2021_replacement", "2022", "2023", "amendment"), 5),
    ]
    points, cues = 0, []
    for name, words, weight in tests:
        if any(word in text for word in words) or (name == "legislative_revision" and
                "amendment" in str(row.get("version_track", "")).lower()):
            points += weight
            cues.append(name)
    if row["book"] in (6, 7):
        points += 2
        cues.append("Book_VI_or_VII")
    return points, cues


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
    base.read_json = lambda relative: load(ROOT / relative)
    rng = random.Random(SEED)
    frame = stage4_frame(base)
    complete = [row for row in frame if row.get("mathematical_formalization") in
                ("complete", "complete_relative_to_local_witness")]
    s4r = [dict(row, selection_category="random") for row in sampler.draw(complete, 100, rng)]
    random_ids = {row["audit_id"] for row in s4r}
    risk_pool = [row for row in complete if row["audit_id"] not in random_ids]
    high50, risk_count = sampler.weighted_high_risk(risk_pool, 50, stage4_risk, rng)
    s4high50 = [dict(row, selection_category="high_risk") for row in high50]
    s4h = s4high50[:30]
    s4stats = {"full_operative_population": len(frame), "full_complete_population": len(complete),
               "high_risk_candidates_after_random": risk_count,
               "per_book_complete": dict(Counter(str(row["book"]) for row in complete))}
    selected = {row["audit_id"] for row in s4r + s4h}
    corrected = set()
    for assignment in assigned_workers(HERE):
        worker = assignment["worker"]
        for line in (HERE / f"worker-{worker}/assessments.jsonl").read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            if row["corrected"]:
                corrected.add(row["stable_id"])
    repaired_pool = []
    for row in frame:
        stable = row.get("stable_id") or f"CIC:{row['canon']}:{row['clause']}@reconciled"
        if stable in corrected and row["audit_id"] not in selected:
            repaired_pool.append(dict(row, selection_category="recently_remediated"))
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
        "data/processed/reconciled-candidate-inventory.json", "data/processed/sources.json",
        "data/source_lock.json", "data/source_corrections.json", "data/editions/registry.json",
        "data/amendments/nontextual_effects.json", "data/amendments/ledger.json",
        "review/stage5/progress.json", "review/stage7/integration-registry.json",
        "research/stage8/results/definition-mappings.json", "research/stage8/results/stage7-mappings.json",
        "research/stage8/results/lean-correspondence-axioms.json", "results/proof_dependencies.json",
        "research/stage8/engine.py", "research/spot-check/methodology.md", "research/spot-check/sample.py",
        "review/audit/comprehensive-semantic/sample_validation.py", "review/audit/semantic-post-remediation/sample.py",
        "review/audit/comprehensive-semantic/inventory.json", "review/audit/comprehensive-semantic/integration-ledger.json",
        "review/audit/semantic-post-remediation/sample-manifest.json",
    )]
    for effect in load(ROOT / "data/amendments/nontextual_effects.json")["effects"]:
        paths.extend(ROOT / witness["audit_evidence_path"] for witness in effect.get("source_witnesses", []))
    manifest["input_sha256"] = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    manifest["counts"] = counts
    target.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Frozen independent sample of {sum(counts.values())} items, seed {SEED}")


if __name__ == "__main__":
    main()
