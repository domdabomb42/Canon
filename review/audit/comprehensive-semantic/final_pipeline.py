"""Run the final rebuild and verification only after every worker batch is integrated."""
from __future__ import annotations

import datetime
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from assignment_support import load_manifest, workers as assigned_workers

from unresolved_fields import validate_new
from unresolved_policy import evaluate, load_reviews, load_triage

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = HERE / "final-verification"


def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def require_integrated_inventory():
    inventory = load(HERE / "inventory.json")
    ledger = load(HERE / "integration-ledger.json")
    assignments = load_manifest(HERE)
    universe = {row["stable_id"] for row in inventory["provisions"]}
    confirmed = []
    classified_receipts = []
    for worker in assignments["workers"]:
        folder = HERE / f"worker-{worker['worker']}"
        receipts = [json.loads(line) for line in (folder / "assessments.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
        if [row["stable_id"] for row in receipts] != worker["provision_ids"]:
            raise ValueError(f"Worker {worker['worker']} is missing or has duplicated primary receipts")
        for ordinal, row in enumerate(receipts, 1):
            classified_receipts.append({"worker": worker["worker"], **row})
            validate_new(row, worker["worker"], ordinal)
            status = row.get("verification_status", row.get("compile_status"))
            if str(status).lower() not in {"passed", "pass", "verified", "success", "compiled"}:
                raise ValueError(f"Individual compile evidence missing for {row['stable_id']}")
            if row["final_severity"] == "UNRESOLVED" and not (row.get("unresolved_reason") or row.get("unresolved")):
                raise ValueError(f"Unresolved receipt lacks precise blocker: {row['stable_id']}")
            if row["final_severity"] in {"MAJOR", "CRITICAL"}:
                raise ValueError(f"Residual {row['final_severity']} defect requires remediation or documented unresolved disposition: {row['stable_id']}")
            if row["final_severity"] == "MINOR" and not (row.get("unresolved_reason") or row.get("unresolved") or row.get("qualification")):
                raise ValueError(f"Minor residual lacks precise qualification: {row['stable_id']}")
        confirmed.extend(row["stable_id"] for row in receipts)
    integrated = [identity for entry in ledger if entry["status"] == "integrated_and_verified"
                  for identity in entry["batch_receipt_ids"]]
    if len(confirmed) != len(set(confirmed)) or set(confirmed) != universe:
        raise ValueError("Primary assessments do not exactly cover the frozen inventory")
    if len(integrated) != len(set(integrated)) or set(integrated) != universe:
        raise ValueError("Integrated verified batches do not exactly cover the frozen inventory")
    triage, triage_errors = load_triage(HERE)
    reviews, review_errors = load_reviews(HERE)
    _, policy_failures = evaluate(classified_receipts, set(integrated), triage, reviews)
    if triage_errors or review_errors or policy_failures:
        examples = (triage_errors + review_errors + [json.dumps(row) for row in policy_failures])[:5]
        raise ValueError(f"Unresolved policy completion gate failed: "
                         f"{len(triage_errors) + len(review_errors)} journal errors, "
                         f"{len(policy_failures)} open or unclassified findings; "
                         f"examples: {examples}")
    return len(universe)


def commands():
    python = [sys.executable, "-X", "utf8"]
    steps = [
        ("source-ledger", python + ["tools/build_ledger.py", "--offline"]),
        ("source-ingest", python + ["tools/ingest.py", "--offline"]),
        ("edition-registry", python + ["tools/edition_registry.py", "--offline"]),
        ("provision-source-audit", python + ["tools/audit_provisions.py"]),
        ("reconciled-inventory", python + ["tools/build_reconciled_inventory.py"]),
        ("legislative-mapping-audit", python + ["tools/audit_legislative_mappings.py"]),
        ("structural-analysis", python + ["tools/analyze.py"]),
        ("generate-lean", python + ["tools/generate_lean.py"]),
        ("generate-versions", python + ["tools/generate_versions.py"]),
        ("lake-build", ["lake", "build"]),
        ("proof-integrity-audit", python + ["tools/audit.py"]),
        ("book-1-coverage", python + ["tools/stage4_coverage.py"]),
        ("book-6-historical-source-witnesses", python + ["tools/book6_1983_witnesses.py"]),
    ]
    for book in range(2, 8):
        steps.append((f"book-{book}-coverage", python + [f"tools/stage4_book{book}_coverage.py"]))
    steps.extend([
        ("stage4-reconciliation", python + ["tools/reconcile_stage4_witnesses.py"]),
        ("stage4-seven-book-assessment", python + ["tools/stage4_seven_book_assessment.py"]),
        ("stage5-source-refresh", python + ["tools/stage5_applicability_review.py", "--refresh-summary", "--accept-reviewed-source-change"]),
        ("stage5-sync-stage4", python + ["tools/stage5_applicability_review.py", "--sync-stage4"]),
        ("stage5-revisit", python + ["tools/stage5_applicability_review.py", "--revisit-books-4-7"]),
        ("stage7-registry", python + ["tools/stage7_integration.py"]),
        ("unified-registry", python + ["tools/build_unified_registry.py"]),
        ("stage8-extract", python + ["research/stage8/extract_definitions.py"]),
        ("stage8-definition-mappings", python + ["research/stage8/map_definitions.py"]),
        ("stage8-stage7-mappings", python + ["research/stage8/map_stage7.py"]),
        ("stage8-analysis", python + ["research/stage8/analyze.py"]),
        ("stage8-scenarios", python + ["research/stage8/run_scenario_checks.py"]),
        ("stage8-legislative-screen", python + ["research/stage8/legislative_certification.py"]),
        ("stage8-mapping-scenarios", python + ["research/stage8/run_mapping_scenarios.py"]),
        ("stage8-axiom-audit", python + ["research/stage8/audit_proof_axioms.py"]),
        ("stage8-integrity-audit", python + ["research/stage8/audit_stage8.py"]),
        ("all-project-tests", python + ["-m", "pytest", "tests", "-q"]),
        ("stage8-engine-tests", python + ["-m", "unittest", "research.stage8.test_engine", "-v"]),
    ])
    fixtures = sorted((ROOT / "tests/fixtures").glob("comprehensive_semantic_worker_*.lean"))
    for assignment in assigned_workers(HERE):
        worker = assignment["worker"]
        folder = HERE / f"worker-{worker}"
        fixtures.extend(sorted(folder.glob("Batch*.lean")))
        if (folder / "Regression.lean").exists():
            fixtures.append(folder / "Regression.lean")
    for index, fixture in enumerate(fixtures, 1):
        steps.append((f"worker-lean-regression-{index:03}", ["lake", "env", "lean", "-j", "1", str(fixture)]))
    steps.append(("source-based-bridge-scenarios", python + [str(HERE / "bridge_scenarios.py")]))
    return steps


def main():
    total = require_integrated_inventory()
    OUT.mkdir(exist_ok=True)
    result = {
        "inventory_identities_integrated": total,
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "steps": [], "rebuild_and_regression_passed": False,
        "independent_390_item_audit_completed": False,
    }
    state_path = OUT / "checkpoint.json"
    for name, command in commands():
        print(f"Running {name}", flush=True)
        log = OUT / f"{name}.log"
        with log.open("wb") as stream:
            process = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
        result["steps"].append({
            "name": name, "command": command, "exit_code": process.returncode,
            "log": log.relative_to(ROOT).as_posix(), "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
            "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        })
        state_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        if process.returncode:
            raise SystemExit(f"{name} failed, see {log}. Diagnose before resuming final verification.")
    result["rebuild_and_regression_passed"] = True
    result["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    state_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("Rebuild and executable regressions passed. Review scenario outcomes and conduct the independent 390-item audit.")


if __name__ == "__main__":
    main()
