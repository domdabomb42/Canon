"""Inspect a worker's committed batch and produce a conflict-checkable code patch."""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from unresolved_fields import validate_new
from unresolved_policy import issue_state, present
from assignment_support import (validate_receipt_sequence, worker as assigned_worker,
                                workers as assigned_workers)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GRADES = {"PASS", "MINOR", "MAJOR", "CRITICAL", "UNRESOLVED"}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def validate_batch_triage(rows, worker, sidecar_text):
    """Require a documented disposition for each residual receipt in a batch.

    Coordinator acceptance is a separate, hash-bound review after the code
    patch and regressions have been integrated on main.
    """
    latest = {}
    for line in sidecar_text.splitlines():
        if not line.strip():
            continue
        entry = json.loads(line)
        if entry.get("worker") != worker or not present(entry.get("stable_id")):
            raise ValueError("Committed triage has invalid worker or stable ID")
        issues = entry.get("issues")
        if not isinstance(issues, list):
            raise ValueError("Committed triage issues must be a list")
        ids = [issue.get("issue_id") for issue in issues if isinstance(issue, dict)]
        if len(ids) != len(issues) or not all(map(present, ids)) or len(ids) != len(set(ids)):
            raise ValueError("Committed triage issue IDs must be present and unique")
        latest[entry["stable_id"]] = entry
    for row in rows:
        if row["final_severity"] == "PASS":
            continue
        stable = row["stable_id"]
        entry = latest.get(stable)
        if entry is None:
            raise ValueError(f"Residual batch receipt lacks committed triage: {stable}")
        issues = entry["issues"]
        if not issues:
            if entry.get("assessment_effect") != "no_open_issue" or not present(entry.get("supporting_evidence")):
                raise ValueError(f"Empty triage lacks evidenced no-open-issue reconciliation: {stable}")
            continue
        for issue in issues:
            category, state, reason = issue_state(issue)
            if state not in {"review_pending", "blocked_source", "blocked_external"}:
                raise ValueError(f"Unresolved batch defect is not remediated or documented as blocked: "
                                 f"{stable} {issue['issue_id']} {category} {state}: {reason}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("worker", type=int, choices=[row["worker"] for row in assigned_workers(HERE)])
    parser.add_argument("commit")
    parser.add_argument(
        "--triage-commit",
        help="use a descendant zero-credit supplemental commit for the batch triage sidecar",
    )
    args = parser.parse_args()
    assignment_file = json.loads((HERE / "assignments.json").read_text(encoding="utf-8"))
    worker = assigned_worker(HERE, args.worker)
    commit = git("rev-parse", args.commit).decode().strip()
    subprocess.run(["git", "merge-base", "--is-ancestor", commit, worker["branch"]], cwd=ROOT, check=True)
    ledger_path = HERE / "integration-ledger.json"
    ledger = json.loads(ledger_path.read_text(encoding="utf-8")) if ledger_path.exists() else []
    previous = [entry for entry in ledger if entry["worker"] == args.worker]
    parent = previous[-1]["worker_commit"] if previous else worker.get("starting_commit", assignment_file["baseline_commit"])
    start = previous[-1]["end_exclusive"] if previous else 0
    end = min(start + assignment_file["batch_size"], worker["count"])
    actual_parent = git("rev-parse", commit + "^").decode().strip()
    # A worker may commit a centrally reviewed supplemental remediation
    # between primary batches. Such commits carry zero primary credit and are
    # recorded separately so the next 50-item batch can resume without
    # rewriting history or counting the remediation as new assessments.
    supplemental_path = HERE / "supplemental-ledger.jsonl"
    if actual_parent != parent and supplemental_path.exists():
        accepted = set()
        for line in supplemental_path.read_text(encoding="utf-8-sig").splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            if row.get("worker") != args.worker or row.get("primary_credit") != 0:
                continue
            if row.get("parent") in {parent, *accepted}:
                supplemental_commit = git("rev-parse", row["worker_commit"]).decode().strip()
                supplemental_parent = git("rev-parse", supplemental_commit + "^").decode().strip()
                if supplemental_parent != row["parent"]:
                    raise ValueError("Supplemental ledger parent does not match its immutable worker commit")
                accepted.add(supplemental_commit)
        if actual_parent in accepted:
            parent = actual_parent
    if actual_parent != parent:
        raise ValueError(f"Expected the next batch commit directly after {parent}; found {actual_parent}")
    folder = f"review/audit/comprehensive-semantic/worker-{args.worker}"
    records = [json.loads(line) for line in git("show", f"{commit}:{folder}/assessments.jsonl").decode("utf-8-sig").splitlines() if line.strip()]
    validate_receipt_sequence(worker["provision_ids"], [row["stable_id"] for row in records], complete=(end == worker["count"]))
    if len(records) != end:
        raise ValueError("The committed receipt sequence has the wrong batch length")
    for ordinal, row in enumerate(records[start:end], start + 1):
        validate_new(row, args.worker, ordinal)
        if row["initial_severity"] not in GRADES or row["final_severity"] not in GRADES:
            raise ValueError(f"Invalid grade in {row['stable_id']}")
        status = row.get("verification_status", row.get("compile_status"))
        if str(status).lower() not in {"passed", "pass", "verified", "success", "compiled"}:
            raise ValueError(f"Missing individual compile result for {row['stable_id']}")
    triage_commit = git("rev-parse", args.triage_commit or args.commit).decode().strip()
    if args.triage_commit:
        subprocess.run(["git", "merge-base", "--is-ancestor", commit, triage_commit], cwd=ROOT, check=True)
        subprocess.run(["git", "merge-base", "--is-ancestor", triage_commit, worker["branch"]], cwd=ROOT, check=True)
        chain = git("rev-list", "--first-parent", "--reverse", f"{commit}..{triage_commit}").decode().splitlines()
        supplemental = {}
        if supplemental_path.exists():
            for line in supplemental_path.read_text(encoding="utf-8-sig").splitlines():
                if line.strip():
                    row = json.loads(line)
                    if (row.get("worker") == args.worker and row.get("primary_credit") == 0
                            and row.get("worker_commit")):
                        supplemental[git("rev-parse", row["worker_commit"]).decode().strip()] = row
        triage_chain_parent = commit
        for supplemental_commit in chain:
            row = supplemental.get(supplemental_commit)
            if row is None or git("rev-parse", supplemental_commit + "^").decode().strip() != triage_chain_parent:
                raise ValueError("Triage commit chain contains an unregistered or non-zero-credit commit")
            triage_chain_parent = supplemental_commit
    try:
        sidecar = git("show", f"{triage_commit}:{folder}/unresolved_triage.jsonl").decode("utf-8-sig")
    except subprocess.CalledProcessError as exc:
        if any(row["final_severity"] != "PASS" for row in records[start:end]):
            raise ValueError("Residual batch receipts require a committed triage sidecar") from exc
        sidecar = ""
    validate_batch_triage(records[start:end], args.worker, sidecar)
    checkpoint = json.loads(git("show", f"{commit}:{folder}/checkpoint.json").decode("utf-8-sig"))
    if checkpoint["completed"] != end:
        raise ValueError("Committed checkpoint count disagrees with the batch prefix")

    paths = git("diff", "--name-only", "-z", parent, commit).decode("utf-8").strip("\0").split("\0")
    production_paths = []
    for path in paths:
        if not path:
            continue
        if path.startswith(folder + "/"):
            # Worker evidence stays in the branch and in the mirrored receipt
            # directory. Include its Lean regression fixtures in code review.
            if path.endswith(".lean") and not path.endswith(("-proof-inspection.lean", "-source-link-check.lean")):
                production_paths.append(path)
            continue
        owner = assignment_file["mapped_module_owners"].get(path)
        if owner is not None and owner != args.worker:
            raise ValueError(f"Uncoordinated module change by worker {args.worker}: {path}")
        production_paths.append(path)
    patch_dir = HERE / "integration" / f"worker-{args.worker}-batch-{start // 50 + 1:03}"
    patch_dir.mkdir(parents=True, exist_ok=True)
    patch = patch_dir / "code.patch"
    data = git("diff", "--binary", parent, commit, "--", *production_paths) if production_paths else b""
    patch.write_bytes(data)
    result = {
        "worker": args.worker, "worker_commit": commit, "parent": parent,
        "start_inclusive": start, "end_exclusive": end, "count": end - start,
        "paths_changed": paths, "code_and_regression_paths": production_paths,
        "patch_sha256": hashlib.sha256(data).hexdigest(),
        "batch_receipt_ids": worker["provision_ids"][start:end],
        "status": "awaiting coordinator semantic review and integration",
    }
    (patch_dir / "review.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
