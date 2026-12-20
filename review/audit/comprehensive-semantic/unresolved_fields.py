"""Audit unresolved receipt fields and validate the required format after cutover.

Legacy receipts remain evidence, without invented repairs or recommendations.
The per-worker cutover is an ordinal in the ordered primary JSONL journal.
"""
from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path
from assignment_support import workers as assigned_workers, worker_audit_folder

HERE = Path(__file__).resolve().parent
REQUIRED = ("stable_id", "specific_reason", "supporting_evidence",
            "attempted_repairs", "recommended_resolution")
# Last saved primary receipt in each worktree when the three-category policy
# began. Earlier receipts are preserved and must be triaged in a sidecar.
LEGACY_CUTOVER = {1: 207, 2: 157, 3: 164}


def cutovers():
    return {row["worker"]: row.get("legacy_cutover_ordinal", LEGACY_CUTOVER.get(row["worker"], 0))
            for row in assigned_workers(HERE)}


def present(value):
    if isinstance(value, str):
        return bool(value.strip())
    if isinstance(value, list):
        return bool(value) and all(present(item) for item in value)
    if isinstance(value, dict):
        return bool(value) and any(present(item) for item in value.values())
    return False


def missing_fields(row):
    """Check the explicit post-cutover format, with stable_id as provision ID."""
    return [field for field in REQUIRED if not present(row.get(field))]


def validate_new(row, worker, ordinal):
    if row.get("final_severity") != "UNRESOLVED" or ordinal <= cutovers().get(worker, 0):
        return
    missing = missing_fields(row)
    if missing:
        raise ValueError(f"worker {worker} receipt {ordinal} ({row.get('stable_id')}): "
                         f"unresolved assessment lacks {', '.join(missing)}")


def receipt_rows():
    for assignment in assigned_workers(HERE):
        worker = assignment["worker"]
        path = worker_audit_folder(HERE, assignment) / "assessments.jsonl"
        for ordinal, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            if line.strip():
                yield worker, ordinal, json.loads(line)


def audit():
    rows = [(worker, ordinal, row) for worker, ordinal, row in receipt_rows()
            if row.get("final_severity") == "UNRESOLVED"]
    fields = Counter()
    by_initial = defaultdict(lambda: Counter())
    by_worker = defaultdict(lambda: Counter())
    incomplete = []
    for worker, ordinal, row in rows:
        # Legacy names for the reason are accepted in the inventory audit.
        # Evidence and repairs can be scattered in legacy fields, but do not
        # satisfy the new explicit record format without human reconciliation.
        missing = missing_fields(row)
        if "specific_reason" in missing and present(row.get("unresolved_reason") or row.get("unresolved")):
            missing.remove("specific_reason")
        category = row.get("initial_severity", "UNKNOWN")
        by_initial[category]["total"] += 1
        by_worker[str(worker)]["total"] += 1
        if missing:
            incomplete.append({"worker": worker, "ordinal": ordinal,
                               "stable_id": row.get("stable_id"), "missing": missing})
            by_initial[category]["lacking_any"] += 1
            by_worker[str(worker)]["lacking_any"] += 1
        for field in missing:
            fields[field] += 1
            by_initial[category][field] += 1
            by_worker[str(worker)][field] += 1
    return {
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Live primary JSONL receipts with final_severity UNRESOLVED; excludes MINOR residuals",
        "cutover_receipt_ordinals": cutovers(),
        "total_unresolved": len(rows),
        "lacking_any_required_field": len(incomplete),
        "missing_by_field": {field: fields[field] for field in REQUIRED},
        "by_initial_severity": {key: dict(value) for key, value in sorted(by_initial.items())},
        "by_worker": {key: dict(value) for key, value in sorted(by_worker.items())},
        "incomplete": incomplete,
        "interpretation": "stable_id is the provision ID; legacy unresolved/unresolved_reason counts as a specific reason. Legacy evidence and repair notes are not promoted to explicit fields, and no recommendation is inferred.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="write a timestamped audit snapshot")
    args = parser.parse_args()
    result = audit()
    if args.write:
        (HERE / "unresolved-fields-audit.json").write_text(
            json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items() if key != "incomplete"}, indent=2))


if __name__ == "__main__":
    main()
