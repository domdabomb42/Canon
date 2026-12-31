"""Consolidate actual sequential worker receipts without inferring semantic grades."""
from __future__ import annotations

import csv
import hashlib
import json
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

from unresolved_fields import validate_new
from unresolved_policy import evaluate, load_reviews, load_triage
from assignment_support import load_manifest, validate_receipt_sequence, worker_audit_folder

HERE = Path(__file__).resolve().parent
GRADES = {"PASS", "MINOR", "MAJOR", "CRITICAL", "UNRESOLVED"}


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def save(path: Path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def digest(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def main():
    now = datetime.now(timezone.utc)
    inventory = load(HERE / "inventory.json")
    assignments = load_manifest(HERE)
    ids = [row["stable_id"] for row in inventory["provisions"]]
    assigned = [sid for worker in assignments["workers"] for sid in worker["provision_ids"]]
    if len(ids) != len(set(ids)) or len(assigned) != len(set(assigned)) or set(ids) != set(assigned):
        raise ValueError("Inventory and worker assignments do not form an exact partition")
    baseline = load(HERE / "baseline.json")
    elapsed_hours = max((now - datetime.fromisoformat(baseline["frozen_at_utc"])).total_seconds() / 3600, 1 / 3600)
    workers, receipts, pending, errors = [], [], [], []
    source_snapshots = {}
    folders = {}
    for assignment in assignments["workers"]:
        number = assignment["worker"]
        folder = worker_audit_folder(HERE, assignment)
        folders[number] = folder
        source_snapshots[number] = {
            name: digest(folder / name)
            for name in ("assessments.jsonl", "checkpoint.json", "unresolved_triage.jsonl")
        }
    for assignment in assignments["workers"]:
        number = assignment["worker"]
        folder = folders[number]
        checkpoint = load(folder / "checkpoint.json")
        rows = []
        for line_number, line in enumerate((folder / "assessments.jsonl").read_text(encoding="utf-8-sig").splitlines(), 1):
            if not line.strip():
                continue
            try:
                row = json.loads(line)
                if len(rows) >= len(assignment["provision_ids"]):
                    raise ValueError("receipt sequence exceeds the assigned queue")
                if row["stable_id"] != assignment["provision_ids"][len(rows)]:
                    raise ValueError("receipt is not the next assigned provision")
                if row["initial_severity"] not in GRADES or row["final_severity"] not in GRADES:
                    raise ValueError("invalid severity")
                if type(row["corrected"]) is not bool:
                    raise ValueError("corrected must be Boolean")
                validate_new(row, number, len(rows) + 1)
                rows.append(row)
            except (ValueError, KeyError, IndexError) as exc:
                errors.append(f"worker {number}, line {line_number}: {exc}")
                break
        recorded = len(rows)
        validate_receipt_sequence(assignment["provision_ids"], [row["stable_id"] for row in rows])
        verified = []
        for row in rows:
            status = row.get("verification_status", row.get("compile_status", "missing"))
            if str(status).lower() not in {"passed", "pass", "verified", "success", "compiled"}:
                break
            verified.append(row)
        count = len(verified)
        pending.extend({"worker": number, **row} for row in rows[count:])
        if checkpoint.get("completed") != recorded:
            errors.append(f"worker {number}: checkpoint count {checkpoint.get('completed')} differs from receipt count {recorded}")
        remaining = assignment["count"] - count
        rate = count / elapsed_hours
        workers.append({
            "worker": number, "assigned": assignment["count"], "recorded": recorded,
            "individually_compile_verified": count,
            "remaining": remaining, "next_id": assignment["provision_ids"][count] if remaining else None,
            "initial_severities": dict(Counter(row["initial_severity"] for row in verified)),
            "final_severities": dict(Counter(row["final_severity"] for row in verified)),
            "corrections_reported": sum(row["corrected"] for row in verified),
            "unresolved": sum(row["final_severity"] == "UNRESOLVED" for row in verified),
            "verified_batches": checkpoint.get("verified_batches", []),
            "provisional_rate_per_hour": round(rate, 2),
            "estimated_remaining_hours": round(remaining / rate, 2) if rate else None,
        })
        receipts.extend({"worker": number, **row} for row in verified)
    # A worker may append or amend evidence while consolidation is reading.
    # Never publish a partial summary from a mixed live state; rerun when all
    # source hashes remain stable for the full pass.
    for number, folder in folders.items():
        current = {name: digest(folder / name) for name in source_snapshots[number]}
        if current != source_snapshots[number]:
            raise RuntimeError(f"worker {number} changed during consolidation; retry")
    unresolved = [row for row in receipts if row["final_severity"] == "UNRESOLVED"]
    residual = [row for row in receipts if row["final_severity"] != "PASS"]
    findings = [row for row in receipts if row["initial_severity"] != "PASS" or row["final_severity"] != "PASS"]
    integrated_file = HERE / "integration-ledger.json"
    integrated = load(integrated_file) if integrated_file.exists() else []
    integrated_ids = {identity for batch in integrated if batch["status"] == "integrated_and_verified"
                      for identity in batch["batch_receipt_ids"]}
    triage, triage_errors = load_triage(HERE)
    reviews, review_errors = load_reviews(HERE)
    policy_counts, policy_failures = evaluate(receipts, integrated_ids, triage, reviews)
    repaired = [row for row in receipts if row["corrected"]]
    repair_kinds = Counter(row.get("repair_kind") or "pending_classification" for row in repaired)
    repair_types = {}
    for row in repaired:
        primary = row.get("repair_id")
        references = [(primary, row.get("repair_kind"))] if primary else []
        related_ids = row.get("related_repair_ids") or []
        related_kinds = row.get("related_repair_kinds") or {}
        if isinstance(related_kinds, dict):
            references += [(identifier, related_kinds.get(identifier)) for identifier in related_ids]
        elif isinstance(related_kinds, list) and len(related_kinds) == len(related_ids):
            # Some historical receipts stored the aligned kinds as a list;
            # preserve that provenance while accepting the later mapping form.
            references += list(zip(related_ids, related_kinds))
        else:
            raise ValueError(f"{row['stable_id']}: related repair kinds do not match related repair IDs")
        for identifier, kind in references:
            key = (row["worker"], identifier)
            repair_types.setdefault(key, set())
            if kind:
                repair_types[key].add(kind)
    repair_ids = set(repair_types)
    semantic_ids = {key for key, kinds in repair_types.items()
                    if kinds & {"substantive_model", "combined"}}
    distinct_kind_counts = Counter(
        next(iter(kinds)) if len(kinds) == 1 else "pending_classification" if not kinds else "mixed_classification"
        for kinds in repair_types.values())
    translation_discrepancies = [
        {"worker": row["worker"], "stable_id": row["stable_id"], "evidence": row["translation_semantic_discrepancy"]}
        for row in receipts if row.get("translation_semantic_discrepancy")
    ]
    summary = {
        "updated_at_utc": now.isoformat(), "baseline_commit": inventory["baseline_commit"],
        "inventory_total": len(ids), "primary_receipts_recorded": len(receipts) + len(pending),
        "individually_compile_verified_receipts": len(receipts), "pending_receipts": len(pending),
        "remaining": len(ids) - len(receipts), "workers": workers,
        "initial_severities": dict(Counter(row["initial_severity"] for row in receipts)),
        "final_severities": dict(Counter(row["final_severity"] for row in receipts)),
        "corrections_reported_by_workers": sum(row["corrected"] for row in receipts),
        "distinct_reported_repair_ids": len(repair_ids),
        "reported_repair_kind_receipts": dict(repair_kinds),
        "distinct_reported_repair_kind_counts": dict(distinct_kind_counts),
        "distinct_reported_substantive_model_repair_ids": len(semantic_ids),
        "reported_structured_translation_discrepancies": translation_discrepancies,
        "corrected_receipts_without_repair_id": sum(not row.get("repair_id") for row in repaired),
        "unresolved_receipts": len(unresolved),
        "residual_nonpass_receipts": len(residual),
        "residual_nonpass_grades": dict(Counter(row["final_severity"] for row in residual)),
        "integrated_batches": integrated,
        "integrated_provisions": sum(batch["count"] for batch in integrated if batch["status"] == "integrated_and_verified"),
        "unresolved_policy_counts": policy_counts,
        "unresolved_policy_failures": policy_failures,
        "unresolved_policy_errors": triage_errors,
        "unresolved_policy_review_errors": review_errors,
        "receipt_errors": errors,
        "full_verification_complete": False,
        "limits": "Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.",
    }
    save(HERE / "summary.json", summary)
    save(HERE / "unresolved.json", residual)
    with (HERE / "findings.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=["worker", "stable_id", "initial_severity", "final_severity", "corrected", "evidence"])
        writer.writeheader()
        for row in findings:
            writer.writerow({**{key: row[key] for key in writer.fieldnames if key in row and key != "evidence"},
                             "evidence": json.dumps(row, ensure_ascii=False)})
    lines = [
        "# Comprehensive Stage 4 semantic audit progress", "",
        f"Updated {now.isoformat()}. Baseline commit `{inventory['baseline_commit']}`.", "",
        f"**{len(receipts)}/{len(ids)} primary assessments with individual compile evidence recorded.** {len(ids)-len(receipts)} remaining, including {len(pending)} pending receipts.",
        f"Worker-reported corrected provision receipts: {summary['corrections_reported_by_workers']}. Unresolved: {len(unresolved)}.",
        f"Residual non-PASS grades are retained in unresolved.json: {summary['residual_nonpass_grades']}.",
        f"Distinct reported repair identifiers: {len(repair_ids)} ({summary['corrected_receipts_without_repair_id']} corrected receipts awaiting a repair identifier).",
        f"Reported primary repair kinds by receipt: {dict(repair_kinds)}. Distinct repair IDs, including related repair references: {dict(distinct_kind_counts)}. Distinct substantive-model repair IDs with explicit type: {len(semantic_ids)}.",
        f"Integrated and centrally verified batch provisions: {summary['integrated_provisions']}.",
        f"Integrated provisions with final PASS or independently reviewed closure and no open issues: {policy_counts.get('integrated_semantically_verified_provisions', 0)}. Corrected and reverified within that scope: {policy_counts.get('integrated_corrected_reverified_provisions', 0)}.",
        f"Unresolved policy issue counts: {policy_counts}. Unclassified or otherwise blocked records: {len(policy_failures)}; journal errors: {len(triage_errors) + len(review_errors)}.",
        f"Explicitly structured translation discrepancies: {len(translation_discrepancies)}. Further differences are documented in individual receipt comparisons.",
        f"Initial grades: {summary['initial_severities']}. Final grades: {summary['final_severities']}.",
        "", "| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for w in workers:
        eta = w["estimated_remaining_hours"] if w["estimated_remaining_hours"] is not None else "Unavailable"
        lines.append(f"| {w['worker']} | {w['assigned']} | {w['individually_compile_verified']} | {w['corrections_reported']} | {w['unresolved']} | {len(w['verified_batches'])} | {w['provisional_rate_per_hour']} | {eta} |")
    lines += ["", summary["limits"], "", "Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending."]
    if errors:
        lines += ["", "Receipt consistency checks requiring attention", ""] + [f"- {error}" for error in errors]
    (HERE / "progress.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Compile-verified receipts {len(receipts)}/{len(ids)}; pending {len(pending)}; errors: {len(errors)}")


if __name__ == "__main__":
    main()
