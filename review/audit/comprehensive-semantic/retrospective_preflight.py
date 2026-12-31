"""Inventory evidence for a previously integrated batch without closing findings.

This is a resumable preflight, not an independent semantic acceptance. It
checks exact issue fingerprints, referenced regression names and historical
proof-output lines so a coordinator can review the actual source and model.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from unresolved_policy import fingerprint, load_reviews, load_triage, issue_state

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ALLOWED_AXIOMS = {"propext", "Quot.sound"}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("worker", type=int)
    parser.add_argument("batch", type=int)
    args = parser.parse_args()
    ledger = json.loads((HERE / "integration-ledger.json").read_text(encoding="utf-8"))
    matches = [row for row in ledger if row["worker"] == args.worker
               and row.get("start_inclusive") == (args.batch - 1) * 50
               and row["status"] == "integrated_and_verified"]
    if len(matches) != 1:
        raise ValueError("expected exactly one previously integrated batch")
    batch = matches[0]
    triage, triage_errors = load_triage(HERE)
    reviews, review_errors = load_reviews(HERE)
    if triage_errors or review_errors:
        raise ValueError(f"malformed policy journal: {triage_errors + review_errors}")
    fixture_text = "\n".join(path.read_text(encoding="utf-8-sig", errors="replace")
                             for path in (ROOT / "tests/fixtures").glob(
                                 f"comprehensive_semantic_worker_{args.worker}_*.lean"))
    log_text = "\n".join(path.read_text(encoding="utf-8-sig", errors="replace")
                         for path in (HERE / "integration").glob(
                             f"worker-{args.worker}-batch-*/regression*.log"))
    log_text += "\n" + "\n".join(path.read_text(encoding="utf-8-sig", errors="replace")
                                    for path in (HERE / f"worker-{args.worker}").glob("*regression*.log"))
    alternate_witnesses = {}
    if args.worker == 1:
        sys.path.insert(0, str(ROOT / "tools"))
        from alternate_english_witness import verify_witness
        coverage = json.loads((ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))
        for provision in coverage["provisions"]:
            if "alternate_english_witness" in provision:
                stable_id = f"CIC:{provision['canon']}:{provision['clause']}@reconciled"
                alternate_witnesses[stable_id] = verify_witness(
                    ROOT, stable_id, provision["alternate_english_witness"])
    entries = []
    for stable_id in batch["batch_receipt_ids"]:
        for issue in triage.get((args.worker, stable_id), {}).get("issues", []):
            category, state, reason = issue_state(
                issue, reviews.get((args.worker, stable_id, issue["issue_id"])))
            names = sorted({value for value in issue.get("resolution_evidence", [])
                            if isinstance(value, str) and value.startswith(f"worker{args.worker}_")})
            proofs = []
            for name in names:
                proof_line = next((line for line in log_text.splitlines()
                                   if line.startswith(f"'{name}' ") and
                                   ("does not depend on any axioms" in line or "depends on axioms:" in line)), None)
                if proof_line is None:
                    axiom_status = "historical_proof_line_missing"
                elif "does not depend on any axioms" in proof_line:
                    axiom_status = "no_axioms"
                else:
                    axiom_text = proof_line.split("depends on axioms: [", 1)[1].split("]", 1)[0]
                    axioms = {item.strip() for item in axiom_text.split(",")}
                    axiom_status = "allowed_foundations_only" if axioms <= ALLOWED_AXIOMS else "disallowed_axiom"
                proofs.append({"name": name, "fixture_name_present": name in fixture_text,
                               "historical_proof_line": proof_line, "axiom_status": axiom_status})
            entries.append({
                "stable_id": stable_id, "issue_id": issue["issue_id"],
                "category": category, "current_policy_state": state,
                "current_policy_reason": reason, "proposal_sha256": fingerprint(issue),
                "source_reason": issue.get("specific_reason"),
                "resolution_evidence": issue.get("resolution_evidence", []),
                "alternate_english_exact_cache_check": alternate_witnesses.get(stable_id),
                "referenced_regression_proofs": proofs,
                "independent_review_complete": state in {"resolved", "accepted_uncertainty"},
            })
    output = {
        "worker": args.worker, "batch": args.batch,
        "batch_worker_commit": batch["worker_commit"],
        "primary_receipt_count": batch["count"],
        "finding_count": len(entries), "findings": entries,
        "status": "preflight_only_no_new_policy_acceptance",
        "limits": "Historical proof lines and file presence are mechanical checks. They do not establish source correctness, semantic completeness or a legal interpretation. Review each finding independently before accepting it.",
    }
    destination = HERE / "integration" / f"retrospective-worker-{args.worker}-batch-{args.batch:03}-preflight.json"
    destination.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{destination}: {len(entries)} findings; no new dispositions")


if __name__ == "__main__":
    main()
