"""Classify residual semantic findings without rewriting primary assessments.

An absent or incomplete triage entry remains a completion failure. Worker
proposals for canonical uncertainty require independent coordinator acceptance.
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path
from assignment_support import workers as assigned_workers, worker_audit_folder

CATEGORIES = {"CATEGORY_1", "CATEGORY_2", "CATEGORY_3"}
STATUSES = {"open", "resolved", "blocked_source", "blocked_external"}
REVIEWS = {"accepted", "rejected"}


def present(value):
    if isinstance(value, str):
        return bool(value.strip())
    if isinstance(value, list):
        return bool(value) and all(present(item) for item in value)
    if isinstance(value, dict):
        return bool(value) and any(present(item) for item in value.values())
    return False


def load_triage(here: Path):
    """Return latest immutable-history entry per worker/provision and errors."""
    latest, errors = {}, []
    for assignment in assigned_workers(here):
        worker = assignment["worker"]
        path = worker_audit_folder(here, assignment) / "unresolved_triage.jsonl"
        if not path.exists():
            continue
        for line_number, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            if not line.strip():
                continue
            try:
                entry = json.loads(line)
                if entry.get("worker") != worker or not present(entry.get("stable_id")):
                    raise ValueError("worker or stable_id mismatch")
                if not isinstance(entry.get("issues"), list):
                    raise ValueError("issues must be a list")
                ids = [issue.get("issue_id") for issue in entry["issues"] if isinstance(issue, dict)]
                if len(ids) != len(entry["issues"]) or not all(map(present, ids)) or len(ids) != len(set(ids)):
                    raise ValueError("issue IDs must be present and unique")
                latest[(worker, entry["stable_id"])] = entry
            except (ValueError, TypeError) as exc:
                errors.append(f"{path.name}:{worker}:{line_number}: {exc}")
    return latest, errors


def fingerprint(value):
    """Bind a coordinator decision to the exact worker proposal reviewed."""
    proposal = {key: item for key, item in value.items() if key != "coordinator_review"}
    raw = json.dumps(proposal, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def load_reviews(here: Path):
    path = here / "policy-reviews.jsonl"
    latest, errors = {}, []
    if not path.exists():
        return latest, errors
    for line_number, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
            key = row["worker"], row["stable_id"], row["issue_id"]
            if (row.get("reviewer") != "coordinator" or row.get("decision") not in REVIEWS
                    or not present(row.get("proposal_sha256")) or not present(row.get("review_evidence"))):
                raise ValueError("incomplete independent review")
            latest[key] = row
        except (KeyError, ValueError, TypeError) as exc:
            errors.append(f"{path.name}:{line_number}: {exc}")
    return latest, errors


def reviewed(issue, decision):
    return bool(decision and decision["decision"] == "accepted"
                and decision["proposal_sha256"] == fingerprint(issue))


def issue_state(issue, decision=None):
    """Return category, state, and reason; malformed proposals stay blocked."""
    category, status = issue.get("category"), issue.get("status")
    if category not in CATEGORIES or status not in STATUSES:
        return "UNCLASSIFIED", "open", "missing or invalid category/status"
    if not present(issue.get("specific_reason")) or not present(issue.get("supporting_evidence")):
        return category, "open", "missing exact reason or supporting evidence"
    if status == "blocked_source" and category != "CATEGORY_2":
        return category, "open", "BLOCKED_SOURCE applies only to Category 2"
    if status == "blocked_external" and category != "CATEGORY_3":
        return category, "open", "external verification blocker applies only to Category 3"
    if status == "resolved":
        if not present(issue.get("resolution_evidence")) or issue.get("reverified") is not True:
            return category, "open", "resolution lacks evidence and re-verification"
        if not reviewed(issue, decision):
            return category, "review_pending", "resolution lacks central verification"
        return category, "resolved", ""
    if category == "CATEGORY_1":
        if status != "open":
            return category, "open", "canonical uncertainty requires independent review"
        interpretations = issue.get("competing_interpretations")
        if (not isinstance(interpretations, list) or len(interpretations) < 2
                or not all(map(present, interpretations))
                or not present(issue.get("attempted_resolutions"))
                or not present(issue.get("reason_resolution_unjustified"))):
            return category, "open", "canonical alternatives or resolution attempts are undocumented"
        if not reviewed(issue, decision):
            return category, "review_pending", "independent canonical review not accepted"
        return category, "accepted_uncertainty", ""
    if status in {"blocked_source", "blocked_external"} and not present(issue.get("attempted_resolutions")):
        return category, "open", "external blocker lacks retrieval or resolution attempts"
    return category, status, ""


def evaluate(receipts, integrated_ids, triage, reviews=None):
    """Count provision outcomes conservatively; no missing entry is inferred."""
    reviews = reviews or {}
    counters = Counter()
    failures = []
    seen = {(row["worker"], row["stable_id"]) for row in receipts}
    for key in triage.keys() - seen:
        failures.append({"worker": key[0], "stable_id": key[1], "reason": "triage has no primary receipt"})
    for row in receipts:
        key = row["worker"], row["stable_id"]
        residual = row["final_severity"] != "PASS"
        entry = triage.get(key)
        if residual and not entry:
            counters["unclassified_residual_provisions"] += 1
            failures.append({"worker": key[0], "stable_id": key[1], "reason": "residual grade lacks triage"})
            continue
        issues = entry.get("issues", []) if entry else []
        if residual and not issues:
            review = reviews.get((key[0], key[1], "__no_open_issue__"))
            if (entry.get("assessment_effect") != "no_open_issue"
                    or not reviewed(entry, review)
                    or not present(entry.get("supporting_evidence"))):
                counters["unclassified_residual_provisions"] += 1
                failures.append({"worker": key[0], "stable_id": key[1], "reason": "empty issue list lacks independent no-open-issue review"})
                continue
        active = False
        for issue in issues:
            review = reviews.get((key[0], key[1], issue["issue_id"]))
            category, state, reason = issue_state(issue, review)
            counters[f"{category}_{state}_issues"] += 1
            if state not in {"resolved", "accepted_uncertainty"}:
                active = True
                failures.append({"worker": key[0], "stable_id": key[1],
                                 "issue_id": issue.get("issue_id"), "category": category,
                                 "state": state, "reason": reason or issue.get("specific_reason")})
        if (row["stable_id"] in integrated_ids and not active
                and not any(issue_state(issue, reviews.get((key[0], key[1], issue["issue_id"])))[1]
                            == "accepted_uncertainty" for issue in issues)):
            if row["final_severity"] == "PASS" or (entry and not issues):
                counters["integrated_semantically_verified_provisions"] += 1
                if row["corrected"]:
                    counters["integrated_corrected_reverified_provisions"] += 1
            elif issues and all(issue_state(issue, reviews.get((key[0], key[1], issue["issue_id"])))[1]
                                == "resolved" for issue in issues):
                counters["integrated_semantically_verified_provisions"] += 1
                if row["corrected"]:
                    counters["integrated_corrected_reverified_provisions"] += 1
    return dict(counters), failures
