"""Load the immutable active assignment generation for audit tooling."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path


def load_manifest(here: Path) -> dict:
    pointer = here / "active-assignment.json"
    if not pointer.exists():
        return json.loads((here / "assignments.json").read_text(encoding="utf-8"))
    active = json.loads(pointer.read_text(encoding="utf-8"))
    path = here / active["manifest"]
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != active["sha256"]:
        raise ValueError(f"Active assignment checksum mismatch: {path.name}")
    manifest = json.loads(raw.decode("utf-8-sig"))
    if manifest.get("generation") != active.get("generation"):
        raise ValueError("Active assignment generation does not match its pointer")
    return manifest


def workers(here: Path) -> list[dict]:
    manifest = load_manifest(here)
    rows = manifest["workers"]
    numbers = [row["worker"] for row in rows]
    if len(numbers) != len(set(numbers)):
        raise ValueError("Assignment has duplicate worker numbers")
    for row in rows:
        if row.get("count") != len(row.get("provision_ids", [])):
            raise ValueError(f"Worker {row['worker']} count does not match its queue")
    return sorted(rows, key=lambda row: row["worker"])


def worker(here: Path, number: int) -> dict:
    for row in workers(here):
        if row["worker"] == number:
            return row
    raise ValueError(f"Worker {number} is not in the active assignment")


def worker_audit_folder(here: Path, assignment: dict) -> Path:
    """Prefer the assigned live worktree; fall back to the central mirror.

    Read-only consolidation must inspect active worker journals rather than
    treating central mirrors as current. The mirror fallback keeps frozen
    reports reproducible in clones that do not have the original worktrees.
    """
    number = assignment["worker"]
    worktree = assignment.get("worktree")
    if worktree:
        live = Path(worktree) / "review" / "audit" / "comprehensive-semantic" / f"worker-{number}"
        if (live / "assessments.jsonl").is_file():
            return live
    return here / f"worker-{number}"


def validate_receipt_sequence(expected: list[str], actual: list[str], *, complete: bool = False) -> None:
    """Reject reordered, duplicate, missing, or unauthorized assignment IDs."""
    if len(actual) != len(set(actual)):
        raise ValueError("receipt sequence contains duplicate IDs")
    if len(actual) > len(expected) or actual != expected[:len(actual)]:
        raise ValueError("receipt sequence is reordered or contains an unauthorized ID")
    if complete and actual != expected:
        raise ValueError("receipt sequence is incomplete")
