"""Generate the row-level Book VII parallel-work assignments from coverage JSON."""
from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review/stage4/book7-parallel"
BASE_COMMIT = "3d64ceb5b762984f5192ac5e83093daa64d923f6"


def owner(row: dict) -> str | None:
    if row["mathematical_formalization"] == "complete":
        return None
    n = row["canon"]
    if 1400 <= n <= 1516:
        return "book7-agent-1"
    if 1517 <= n <= 1635 or 1646 <= n <= 1653:
        return "book7-agent-2"
    if 1636 <= n <= 1645 or 1670 <= n <= 1691:
        return "book7-agent-3"
    if 1654 <= n <= 1669 or 1692 <= n <= 1752:
        return "book7-agent-4"
    raise ValueError(f"Unassigned Book VII canon {n}, clause {row['clause']}")


def inventory_row(row: dict, assigned_to: str | None) -> dict:
    witness = row.get("source_witness") or {}
    status = row["mathematical_formalization"]
    requirements = []
    if not witness:
        requirements.append("Recover a unique exact clause span from the pinned local source witness; do not infer offsets.")
    if status != "complete":
        requirements.append("Create a clause-specific substantive model and proved theorem(s); generated candidate gates alone do not count.")
    if row.get("version_track") == "registered_amendment_witness" and status != "complete":
        requirements.append("Keep this 2015 replacement witness separate from the archived wording; do not inherit archive proof credit.")
    if status == "complete":
        requirements = []
    return {
        "stable_id": row["stable_id"],
        "canon": row["canon"],
        "clause": row["clause"],
        "version_track": row["version_track"],
        "status": status,
        "latin_text": row.get("latin_text"),
        "english_text": row.get("english_text"),
        "source_reference": {
            "url": witness.get("source_url"),
            "sha256": witness.get("source_sha256"),
            "coordinate": witness.get("coordinate"),
            "start": witness.get("start"),
            "end": witness.get("end"),
            "clause_text_sha256": witness.get("clause_text_sha256"),
            "source_transcription_status": row.get("source_transcription_status"),
            "alignment_status": row.get("alignment_status"),
            "source_version": row.get("source_version"),
        },
        "lean_module": row.get("lean_module"),
        "lean_declarations": row.get("proved_theorem_declarations", []),
        "outstanding_requirements": requirements,
        "source_or_mapping_blocker": row.get("blocker"),
        "assigned_to": assigned_to,
    }


def main() -> None:
    coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    rows = [inventory_row(r, owner(r)) for r in coverage["provisions"]]
    status_counts = Counter(r["status"] for r in rows)
    assignments = {}
    for n in range(1, 5):
        agent_id = f"book7-agent-{n}"
        assigned = [r for r in rows if r["assigned_to"] == agent_id]
        assignments[agent_id] = assigned
    counts = {name: len(items) for name, items in assignments.items()}
    expected = {"book7-agent-1": 144, "book7-agent-2": 146,
                "book7-agent-3": 144, "book7-agent-4": 144}
    if counts != expected:
        raise ValueError(f"Assignment partition changed: {counts}; expected {expected}")
    ids = [r["stable_id"] for items in assignments.values() for r in items]
    if len(ids) != len(set(ids)) or len(ids) != status_counts["partial"] + status_counts["unstarted"]:
        raise ValueError("Assignments overlap or omit incomplete versioned source rows")

    OUT.mkdir(parents=True, exist_ok=True)
    master = {
        "checkpoint_commit": BASE_COMMIT,
        "scope": "All local Book VII archive and separately registered amendment clause witnesses.",
        "requested_denominator_reconciliation": {
            "user_requested_clause_count": 756,
            "local_archive_witness_rows": coverage["structural_reconciliation"]["archive_clause_witness_count"],
            "local_registered_replacement_rows": coverage["structural_reconciliation"]["registered_amendment_witness_count"],
            "versioned_witness_rows": len(rows),
            "unique_canon_clause_pairs": len({(r["canon"], r["clause"]) for r in rows}),
            "discrepancy": "The local inventory has 786 versioned rows and 727 unique (canon, clause) pairs. All 59 registered replacement rows overlap an archive (canon, clause) pair. The requested 756 does not reconcile to the present source inventory; no clauses were fabricated or silently dropped.",
        },
        "status_counts_versioned_rows": dict(status_counts),
        "assignment_counts": counts,
        "clauses": rows,
    }
    (OUT / "master-inventory.json").write_text(json.dumps(master, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    summary_lines = [
        "# Book VII parallel checkpoint and progress",
        "",
        f"Checkpoint: `{BASE_COMMIT}`",
        "",
        "## Coverage baseline",
        "",
        f"- Local inventory: {len(rows)} versioned source-witness rows; status: {status_counts['complete']} complete, {status_counts['partial']} partial, {status_counts['unstarted']} unstarted.",
        f"- Unique `(canon, clause)` identities: {master['requested_denominator_reconciliation']['unique_canon_clause_pairs']}. The requested 756 does not match the local inventory; see `master-inventory.json`.",
        f"- Remaining assigned work: {sum(counts.values())} incomplete versioned rows.",
        "- Complete means a clause-specific substantive theorem mapping is present and the local source witness is exact. Infrastructure and generated candidate gates receive no clause credit.",
        "",
        "## Agent status",
        "",
        "| Agent | Assigned | Complete | Remaining | Current canon | Speed | ETA | Verification/blockers |",
        "|---|---:|---:|---:|---|---|---|---|",
    ]
    for i in range(1, 5):
        agent_id = f"book7-agent-{i}"
        summary_lines.append(f"| {agent_id} | {counts[agent_id]} | 0 | {counts[agent_id]} | Not started | n/a | n/a | Awaiting launch |")
    summary_lines += [
        "",
        "## Checkpoint verification",
        "",
        "- `lake build`: passed, 1,952 jobs.",
        "- `python tools/audit.py`: passed, 15,879 declarations, 7,343 theorems, zero violations.",
        "- Focused Book VII inventory tests: 4 passed.",
        "- Source spans: exact matching is hash-checked where unique; nine archive clause labels remain source-span blockers.",
        "- Full regression suite is deferred until agent integration.",
        "",
        "## Coordination rules",
        "",
        "- Each agent edits only its assigned `CanonLaw/BookVII/Parallel/AgentN.lean`, `tests/book7_parallel/test_agentN.py`, and `review/stage4/book7-parallel/agent-N-progress.md` in its own worktree.",
        "- Shared imports, framework files, root imports, coverage tools/reports, and aggregate progress belong to the coordinator. Agents report proposed shared-definition changes; do not edit shared files.",
        "- Preserve `ProceduralFramework`, `ProceduralRules`, `SentenceProcedure`, Book IV, and Book VI definitions. No `sorry`, `admit`, local axioms, generic wrappers, or assumed conclusions.",
        "- After every completed clause, update the agent progress file with the stable ID, declaration names, test/build status, and next canon. Coordinator consolidates at least every five minutes.",
        "- Reassignment may occur only by updating the manifest and notifying both affected agents; the stable IDs must remain mutually exclusive.",
    ]
    (OUT / "progress.md").write_text("\n".join(summary_lines) + "\n", encoding="utf-8")

    notes = {
        "book7-agent-1": "Tribunal jurisdiction, organization, parties, advocates, procurators, and early contentious process (cc.1400-1516).",
        "book7-agent-2": "Ordinary contentious process, evidence, sentence deliberation, nullity grounds, and early appeal clauses (cc.1517-1635 plus 1646-1653).",
        "book7-agent-3": "Appeal effects in cc.1636-1645 and all separately registered/archived matrimonial process witnesses (cc.1670-1691).",
        "book7-agent-4": "Appeal effects in cc.1654-1669, penal processes, administrative recourse, and pastor removal/transfer (cc.1692-1752).",
    }
    for i in range(1, 5):
        agent_id = f"book7-agent-{i}"
        assigned = assignments[agent_id]
        (OUT / f"{agent_id}.json").write_text(json.dumps({
            "agent": agent_id,
            "checkpoint_commit": BASE_COMMIT,
            "assignment_count": counts[agent_id],
            "assignment_description": notes[agent_id],
            "stable_ids": [r["stable_id"] for r in assigned],
            "clauses": assigned,
            "exclusive_files": [
                f"CanonLaw/BookVII/Parallel/Agent{i}.lean",
                f"tests/book7_parallel/test_agent{i}.py",
                f"review/stage4/book7-parallel/agent-{i}-progress.md",
            ],
            "shared_file_policy": "Coordinator only: root imports, common framework, coverage generator, aggregate reports. Propose shared changes to coordinator by message.",
        }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        agent_progress = f"""# {agent_id} progress

- Assigned: {counts[agent_id]} versioned source-witness rows.
- Complete: 0.
- Remaining: {counts[agent_id]}.
- Current canon: not started.
- Speed: not measured; ETA: not available.
- Last verification: checkpoint build and audit passed before agent work began.
- Blockers: none reported yet.

## Completed clause log

| Stable ID | Declarations | Verification | Notes |
|---|---|---|---|
"""
        (OUT / f"agent-{i}-progress.md").write_text(agent_progress, encoding="utf-8")
    print(json.dumps({"versioned_rows": len(rows), "unique_clause_pairs": master["requested_denominator_reconciliation"]["unique_canon_clause_pairs"],
                      "status_counts": status_counts, "assignment_counts": counts}))


if __name__ == "__main__":
    main()
