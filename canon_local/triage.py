"""Turn Qwen's non-candidates into explicit, source-bound Codex tasks."""
from __future__ import annotations

import json
from pathlib import Path

from .pipeline import BASE, key, load_work, source_record


def collect_tasks(base: Path, sources: dict[str, dict], source_issues: dict | None = None) -> list[dict]:
    source_issues = source_issues or {}
    tasks = []
    for path in sorted((base / "checkpoints").glob("*/agent-status.json")):
        status = json.loads(path.read_text(encoding="utf-8"))
        if status.get("success"):
            continue
        name = status.get("key", path.parent.name)
        source = sources.get(name)
        if source is None:
            continue
        rounds = status.get("rounds", [])
        blockers = [b for r in rounds for b in r.get("blockers", [])]
        errors = [r["error"] for r in rounds if r.get("error")]
        compiler = [r["compiler_output"] for r in rounds
                    if r.get("compiler_output") and not r.get("lean_compiled")]
        extraction_path = path.parent / "ir.json"
        extraction = json.loads(extraction_path.read_text(encoding="utf-8")) if extraction_path.exists() else {}
        classification = status.get("classification", "pending")
        if classification == "unsupported":
            next_action = ("Review the Latin and the extraction's ambiguities; define a clause-specific "
                           "proposition only if its direction and scope are justified. Fix invalid Lean "
                           "drafts separately. Preserve any unresolved interpretation as an open task.")
        else:
            next_action = ("Inspect the last validation or Lean failure, repair the staged candidate, "
                           "then compile and audit it. Keep unresolved source interpretation open.")
        tasks.append({
            "key": name,
            "status": "open",
            "qwen_classification": classification,
            "canon": source["canon"],
            "clause": source["clause"],
            "latin_text": source["latin_text"],
            "witness_sha256": source["witness_sha256"],
            "source_fingerprint": status.get("source_fingerprint"),
            "source_version_certified": source.get("source_version_certified", False),
            "english_language_status": source.get("english_language_status"),
            "rounds": len(rounds),
            "extraction_ambiguities": extraction.get("ambiguities", []),
            "source_issues": [issue for issue in source_issues.get(name, [])
                              if issue.get("local_witness_sha256") == source["witness_sha256"]],
            "qwen_blockers": list(dict.fromkeys(blockers)),
            "validation_errors": list(dict.fromkeys(errors)),
            "lean_errors": list(dict.fromkeys(compiler)),
            "next_action": next_action,
            "checkpoint": str(path.parent.relative_to(base)),
            "semantic_review_required": True,
            "legislative_applicability_certified": False,
        })
    return tasks


def build_queue(base: Path = BASE) -> dict:
    attempted = {path.parent.name for path in (base / "checkpoints").glob("*/agent-status.json")}
    sources = {key(n, c): source_record(n, c) for n, c in load_work(set(range(1, 8)))
               if key(n, c) in attempted and c.get("latin_text")}
    issue_path = base / "qualified-review/source-issues.json"
    issues = json.loads(issue_path.read_text(encoding="utf-8")) if issue_path.exists() else {}
    tasks = collect_tasks(base, sources, issues)
    queue = {"schema_version": 1, "task_count": len(tasks), "tasks": tasks}
    output = base / "codex-tasks.json"
    output.write_text(json.dumps(queue, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return {"task_count": len(tasks), "path": str(output)}
