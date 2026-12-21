"""Freeze independently reviewed W6 Batch001 Stage 4 mapping proposals."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "review/audit/comprehensive-semantic"
OWNER = AUDIT / "worker-3"
OUT = AUDIT / "integration/worker-6-batch-001-mapping-registry.json"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def build() -> dict:
    base_path = OWNER / "w6-b001-owner-mapping-proposal.json"
    followup_path = OWNER / "w6-b001-owner-followup-mapping-delta.json"
    rereview_path = (
        AUDIT.parent.parent.parent
        / "Canon-semantic-worker-2-w5-b001-remediation"
        / "review/audit/comprehensive-semantic/worker-2/w5-b001-remediation"
        / "w6-b001-owner-followup-independent-rereview.json"
    )
    base = read(base_path)
    followup = read(followup_path)
    latest = {
        row["stable_id"]: row["proposed_declarations"]
        for row in base["mappings"]
    }
    for row in followup["proposed_followup_mappings"]:
        latest[row["stable_id"]] = row["proposed_declarations"]

    if len(latest) != 45:
        raise ValueError(f"expected 45 unique mapped stable IDs, got {len(latest)}")
    entries = []
    for stable_id, declarations in sorted(latest.items()):
        match = re.fullmatch(r"CIC:(\d+):([^@]+)@archive-([0-9a-f]{12})", stable_id)
        if not match:
            raise ValueError(f"invalid W6 stable ID: {stable_id}")
        names = []
        for item in declarations:
            name = item["name"]
            module = item["module"]
            source = ROOT / module
            if not source.is_file():
                raise ValueError(f"missing module for {stable_id}: {module}")
            pattern = rf"^[ \t]*(?:def|theorem|lemma|abbrev|structure|inductive)[ \t\n]+{re.escape(name)}\b"
            if not re.search(pattern, source.read_text(encoding="utf-8"), re.M):
                raise ValueError(f"declaration not found: {module}:{name}")
            names.append({"name": name, "qualified_name": item["qualified_name"], "module": module})
        entries.append({
            "stable_id": stable_id,
            "canon": int(match.group(1)),
            "clause": match.group(2),
            "source_sha256_prefix": match.group(3),
            "module": declarations[0]["module"],
            "declarations": names,
            "primary_credit": 0,
        })

    review = None
    if rereview_path.is_file():
        review = {"path": rereview_path.name, "sha256": digest(rereview_path)}
    return {
        "version": "worker6-batch001-owner-mapping-v1",
        "source_batch_commit": base["source_batch_commit"],
        "owner_remediation_commits": [
            "fad22fcbd3558bb0281404858fe6292a9c907e55",
            "7eeec92c394b4b66a20512d248451f476bda51fd",
        ],
        "source_artifacts": [
            {"path": str(base_path.relative_to(ROOT)).replace("\\", "/"), "sha256": digest(base_path)},
            {"path": str(followup_path.relative_to(ROOT)).replace("\\", "/"), "sha256": digest(followup_path)},
        ],
        "independent_rereview": review,
        "status": "owner_side_mapping_proposal; central source-span and translation remediation remain separate",
        "primary_credit": 0,
        "unique_provisions": len(entries),
        "entries": entries,
    }


def main() -> None:
    result = build()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}: {len(result['entries'])} exact provisions")


if __name__ == "__main__":
    main()
