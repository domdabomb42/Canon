"""Recover reviewed Book VII mappings from the merged parallel work logs.

The logs are evidence of a proposed clause-to-theorem link, not legal review.
Only the three completed assignments are eligible. Agent 4's drafts remain open.
"""
from __future__ import annotations

import re
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "review/stage4/book7-parallel"
MODULES = ROOT / "CanonLaw/BookVII/Parallel"
LOG_TO_MODULES = {
    "agent-1-progress.md": ("Agent1.lean", "Agent1Supplement.lean"),
    "agent-2-progress.md": ("Agent2.lean", "Agent2Supplement.lean"),
    "agent-3-progress.md": ("Agent3.lean",),
    "agent-3-transfer-progress.md": ("Agent3Transfer.lean",),
}
ID = re.compile(r"^CIC:\d+:[^@\s]+@[^\s]+$")
DECL = re.compile(r"^[ \t]*(theorem|lemma)[ \t]+([\w'!?]+)", re.M)


def reviewed_mappings() -> dict[str, list[tuple[str, str]]]:
    """Return explicit stable-ID mappings whose theorem declarations exist."""
    mapped: dict[str, list[tuple[str, str]]] = {}
    for log_name, module_names in LOG_TO_MODULES.items():
        declarations: dict[str, str] = {}
        for module_name in module_names:
            path = MODULES / module_name
            module = path.relative_to(ROOT).as_posix()
            for _, name in DECL.findall(path.read_text(encoding="utf-8")):
                if name in declarations:
                    raise ValueError(f"Ambiguous parallel declaration {name}")
                declarations[name] = module
        for line in (LOGS / log_name).read_text(encoding="utf-8").splitlines():
            cells = [cell.strip() for cell in line.split("|")]
            if len(cells) < 4 or not cells[1].lstrip("`").startswith("CIC:"):
                continue
            stable_id = cells[1].strip("`")
            if not ID.fullmatch(stable_id):
                continue
            # A source blocker has no clause text and must never gain credit.
            if stable_id.endswith("@archive-unspanned") and not stable_id.startswith((
                "CIC:1572:maini4@", "CIC:1622:maini6@")):
                continue
            mapping_cell = cells[5] if stable_id.endswith("@archive-unspanned") and len(cells) > 6 else cells[2]
            names = [name for name in declarations if re.search(rf"(?<![\w']){re.escape(name)}(?![\w'])", mapping_cell)]
            for name in names:
                if name not in declarations:
                    continue
                item = (name, declarations[name])
                if item not in mapped.setdefault(stable_id, []):
                    mapped[stable_id].append(item)
    return mapped


def assignment_mappings() -> dict[str, list[tuple[str, str]]]:
    """Supplement logs with the clause-prefix checks used by owned tests.

    Prefix matches are restricted to the completed agents' exact assignments,
    source-backed rows, theorem declarations in their own modules, and an
    unambiguous module. A name match alone is never source verification.
    """
    mapped = reviewed_mappings()
    for number in (1, 2, 3):
        assignment = json.loads((LOGS / f"book7-agent-{number}.json").read_text(encoding="utf-8"))
        modules = sorted(MODULES.glob(f"Agent{number}*.lean"))
        declarations: dict[str, str] = {}
        for path in modules:
            for _, name in DECL.findall(path.read_text(encoding="utf-8")):
                if name in declarations:
                    raise ValueError(f"Ambiguous parallel declaration {name}")
                declarations[name] = path.relative_to(ROOT).as_posix()
        for row in assignment["clauses"]:
            stable_id = row["stable_id"]
            if not row.get("latin_text") or not row.get("source_reference", {}).get("start"):
                continue
            if stable_id in mapped:
                continue
            canon, clause = row["canon"], row["clause"]
            if clause == "main":
                prefixes = (f"canon{canon}_", f"canon{canon}main_")
            elif clause.startswith("maini"):
                prefixes = (f"canon{canon}{clause}_", f"canon{canon}i{clause[5:]}_")
            else:
                prefixes = (f"canon{canon}{clause}_",)
            matches = [(name, module) for name, module in declarations.items()
                       if any(name.startswith(prefix) for prefix in prefixes)]
            if matches:
                mapped[stable_id] = matches
    return mapped
