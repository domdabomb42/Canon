"""Read-only baseline capture for the independent audit."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "audit"


def inventory():
    files = []
    roots = [ROOT / d for d in ("CanonLaw", "tools", "tests", "data", "results", "handoff")]
    paths = [p for p in ROOT.iterdir() if p.is_file() and p.name not in {"AUDIT_REPORT.md", "SOL_CORRECTIONS.md", "ASTRA_REMAINING.md"}]
    for directory in roots:
        paths.extend(p for p in directory.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    for p in sorted(paths):
        blob = p.read_bytes()
        files.append({"file": p.relative_to(ROOT).as_posix(), "size": len(blob), "sha256": hashlib.sha256(blob).hexdigest()})
    return files


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    if "--check-unchanged" in sys.argv:
        before = json.loads((OUT / "baseline_files.json").read_text(encoding="utf-8"))
        after = inventory()
        changed = [p for p in before if p not in after]
        added = [p for p in after if p not in before]
        (OUT / "production_unchanged.json").write_text(json.dumps({"changed_or_removed": changed, "added": added, "unchanged": not changed and not added}, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"production_unchanged": not changed and not added, "files": len(before)}))
        raise SystemExit(bool(changed or added))
    (OUT / "baseline_files.json").write_text(json.dumps(inventory(), indent=2) + "\n", encoding="utf-8")
    lean_files = sorted((ROOT / "CanonLaw").rglob("*.lean")) + [ROOT / "CanonLaw.lean"]
    theorems = []
    examples = []
    for p in lean_files:
        namespace = ""
        for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"namespace (\S+)", line)
            if m:
                namespace = m[1]
            m = re.match(r"(?:theorem|lemma) (\w+)", line)
            if m:
                theorems.append({"name": namespace + "." + m[1], "file": p.relative_to(ROOT).as_posix(), "line": i})
            if re.match(r"example\s*:", line):
                examples.append({"file": p.relative_to(ROOT).as_posix(), "line": i, "statement": line})
    (OUT / "declared_proofs.json").write_text(json.dumps({"theorems": theorems, "examples": examples}, indent=2) + "\n", encoding="utf-8")
    inspection = ["import CanonLaw", ""]
    inspection += ["#print axioms " + t["name"] for t in theorems]
    inspection += ["", "def auditedCanons : Array CanonLaw.Canon := " + " ++ ".join("CanonLaw.Book" + roman + ".canons" for roman in ["I", "II", "III", "IV", "V", "VI", "VII"]),
                   '#eval ("canon_records", auditedCanons.size)',
                   '#eval ("clause_records", auditedCanons.foldl (fun n c => n + c.clauses.size) 0)',
                   '#eval ("ids_equal_1_through_1752", auditedCanons.toList.map (·.number) == (List.range 1752).map (· + 1))',
                   '#eval ("citation_records", CanonLaw.References.citations.size)',
                   ""]
    (OUT / "Inspect.lean").write_text("\n".join(inspection), encoding="utf-8")
    commands = [("build", [str(Path.home() / ".elan/bin/lake.exe"), "build"]),
                ("tests", [sys.executable, "-m", "unittest", "discover", "-s", "tests", "-v"]),
                ("lean_inspection", [str(Path.home() / ".elan/bin/lake.exe"), "env", "lean", "audit/Inspect.lean"])]
    summaries = []
    for label, command in commands:
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
        (OUT / (label + ".log")).write_text(result.stdout + result.stderr, encoding="utf-8")
        summaries.append({"command": command, "exit_code": result.returncode, "log": "audit/" + label + ".log"})
        print(label, result.returncode, flush=True)
    (OUT / "verification_runs.json").write_text(json.dumps(summaries, indent=2) + "\n", encoding="utf-8")
