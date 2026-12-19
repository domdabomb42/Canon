"""Inspect every generated research theorem's transitive Lean axioms.

All generated files and logs stay under research/stage8. The allowlist contains
Lean's standard logical foundations, not legal/source assumptions. Explicit
correspondence hypotheses are theorem parameters and remain separate.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run():
    source = HERE / "generated/LeanCorrespondenceCertificates.lean"
    raw = source.read_bytes()
    text = raw.decode("utf-8").replace("\r\n", "\n")
    names = re.findall(r"^theorem\s+(\S+)", text, re.MULTILINE)
    if len(names) != len(set(names)):
        raise AssertionError("duplicate theorem name in certificate artifact")
    generated = HERE / "generated/AuditCorrespondenceAxioms.lean"
    generated.write_text(text + "\n" + "\n".join("#print axioms " + n for n in names) + "\n", encoding="utf-8")
    proc = subprocess.run(["lake", "env", "lean", str(generated.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
    log = proc.stdout + proc.stderr
    (HERE / "results/lean-correspondence-axioms.log").write_text(log, encoding="utf-8")
    records = {}
    for name, dependencies in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        records[name] = sorted(x.strip() for x in dependencies.split(",") if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        records[name] = []
    missing = sorted(set(names) - records.keys())
    axioms = {x for deps in records.values() for x in deps}
    forbidden = re.findall(r"\b(?:sorry|admit|axiom)\b", text)
    out = {"certificate_sha256": hashlib.sha256(raw).hexdigest(),
        "lean_exit_code": proc.returncode, "expected_theorems": len(names),
        "inspected_theorems": len(records), "missing_theorems": missing,
        "standard_foundation_allowlist": sorted(ALLOWED), "observed_axioms": sorted(axioms),
        "unexpected_axioms": sorted(axioms - ALLOWED),
        "forbidden_source_keywords": forbidden,
        "passed": proc.returncode == 0 and not missing and not (axioms - ALLOWED) and not forbidden,
        "scope": "generated correspondence and numeric helper theorems, including transitive source theorem dependencies",
        "limitation": "theorem parameters and legal/source/abstraction assumptions are not axioms and require separate review",
        "records": records}
    (HERE / "results/lean-correspondence-axioms.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    if not out["passed"]:
        raise AssertionError("Lean axiom audit failed; inspect results/lean-correspondence-axioms.json")
    return out


if __name__ == "__main__":
    print(json.dumps({k: v for k, v in run().items() if k != "records"}, indent=2))
