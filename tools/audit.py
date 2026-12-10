"""Syntactic proof inventory and incomplete-proof gate (not a kernel audit)."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
files = sorted((ROOT / "CanonLaw").rglob("*.lean")) + [ROOT / "CanonLaw.lean"]
inventory = []
violations = []
for path in files:
    text = path.read_text(encoding="utf-8")
    relative = str(path.relative_to(ROOT)).replace("\\", "/")
    imports = re.findall(r"^import\s+([\w.]+)", text, re.M)
    declarations = re.findall(r"^\s*(?:theorem|lemma)\s+([\w']+)", text, re.M)
    inventory.append({"file": relative, "imports": imports, "theorems": declarations})
    for match in re.finditer(r"^\s*(?:axiom\s+|sorry\b|admit\b)|(?::=|\bby)\s+(?:sorry|admit)\b", text, re.M):
        violations.append({"file": relative, "offset": match.start(), "token": match.group(0).strip()})
out = {"method": "syntax inventory; kernel assurance requires lake build", "files": inventory,
       "theorem_count": sum(len(item["theorems"]) for item in inventory), "violations": violations}
(ROOT / "results").mkdir(exist_ok=True)
(ROOT / "results/proof_dependencies.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"theorems": out["theorem_count"], "violations": len(violations)}))
if violations:
    raise SystemExit(1)
