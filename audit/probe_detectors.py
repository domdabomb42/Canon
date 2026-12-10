"""Isolated probes of production functions, without writing production outputs."""
import ast
import copy
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "audit"
sys.path.insert(0, str(ROOT / "tools"))
import ingest
import analyze

data = json.loads((ROOT / "data/processed/corpus.json").read_text(encoding="utf-8"))
probe_inputs = [
    ("comma_before_paragraph", "can. 97, § 99", "The absent paragraph 99 must be checked, not only canon 97."),
    ("canonical_list", "cann. 284, 285, §§ 3 et 4, 286, 287, § 2", "Targets 284, 285, 286, 287; paragraph qualifiers on 285 and 287."),
    ("list_missing_second_target", "cann. 97 et 9999", "Target 9999 must be checked."),
    ("long_range", "cann. 1-100", "All 100 canon targets or an explicit unresolved-range result."),
    ("nonbreaking_hyphen", "cann. 1331‑1333", "Targets 1331, 1332, 1333."),
    ("item_reference", "can. 1303 § 1, 2°", "Preserve item 2 as well as paragraph 1."),
    ("plain_missing_target_control", "can. 9999", "Target 9999."),
    ("plain_missing_paragraph_control", "can. 97 § 99", "Canon 97 paragraph 99."),
]
results = [{"id": name, "input": value, "expected": expected, "actual": ingest.refs(value)} for name, value, expected in probe_inputs]
mutations = []
for name, value in [("comma_missing_paragraph", "can. 97, § 99"), ("second_missing_canon", "cann. 97 et 9999"), ("invented_paragraph_accepted", "can. 35 § 1")]:
    modified = copy.deepcopy(data)
    modified["canons"][0]["latin"]["text"] += " " + value + "."
    analyzed = analyze.analyze(modified)
    rows = [e for e in analyzed["edges"] if e["source"] == "1" and e["language"] == "latin"]
    mutations.append({"id": name, "injected": value, "output_edges": rows, "any_missing_finding": any(f["category"].startswith("missing") and "1" in f["canons"] for f in analyzed["findings"])})

subdivisions = []
for value in ["Actus ... firmo praescripto can. 76, § 1.", "Praescriptioni obnoxia non sunt: 1° first; 2° second.", "§ 1. Categories: 1º first; 2º second.", "§ 1. Categories: 1) first; 2) second."]:
    subdivisions.append({"input": value, "output": ingest.split_clauses(value)})

tree = ast.parse((ROOT / "tools/audit.py").read_text(encoding="utf-8"))
gate_pattern = next(ast.literal_eval(node.args[0]) for node in ast.walk(tree) if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "finditer")
gate_probes = []
for value in ["theorem bogus : False := by\n  exact sorry\n", "private axiom bogus : False\n", "theorem bogus : False := by sorry\n"]:
    gate_probes.append({"input": value, "flagged": bool(re.search(gate_pattern, value, re.M))})

no97 = copy.deepcopy(data)
no97["canons"] = [c for c in no97["canons"] if c["id"] != "97"]
counts = analyze.analyze(no97)["stats"]
payload = {"reference_probes": results, "mutation_probes": mutations,
           "subdivision_probes": subdivisions, "incomplete_proof_gate_probes": gate_probes,
           "semantic_count_after_removing_97": counts["preliminary_semantic_canons"]}
(OUT / "detector_probes.json").write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print(json.dumps(payload, ensure_ascii=False, indent=2))

# Re-run the existing generators in an isolated copy. This tests deterministic
# reproduction from the existing cache, not the correctness of those sources.
isolated = OUT / "reproduction"
(isolated / "tools").mkdir(parents=True, exist_ok=True)
(isolated / "data/raw").mkdir(parents=True, exist_ok=True)
for p in (ROOT / "tools").glob("*.py"):
    shutil.copyfile(p, isolated / "tools" / p.name)
for p in (ROOT / "data/raw").glob("*"):
    shutil.copyfile(p, isolated / "data/raw" / p.name)
runs = []
for args in [["tools/ingest.py", "--offline"], ["tools/analyze.py"], ["tools/generate_lean.py"]]:
    result = subprocess.run([sys.executable, *args], cwd=isolated, capture_output=True, text=True, encoding="utf-8", errors="replace")
    runs.append({"command": args, "exit_code": result.returncode, "output": result.stdout + result.stderr})
compared = []
for base in ["data/processed", "data/amendments", "results", "CanonLaw"]:
    for p in sorted((isolated / base).rglob("*")):
        if p.is_file():
            relative = p.relative_to(isolated)
            original = ROOT / relative
            compared.append({"file": relative.as_posix(), "byte_identical": original.exists() and original.read_bytes() == p.read_bytes()})
(OUT / "reproduction_results.json").write_text(json.dumps({"runs": runs, "files": compared}, indent=2) + "\n", encoding="utf-8")
print("isolated reproduction", all(r["exit_code"] == 0 for r in runs), len(compared), "files; equal", all(r["byte_identical"] for r in compared))
