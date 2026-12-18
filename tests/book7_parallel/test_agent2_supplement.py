import json
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "CanonLaw/BookVII/Parallel/Agent2Supplement.lean"
SOURCE_IDS = {
    "CIC:1717:p2", "CIC:1717:p3", "CIC:1718:p2", "CIC:1718:p3",
    "CIC:1718:p4", "CIC:1721:p2", "CIC:1723:p1", "CIC:1724:p1",
    "CIC:1724:p2", "CIC:1725:main", "CIC:1726:main", "CIC:1727:p1",
    "CIC:1727:p2", "CIC:1728:p1", "CIC:1728:p2", "CIC:1729:p1",
    "CIC:1729:p2", "CIC:1729:p3", "CIC:1730:p1", "CIC:1730:p2",
    "CIC:1731:main",
}


def _prefix(row):
    clause = row["clause"]
    return f"canon{row['canon']}{clause}_" if clause != "main" else f"canon{row['canon']}_"


def test_transferred_source_rows_have_clause_specific_supplement_proofs():
    assignment = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-4.json").read_text(encoding="utf-8"))
    rows = [r for r in assignment["clauses"] if r["stable_id"].split("@")[0] in SOURCE_IDS]
    assert len(rows) == 21
    assert {r["stable_id"].split("@")[0] for r in rows} == SOURCE_IDS
    text = MODULE.read_text(encoding="utf-8")
    declarations = set(re.findall(r"^[ \t]*theorem[ \t]+([\w'!?]+)", text, re.M))
    for row in rows:
        assert row["latin_text"], row["stable_id"]
        assert any(name.startswith(_prefix(row)) for name in declarations), row["stable_id"]
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", text)


def test_source_witness_hashes_match_coverage_inventory():
    assignment = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-4.json").read_text(encoding="utf-8"))
    rows = [r for r in assignment["clauses"] if r["stable_id"].split("@")[0] in SOURCE_IDS]
    coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    by_id = {r["stable_id"]: r for r in coverage["provisions"]}
    for row in rows:
        witness = by_id[row["stable_id"]]["source_witness"]
        ref = row["source_reference"]
        assert ref["start"] == witness["start"]
        assert ref["end"] == witness["end"]
        assert ref["clause_text_sha256"] == witness["clause_text_sha256"]


def test_supplement_module_compiles():
    result = subprocess.run(
        ["lake", "env", "lean", "CanonLaw/BookVII/Parallel/Agent2Supplement.lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
