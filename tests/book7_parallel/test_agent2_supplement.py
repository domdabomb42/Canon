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
    "CIC:1731:main", "CIC:1654:p1", "CIC:1654:p2", "CIC:1655:p1",
    "CIC:1655:p2", "CIC:1656:p1", "CIC:1656:p2", "CIC:1657:main",
    "CIC:1658:p1", "CIC:1658:p1i1", "CIC:1658:p1i2", "CIC:1658:p2",
    "CIC:1659:p1", "CIC:1659:p2", "CIC:1660:main", "CIC:1661:p1",
    "CIC:1661:p2", "CIC:1662:main", "CIC:1663:p1", "CIC:1663:p2",
    "CIC:1664:main", "CIC:1665:main", "CIC:1666:main", "CIC:1667:main",
    "CIC:1668:p1", "CIC:1668:p2", "CIC:1668:p3", "CIC:1669:main",
    "CIC:1716:p1", "CIC:1716:p2", "CIC:1718:p1", "CIC:1718:p1i1",
    "CIC:1718:p1i2", "CIC:1718:p1i3", "CIC:1719:main", "CIC:1720:main",
    "CIC:1720:maini1", "CIC:1720:maini2", "CIC:1720:maini3", "CIC:1722:main",
    "CIC:1723:p2",
}


def _prefix(row):
    clause = row["clause"]
    canon = row["canon"]
    if clause == "main":
        return (f"canon{canon}_", f"canon{canon}main_")
    if clause.startswith("maini"):
        return (f"canon{canon}{clause}_", f"canon{canon}i{clause[5:]}_")
    return (f"canon{canon}{clause}_",)


def test_transferred_source_rows_have_clause_specific_supplement_proofs():
    assignment = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-2.json").read_text(encoding="utf-8"))
    rows = [r for r in assignment["clauses"] if r["stable_id"].split("@")[0] in SOURCE_IDS]
    assert len(rows) == 61
    assert {r["stable_id"].split("@")[0] for r in rows} == SOURCE_IDS
    text = MODULE.read_text(encoding="utf-8")
    declarations = set(re.findall(r"^[ \t]*theorem[ \t]+([\w'!?]+)", text, re.M))
    for row in rows:
        assert row["latin_text"], row["stable_id"]
        assert any(name.startswith(prefix) for prefix in _prefix(row) for name in declarations), row["stable_id"]
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", text)


def test_source_witness_hashes_match_coverage_inventory():
    assignment = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-2.json").read_text(encoding="utf-8"))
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


def test_supplement_reuses_assigned_and_shared_procedural_rules():
    text = MODULE.read_text(encoding="utf-8")
    assert "CanonLaw.BookVII.Canon1428.auditorProofCollectionCompetence" in text
    assert "thirdPartyInterventionValid" in text
    assert "DecreeMayImposeOrDeclarePenaltyByCanon1342" in text
