import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ASSIGNMENT = ROOT / "review/stage4/book7-parallel/book7-agent-2.json"
MODULES = [
    ROOT / "CanonLaw/BookVII/Parallel/Agent2.lean",
    ROOT / "CanonLaw/BookVII/Parallel/Agent2Supplement.lean",
]


def _decls():
    text = "\n".join(path.read_text(encoding="utf-8") for path in MODULES if path.exists())
    return text, set(re.findall(r"^[ \t]*theorem[ \t]+([\w'!?]+)", text, re.M))


def _prefixes(canon, clause):
    if clause == "main":
        return (f"canon{canon}_", f"canon{canon}main_")
    if clause.startswith("maini"):
        return (f"canon{canon}{clause}_", f"canon{canon}i{clause[5:]}_")
    return (f"canon{canon}{clause}_",)


def test_every_assigned_clause_has_a_clause_specific_proof_name_or_source_blocker():
    assignment = json.loads(ASSIGNMENT.read_text(encoding="utf-8"))
    text, declarations = _decls()
    source_blockers = []
    for row in assignment["clauses"]:
        prefixes = _prefixes(row["canon"], row["clause"])
        if not row["latin_text"]:
            source_blockers.append(row["stable_id"])
            assert row["source_or_mapping_blocker"]
            assert not any(any(name.startswith(prefix) for name in declarations) for prefix in prefixes)
            continue
        if not any(any(name.startswith(prefix) for name in declarations) for prefix in prefixes):
            raise AssertionError(f"Missing clause-specific theorem for {row['stable_id']}: {prefixes}")
    assert set(source_blockers) == set()
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", text)


def test_assignment_rows_match_master_inventory_and_are_exclusive():
    assignment = json.loads(ASSIGNMENT.read_text(encoding="utf-8"))
    master = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    master_rows = {r["stable_id"]: r for r in master["clauses"]}
    ids = assignment["stable_ids"]
    assert len(ids) == assignment["assignment_count"] == 205
    assert len(ids) == len(set(ids))
    assert all(master_rows[sid]["assigned_to"] == "book7-agent-2" for sid in ids)
    assert all(master_rows[sid]["status"] != "complete" for sid in ids)


def test_exact_source_references_are_preserved():
    assignment = json.loads(ASSIGNMENT.read_text(encoding="utf-8"))
    coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    by_id = {r["stable_id"]: r for r in coverage["provisions"]}
    for row in assignment["clauses"]:
        source_row = by_id[row["stable_id"]]
        if source_row.get("source_witness"):
            ref = row["source_reference"]
            witness = source_row["source_witness"]
            assert ref["url"] == witness["source_url"]
            assert ref["sha256"] == witness["source_sha256"]
            assert ref["start"] == witness["start"]
            assert ref["end"] == witness["end"]
            assert ref["clause_text_sha256"] == witness["clause_text_sha256"]
        else:
            assert row["source_reference"]["start"] is None
            assert row["source_reference"]["end"] is None


def test_canon1572_model_requires_letters_when_needed():
    text, declarations = _decls()
    for field in ("testimonialLettersNeeded", "testimonialLettersObtained"):
        assert re.search(rf"\b{field}\s*:\s*Bool", text)
    assert "f.testimonialLettersNeeded = false ∨ f.testimonialLettersObtained = true" in text
    assert "canon1572main_credibility_review_separates_coherence_knowledge_condition_and_relation" in declarations


def test_agent_module_compiles_with_checkpoint_dependencies():
    result = subprocess.run(
        ["lake", "build", "CanonLaw.BookVII.Parallel.Agent2",
         "CanonLaw.BookVII.Parallel.Agent2Supplement"],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
