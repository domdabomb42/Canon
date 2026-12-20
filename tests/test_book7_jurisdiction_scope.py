import json
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_canon1405_source_scope_and_outside_domain_boundary_are_explicit():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    row = next(r for r in data["provisions"] if r["canon"] == 1405 and
               r["clause"] == "p1i1" and
               r["version_track"] == "pinned_archive_page_witness")
    review = json.loads(
        (ROOT / "research/remediation/fragment-context-review.json").read_text(encoding="utf-8"))
    context = next(r for r in review["records"]
                   if r["stable_id"] == "CIC:1405:p1i1@archive-7eb4bdf06c28")
    assert "in causis de quibus in can. 1401" in context["context_text"]
    assert "ReservedCase" in row["lean_declarations"]
    assert "reservationForum" in row["lean_declarations"]
    assert "canon1405p1i1_highest_state_office_case_is_pontifical" in row["proved_theorem_declarations"]
    assert "outside-domain cases" in row["source_context_note"]
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1.lean").read_text(encoding="utf-8")
    assert "outsideEcclesiasticalDomain" in module
    assert "caseFallsWithinCanon1401EcclesiasticalDomain" in module


def test_canon1405_scope_fixture_compiles():
    if not shutil.which("lake"):
        return
    result = subprocess.run(
        ["lake", "env", "lean", "tests/fixtures/canon1405_scope_boundary.lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert result.returncode == 0, result.stdout + result.stderr
