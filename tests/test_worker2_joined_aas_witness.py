import copy
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from aas_joined_witness import verify_joined_aas_witness
import stage4_book4_coverage as coverage

PROPOSAL = ROOT / "review/audit/comprehensive-semantic/worker-2/c844p5-source-correction-proposal.json"
PDF = ROOT / "data/editions/book6_1983_aas.pdf"


def load_proposal():
    return json.loads(PROPOSAL.read_text(encoding="utf-8"))


def test_joined_aas_exact_ordered_page_slices():
    proposal = load_proposal()
    assert verify_joined_aas_witness(proposal["controlling_witness_coordinates"], proposal["editorial_reading"], PDF)


@pytest.mark.parametrize("mutation", ["reversed", "offset", "header", "join", "hash", "word"])
def test_joined_aas_rejects_corrupted_witness(mutation):
    proposal = load_proposal()
    witness = proposal["controlling_witness_coordinates"]
    latin = proposal["editorial_reading"]
    if mutation == "reversed":
        witness["slices"].reverse()
    elif mutation == "offset":
        witness["slices"][0]["end"] -= 1
    elif mutation == "header":
        witness["slices"][1]["excluded_page_header"] = "different header"
    elif mutation == "join":
        witness["join_rule"] = "join_without_space"
    elif mutation == "hash":
        witness["slices"][1]["page_text_sha256"] = "0" * 64
    elif mutation == "word":
        latin = latin.replace("quibus", "quo")
    assert not verify_joined_aas_witness(witness, latin, PDF)


@pytest.mark.parametrize("regenerated", [False, True])
def test_joined_aas_coverage_preserves_archive_identity(monkeypatch, regenerated):
    proposal = load_proposal()
    original_read = coverage.read

    def read_with_alternate(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data["corrections"] = [
                item for item in data["corrections"] if item["id"] != proposal["id"]
            ] + [copy.deepcopy(proposal)]
        elif path in ("data/processed/corpus.json", "data/processed/reconciled-candidate-inventory.json"):
            canon = next(item for item in data["canons"] if int(item["id"]) == 844)
            clause = next(item for item in canon["clauses"] if item["id"] == "p5")
            clause["latin_text"] = proposal["editorial_reading"] if regenerated else proposal["observed"]
            if regenerated:
                clause["raw_latin_text"] = proposal["observed"]
            else:
                clause.pop("raw_latin_text", None)
        return data

    monkeypatch.setattr(coverage, "read", read_with_alternate)
    row = next(item for item in coverage.build()["provisions"]
               if item["stable_id"] == "CIC:844:p5@archive-853b93dd0ad7")
    assert row["latin_text"] == proposal["observed"]
    assert row["controlling_latin_text"] == proposal["editorial_reading"]
    assert row["source_correction_id"] == proposal["id"]
    assert row["controlling_source_witness"] == proposal["controlling_witness_coordinates"]
    assert row["legislative_applicability"] == "not_certified"
