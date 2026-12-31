import copy
import json
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import stage4_book4_coverage as coverage

PROPOSAL = ROOT / "review/audit/comprehensive-semantic/worker-2/c839p1-source-correction-proposal.json"
STABLE_ID = "CIC:839:p1@archive-853b93dd0ad7"


@pytest.mark.parametrize("regenerated", [False, True])
def test_book4_alternate_aas_preserves_raw_archive_identity(monkeypatch, regenerated):
    proposal = json.loads(PROPOSAL.read_text(encoding="utf-8"))
    original_read = coverage.read

    def read_with_proposed_alternate(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data["corrections"] = [
                row for row in data["corrections"] if row["id"] not in {proposal["id"], "WEB-835-P4"}
            ] + [copy.deepcopy(proposal)]
        elif path in ("data/processed/corpus.json", "data/processed/reconciled-candidate-inventory.json"):
            for canon in data["canons"]:
                if int(canon["id"]) == 839:
                    clause = next(row for row in canon["clauses"] if row["id"] == "p1")
                    clause["latin_text"] = proposal["editorial_reading"] if regenerated else proposal["observed"]
                    if regenerated:
                        clause["raw_latin_text"] = proposal["observed"]
                    else:
                        clause.pop("raw_latin_text", None)
                    break
        return data

    monkeypatch.setattr(coverage, "read", read_with_proposed_alternate)
    rows = coverage.build()["provisions"]
    row = next(item for item in rows if item["stable_id"] == STABLE_ID)
    historical = next(item for item in rows if item["stable_id"] == "CIC:835:p4@archive-853b93dd0ad7")
    assert historical.get("source_correction_id") != "WEB-835-P4"
    assert row["latin_text"] == proposal["observed"]
    assert row["source_witness"]["source_sha256"].startswith("853b93dd0ad7")
    assert row["source_correction_id"] == proposal["id"]
    assert row["controlling_latin_text"] == proposal["controlling_witness_latin_text"]
    assert row["controlling_source_witness"] == proposal["controlling_witness_coordinates"]
    assert row["legislative_applicability"] == "not_certified"


def test_book4_alternate_aas_rejects_wrong_span(monkeypatch):
    proposal = json.loads(PROPOSAL.read_text(encoding="utf-8"))
    proposal["controlling_witness_coordinates"]["slices"][0]["start"] += 1
    original_read = coverage.read

    def read_with_invalid_alternate(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data["corrections"] = [
                row for row in data["corrections"] if row["id"] not in {proposal["id"], "WEB-835-P4"}
            ] + [proposal]
        return data

    monkeypatch.setattr(coverage, "read", read_with_invalid_alternate)
    with pytest.raises(ValueError, match="WEB-839-P1: controlling AAS clause span mismatch"):
        coverage.build()


@pytest.mark.parametrize("regenerated", [False, True])
def test_c844p4_direct_aas_alternate_retains_raw_archive(monkeypatch, regenerated):
    proposal_path = PROPOSAL.with_name("c844p4-source-correction-proposal.json")
    proposal = json.loads(proposal_path.read_text(encoding="utf-8"))
    original_read = coverage.read

    def read_with_c844p4_alternate(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data["corrections"] = [
                item for item in data["corrections"] if item["id"] != proposal["id"]
            ] + [copy.deepcopy(proposal)]
        elif path in ("data/processed/corpus.json", "data/processed/reconciled-candidate-inventory.json"):
            canon = next(item for item in data["canons"] if int(item["id"]) == 844)
            clause = next(item for item in canon["clauses"] if item["id"] == "p4")
            clause["latin_text"] = proposal["editorial_reading"] if regenerated else proposal["observed"]
            if regenerated:
                clause["raw_latin_text"] = proposal["observed"]
            else:
                clause.pop("raw_latin_text", None)
        return data

    monkeypatch.setattr(coverage, "read", read_with_c844p4_alternate)
    row = next(item for item in coverage.build()["provisions"]
               if item["stable_id"] == "CIC:844:p4@archive-853b93dd0ad7")
    assert row["latin_text"] == proposal["observed"]
    assert row["source_correction_id"] == proposal["id"]
    assert row["controlling_latin_text"] == proposal["editorial_reading"]
    assert row["controlling_source_witness"] == proposal["controlling_witness_coordinates"]
    assert row["legislative_applicability"] == "not_certified"


def test_c844p4_direct_aas_alternate_rejects_wrong_span(monkeypatch):
    proposal = json.loads(PROPOSAL.with_name("c844p4-source-correction-proposal.json").read_text(encoding="utf-8"))
    proposal["controlling_witness_coordinates"]["start"] += 1
    original_read = coverage.read

    def read_with_invalid_alternate(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data["corrections"] = [
                item for item in data["corrections"] if item["id"] != proposal["id"]
            ] + [proposal]
        return data

    monkeypatch.setattr(coverage, "read", read_with_invalid_alternate)
    with pytest.raises(ValueError, match="WEB-844-P4: controlling AAS clause span mismatch"):
        coverage.build()
