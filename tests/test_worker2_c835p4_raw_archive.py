import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import stage4_book4_coverage as coverage

WORKER = ROOT / "review/audit/comprehensive-semantic/worker-2"
STABLE_ID = "CIC:835:p4@archive-853b93dd0ad7"
CORPUS = "data/processed/corpus.json"
INVENTORY = "data/processed/reconciled-candidate-inventory.json"


@pytest.mark.parametrize("stale_paths", [(INVENTORY,), (CORPUS,), (CORPUS, INVENTORY)])
def test_c835p4_retains_exact_archive_after_withdrawn_correction(monkeypatch, stale_paths):
    original_read = coverage.read
    withdrawn = original_read(str((WORKER / "c835p4-source-correction-proposal.json").relative_to(ROOT)))
    historical = json.loads((WORKER / "c825-c835-c839-official-errata-proposals.json").read_text(encoding="utf-8"))
    erratum = next(row for row in historical["official_errata_witnesses"] if row["id"] == "AAS-1983-ERRATUM-835-P4")

    def read_with_stale_generated_clauses(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data["corrections"] = [row for row in data["corrections"] if row["id"] != withdrawn["id"]]
        elif path in (CORPUS, INVENTORY):
            canon = next(row for row in data["canons"] if int(row["id"]) == 835)
            clause = next(row for row in canon["clauses"] if row["id"] == "p4")
            clause["latin_text"] = withdrawn["editorial_reading"]
            clause.pop("raw_latin_text", None)
            if path in stale_paths:
                clause["raw_latin_text"] = withdrawn["observed"]
        return data

    monkeypatch.setattr(coverage, "read", read_with_stale_generated_clauses)
    row = next(row for row in coverage.build()["provisions"] if row["stable_id"] == STABLE_ID)
    assert row["latin_text"] == erratum["composed_corrected_text"] == withdrawn["observed"]
    assert row["source_witness"]["clause_text_sha256"] == erratum["composed_sha256"]
    assert row["source_witness"]["source_sha256"].startswith("853b93dd0ad7")
    assert row["source_transcription_status"] == "exact_clause_span_hash_verified"
    assert row.get("source_correction_id") is None
    assert row.get("controlling_latin_text") is None
    assert row["legislative_applicability"] == "not_certified"
