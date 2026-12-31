import copy
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import stage4_book4_coverage as coverage


@pytest.mark.parametrize("canon,clause,correction_id", [
    (861, "p2", "WEB-861-P2"),
    (863, "main", "WEB-863-MAIN"),
])
def test_aas_correction_preserves_archive_and_locks_controlling_text(canon, clause, correction_id):
    correction = next(item for item in coverage.read("data/source_corrections.json")["corrections"]
                      if item["id"] == correction_id)
    row = next(item for item in coverage.build()["provisions"]
               if item["canon"] == canon and item["clause"] == clause
               and item["version_track"] == "pinned_archive_page_witness")
    assert row["latin_text"] == correction["observed"]
    assert row["source_correction_id"] == correction_id
    assert row["controlling_latin_text"] == correction["editorial_reading"]
    assert row["controlling_source_witness"] == correction["controlling_witness_coordinates"]
    assert row["legislative_applicability"] == "not_certified"


@pytest.mark.parametrize("correction_id", ["WEB-861-P2", "WEB-863-MAIN"])
def test_aas_correction_rejects_one_character_shifted_span(monkeypatch, correction_id):
    original_read = coverage.read

    def tampered_read(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data = copy.deepcopy(data)
            row = next(item for item in data["corrections"] if item["id"] == correction_id)
            row["controlling_witness_coordinates"]["start"] += 1
        return data

    monkeypatch.setattr(coverage, "read", tampered_read)
    with pytest.raises(ValueError, match=f"{correction_id}: controlling AAS clause span mismatch"):
        coverage.build()
