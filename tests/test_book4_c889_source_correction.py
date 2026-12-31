import copy
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import stage4_book4_coverage as coverage


def test_c889_aas_reading_preserves_raw_archive_and_scope():
    correction = next(row for row in coverage.read("data/source_corrections.json")["corrections"]
                      if row["id"] == "WEB-889-P1")
    row = next(row for row in coverage.build()["provisions"]
               if row["stable_id"] == "CIC:889:p1@archive-853b93dd0ad7")
    assert row["latin_text"] == correction["observed"]
    assert row["controlling_latin_text"] == correction["editorial_reading"]
    assert row["source_correction_id"] == "WEB-889-P1"
    assert row["legislative_applicability"] == "not_certified"


def test_c889_aas_reading_rejects_shifted_source_span(monkeypatch):
    original_read = coverage.read

    def tampered_read(path):
        data = original_read(path)
        if path == "data/source_corrections.json":
            data = copy.deepcopy(data)
            row = next(row for row in data["corrections"] if row["id"] == "WEB-889-P1")
            row["controlling_witness_coordinates"]["start"] += 1
        return data

    monkeypatch.setattr(coverage, "read", tampered_read)
    with pytest.raises(ValueError, match="WEB-889-P1: controlling AAS clause span mismatch"):
        coverage.build()
