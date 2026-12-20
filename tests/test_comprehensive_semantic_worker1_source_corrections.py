"""Source-correction regression for the worker 1 Book I audit."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_coverage import controlling_witness_metadata


def test_controlling_witness_preserves_raw_archive_before_and_after_ingestion():
    corrections = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
    corrected = {
        row["id"]: row
        for row in corrections
        if 1 <= int(row["canon"]) <= 203 and row.get("language") == "latin"
        and row.get("provision") and row.get("controlling_witness_coordinates")
        and row.get("controlling_witness_latin_text")
    }
    assert {"WEB-36-P1", "WEB-38-MAIN", "WEB-52-MAIN", "WEB-58-P1",
            "WEB-63-P1", "WEB-63-P2", "WEB-65-P1", "WEB-74-MAIN", "WEB-80-P1"} <= set(corrected)
    locks = json.loads((ROOT / "data/source_lock.json").read_text(encoding="utf-8"))["sources"]
    for ident, row in corrected.items():
        raw_text = row["observed"]
        corrected_text = row["controlling_witness_latin_text"]
        raw_witness = {"source_url": row["web_source"], "start": 11, "end": 22}
        raw_sha256 = locks[row["web_source"]]["sha256"]
        for clause in (
            {"latin_text": raw_text, "source_witness": raw_witness},
            {"latin_text": corrected_text, "raw_latin_text": raw_text,
             "source_witness": row["controlling_witness_coordinates"],
             "raw_source_witness": raw_witness},
        ):
            metadata = controlling_witness_metadata(row, clause, raw_sha256)
            assert metadata["source_anomaly"]["archive_source_witness"] == raw_witness
            assert metadata["source_anomaly"]["archive_source_sha256"] == raw_sha256
            assert metadata["source_anomaly"]["archive_latin_text"] == raw_text
            assert metadata["latin_text"] == corrected_text
            assert metadata["source_correction_id"] == ident
            assert metadata["source_witness"] == row["controlling_witness_coordinates"]
            assert metadata["source_transcription_status"] == row["status"]

def test_c79_official_erratum_preserves_archive_source_identity():
    registry = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))
    erratum = next(row for row in registry["official_errata_witnesses"]
                   if row["id"] == "AAS-1983-ERRATUM-79-MAIN")
    coverage = json.loads((ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))
    row = next(row for row in coverage["provisions"]
               if row["canon"] == 79 and row["clause"] == "main")
    assert row["official_erratum_witness"] == erratum
    assert row["source_provenance"]["latin_source_span"]
    assert "source_correction_id" not in row
    assert row["official_erratum_witness"]["corrected_reading"] == "firmo praescripto can. 81."
