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
        if row["id"] in {"WEB-36-P1", "WEB-38-MAIN", "WEB-52-MAIN", "WEB-58-P1",
                         "WEB-63-P1", "WEB-63-P2", "WEB-65-P1"}
    }
    assert len(corrected) == 7
    for ident, row in corrected.items():
        raw_text = row["observed"]
        corrected_text = row["controlling_witness_latin_text"]
        for clause in (
            {"latin_text": raw_text},
            {"latin_text": corrected_text, "raw_latin_text": raw_text},
        ):
            metadata = controlling_witness_metadata(row, clause)
            assert metadata["source_anomaly"]["archive_latin_text"] == raw_text
            assert metadata["latin_text"] == corrected_text
            assert metadata["source_correction_id"] == ident
            assert metadata["source_witness"] == row["controlling_witness_coordinates"]
            assert metadata["source_transcription_status"] == row["status"]
