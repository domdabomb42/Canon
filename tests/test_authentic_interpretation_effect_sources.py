import copy
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from verify_authentic_interpretation_sources import verify_effect_registry  # noqa: E402


def test_collated_interpretation_sources_reconstruct_exact_locked_spans():
    result = verify_effect_registry()
    assert result == {"effects": 6, "source_witnesses_verified": 12}


def test_canon434_authentic_interpretation_is_historically_collated_without_current_law_claim():
    registry = json.loads((ROOT / "data/amendments/authentic_interpretation_effects.json").read_text(encoding="utf-8"))
    row = next(effect for effect in registry["effects"]
               if effect["id"] == "authentic_interpretation_434_452_1988")
    assert row["related_cic_canons"] == [434, 452]
    assert row["aas_citation"] == "AAS, LXXXI (1989), p. 388"
    assert row["textual_replacement"] is False
    assert row["law_in_force_certified"] is False
    assert len(row["source_witnesses"]) == 2
    assert any(w["source_url"].endswith("AAS-81-1989-ocr.pdf") for w in row["source_witnesses"])


def test_canon705_audience_date_conflict_is_preserved_without_effective_date_claim():
    registry = json.loads((ROOT / "data/amendments/authentic_interpretation_effects.json").read_text(encoding="utf-8"))
    effect = next(row for row in registry["effects"] if row["id"] == "authentic_interpretation_religious_bishop_voice_1986")
    assert "AAS p1324" in effect["source_discrepancy"]
    html = next(w for w in effect["source_witnesses"] if w["coordinates"]["coordinate"] == "normalized_page_text")
    aas = next(w for w in effect["source_witnesses"] if w["coordinates"]["coordinate"] == "normalized_pdf_page_text")
    assert "17 maii 1986" in html["coordinates"]["slice_text"]
    assert "11 maii 1986" in aas["coordinates"]["slices"][1]["slice_text"]
    assert effect["textual_replacement"] is False
    assert effect["law_in_force_certified"] is False
    assert not any("effective_date" in witness for witness in effect["source_witnesses"])


def test_historical_canon700_response_is_not_applied_to_later_archive_version():
    registry = json.loads((ROOT / "data/amendments/authentic_interpretation_effects.json").read_text(encoding="utf-8"))
    effect = next(row for row in registry["effects"] if row["id"] == "authentic_interpretation_700_1986_historical")
    assert effect["anchor_stable_id"] is None
    assert effect["current_applicability"] == "not_established_no_1983_provision_version_in_frozen_inventory"
    assert effect["original_statutory_witness"]["clause_sha256"] == "375896bc9be166e9462ea8fdccb7e3cc9536200a13c9ac434bc8bd2330383c70"
    coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))
    c700 = next(row for row in coverage["provisions"] if row["stable_id"] == "CIC:700:main@archive-be259afe3e25")
    assert "supplementary_authentic_interpretations" not in c700
    assert "authentic_interpretation_700_1986_historical" in coverage["historical_authentic_interpretation_evidence_not_applied"]


def test_stage4_mappings_keep_interpretations_separate_from_statute():
    coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))
    c684 = next(row for row in coverage["provisions"] if row["stable_id"] == "CIC:684:p3@archive-be259afe3e25")
    c705 = next(row for row in coverage["provisions"] if row["stable_id"] == "CIC:705:main@archive-be259afe3e25")
    assert c684["supplementary_authentic_interpretations"][0]["source_verified"] is True
    assert c684["supplementary_authentic_interpretations"][0]["applicability"] == "qualified_review_pending"
    assert {entry["effect_id"] for entry in c705["supplementary_authentic_interpretations"]} == {
        "authentic_interpretation_religious_bishop_voice_1986",
        "authentic_interpretation_rota_religious_auditors_1988",
    }
    c684_effect = c684["supplementary_authentic_interpretations"][0]
    assert c684_effect["declarations"][0] in c684["lean_declarations"]
    assert c684_effect["declarations"][1] not in c684["proved_theorem_declarations"]
    assert c684_effect["source_verified"] is True
    for entry in c705["supplementary_authentic_interpretations"]:
        assert set(entry["declarations"]).isdisjoint(c705["lean_declarations"])
    for entry in c684["supplementary_authentic_interpretations"] + c705["supplementary_authentic_interpretations"]:
        assert entry["law_in_force_certified"] is False
    book3 = json.loads((ROOT / "review/stage4/book3-coverage.json").read_text(encoding="utf-8"))
    c830 = next(row for row in book3["provisions"] if row["stable_id"] == "CIC:830:p3@archive-9184880a33a2")
    c830_effect = c830["supplementary_authentic_interpretations"][0]
    assert c830_effect["effect_id"] == "authentic_interpretation_830p3_1987"
    assert c830_effect["applicability"] == "qualified_review_pending"
    assert c830_effect["law_in_force_certified"] is False


def test_changed_authentic_interpretation_span_is_rejected(tmp_path):
    registry = json.loads((ROOT / "data/amendments/authentic_interpretation_effects.json").read_text(encoding="utf-8"))
    changed = copy.deepcopy(registry)
    changed["effects"][0]["source_witnesses"][0]["coordinates"]["start"] += 1
    path = tmp_path / "changed.json"
    path.write_text(json.dumps(changed), encoding="utf-8")
    with pytest.raises(ValueError):
        verify_effect_registry(path)
