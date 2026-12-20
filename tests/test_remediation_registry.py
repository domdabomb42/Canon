import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def test_remediation_register_preserves_all_original_sample_scores():
    registry = json.loads((ROOT / "research/remediation/registry.json").read_text(encoding="utf-8"))
    assert registry["immutable_baseline"] is True
    assert registry["baseline_path"] == "research/spot-check/"
    actual = {(row["stage"], row["sample_id"]): row["baseline_score"]
              for row in registry["items"] if row["stage"] in (4, 5, 7, 8)}
    expected = {}
    for stage in (4, 5, 7, 8):
        baseline = json.loads((ROOT / f"research/spot-check/stage{stage}-results.json")
                              .read_text(encoding="utf-8-sig"))
        expected.update({(stage, row["audit_id"]): row["score"]
                         for row in baseline["records"]})
    assert actual == expected
    assert len(actual) == 390


def test_corrected_source_anomalies_remain_pending_full_reaudit():
    registry = json.loads((ROOT / "research/remediation/registry.json").read_text(encoding="utf-8"))
    by_id = {row["registry_id"]: row for row in registry["items"]}
    assert by_id["BASE-S4-074"]["disposition_status"] == "source_witness_repaired_pending_full_reaudit"
    assert by_id["BASE-S4-097"]["disposition_status"] == "source_transcription_repaired_pending_full_reaudit"
    assert by_id["BASE-S4-074"]["baseline_score"] == "UNRESOLVED"
    assert by_id["BASE-S4-097"]["baseline_score"] == "UNRESOLVED"


def test_mismatched_or_incomplete_english_is_not_paired_to_sampled_latin():
    coverage = {}
    for path in (ROOT / "review/stage4").glob("book*-coverage.json"):
        report = json.loads(path.read_text(encoding="utf-8"))
        coverage.update({row["stable_id"]: row for row in report["provisions"]
                         if row.get("stable_id")})
    for stable_id in (
        "CIC:1681:main@archive-7eb4bdf06c28",
        "CIC:1686:main@archive-7eb4bdf06c28",
    ):
        row = coverage[stable_id]
        assert row["english_text"] is None
        assert row.get("translation_witness") is None
        assert row["english_language_status"] == "earlier_wording_not_aligned_to_current_latin"
    for stable_id in (
        "CIC:1384:main@1983-aas-85cd71a9fcf1",
        "CIC:1321:p1@1983-aas-85cd71a9fcf1",
        "CIC:1368:main@1983-aas-85cd71a9fcf1",
        "CIC:1355:p2@1983-aas-85cd71a9fcf1",
        "CIC:1325:main@1983-aas-85cd71a9fcf1",
    ):
        row = coverage[stable_id]
        assert row["english_text"] is None
        assert row.get("translation_witness") is None
        assert row["english_language_status"] == "translation_unavailable"
    amendment = coverage["CIC:579:main@CIC:579:whole:authenticum_charismatis_2020"]
    assert amendment["english_text"] is None
    assert amendment.get("translation_witness") is None
