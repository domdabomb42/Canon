from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import stage4_book4_coverage as coverage


def test_c861p2_article11_keeps_bilingual_conflict_out_of_model():
    rows = coverage.build()["provisions"]
    row = next(row for row in rows if row["stable_id"] == coverage.ARTICLE11_C861P2)
    provenance = row["article11_supplementary_source_provenance"]
    original = provenance["source_witnesses"]["promulgated_aas_latin_original"]
    translation = provenance["source_witnesses"]["official_conflicting_english_translation"]
    for witness in (original, translation):
        assert witness["verification"] == ("exact_document_and_slices_verified"
            if (ROOT / witness["cache_path"]).is_file() else "local_cache_unavailable")
    assert original["example_paragraph"]["page_zero_based"] == 873
    assert original["example_paragraph"]["sha256"] == "b8c5c5c927afe834eb93c30cdcf721d56a0248d8771f8fd1f914aed12ab3f6e8"
    assert translation["example_paragraph"]["sha256"] == "3568e9cca6609acd14dac0d15e48a110df118b325d2cf21f3fe72675db951495"
    assert provenance["original_example_minister_role"] == "ministri extraordinarii"
    assert provenance["english_example_minister_role"] == "ordinary minister"
    assert provenance["minister_role_translation_status"] == "conflicting_in_example_paragraph"
    assert provenance["case_applicability"] == "qualified_review_pending"
    assert provenance["example_paragraph_model_declarations"] == []
    assert provenance["example_translation_usable_for_model"] is False
    assert provenance["opening_paragraph_model_declarations"] == list(coverage.ARTICLE11_OPENING_DECLARATIONS)
    assert not set(provenance["opening_paragraph_model_declarations"]) & set(row["lean_declarations"])
    assert all("article11_supplementary_source_provenance" not in other for other in rows if other is not row)


@pytest.mark.parametrize("witness_index, field", [(0, "start"), (1, "sha256")])
def test_c861p2_article11_rejects_corrupted_example_coordinates(monkeypatch, witness_index, field):
    evidence = coverage.read(coverage.ARTICLE11_SOURCE_EVIDENCE)
    witness = evidence["source_witnesses"][witness_index]
    cache = ROOT / "data/raw/instruments" / Path(witness["cache_path"]).name
    if not cache.is_file():
        pytest.skip(f"Local locked witness is unavailable: {cache.name}")
    span = witness["slices"][1]
    span[field] = span["start"] + 1 if field == "start" else "0" * 64
    monkeypatch.setattr(coverage, "read", lambda _: evidence)
    with pytest.raises(ValueError, match="Article 11 source slice mismatch"):
        coverage.article11_c861p2_provenance(coverage.ARTICLE11_OPENING_DECLARATIONS)


def test_c861p2_article11_does_not_label_uncached_witnesses_as_verified(monkeypatch, tmp_path):
    evidence = coverage.read(coverage.ARTICLE11_SOURCE_EVIDENCE)
    monkeypatch.setattr(coverage, "read", lambda _: evidence)
    monkeypatch.setattr(coverage, "ROOT", tmp_path)
    provenance = coverage.article11_c861p2_provenance(coverage.ARTICLE11_OPENING_DECLARATIONS)
    assert all(witness["verification"] == "local_cache_unavailable"
               for witness in provenance["source_witnesses"].values())
