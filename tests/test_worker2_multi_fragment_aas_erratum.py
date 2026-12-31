import copy
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from aas_erratum_witness import verify_composite_aas_witness  # noqa: E402

WORKER = ROOT / "review/audit/comprehensive-semantic/worker-2"
PDF = ROOT / "data/editions/book6_1983_aas.pdf"


def historical_witness(entry):
    return {
        "coordinate": "official_erratum_composite",
        "source_url": entry["source_url"],
        "source_sha256": entry["source_sha256"],
        "clause_text_sha256": entry["composed_sha256"],
        "join_rule": "replace_original_reading_with_official_erratum_and_normalize_punctuation_spacing",
        "slices": [
            dict(entry["original_text"], role="original_clause"),
            dict(entry["erratum"], role="published_erratum"),
        ],
        "replacements": entry["replacements"],
    }


def test_1983_supplement_official_errata_and_line_wrapped_replacement():
    entries = json.loads((WORKER / "c825-c835-c839-official-errata-proposals.json").read_text(
        encoding="utf-8"))["official_errata_witnesses"]
    assert len(entries) == 4
    for entry in entries:
        assert verify_composite_aas_witness(
            historical_witness(entry), entry["composed_corrected_text"], PDF
        )
    p4 = next(entry for entry in entries if entry["canon"] == 835 and entry["provision"] == "p4")
    assert p4["archive_matches_composed"]
    assert "euchari-" in p4["erratum"]["text"]
    assert p4["replacements"][0]["replacement_to"] not in p4["erratum"]["text"]


def test_c839_multi_fragment_composition_guards_both_exact_replacements():
    proposal = json.loads((WORKER / "c839p1-source-correction-proposal.json").read_text(encoding="utf-8"))
    witness = proposal["controlling_witness_coordinates"]
    latin = proposal["controlling_witness_latin_text"]
    assert verify_composite_aas_witness(witness, latin, PDF)
    assert len(witness["replacements"]) == 2
    assert "..." in witness["slices"][1]["text"]
    swapped = copy.deepcopy(witness)
    swapped["replacements"].reverse()
    assert not verify_composite_aas_witness(swapped, latin, PDF)
    omitted = copy.deepcopy(witness)
    omitted["replacements"].pop()
    assert not verify_composite_aas_witness(omitted, latin, PDF)
    altered = copy.deepcopy(witness)
    altered["replacements"][1]["replacement_to"] = "veritate, sive paenitentiae vel caritatis"
    altered_latin = latin.replace("paenitentiae et caritatis", "paenitentiae vel caritatis")
    altered["clause_text_sha256"] = hashlib.sha256(altered_latin.encode()).hexdigest()
    assert not verify_composite_aas_witness(altered, altered_latin, PDF)
