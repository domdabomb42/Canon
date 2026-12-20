import copy
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from aas_erratum_witness import verify_composite_aas_witness  # noqa: E402


def test_c762_wrapped_official_erratum_reconstructs_exact_source():
    proposal = json.loads((ROOT / "review/audit/comprehensive-semantic/worker-2/c762-source-correction-proposal.json")
                          .read_text(encoding="utf-8"))
    witness = proposal["controlling_witness_coordinates"]
    latin = proposal["controlling_witness_latin_text"]
    pdf = ROOT / "data/editions/book6_1983_aas.pdf"
    assert witness["replacement_to"] not in witness["slices"][1]["text"]
    assert verify_composite_aas_witness(witness, latin, pdf)

    changed_word = copy.deepcopy(witness)
    changed_word["replacement_to"] = changed_word["replacement_to"].replace("quorum", "eorum")
    changed_latin = latin.replace("quorum", "eorum")
    changed_word["clause_text_sha256"] = hashlib.sha256(changed_latin.encode("utf-8")).hexdigest()
    assert not verify_composite_aas_witness(changed_word, changed_latin, pdf)

    changed_hash = copy.deepcopy(witness)
    changed_hash["slices"][1]["clause_text_sha256"] = "0" * 64
    assert not verify_composite_aas_witness(changed_hash, latin, pdf)
