import json
import re
from pathlib import Path

import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import exact_span, pinned_page

WITNESS_SHA = "7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688"
CLAUSE_TEXTS = {
    "CIC:1572:maini4@archive-unspanned": (
        "4 utrum testimonii contestes habeat, aliisve probationis elementis confirmetur necne.",
        53981, 54066, "effb50eb8c53105fd33a0034b00835e73619d4a458ddc41128c813ae56ab199e",
    ),
    "CIC:1622:maini6@archive-unspanned": (
        "6 lata est contra partem legitime absentem, iuxta can. 1593, " + chr(0xA7) + " 2.",
        71208, 71273, "80fcbce7910e47336ab47a7ea8227caae2cc00ed5ccba58215f4e7f9ccb22399",
    ),
}
DECLARATIONS = {
    "CIC:1572:maini4@archive-unspanned": [
        "canon1572Item4ReviewComplies", "canon1572Item4EvaluationOmission",
        "canon1572Item4_compliance_iff_no_evaluation_or_factor_considered",
        "canon1572Item4_omitted_factors_fail_review",
        "canon1572Item4_no_evaluation_has_no_omission",
    ],
    "CIC:1622:maini6@archive-unspanned": [
        "canon1622Item6NullityGround", "canon1622Item6_ground_requires_both_facts",
        "canon1622Item6_no_sentence_against_party_no_ground",
        "canon1622Item6_no_legitimate_absence_no_ground",
    ],
}


def test_unspanned_rows_recover_unique_exact_hash_checked_source_spans():
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    for text, start, end, clause_hash in CLAUSE_TEXTS.values():
        assert page.count(text) == 1
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (start, end, clause_hash)


def test_each_recovered_id_maps_to_substantive_supplement_declarations():
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    for declarations in DECLARATIONS.values():
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem)\s+{re.escape(declaration)}\b", module)
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", module)
