"""Record source-first scenario expectations before executing the integrated model."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

# The expectations are explicit source readings. The facts identify the same
# object/event and assume the listed wording applies for a synthetic case.
FAMILIES = [
    {
        "name": "support",
        "canons": [222, 1260, 1262],
        "question": "Does this case satisfy the three specified features of the c.1262 support route (faithful person, requested contribution, conference norms observed)?",
        "reading": "The duty of the faithful under c.222 §1 and the Church's right under c.1260 are distinct from the specified manner of support in c.1262. The latter concerns requested contributions in accordance with conference norms.",
        "inputs": ["faithful", "appeal_requested", "conference_norms_observed", "church_need"],
        "cases": [
            ([True, True, True, True], True),
            ([False, True, True, True], False),
            ([True, False, True, True], False),
            ([True, True, False, True], False),
            ([True, True, True, False], True),
        ],
    },
    {
        "name": "finance",
        "canons": [494, 1276, 1278, 1279],
        "question": "Has the given optional c.1278 delegated function been placed within the finance officer's assigned functions?",
        "reading": "C.1278 permits a diocesan bishop to entrust the c.1276 §1 and c.1279 §2 functions to the finance officer in addition to the ordinary c.494 §§3–4 functions. Holding office alone supplies neither optional entrustment.",
        "inputs": ["finance_officer", "diocesan_bishop_entrusted", "is_1276_1", "is_1279_2"],
        "cases": [
            ([True, True, True, False], True),
            ([True, True, False, True], True),
            ([True, False, True, False], False),
            ([False, True, True, False], False),
            ([True, True, False, False], False),
        ],
    },
    {
        "name": "pious_trust",
        "canons": [1301, 1302],
        "question": "Is the c.1302 §2 ordinary's duty to demand safeguarding of the trust goods triggered?",
        "reading": "For property held in trust for pious purposes, the ordinary must demand safe placement and must oversee execution under c.1301. Trust safeguarding is distinct from the actual completed placement of goods and the prior notification by the trustee.",
        "inputs": ["goods_held_in_pious_trust", "competent_ordinary", "goods_already_safe", "trustee_notified"],
        "cases": [
            ([True, True, False, True], True),
            ([True, True, True, True], True),
            ([True, True, False, False], True),
            ([False, True, False, True], False),
            ([True, False, False, True], False),
        ],
    },
    {
        "name": "school_teaching",
        "canons": [804, 805],
        "question": "Are the express c.804 §2 qualities present for a school religion teacher?",
        "reading": "The local ordinary is to ensure sound doctrine, Christian-life witness, and pedagogical skill of designated teachers of religion in any school, including non-Catholic schools. C.805 separately gives appointment/approval authority and a conditioned removal right.",
        "inputs": ["correct_doctrine", "christian_life_witness", "pedagogical_skill", "catholic_school", "already_approved"],
        "cases": [
            ([True, True, True, True, True], True),
            ([True, True, True, False, False], True),
            ([False, True, True, True, True], False),
            ([True, False, True, False, True], False),
            ([True, True, False, True, True], False),
        ],
    },
    {
        "name": "university_mandate",
        "canons": [810, 812],
        "question": "Is the c.812 mandate requirement triggered by these teaching facts?",
        "reading": "Teaching theology in any higher-education institution requires a mandate from the competent ecclesiastical authority. C.810's qualification and supervision duties for Catholic universities do not limit c.812 to Catholic universities.",
        "inputs": ["teaches_theology", "higher_education_institution", "catholic_university", "has_mandate"],
        "cases": [
            ([True, True, True, True], True),
            ([True, True, False, False], True),
            ([True, True, True, False], True),
            ([False, True, True, False], False),
            ([True, False, False, False], False),
        ],
    },
    {
        "name": "confirmation_notice",
        "canons": [535, 895, 896],
        "question": "Is the minister's c.896 duty to notify the pastor of the place of confirmation triggered?",
        "reading": "If the local pastor was absent when confirmation was conferred, the minister must inform him promptly, personally or through another. C.895 also imposes the distinct notice to the pastor of the place of baptism for the c.535 §2 register notation.",
        "inputs": ["confirmation_conferred", "local_pastor_present", "baptism_pastor_notified", "notice_already_sent"],
        "cases": [
            ([True, False, False, False], True),
            ([True, False, True, False], True),
            ([True, False, False, True], True),
            ([True, True, False, False], False),
            ([False, False, False, False], False),
        ],
    },
]


def main():
    rows = []
    for family in FAMILIES:
        for index, (values, expected) in enumerate(family["cases"], 1):
            rows.append({
                "id": f"COMPREHENSIVE-{family['name']}-{index}",
                "family": family["name"],
                "canons": family["canons"],
                "question": family["question"],
                "source_reading": family["reading"],
                "facts": dict(zip(family["inputs"], values, strict=True)),
                "expected": expected,
                "source_version_applicability": "assumed synthetically for the stated source witness",
                "same_object_and_event": True,
                "qualified_canonical_review": False,
            })
    assert len(rows) == 30
    path = HERE / "scenario-expectations.json"
    if path.exists():
        assert json.loads(path.read_text(encoding="utf-8")) == rows
    else:
        path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"{len(rows)} frozen source-first scenarios: {hashlib.sha256(path.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
