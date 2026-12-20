"""Freeze 30 source-derived questions for existing Stage 7 bridge endpoints."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Each expected result concerns a specified route or duty, not the complete
# authorization or legal status of the act. Facts are synthetic and same-event.
FAMILIES = {
    "bishop_support": {
        "canons": [1261, 222],
        "question": "Do both the bishop's admonition duty and the faithful person's Church-support duty arise in this pastoral context?",
        "reading": "C.1261 §2 imposes admonition and urging on the diocesan bishop. C.222 §1 imposes the support obligation on the faithful; the latter is independent of actual admonition or resources for poor assistance.",
        "inputs": ["diocesan_bishop", "faithful", "own_resources"],
        "cases": [
            ([1, 1, 1], True), ([1, 1, 0], True), ([0, 1, 1], False),
            ([1, 0, 1], False), ([0, 0, 0], False),
        ],
    },
    "finance_delegation": {
        "canons": [1278, 1276, 1279],
        "question": "Are both the specified c.1278 appointment delegation and underlying c.1279 §2 appointment-duty condition present?",
        "reading": "The diocesan bishop may entrust the named appointment function to the finance officer; the underlying appointment duty concerns a subject public juridic person lacking its own administrators.",
        "inputs": ["diocesan_bishop", "finance_officer", "appointment_entrusted", "subject_public_person", "no_own_administrators"],
        "cases": [
            ([1, 1, 1, 1, 1], True), ([1, 1, 1, 1, 0], False),
            ([1, 1, 1, 0, 1], False), ([1, 1, 0, 1, 1], False),
            ([0, 1, 1, 1, 1], False),
        ],
    },
    "trust_execution": {
        "canons": [1302, 1301],
        "question": "Are the ordinary's safeguarding and execution-oversight duties triggered for the identified pious trust?",
        "reading": "C.1302 §2 assigns both duties; c.1301 §2 provides the oversight norm. An ordinary lacking competence over that trust has neither duty on that basis. A nontrust disposition may have other c.1301 duties, outside this particular route.",
        "inputs": ["competent_ordinary", "pious_trust", "already_safeguarded"],
        "cases": [
            ([1, 1, 0], True), ([1, 1, 1], True), ([0, 1, 0], False),
            ([1, 0, 0], False), ([0, 1, 1], False),
        ],
    },
    "lay_preaching": {
        "canons": [766, 767],
        "question": "Is the narrow lay preaching permission route available on the specified facts?",
        "reading": "C.766 allows lay preaching in a church or oratory when necessity or advantage supports permission under conference prescripts. C.767 §1 reserves the homily to priest or deacon. Assume the stated permission concerns this event and is otherwise adequate.",
        "inputs": ["lay_person", "church_or_oratory", "necessity_or_advantage", "conference_norms", "permission", "homily"],
        "cases": [
            ([1, 1, 1, 1, 1, 0], True), ([1, 1, 1, 1, 1, 1], False),
            ([1, 1, 0, 1, 1, 0], False), ([1, 1, 1, 0, 1, 0], False),
            ([1, 1, 1, 1, 0, 0], False),
        ],
    },
    "extended_mandate": {
        "canons": [818, 812],
        "question": "Is the c.812 theology mandate obligation triggered specifically on the facts of the c.818 extension route?",
        "reading": "C.818 extends the named norms to ecclesiastical universities and faculties; c.812 requires the mandate for teaching theological disciplines. Holding a mandate fulfills a duty without removing its normative trigger. Other institutes can be within c.812 independently of c.818.",
        "inputs": ["ecclesiastical_university_or_faculty", "teaches_theology", "has_mandate"],
        "cases": [
            ([1, 1, 1], True), ([1, 1, 0], True), ([1, 0, 0], False),
            ([0, 1, 0], False), ([0, 0, 1], False),
        ],
    },
    "confirmation_record": {
        "canons": [895, 535],
        "question": "Do the notice and baptism-register entry obligations arise for this identified conferral and baptism parish?",
        "reading": "C.895 requires the pastor to notify the baptism pastor of the conferral so the notation is made under c.535 §2. Confirmation recording in a separate register and present availability of a baptism register concern performance. Their absence does not by itself cancel the duties.",
        "inputs": ["confirmation_conferred", "confirmation_recorded", "baptism_parish_identified", "baptism_register_available"],
        "cases": [
            ([1, 1, 1, 1], True), ([1, 0, 1, 1], True),
            ([1, 1, 1, 0], True), ([0, 0, 1, 1], False),
            ([1, 0, 1, 0], True),
        ],
    },
}


def main():
    rows = []
    for name, family in FAMILIES.items():
        for index, (bits, expected) in enumerate(family["cases"], 1):
            rows.append({
                "id": f"BRIDGE-{name}-{index}", "family": name,
                "canons": family["canons"], "question": family["question"],
                "source_reading": family["reading"],
                "facts": dict(zip(family["inputs"], map(bool, bits), strict=True)),
                "expected": expected,
                "source_version_applicability": "assumed for this synthetic same-object scenario",
                "qualified_canonical_review": False,
            })
    assert len(rows) == 30
    path = HERE / "bridge-scenario-expectations.json"
    if path.exists():
        assert json.loads(path.read_text(encoding="utf-8")) == rows
    else:
        path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
