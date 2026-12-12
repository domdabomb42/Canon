"""Stage 1F: reconcile unmapped rules and legacy exclusions."""

import json
from pathlib import Path
from collections import defaultdict, Counter

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review" / "stage1"


def load(path):
    return json.loads(
        (ROOT / path).read_text(encoding="utf-8-sig")
    )


rules = load("review/stage1/rule-inventory.json")
ledger = load("review/provision-ledger.json")
exclusions = load(
    "review/iv-vii-legacy-candidate-exclusions.json"
)
inventory = load(
    "data/processed/reconciled-candidate-inventory.json"
)

rule_index = {
    (r["canon"], r["short_name"]): r
    for r in rules
}

assert len(rule_index) == len(rules)

exclusion_index = defaultdict(list)

for e in exclusions:
    exclusion_index[
        (int(e["canon"]), e["legacy_rule"])
    ].append(e)

ledger_by_canon = defaultdict(list)
linked = set()

for row in ledger:
    n = int(row["canon"])
    ledger_by_canon[n].append(row)

    for name in row["candidate_rules"]:
        linked.add((n, name))

source_index = {
    (int(c["id"]), p["id"]): p
    for c in inventory["canons"]
    for p in c["clauses"]
}

records = []

for key, rule in sorted(rule_index.items()):

    n, name = key
    excluded = exclusion_index.get(key, [])
    mapped = key in linked

    assert mapped == rule["source_mapping_present"]

    if mapped and not excluded:
        continue

    if not mapped and excluded:
        status = "documented_legacy_exclusion"

    elif mapped and excluded:
        status = "exclusion_mapping_conflict"

    else:
        status = "unmapped_requires_semantic_review"

    provisions = []

    for row in ledger_by_canon[n]:

        p = row["provision"]
        source = source_index[n, p]

        provisions.append({
            "provision": p,
            "latin_text": source.get("latin_text"),
            "english_text": source.get("english_text"),
            "currently_linked_rules": row["candidate_rules"],
            "existing_review_note": row["review_note"],
            "proposed_new_mapping": None
        })

    records.append({
        "canon": n,
        "rule": name,
        "qualified_name": rule["name"],
        "lean_file": rule["lean_file"],
        "expression": rule["expression"],
        "intended_meaning": rule["intended_meaning"],
        "identity_proxy": rule["identity_proxy"],
        "category_hints": rule["category_hints"],
        "status": status,
        "legacy_exclusion_records": excluded,
        "existing_source_links": [
            x["id"] for x in rule["source_provisions"]
        ],
        "same_canon_provisions_for_review": provisions,
        "semantic_review_complete": False,
        "legal_review_complete": False,
        "mapping_changed": False
    })

stale_exclusions = [
    e for e in exclusions
    if (int(e["canon"]), e["legacy_rule"])
    not in rule_index
]

counts = Counter(r["status"] for r in records)

unmapped_count = sum(
    not r["source_mapping_present"] for r in rules
)

assert unmapped_count == (
    counts["documented_legacy_exclusion"]
    + counts["unmapped_requires_semantic_review"]
)

summary = {
    "generated_rules": len(rules),
    "mapped_rules": len(rules) - unmapped_count,
    "unmapped_rules": unmapped_count,
    "documented_legacy_exclusions":
        counts["documented_legacy_exclusion"],
    "unmapped_requires_semantic_review":
        counts["unmapped_requires_semantic_review"],
    "exclusion_mapping_conflicts":
        counts["exclusion_mapping_conflict"],
    "exclusion_records_without_generated_rule":
        len(stale_exclusions),
    "mechanical_inventory_complete": True,
    "semantic_reconciliation_complete": False,
    "lean_definitions_modified": 0,
    "provision_mappings_modified": 0
}

(OUT / "mapping-review-queue.json").write_text(
    json.dumps({
        "summary": summary,
        "records": records,
        "stale_exclusions": stale_exclusions
    }, indent=2, ensure_ascii=False) + "\n",
    encoding="utf-8"
)

print(json.dumps(summary, indent=2))

print("\nEXCLUSION MAPPING CONFLICTS")

for r in records:
    if r["status"] == "exclusion_mapping_conflict":
        print(r["canon"], r["rule"])

print("\nEXCLUSION RECORDS WITHOUT GENERATED RULE")

for e in stale_exclusions:
    print(e["canon"], e["legacy_rule"])

print("\nSTAGE 1 MECHANICAL RECONCILIATION COMPLETE")

