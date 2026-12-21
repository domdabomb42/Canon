"""Scoped amendment reconciliation; not a certified consolidation."""

import json
import hashlib
from pathlib import Path
from subdivisions import split_clauses
from edition_registry import normalize
from edition_registry import split_registered_witness

ROOT = Path(__file__).resolve().parents[1]

def load(path):
    return json.loads(
        (ROOT / path).read_text(encoding="utf-8")
    )

corpus = load("data/processed/corpus.json")
versions = load("data/processed/provision_versions.json")
results = load("results/provision_versions.json")
registry = load("data/editions/registry.json")

expected = {
    1308: {"p1", "p2", "p3", "p4"},
    1310: {"p1", "p2"},
    1675: {"main"},
    1677: {"p1", "p1i1", "p1i2", "p2"},
    1684: {"main", "maini1", "maini2", "maini3"}
}

selected = {
    q["selected_version"]
    for q in results["queries"]
    if q["status"] == "unique_recorded_version"
}

report = []

for c in corpus["canons"]:
    n = int(c["id"])
    if n not in expected:
        continue

    matches = [
        v for v in versions
        if v["target"]["canon"] == n
        and v["target"]["paragraph"] is None
        and v["id"] in selected
    ]

    assert len(matches) == 1, (
        "Missing or ambiguous amendment version", n
    )

    version = matches[0]
    witnesses = {
        w["language"]: w for w in version["witnesses"]
    }

    parsed = {}

    for lang, witness in witnesses.items():
        parts = split_clauses(witness["text"])
        parsed[lang] = {q["id"]: q["text"] for q in parts}

        assert len(parts) == len(parsed[lang])
        assert set(parsed[lang]) == expected[n], (
            n, lang, list(parsed[lang])
        )

    original = {q["id"] for q in c["clauses"]}

    clauses = []

    for provision in sorted(expected[n]):
        lt = parsed.get("la", {}).get(provision)
        et = parsed.get("en", {}).get(provision)

        clauses.append({
            "id": provision,
            "latin_text": lt,
            "english_text": et,
            "alignment_status":
                "registered_amendment_bilingual_unreviewed"
                if lt and et else
                "registered_amendment_english_only",
            "source_version_id": version["id"],
            "source_version_certified": False,
            "latin_source_url":
                registry["sources"][
                    witnesses["la"]["source_id"]
                ]["url"] if "la" in witnesses else None,
            "english_source_url":
                registry["sources"][
                    witnesses["en"]["source_id"]
                ]["url"] if "en" in witnesses else None
        })

    c["clauses"] = clauses

    report.append({
        "canon": n,
        "selected_version": version["id"],
        "original_provision_ids": sorted(original),
        "replacement_provision_ids": sorted(expected[n]),
        "excluded_historical_ids": sorted(original - expected[n]),
        "law_in_force_certified": False
    })

    print(n, version["id"], sorted(expected[n]))

# Create a separate provision inventory, not a replacement corpus.
for c in corpus['canons']:
    n = int(c['id'])
    candidates = [v for v in versions if v['target']['canon'] == n
                  and v['target']['paragraph'] is None and v['id'] in selected]
    comparison_only = False
    if n == 1371 and not candidates:
        # Historical c.1371 has an unresolved 1998 effective date. Compare
        # the archived page with the specifically registered 2021 witness
        # without turning source comparison into current-law selection.
        candidates = [v for v in versions if v['id'] == 'CIC:1371:whole:pascite_gregem_dei_2021']
        comparison_only = True
    if len(candidates) != 1:
        continue
    version = candidates[0]
    parsed = {w['language']: {p['id']: p['text'] for p in split_registered_witness(w['text'], n, w['language'])}
              for w in version['witnesses']}
    for clause in c['clauses']:
        provision = clause['id']
        comparison = {}
        for language, field in (('la', 'latin_text'), ('en', 'english_text')):
            recorded = parsed.get(language, {}).get(provision)
            candidate = clause.get(field)
            if recorded is not None:
                comparison[language] = {
                    'registered_text_sha256': hashlib.sha256(recorded.encode('utf-8')).hexdigest(),
                    'candidate_matches_after_normalization':
                        normalize(candidate or '').lstrip('. ') == normalize(recorded).lstrip('. ')
                }
        clause['registered_version_comparison'] = {
            'version_id': version['id'], 'languages': comparison,
            **({'comparison_only': True, 'selection_status': 'undetermined_effective_date'}
               if comparison_only else {}),
            'legal_or_semantic_certification': False}

output = {
    "inventory_scope":
        "Five-canon text reconciliation plus registered-version comparison provenance",
    "snapshot_verified": False,
    "canons": [
        {"id": c["id"], "clauses": c["clauses"]}
        for c in corpus["canons"]
    ]
}

ledger = load("review/provision-ledger.json")

a = {(r["canon"], r["provision"]) for r in ledger}
b = {
    (int(c["id"]), q["id"])
    for c in output["canons"]
    for q in c["clauses"]
}

print("Candidate provisions:", len(a))
print("Reconciled provisions:", len(b))
print("Matching provisions:", len(a & b))
print("Candidate only:", sorted(a - b))
print("Reconciled only:", sorted(b - a))

assert len(report) == 5
assert len(a) == len(ledger)
assert a == b
assert len(b) == len(ledger)
assert all(
    r["source_linkage_status"].startswith("explicit_")
    for r in ledger
)

path = ROOT / "data/processed/reconciled-candidate-inventory.json"
path.write_text(
    json.dumps(output, indent=2, ensure_ascii=False),
    encoding="utf-8"
)

path = ROOT / "review/amendment-reconciliation-summary.json"
path.write_text(
    json.dumps(report, indent=2) + "\n",
    encoding="utf-8"
)

print("PROVISION ID RECONCILIATION PASSED")
