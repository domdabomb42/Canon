"""Stage 2A: version-aware textual and candidate dependency inventory."""

import json
import csv
import sys
import hashlib

from pathlib import Path
from collections import defaultdict, Counter

from citations import refs
from analyze import components

sys.setrecursionlimit(20000)

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review" / "stage2"
OUT.mkdir(parents=True, exist_ok=True)


def load(path):
    return json.loads(
        (ROOT / path).read_text(encoding="utf-8-sig")
    )


def save(name, value):
    (OUT / name).write_text(
        json.dumps(value, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8"
    )


def csv_save(name, rows, fields):
    with (OUT / name).open(
        "w", encoding="utf-8-sig", newline=""
    ) as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()

        for row in rows:
            writer.writerow({
                k: (
                    json.dumps(row.get(k), ensure_ascii=False)
                    if isinstance(row.get(k), (list, dict))
                    else row.get(k)
                )
                for k in fields
            })


def fingerprint(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


rules = load("review/stage1/rule-inventory.json")
inputs = load("review/stage1/input-inventory.json")
inventory = load(
    "data/processed/reconciled-candidate-inventory.json"
)
versions = load("data/processed/provision_versions.json")
registry = load("data/editions/registry.json")
unified = load("results/unified_formalization_registry.json")

canon_ids = {
    int(c["id"]) for c in inventory["canons"]
}

assert canon_ids == set(range(1, 1753))

provisions = {
    (int(c["id"]), p["id"]): p
    for c in inventory["canons"]
    for p in c["clauses"]
}

assert len(provisions) == 3442

sources = {
    (int(p["canon"]), p["provision"]): p["source"]
    for p in unified["provisions"]
}

mentions = []


def add_mentions(n, provision, text, lang, layer,
                 version_id=None, source_url=None,
                 version_target=None, effective_date=None):

    if not text:
        return

    for ref in refs(text):

        target = ref.get("target")

        target = (
            int(target)
            if str(target).isdigit() else None
        )

        if ref["parse_status"] != "parsed":
            status = "unresolved_syntax"

        elif target not in canon_ids:
            status = "target_not_in_candidate_code"

        else:
            status = "canon_exists"

        target_provisions = []

        if status == "canon_exists":

            para = ref.get("paragraph")
            item = ref.get("item")

            available = [
                p for c, p in provisions if c == target
            ]

            if para and item:
                expected = f"p{para}i{item}"

                target_provisions = [
                    p for p in available if p == expected
                ]

            elif para:
                prefix = f"p{para}"

                target_provisions = [
                    p for p in available
                    if p == prefix or p.startswith(prefix + "i")
                ]

            elif item:
                target_provisions = [
                    p for p in available
                    if p.endswith(f"i{item}")
                ]

            else:
                target_provisions = available

            if not target_provisions:
                status = "subdivision_not_found_in_candidate_inventory"

        mentions.append({
            "source_canon": n,
            "source_provision": provision,
            "source_layer": layer,
            "source_version_id": version_id,
            "source_version_target": version_target,
            "effective_date": effective_date,
            "source_url": source_url,
            "source_text_sha256": fingerprint(text),
            "language": lang,
            "target_canon": target,
            "target_paragraph": ref.get("paragraph"),
            "target_item": ref.get("item"),
            "candidate_target_provisions": target_provisions,
            "surface": ref["surface"],
            "source_span": ref["source_span"],
            "parse_status": ref["parse_status"],
            "target_status": status,
            "semantic_dependency_verified": False,
            "law_in_force_certified": False
        })


# Layer 1: candidate provision texts.

for (n, p), row in sorted(provisions.items()):

    for lang, field in [
        ("la", "latin_text"),
        ("en", "english_text")
    ]:

        add_mentions(
            n, p, row.get(field), lang,
            "candidate_provision_text",
            version_id=row.get("source_version_id"),
            source_url=sources[n, p].get(
                "latin_url" if lang == "la" else "english_url"
            )
        )


# Layer 2: registered legislative versions, preserved separately.

for version in versions:

    target = version["target"]
    n = int(target["canon"])

    for witness in version["witnesses"]:

        add_mentions(
            n, None,
            witness["text"],
            witness["language"],
            "registered_legislative_witness",
            version_id=version["id"],
            source_url=registry["sources"][
                witness["source_id"]
            ]["url"],
            version_target=target,
            effective_date=version.get("effective_date")
        )


# Construct separate canon-level graphs.
# Edge direction: referring canon -> referenced canon.

def graph_report(layer):

    graph = {
        str(n): set() for n in sorted(canon_ids)
    }

    for r in mentions:

        if r["source_layer"] != layer:
            continue

        if r["parse_status"] != "parsed":
            continue

        if r["target_canon"] not in canon_ids:
            continue

        graph[str(r["source_canon"])].add(
            str(r["target_canon"])
        )

    incoming = Counter(
        target
        for neighbors in graph.values()
        for target in neighbors
    )

    comps = components(graph)

    cycles = [
        c for c in comps
        if len(c) > 1
        or (len(c) == 1 and c[0] in graph[c[0]])
    ]

    edges = [
        {"source": int(n), "target": int(t)}
        for n, neighbors in graph.items()
        for t in sorted(neighbors, key=int)
    ]

    nodes = [
        {
            "canon": int(n),
            "incoming_references": incoming[n],
            "outgoing_references": len(graph[n])
        }
        for n in graph
    ]

    return {
        "layer": layer,
        "nodes": nodes,
        "edges": edges,
        "strongly_connected_components": comps,
        "cyclic_components": cycles,
        "most_referenced": sorted(
            nodes,
            key=lambda r: (
                -r["incoming_references"], r["canon"]
            )
        )[:30],
        "most_referencing": sorted(
            nodes,
            key=lambda r: (
                -r["outgoing_references"], r["canon"]
            )
        )[:30],
        "semantic_cycle_proved": False
    }


candidate_graph = graph_report("candidate_provision_text")

registered_graph = graph_report(
    "registered_legislative_witness"
)


# Layer 3: possible rule-level mathematical dependencies.

rules_by_canon = defaultdict(list)

for r in rules:
    rules_by_canon[r["canon"]].append(r["name"])

mentions_by_provision = defaultdict(set)

for m in mentions:

    if m["source_layer"] != "candidate_provision_text":
        continue

    if m["parse_status"] != "parsed":
        continue

    if m["target_canon"] not in canon_ids:
        continue

    key = (
        m["source_canon"],
        m["source_provision"]
    )

    mentions_by_provision[key].add(m["target_canon"])

semantic_candidates = []

for rule in rules:

    evidence = defaultdict(set)

    for p in rule["source_provisions"]:

        key = (p["canon"], p["provision"])

        for target in mentions_by_provision[key]:

            if target != rule["canon"]:
                evidence[target].add(
                    "linked_provision_explicit_reference"
                )

    for target in rule["identifier_canon_hints"]:

        if target != rule["canon"]:

            evidence[target].add(
                "numeric_identifier_hint"
            )

    for target, reasons in sorted(evidence.items()):

        relevant_inputs = [
            a["name"] for a in rule["inputs"]
            if str(target) in a["name"]
        ]

        semantic_candidates.append({
            "source_rule": rule["name"],
            "source_canon": rule["canon"],
            "target_canon": target,
            "evidence": sorted(reasons),
            "potentially_related_inputs": relevant_inputs,
            "candidate_target_rules": rules_by_canon[target],
            "selected_target_rule": None,
            "legal_relationship": None,
            "semantic_dependency_verified": False
        })


# Track common input vocabulary without equating legal meanings.

input_groups = defaultdict(list)

for entry in inputs:

    key = (entry["input"], entry["type"])

    input_groups[key].append({
        "rule": entry["rule"],
        "canon": entry["canon"]
    })

shared_cross_canon_inputs = [
    {
        "input": key[0],
        "type": key[1],
        "occurrences": len(records),
        "distinct_canons": len({
            r["canon"] for r in records
        }),
        "uses": records,
        "semantic_equivalence_established": False
    }
    for key, records in input_groups.items()
    if len({r["canon"] for r in records}) > 1
]

shared_cross_canon_inputs.sort(
    key=lambda r: (-r["distinct_canons"], r["input"])
)

save("textual-reference-mentions.json", mentions)
save("candidate-canon-graph.json", candidate_graph)
save("registered-version-canon-graph.json", registered_graph)
save("semantic-dependency-candidates.json", semantic_candidates)
save("shared-cross-canon-inputs.json", shared_cross_canon_inputs)

save(
    "external-legal-mentions.json",
    load("results/external_mentions.json")
)

csv_save(
    "semantic-dependency-candidates.csv",
    semantic_candidates,
    [
        "source_rule", "source_canon", "target_canon",
        "evidence", "potentially_related_inputs",
        "candidate_target_rules",
        "semantic_dependency_verified"
    ]
)


# Graphviz visualization of candidate textual references.

lines = [
    "digraph CanonDependencies {",
    "  rankdir=LR;"
]

for n in sorted(canon_ids):
    lines.append(f'  "{n}";')

for edge in candidate_graph["edges"]:
    lines.append(
        '  "{}" -> "{}";'.format(
            edge["source"], edge["target"]
        )
    )

lines.append("}")

(OUT / "canon-dependencies.dot").write_text(
    "\n".join(lines) + "\n",
    encoding="utf-8"
)

summary = {
    "stage": 2,
    "canon_nodes": len(canon_ids),
    "candidate_provisions": len(provisions),
    "registered_versions_examined": len(versions),
    "textual_reference_mentions": len(mentions),
    "reference_mentions_by_layer": dict(Counter(
        r["source_layer"] for r in mentions
    )),
    "reference_status_counts": dict(Counter(
        r["target_status"] for r in mentions
    )),
    "candidate_textual_edges": len(
        candidate_graph["edges"]
    ),
    "candidate_textual_cyclic_components": len(
        candidate_graph["cyclic_components"]
    ),
    "registered_version_edges": len(
        registered_graph["edges"]
    ),
    "registered_version_cyclic_components": len(
        registered_graph["cyclic_components"]
    ),
    "candidate_semantic_dependencies": len(
        semantic_candidates
    ),
    "rules_with_candidate_dependencies": len({
        r["source_rule"] for r in semantic_candidates
    }),
    "shared_cross_canon_input_groups": len(
        shared_cross_canon_inputs
    ),
    "verified_semantic_dependencies": 0,
    "legal_contradictions_established": 0,
    "legislative_consolidation_certified": False
}

save("dependency-summary.json", summary)

print(json.dumps(summary, indent=2))

print("\nMOST REFERENCED CANONS")

for row in candidate_graph["most_referenced"][:15]:
    print(row)

print("\nLARGEST TEXTUAL REFERENCE CYCLES")

for group in sorted(
    candidate_graph["cyclic_components"],
    key=len,
    reverse=True
)[:10]:
    print(group)

print("\nSTAGE 2A COMPLETE")

