import json
from pathlib import Path
from collections import Counter, defaultdict

OUT = Path("review/stage2")

def load(path):
    return json.loads(
        Path(path).read_text(encoding="utf-8-sig")
    )

def save(name, data):
    (OUT / name).write_text(
        json.dumps(data, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8"
    )

inventory = load("review/stage1/declaration-inventory.json")
rules = load("review/stage1/rule-inventory.json")
raw = load(OUT / "lean-constant-dependencies.json")

declarations = {d["name"]: d for d in inventory}
rule_names = {r["name"] for r in rules}

membership = defaultdict(set)

for d in inventory:
    for p in d["source_provisions"]:
        membership[d["name"]].add(int(p["canon"]))

    for f in d["legacy_fragments"]:
        membership[d["name"]].add(int(f["canon"]))

for r in rules:
    membership[r["name"]].add(r["canon"])

    for t in r["named_theorems"]:
        membership[t["name"]].add(r["canon"])

assert len(raw) == len(declarations)
assert {r["name"] for r in raw} == set(declarations)

edge_types = defaultdict(set)
boundary = defaultdict(set)
external = Counter()
unavailable = []

for row in raw:
    source = row["name"]

    if not row["value_available"]:
        unavailable.append(source)

    for field, kind in [
        ("type_dependencies", "type"),
        ("value_dependencies", "value")
    ]:
        for target in set(row[field]):

            if source == target:
                continue

            if target in declarations:
                edge_types[source, target].add(kind)

            elif target.startswith("CanonLaw."):
                boundary[source, target].add(kind)

            else:
                external[target] += 1

edges = []
cross_canon = []

for (source, target), kinds in sorted(edge_types.items()):

    a = membership[source]
    b = membership[target]

    cross = bool(a and b and a.isdisjoint(b))

    record = {
        "source": source,
        "target": target,
        "dependency_kinds": sorted(kinds),
        "source_kind": declarations[source]["kind"],
        "target_kind": declarations[target]["kind"],
        "source_canons": sorted(a),
        "target_canons": sorted(b),
        "cross_canon": cross,
        "both_generated_candidate_rules": (
            source in rule_names and target in rule_names
        ),
        "observed_in_elaborated_lean": True,
        "legal_semantics_verified": False
    }

    edges.append(record)

    if cross:
        cross_canon.append(record)

boundary_records = [
    {
        "source": s,
        "target": t,
        "dependency_kinds": sorted(kinds)
    }
    for (s, t), kinds in sorted(boundary.items())
]

save("lean-declaration-edges.json", edges)
save("lean-cross-canon-edges.json", cross_canon)
save("lean-project-boundary-dependencies.json", boundary_records)
save("lean-unavailable-values.json", unavailable)

save("lean-external-constants.json", [
    {"constant": name, "occurrences": count}
    for name, count in external.most_common()
])

summary = {
    "audited_declarations": len(declarations),
    "inspected_declarations": len(raw),
    "direct_audited_declaration_edges": len(edges),
    "cross_canon_declaration_edges": len(cross_canon),
    "cross_canon_definition_to_definition_edges": sum(
        r["source_kind"] in {"def", "abbrev", "opaque"}
        and r["target_kind"] in {"def", "abbrev", "opaque"}
        for r in cross_canon
    ),
    "generated_rule_to_generated_rule_edges": sum(
        r["both_generated_candidate_rules"]
        for r in edges
    ),
    "cross_canon_generated_rule_edges": sum(
        r["both_generated_candidate_rules"]
        for r in cross_canon
    ),
    "project_boundary_dependencies": len(boundary_records),
    "unique_external_constants": len(external),
    "declarations_without_available_value": len(unavailable),
    "semantic_correctness_certified": False
}

save("lean-dependency-summary.json", summary)

print(json.dumps(summary, indent=2))

print("\nMOST REFERENCED PROJECT DECLARATIONS")

incoming = Counter(r["target"] for r in edges)

for name, count in incoming.most_common(20):
    print(count, name)

print("\nCROSS-CANON LEAN DEPENDENCIES")

for row in cross_canon[:20]:
    print(row["source"], "->", row["target"])

print("\nSTAGE 2C COMPLETE")

