"""Stage 1: inventory existing mathematics without changing legal semantics."""

import ast
import csv
import hashlib
import json
import re

from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review" / "stage1"
OUT.mkdir(parents=True, exist_ok=True)


def load(path):
    return json.loads(
        (ROOT / path).read_text(encoding="utf-8-sig")
    )


def save(name, data):
    (OUT / name).write_text(
        json.dumps(data, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8"
    )


def write_csv(name, rows, fields):
    with (OUT / name).open(
        "w", encoding="utf-8-sig", newline=""
    ) as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()

        for row in rows:
            writer.writerow({
                k: (
                    json.dumps(row.get(k), ensure_ascii=False)
                    if isinstance(row.get(k), (dict, list))
                    else row.get(k)
                )
                for k in fields
            })


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def tokens(text):
    text = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", text)
    return set(re.findall(r"[a-z]+", text.lower()))


def categories(name):
    """Lexical hints only, not semantic judgments."""

    t = tokens(name)

    groups = {
        "validity": {
            "valid", "validity", "invalid", "invalidity",
            "nullity", "null", "invalidates"
        },
        "liceity": {
            "licit", "liceity", "illicit", "illiceity"
        },
        "obligation": {
            "duty", "obligation", "required", "requirement",
            "mandatory", "must", "bound"
        },
        "permission": {
            "permission", "permitted", "allowed",
            "eligible", "eligibility"
        },
        "prohibition": {
            "prohibition", "prohibited", "forbidden",
            "bar", "blocked"
        },
        "authority": {
            "authority", "competent", "competence",
            "jurisdiction", "power", "faculty"
        },
        "right": {
            "right", "entitlement", "claim"
        },
        "dispensation_or_exception": {
            "dispensation", "dispensed", "exception",
            "exemption", "derogation"
        },
        "temporal": {
            "deadline", "duration", "period", "time",
            "date", "age", "term", "years", "days"
        },
        "procedure": {
            "procedure", "notification", "petition",
            "appeal", "sentence", "decree"
        },
        "penalty": {
            "penalty", "penal", "punishment",
            "censure", "excommunication", "sanction"
        },
        "status": {
            "status", "membership", "classification",
            "office", "incardination"
        },
        "local_gate": {
            "gate", "condition", "conditions"
        }
    }

    return [
        label for label, terms in groups.items()
        if t & terms
    ] or ["unclassified"]


def canon_hints(name):
    """Possible references embedded in an identifier."""

    return sorted({
        int(n)
        for n in re.findall(r"\d+", name)
        if 1 <= int(n) <= 1752
    })


unified = load("results/unified_formalization_registry.json")
proof = load("results/proof_dependencies.json")
vectors = load("review/test-vectors.json")
triage = load("review/legislative-mapping-triage.json")

assert proof["lean_exit_code"] == 0
assert not proof["violations"]

declarations = {
    d["name"]: d for d in proof["declarations"]
}

assert len(declarations) == len(proof["declarations"])

decl_sources = defaultdict(list)
source_by_provision = {}
triage_by_provision = {}

for row in triage["rows"]:
    key = (int(row["canon"]), row["provision"])
    triage_by_provision[key] = row

for p in unified["provisions"]:
    key = (int(p["canon"]), p["provision"])

    comparison = triage_by_provision.get(key)

    link = {
        "id": p["id"],
        "canon": key[0],
        "provision": key[1],
        "source": p["source"],
        "review_note": p["formalization"]["review_note"],
        "legislative_comparison": comparison
    }

    source_by_provision[key] = link

    for d in p["formalization"]["declarations"]:
        assert d["name"] in declarations
        decl_sources[d["name"]].append(link)

legacy_by_declaration = defaultdict(list)
decl_by_file_name = defaultdict(list)

for d in declarations.values():
    short = d["name"].rsplit(".", 1)[-1]
    decl_by_file_name[(d["file"], short)].append(d["name"])

for f in unified["legacy_registry"]["fragments"]:
    for name in f["declarations"]:
        found = decl_by_file_name[(f["lean_file"], name)]
        assert len(found) == 1, (f["id"], name, found)
        legacy_by_declaration[found[0]].append(f)

fixture_counts = Counter(
    (int(v["canon"]), v["rule"]) for v in vectors
)

rule_records = []
input_records = []
input_groups = defaultdict(list)
shape_groups = defaultdict(list)
generated_names = set()
theorem_parents = defaultdict(list)
category_counts = Counter()
input_type_counts = Counter()

for group in unified["generated_semantics"]:
    n = int(group["canon"])

    defs = {
        d["name"].rsplit(".", 1)[-1]: d
        for d in group["definitions"]
    }

    thms = {
        d["name"].rsplit(".", 1)[-1]: d
        for d in group["theorems"]
    }

    assert set(defs) == {
        r["name"] for r in group["rules"]
    }

    for rule in group["rules"]:
        name = rule["name"]
        d = defs[name]
        qname = d["name"]

        assert qname in declarations
        assert qname not in generated_names

        generated_names.add(qname)

        args = rule["args"]
        expression = rule["expression"]

        tree = ast.parse(expression, mode="eval")

        variables = {
            x.id for x in ast.walk(tree)
            if isinstance(x, ast.Name)
        }

        assert variables == {
            a[0] for a in args
        }, qname

        # Syntactic shape: rename arguments by position.
        # Does not establish equivalent legal meanings.

        rename = {
            a[0]: f"arg{i}"
            for i, a in enumerate(args)
        }

        class Rename(ast.NodeTransformer):
            def visit_Name(self, node):
                return ast.copy_location(
                    ast.Name(
                        id=rename[node.id],
                        ctx=node.ctx
                    ),
                    node
                )

        normalized = Rename().visit(
            ast.parse(expression, mode="eval")
        )

        shape = json.dumps({
            "argument_types": [a[1] for a in args],
            "expression": ast.dump(
                normalized,
                include_attributes=False
            )
        }, sort_keys=True)

        shape_id = sha(shape)
        shape_groups[shape_id].append(qname)

        tags = categories(name)
        category_counts.update(tags)

        identity = (
            isinstance(tree.body, ast.Name)
            and len(args) == 1
            and args[0][1] == "Bool"
        )

        negated_identity = (
            isinstance(tree.body, ast.UnaryOp)
            and isinstance(tree.body.op, ast.Not)
            and isinstance(tree.body.operand, ast.Name)
            and len(args) == 1
            and args[0][1] == "Bool"
        )

        linked_theorems = []

        for suffix in ["_blocked", "_sufficient"]:
            if name + suffix in thms:
                theorem = thms[name + suffix]
                linked_theorems.append(theorem)

                theorem_parents[theorem["name"]].append(
                    qname
                )

        sources = decl_sources[qname]

        hints = sorted({
            h for a, _ in args
            for h in canon_hints(a)
            if h != n
        })

        record = {
            "name": qname,
            "canon": n,
            "short_name": name,
            "lean_file": d["file"],
            "line": d["line"],
            "inputs": [
                {"name": a, "type": t}
                for a, t in args
            ],
            "output_type": "Bool",
            "expression": expression,
            "lean_expression": rule["lean"],
            "intended_meaning": rule["meaning"],
            "category_hints": tags,
            "source_provisions": sources,
            "source_mapping_present": bool(sources),
            "axiom_dependencies": d["axiom_dependencies"],
            "named_theorems": linked_theorems,
            "fixture_cases": fixture_counts[n, name],
            "grid_assignments": rule["grid_assignments"],
            "positive_assignments": rule["positive_assignments"],
            "shape_id": shape_id,
            "identity_proxy": identity,
            "negated_identity_proxy": negated_identity,
            "identifier_canon_hints": hints,
            "review_status": rule.get(
                "review_status", "candidate"
            ),
            "mechanically_audited": True,
            "semantic_verification_complete": False,
            "legal_review_complete": False,
            "cross_canon_integration_complete": False
        }

        assert record["fixture_cases"] == rule["fixture_cases"]

        rule_records.append(record)

        for a, t in args:
            input_type_counts[t] += 1

            entry = {
                "rule": qname,
                "canon": n,
                "input": a,
                "type": t,
                "category_hints": categories(a),
                "identifier_canon_hints": canon_hints(a),
                "current_origin": "externally_supplied_argument",
                "semantic_origin": "requires_classification",
                "derived_from": None,
                "integration_verified": False
            }

            input_records.append(entry)
            input_groups[(a, t)].append(qname)


# All declarations covered by the existing Lean audit,
# including handwritten fragments and interaction proofs.

all_declarations = []
file_cache = {}

for name, d in sorted(declarations.items()):
    file = d["file"]

    if file not in file_cache:
        file_cache[file] = (
            (ROOT / file).read_text(encoding="utf-8-sig")
            .splitlines()
        )

    lines = file_cache[file]
    start = d["line"] - 1

    assert 0 <= start < len(lines)

    # Store the declaration header and nearby source lines.
    # This is not an elaborated Lean syntax tree.

    excerpt = "\n".join(lines[start:start + 12])

    all_declarations.append({
        **d,
        "source_excerpt": excerpt,
        "source_provisions": decl_sources[name],
        "legacy_fragments": legacy_by_declaration[name],
        "generated_rule": name in generated_names,
        "generated_theorem_for": theorem_parents[name],
        "legal_review_complete": False
    })


duplicate_shapes = [
    {
        "shape_id": key,
        "count": len(names),
        "rules": sorted(names),
        "semantic_equivalence_established": False
    }
    for key, names in shape_groups.items()
    if len(names) > 1
]

duplicate_shapes.sort(
    key=lambda x: (-x["count"], x["shape_id"])
)

shared_inputs = [
    {
        "input": name,
        "type": typ,
        "count": len(names),
        "rules": sorted(names),
        "shared_legal_meaning_established": False
    }
    for (name, typ), names in input_groups.items()
]

shared_inputs.sort(
    key=lambda x: (-x["count"], x["input"])
)

identity_rules = [
    r for r in rule_records
    if r["identity_proxy"] or r["negated_identity_proxy"]
]

unmapped_rules = [
    r for r in rule_records
    if not r["source_mapping_present"]
]

reference_hints = [
    {
        "rule": r["name"],
        "canon": r["canon"],
        "possible_referenced_canons": r["identifier_canon_hints"],
        "verified_dependency": False
    }
    for r in rule_records
    if r["identifier_canon_hints"]
]

summary = {
    "stage": 1,
    "audited_declarations": len(all_declarations),
    "audited_theorems": sum(
        d["kind"] in {"theorem", "lemma"}
        for d in all_declarations
    ),
    "generated_candidate_rules": len(rule_records),
    "generated_candidate_theorems": sum(
        len(r["named_theorems"]) for r in rule_records
    ),
    "mapped_provisions": len(source_by_provision),
    "rules_without_explicit_provision_mapping": len(unmapped_rules),
    "legacy_fragments": len(
        unified["legacy_registry"]["fragments"]
    ),
    "total_input_occurrences": len(input_records),
    "unique_input_name_type_pairs": len(shared_inputs),
    "input_types": dict(input_type_counts),
    "repeated_input_name_type_pairs": sum(
        x["count"] > 1 for x in shared_inputs
    ),
    "identity_or_negated_identity_rules": len(identity_rules),
    "distinct_expression_shapes": len(shape_groups),
    "repeated_expression_shape_groups": len(duplicate_shapes),
    "rules_with_identifier_reference_hints": len(reference_hints),
    "fixture_cases": len(vectors),
    "category_hint_counts": dict(category_counts),
    "semantic_classification_complete": False,
    "legal_certification_complete": False
}

assert len(rule_records) == unified["metrics"][
    "generated_candidate_definitions"
]

assert len(source_by_provision) == unified["metrics"][
    "candidate_provisions"
]

assert len(all_declarations) == proof["declaration_count"]

assert summary["generated_candidate_theorems"] == unified["metrics"][
    "generated_candidate_theorems"
]

save("summary.json", summary)
save("rule-inventory.json", rule_records)
save("declaration-inventory.json", all_declarations)
save("input-inventory.json", input_records)
save("shared-input-names.json", shared_inputs)
save("expression-shapes.json", duplicate_shapes)
save("identity-proxies.json", identity_rules)
save("unmapped-rules.json", unmapped_rules)
save("reference-hints.json", reference_hints)

write_csv("input-inventory.csv", input_records, [
    "rule", "canon", "input", "type",
    "category_hints", "identifier_canon_hints",
    "current_origin", "semantic_origin",
    "derived_from", "integration_verified"
])

write_csv("rule-inventory.csv", rule_records, [
    "name", "canon", "short_name", "lean_file",
    "line", "inputs", "expression",
    "intended_meaning", "category_hints",
    "fixture_cases", "identity_proxy",
    "negated_identity_proxy", "source_mapping_present",
    "review_status"
])

print(json.dumps(summary, indent=2))

print("\nMOST FREQUENT INPUT NAMES")

for row in shared_inputs[:20]:
    print(row["input"], row["type"], row["count"])

print("\nSTAGE 1 INVENTORY GENERATED")
print(OUT)

