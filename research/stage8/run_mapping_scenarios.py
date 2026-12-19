"""Deterministic assumed valuations for every accepted source mapping.

This checks the typed IR evaluator against Z3 with complete synthetic evidence.
It does not validate Lean/source/legal semantics or independence of opaque atoms.
Lean correspondence is a separate prerequisite. No assignment is promoted to a
canonical or factual premise. Sampling limits are explicit in the output.
"""
from __future__ import annotations

import hashlib
import json
from itertools import product
from collections import Counter, defaultdict
from pathlib import Path

try:
    from . import engine
except ImportError:
    import engine

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def evaluate(node, values):
    """Independent concrete evaluator; deliberately does not call Z3."""
    if isinstance(node, (bool, int)):
        return node
    if not isinstance(node, dict) or len(node) != 1:
        raise ValueError("malformed IR expression")
    op, args = next(iter(node.items()))
    if op == "var":
        return values[args]
    xs = [evaluate(x, values) for x in args]
    if op == "and": return all(xs)
    if op == "or": return any(xs)
    if op == "not": return not xs[0]
    if op == "implies": return not xs[0] or xs[1]
    if op in {"iff", "eq"}: return xs[0] == xs[1]
    if op == "lt": return xs[0] < xs[1]
    if op == "le": return xs[0] <= xs[1]
    if op == "gt": return xs[0] > xs[1]
    if op == "ge": return xs[0] >= xs[1]
    if op == "add": return xs[0] + xs[1]
    if op == "mul": return xs[0] * xs[1]
    raise ValueError(f"no independent evaluator for {op}")


def valuations(mapping):
    specs = mapping["solver_variables"]
    names = sorted(specs)
    candidates = []
    for seed in range(4):
        values = {}
        for i, name in enumerate(names):
            kind = specs[name]["type"]
            if kind == "bool":
                values[name] = bool(seed) if seed < 2 else bool((i + seed) % 2)
            elif kind == "nat":
                values[name] = [0, 1, 2, 3][seed]
            else:
                raise ValueError(f"mapping scenario generator does not support {kind}")
        candidates.append((f"valuation-{seed}", values))
    if ("proposition_conditional" in mapping.get("logical_features", []) and
            len(names) <= 10 and all(specs[name]["type"] == "bool" for name in names)):
        for bits in product([False, True], repeat=len(names)):
            candidates.append(("conditional-truth-table:" + "".join("1" if bit else "0" for bit in bits),
                               dict(zip(names, bits))))
    constants = set()
    def collect(node):
        if isinstance(node, bool): return
        if isinstance(node, int): constants.add(node)
        elif isinstance(node, dict):
            for value in node.values(): collect(value)
        elif isinstance(node, list):
            for value in node: collect(value)
    collect(mapping["formula"])
    # Bounded threshold sampling, not exhaustive arithmetic or Boolean search.
    boundaries = sorted({max(0, n + delta) for n in constants for delta in [-1, 0, 1]})[:12]
    for name in names:
        if specs[name]["type"] == "nat":
            for value in boundaries:
                candidates.append((f"boundary:{name}:{value}", {**candidates[1][1], name: value}))
    seen = set()
    for label, values in candidates:
        key = json.dumps(values, sort_keys=True)
        if key not in seen:
            seen.add(key)
            yield label, values


def run():
    path = RESULTS / "definition-mappings.json"
    raw = path.read_bytes()
    artifact = json.loads(raw)
    rows, totals = [], Counter()
    books = defaultdict(Counter)
    for mapping in artifact["definition_mappings"]:
        if mapping.get("proof_correspondence") != "lean_kernel_verified":
            raise ValueError("scenario sweep requires compiled Lean correspondence")
        cases = []
        for label, values in valuations(mapping):
            truth = evaluate(mapping["formula"], values)
            if not isinstance(truth, bool):
                raise ValueError("mapping root is not Boolean")
            evidence = [{"id": name, "status": "assumed",
                "formula": {"eq": [{"var": name}, value]},
                "provenance": "generated synthetic valuation; no factual or canonical evidence"}
                for name, value in sorted(values.items())]
            scenario = {"id": mapping["mapping_id"] + ":" + label,
                "variables": mapping["solver_variables"], "evidence": evidence, "rules": []}
            result = engine.solve(scenario, mapping["formula"])
            expected = "sat" if truth else "unsat"
            actual = result["query"]["satisfiable"]
            opposite = result["query"]["negation_satisfiable"]
            passed = (result["solver_status"] == "sat" and actual == expected and
                      opposite == ("unsat" if truth else "sat"))
            case = {"id": label, "assumed_values": values, "concrete_formula_value": truth,
                "formula_satisfiable": actual, "negation_satisfiable": opposite,
                "passed": passed}
            cases.append(case)
            totals["cases"] += 1
            totals[actual] += 1
            totals["passed" if passed else "failed"] += 1
        row = {"mapping_id": mapping["mapping_id"], "declaration": mapping["declaration"],
            "role": mapping["role"], "books": sorted({r["book"] for r in mapping["provision_refs"]}),
            "exhaustive_boolean_conditional": "proposition_conditional" in mapping.get("logical_features", []) and
                len(mapping["solver_variables"]) <= 10 and all(spec["type"] == "bool" for spec in mapping["solver_variables"].values()),
            "cases": cases}
        rows.append(row)
        for book in row["books"]:
            books[str(book)]["mappings"] += 1
            books[str(book)]["cases"] += len(cases)
            books[str(book)]["failed"] += sum(not c["passed"] for c in cases)
    out = {"method": "concrete Python IR evaluation compared to Z3 under complete assumed valuations",
        "mapping_artifact_sha256": hashlib.sha256(raw).hexdigest(),
        "distinct_mappings": len(rows), "summary": dict(totals),
        "per_book": {k: dict(v) for k, v in sorted(books.items())},
        "limitations": ["synthetic assignments may be unrealizable in Lean or the legal world",
            "all formula evidence is assumed; no legislative certification or legal validation",
            "four Boolean patterns and bounded Nat threshold samples for general rules; exhaustive Boolean valuations only for conditional mappings with at most ten Boolean variables",
            "this checks the solver encoding against the IR, not the Lean-to-IR abstraction",
            "a true instantiated implication may have a false antecedent; no rule activation inferred"],
        "records": rows}
    (RESULTS / "mapping-scenario-checks.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    if totals["failed"]:
        raise AssertionError(f"{totals['failed']} IR/Z3 scenario discrepancies; inspect mapping-scenario-checks.json")
    return out


if __name__ == "__main__":
    result = run()
    print(json.dumps({k: v for k, v in result.items() if k != "records"}, indent=2))
