"""Stage 8 typed, conservative constraint analysis.

Only the documented JSON IR is translated.  This module does not parse Lean
source or infer rules from names, missing proofs, source prose, or citations.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

try:
    import z3
except ImportError:  # pragma: no cover - exercised in minimal installations
    z3 = None


SUPPORTED_OPS = {"and", "or", "not", "implies", "iff", "eq", "ne",
                 "lt", "le", "gt", "ge", "add", "sub", "mul", "ite"}
EVIDENCE = {"established", "assumed", "unknown", "external", "interpretation"}


class Unsupported(ValueError):
    pass


@dataclass
class Context:
    variables: dict[str, Any]
    evidence: dict[str, dict]
    definitions: dict[str, Any]


def _require_z3():
    if z3 is None:
        raise RuntimeError("Z3 unavailable: install z3-solver; no result was computed")


def _var_types(scenario: dict) -> dict[str, dict]:
    variables = scenario.get("variables")
    if not isinstance(variables, dict):
        raise ValueError("scenario.variables must be an object")
    for name, spec in variables.items():
        if not isinstance(spec, dict) or spec.get("type") not in {"bool", "int", "nat", "enum"}:
            raise Unsupported(f"{name}: variable type must be bool, int, nat, or enum")
        if spec["type"] == "enum" and (not spec.get("values") or
                                           len(set(spec["values"])) != len(spec["values"])):
            raise ValueError(f"{name}: enum needs distinct values")
    return variables


def _declare(scenario: dict) -> Context:
    _require_z3()
    specs = _var_types(scenario)
    env, evidence = {}, {}
    for name, spec in specs.items():
        kind = spec["type"]
        env[name] = z3.Bool(name) if kind == "bool" else z3.Int(name)
        if kind == "nat":
            evidence[f"$domain:{name}"] = env[name] >= 0
        if kind == "enum":
            vals = spec["values"]
            # Integer tags keep the supported fragment quantifier-free.
            evidence[f"$domain:{name}"] = z3.And(env[name] >= 0, env[name] < len(vals))
    return Context(env, evidence, {})


def _term(node: Any, ctx: Context):
    if isinstance(node, bool) or isinstance(node, int):
        return z3.BoolVal(node) if isinstance(node, bool) else z3.IntVal(node)
    if isinstance(node, str):
        raise Unsupported("untyped string literals are unsupported; use a declared enum_value")
    if not isinstance(node, dict) or len(node) != 1:
        raise Unsupported(f"invalid expression node: {node!r}")
    if "var" in node:
        name = node["var"]
        if name not in ctx.variables:
            raise Unsupported(f"undeclared variable {name}")
        return ctx.variables[name]
    if "enum_value" in node:
        spec = node["enum_value"]
        if not isinstance(spec, list) or len(spec) != 2:
            raise Unsupported("enum_value must be [variable, label]")
        name, label = spec
        if name not in ctx.variables or _var_types_cache.get(name, {}).get("type") != "enum":
            raise Unsupported(f"{name}: enum_value requires a declared enum variable")
        values = _var_types_cache[name]["values"]
        if label not in values: raise Unsupported(f"{name}: unknown enum label {label}")
        return z3.IntVal(values.index(label))
    if "rule" in node:
        name = node["rule"]
        if name not in ctx.definitions:
            raise Unsupported(f"undefined rule reference {name}")
        return ctx.definitions[name]
    if "value" in node:
        return node["value"]
    op = next(iter(node))
    if op not in SUPPORTED_OPS:
        raise Unsupported(f"unsupported operator {op}")
    args = node[op]
    if not isinstance(args, list):
        raise Unsupported(f"{op} operands must be a list")
    xs = [_term(a, ctx) for a in args]
    arity = {"not": 1, "and": None, "or": None, "implies": 2, "iff": 2,
             "eq": 2, "ne": 2, "lt": 2, "le": 2, "gt": 2, "ge": 2,
             "add": 2, "sub": 2, "mul": 2, "ite": 3}[op]
    if arity is not None and len(xs) != arity:
        raise Unsupported(f"{op} expects {arity} operands")
    if op == "and": return z3.And(*xs)
    if op == "or": return z3.Or(*xs)
    if op == "not": return z3.Not(xs[0])
    if op == "implies": return z3.Implies(*xs)
    if op == "iff": return xs[0] == xs[1]
    if op == "eq": return xs[0] == xs[1]
    if op == "ne": return xs[0] != xs[1]
    if op == "lt": return xs[0] < xs[1]
    if op == "le": return xs[0] <= xs[1]
    if op == "gt": return xs[0] > xs[1]
    if op == "ge": return xs[0] >= xs[1]
    if op == "add": return xs[0] + xs[1]
    if op == "sub": return xs[0] - xs[1]
    if op == "mul":
        if not (z3.is_int_value(xs[0]) or z3.is_int_value(xs[1])):
            raise Unsupported("multiplication is supported only when one operand is constant")
        return xs[0] * xs[1]
    if op == "ite": return z3.If(*xs)
    raise Unsupported(op)


def _formula(node: Any, ctx: Context):
    try:
        out = _term(node, ctx)
    except z3.Z3Exception as exc:
        raise Unsupported(f"ill-typed expression: {exc}") from exc
    if not z3.is_bool(out):
        raise Unsupported("expected a Boolean formula")
    return out


def _evidence(scenario: dict, ctx: Context):
    constraints = list(ctx.evidence.values())
    for row in scenario.get("evidence", []):
        status, formula = row.get("status"), row.get("formula")
        if status not in EVIDENCE:
            raise ValueError(f"evidence status must be one of {sorted(EVIDENCE)}")
        if not row.get("provenance"):
            raise ValueError("each evidence row requires provenance")
        parsed = _formula(formula, ctx)
        ctx.evidence[row.get("id", f"evidence-{len(ctx.evidence)}")] = row
        # Unknown, external, and unresolved interpretive claims are not facts.
        if status in {"established", "assumed"}:
            constraints.append(parsed)
    return constraints


def _rules(scenario: dict, ctx: Context):
    constraints, rows = [], []
    for rule in scenario.get("rules", []):
        required = ("id", "formula", "source", "verification")
        if any(k not in rule for k in required):
            raise ValueError(f"rule missing required metadata: {rule}")
        if rule["verification"] not in {"lean_verified", "registered_unverified", "research_assumption"}:
            raise ValueError(f"unknown verification state in {rule['id']}")
        if rule.get("role", "constraint") not in {"constraint", "definition"}:
            raise ValueError(f"unknown rule role in {rule['id']}")
        f = _formula(rule["formula"], ctx)
        rows.append((rule, f))
        if rule.get("role", "constraint") == "definition":
            ctx.definitions[rule["id"]] = f
        elif rule["verification"] in {"lean_verified", "research_assumption"}:
            constraints.append(f)
    return constraints, rows


def _model(solver, ctx: Context):
    m = solver.model()
    result = {}
    for name, val in ctx.variables.items():
        spec = _var_types_cache[name]
        v = m.eval(val, model_completion=True)
        result[name] = (spec["values"][v.as_long()] if spec["type"] == "enum"
                        else z3.is_true(v) if spec["type"] == "bool" else v.as_long())
    return result


_var_types_cache: dict[str, dict] = {}


def solve(scenario: dict, query: Any | None = None) -> dict:
    """Solve one scenario. Model assignments to free/unknown symbols are witnesses,
    not findings about the world. The result carries all active premises."""
    ctx = _declare(scenario)
    _var_types_cache.clear(); _var_types_cache.update(_var_types(scenario))
    base = _evidence(scenario, ctx)
    rule_constraints, rules = _rules(scenario, ctx)
    active = base + rule_constraints
    s = z3.Solver(); s.add(*active)
    status = s.check()
    out = {"solver_status": str(status), "solver": z3.get_version_string(),
           "scenario_id": scenario.get("id"), "active_evidence": [
               x.get("id") for x in scenario.get("evidence", [])
               if x.get("status") in {"established", "assumed"}],
           "active_rules": [r["id"] for r, _ in rules
                            if r.get("role", "constraint") == "constraint" and
                            r["verification"] in {"lean_verified", "research_assumption"}],
           "rule_definitions": [r["id"] for r, _ in rules if r.get("role") == "definition"],
           "unsupported_rules": [r["id"] for r, _ in rules
                                 if r["verification"] == "registered_unverified"],
           "epistemic_status": "solver_outcome_only; not legal validation"}
    if status == z3.sat:
        out["model"] = _model(s, ctx)
    if query is not None:
        q = _formula(query, ctx)
        qs = z3.Solver(); qs.add(*active, q)
        nq = z3.Solver(); nq.add(*active, z3.Not(q))
        out["query"] = {"satisfiable": str(qs.check()), "negation_satisfiable": str(nq.check())}
        if qs.check() == z3.sat: out["query_witness"] = _model(qs, ctx)
        if nq.check() == z3.sat: out["counterexample"] = _model(nq, ctx)
    return out


def implies(scenario: dict, antecedent: Any, consequent: Any) -> dict:
    ctx = _declare(scenario); _var_types_cache.clear(); _var_types_cache.update(_var_types(scenario))
    base = _evidence(scenario, ctx); rc, _ = _rules(scenario, ctx)
    s = z3.Solver(); s.add(*(base + rc + [_formula(antecedent, ctx), z3.Not(_formula(consequent, ctx))]))
    result = s.check()
    out = {"solver_status": "unsat" if result == z3.unsat else "sat" if result == z3.sat else "unknown",
           "implication": "entailed_under_explicit_premises" if result == z3.unsat else "not_entailed",
           "premises": ["scenario evidence/rules", "antecedent"],
           "epistemic_status": "conditional solver result; not Lean proof or legal conclusion"}
    if result == z3.sat: out["counterexample"] = _model(s, ctx)
    return out


def detect_deontic_conflicts(scenario: dict) -> list[dict]:
    """Check explicitly tagged same-act obligation/prohibition rules pairwise."""
    ctx = _declare(scenario); _var_types_cache.clear(); _var_types_cache.update(_var_types(scenario))
    base = _evidence(scenario, ctx); parsed = []
    for rule in scenario.get("rules", []):
        tag = rule.get("deontic")
        if tag in {"obligation", "prohibition"} and rule.get("verification") in {
                "lean_verified", "research_assumption"}:
            parsed.append((rule, _formula(rule["formula"], ctx)))
    conflicts = []
    for i, (a, fa) in enumerate(parsed):
        for b, fb in parsed[i + 1:]:
            if a.get("act") != b.get("act") or {a.get("deontic"), b.get("deontic")} != {
                    "obligation", "prohibition"}:
                continue
            s = z3.Solver(); s.add(*(base + [fa, fb]))
            if s.check() == z3.sat:
                conflicts.append({"rules": [a["id"], b["id"]], "act": a["act"],
                    "status": "conditional_joint_satisfiability", "model": _model(s, ctx),
                    "caveat": "tagging and premises are supplied; no legal conflict is inferred"})
    return conflicts


def redundancy_and_implications(scenario: dict) -> list[dict]:
    ctx = _declare(scenario); _var_types_cache.clear(); _var_types_cache.update(_var_types(scenario))
    base = _evidence(scenario, ctx)
    parsed = [(r, _formula(r["formula"], ctx)) for r in scenario.get("rules", [])
              if r.get("verification") in {"lean_verified", "research_assumption"}]
    out = []
    for i, (a, fa) in enumerate(parsed):
        for b, fb in parsed:
            if a is b: continue
            # Test whether A entails B under scenario facts alone. Other rule
            # formulas are intentionally not asserted, or every pair would
            # trivially entail one another by construction.
            s = z3.Solver(); s.add(*(base + [fa, z3.Not(fb)]))
            if s.check() == z3.unsat:
                out.append({"from": a["id"], "implies": b["id"],
                            "status": "entailed_under_explicit_premises"})
    return out


def dependency_analysis(edges: list[dict], starts: list[str] | None = None) -> dict:
    """Graph diagnostics only; edges must be explicitly classified prerequisites."""
    graph: dict[str, list[str]] = {}
    nodes = set()
    for e in edges:
        if e.get("kind") != "prerequisite" or e.get("evidence_status") not in {
                "lean_verified", "reviewed_assumption"}:
            continue
        a, b = e["from"], e["to"]; nodes |= {a, b}; graph.setdefault(a, []).append(b)
    index = 0; stack = []; on = set(); idx = {}; low = {}; sccs = []
    def visit(v):
        nonlocal index
        idx[v] = low[v] = index; index += 1; stack.append(v); on.add(v)
        for w in graph.get(v, []):
            if w not in idx: visit(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = stack.pop(); on.remove(w); comp.append(w)
                if w == v: break
            if len(comp) > 1 or v in graph.get(v, []): sccs.append(sorted(comp))
    for n in sorted(nodes):
        if n not in idx: visit(n)
    reachable = set(starts or []); todo = list(reachable)
    while todo:
        for nxt in graph.get(todo.pop(), []):
            if nxt not in reachable: reachable.add(nxt); todo.append(nxt)
    deadends = set(n for n in reachable if not graph.get(n))
    # A reachable closed cycle is a procedural trap even though every node has
    # an outgoing edge: no path can leave the prerequisite component.
    for comp in sccs:
        if set(comp) <= reachable and not any(w not in comp for v in comp for w in graph.get(v, [])):
            deadends.update(comp)
    return {"accepted_prerequisite_edges": sum(map(len, graph.values())),
            "circular_prerequisites": sccs, "reachable": sorted(reachable),
            "reachable_dead_ends": sorted(deadends),
            "excluded_edges": "citations, constant uses, and unreviewed claims are omitted"}


def boundary_sweep(var_name: str, values: list[int], predicate: Any, scenario: dict) -> dict:
    if var_name not in scenario.get("variables", {}) or scenario["variables"][var_name]["type"] not in {"int", "nat"}:
        raise Unsupported("boundary sweep requires a declared Int or Nat variable")
    if any(type(value) is not int for value in values):
        raise Unsupported("boundary sweep values must be integer literals")
    rows = []
    for value in values:
        case = {**scenario, "evidence": list(scenario.get("evidence", [])) + [{
            "id": f"sensitivity:{var_name}={value}", "status": "assumed",
            "formula": {"eq": [{"var": var_name}, value]},
            "provenance": "generated one-variable sensitivity intervention"}]}
        result = solve(case, predicate)
        rows.append({"value": value, "solver_status": result["solver_status"],
                     "query": result.get("query"), "witness": result.get("query_witness"),
                     "domain_status": "outside_nat_domain" if
                         scenario["variables"][var_name]["type"] == "nat" and value < 0 else "in_domain",
                     "status": "conditional_sensitivity_case"})
    return {"variable": var_name, "cases": rows,
            "limitations": "finite supplied values only; generated interventions are assumptions"}
