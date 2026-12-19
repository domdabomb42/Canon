"""Run reproducible source-schema checks with explicitly synthetic inputs."""
from __future__ import annotations

import json
from pathlib import Path

try:
    from . import engine
except ImportError:  # direct execution from the repository root
    import engine

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def _assume(atom: str, value: bool, tag: str) -> dict:
    return {"id": f"{tag}:{atom}", "status": "assumed",
        "formula": {"eq": [{"var": atom}, value]},
        "provenance": "synthetic Stage 8 logical boundary fixture; not a factual or canonical premise"}


def run() -> dict:
    artifact = json.loads((RESULTS / "definition-mappings.json").read_text(encoding="utf-8"))
    declaration = "CanonLaw.BookVII.ProceduralRules.canon1400_administrative_act_excludes_ordinary_courts"
    mapping = next(x for x in artifact["definition_mappings"] if x["declaration"] == declaration)
    if mapping.get("proof_correspondence") != "lean_kernel_verified":
        raise RuntimeError("source theorem lacks a passing Lean correspondence certificate")
    premise, left, right = [x["id"] for x in mapping["atoms"]]
    base = {"id": "synthetic-canon1400-schema", "variables": mapping["solver_variables"],
        "evidence": [], "rules": [{"id": mapping["mapping_id"], "source": declaration,
            "verification": "lean_verified", "role": "constraint", "formula": mapping["formula"]}]}

    def case(name: str, truth: dict[str, bool], expected: str, purpose: str) -> dict:
        scenario = {**base, "id": name,
            "evidence": [_assume(k, v, name) for k, v in truth.items()]}
        result = engine.solve(scenario)
        if result["solver_status"] != expected:
            raise AssertionError(f"{name}: expected {expected}, got {result['solver_status']}")
        return {"id": name, "purpose": purpose, "solver_status": result["solver_status"],
            "active_rules": result["active_rules"], "active_evidence": result["active_evidence"],
            "epistemic_status": result["epistemic_status"]}

    cases = [
        case("canon1400-positive-alternative", {premise: True, left: True, right: False}, "sat",
             "active premise with one disjunctive conclusion branch"),
        case("canon1400-boundary-trigger-absent", {premise: False, left: False, right: False}, "sat",
             "conditional boundary: antecedent absent, conclusion unconstrained"),
        case("canon1400-contradictory-evidence", {premise: True, left: False, right: False}, "unsat",
             "synthetic evidence contradicts the Lean-verified implication schema"),
    ]
    # Generic, explicitly synthetic exception-scope fixture. This tests the
    # engine's implication handling; it is not an interpretation of a canon.
    exception = {"id": "exception-scope-fixture", "variables": {
        "exception_applies": {"type": "bool"}, "duty": {"type": "bool"}},
        "evidence": [_assume("exception_applies", True, "exception-fixture"),
                     _assume("duty", False, "exception-fixture")],
        "rules": [{"id": "synthetic-exception-rule", "source": "Stage8 test fixture",
            "verification": "research_assumption", "formula": {"implies": [
                {"not": [{"var": "exception_applies"}]}, {"var": "duty"}]}}]}
    ex = engine.solve(exception)
    if ex["solver_status"] != "sat": raise AssertionError("exception-scoped duty should be inactive")
    cases.append({"id": exception["id"], "purpose": "synthetic exception scope preserves conditional duty",
        "solver_status": ex["solver_status"], "active_evidence": ex["active_evidence"],
        "epistemic_status": ex["epistemic_status"]})

    # Majority boundary adapter: these are assumed integer values, not claims
    # about any assembly or voter record.
    boundary = {"id": "book1-majority-boundary-fixture", "variables": {
        "votes": {"type": "nat"}, "electorate": {"type": "nat"}}, "evidence": [], "rules": []}
    q = {"gt": [{"mul": [2, {"var": "votes"}]}, {"var": "electorate"}]}
    boundary_rows = []
    for votes, electorate, expected in [(1, 2, "unsat"), (2, 3, "sat")]:
        s = {**boundary, "id": f"majority:{votes}/{electorate}", "evidence": [
            {"id": "synthetic-vote-count", "status": "assumed",
             "formula": {"and": [{"eq": [{"var": "votes"}, votes]},
                                    {"eq": [{"var": "electorate"}, electorate]}]},
             "provenance": "synthetic integer boundary fixture"}]}
        r = engine.solve(s, q)
        actual = r["query"]["satisfiable"]
        if actual != expected: raise AssertionError(f"majority {votes}/{electorate}: {actual}")
        boundary_rows.append({"votes": votes, "electorate": electorate,
            "predicate_satisfiability": actual, "expected": expected,
            "status": "synthetic_boundary_case"})

    # Exercise the newly verified theorem-level Nat/Int bridge using a real
    # source-linked Book VII schema. Assumptions remain synthetic; the Lean
    # proof certifies translation correspondence, not the assumed facts.
    numeric_decl = "CanonLaw.BookVII.ProceduralRules.canon1425_reserved_panel_requires_three_judges"
    numeric_mapping = next(x for x in artifact["definition_mappings"]
        if x["declaration"] == numeric_decl)
    if numeric_mapping.get("proof_correspondence") != "lean_kernel_verified":
        raise RuntimeError("source numeric theorem lacks a passing Lean correspondence certificate")
    numeric_atom = numeric_mapping["atoms"][0]["id"]
    count_var = next(name for name, spec in numeric_mapping["solver_variables"].items()
        if spec.get("type") == "nat")
    numeric_base = {"id": "synthetic-canon1425-numeric-schema",
        "variables": numeric_mapping["solver_variables"], "evidence": [],
        "rules": [{"id": numeric_mapping["mapping_id"], "source": numeric_decl,
            "verification": "lean_verified", "role": "constraint",
            "formula": numeric_mapping["formula"]}]}
    numeric_cases = []
    for value, expected in [(3, "sat"), (2, "unsat")]:
        tag = f"canon1425-count-{value}"
        scenario = {**numeric_base, "id": tag, "evidence": [
            _assume(numeric_atom, True, tag),
            {"id": f"{tag}:{count_var}", "status": "assumed",
             "formula": {"eq": [{"var": count_var}, value]},
             "provenance": "synthetic Nat boundary assumption; not factual or canonical evidence"}]}
        result = engine.solve(scenario)
        if result["solver_status"] != expected:
            raise AssertionError(f"{tag}: expected {expected}, got {result['solver_status']}")
        numeric_cases.append({"id": tag, "count": value,
            "solver_status": result["solver_status"], "expected": expected,
            "active_rules": result["active_rules"], "active_evidence": result["active_evidence"],
            "epistemic_status": result["epistemic_status"]})
    out = {"method": "Z3 on Lean-correspondence-verified formula plus explicit synthetic evidence",
        "source_rule": declaration, "source_rule_lean_status": mapping["proof_correspondence"],
        "cases": cases, "numeric_boundary_cases": boundary_rows,
        "source_numeric_schema": numeric_decl,
        "source_numeric_schema_lean_status": numeric_mapping["proof_correspondence"],
        "source_numeric_schema_cases": numeric_cases,
        "limitations": ["synthetic assumptions are not external or canonical facts",
            "opaque atoms are unconstrained except where the fixture explicitly assumes them",
            "results are solver outcomes, not legal validation"]}
    (RESULTS / "scenario-checks.json").write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return out


if __name__ == "__main__":
    print(json.dumps(run(), ensure_ascii=False, indent=2))
