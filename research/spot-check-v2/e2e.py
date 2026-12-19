"""Rerun 20 original and execute 20 new Stage 4→7→8 solver scenarios.

All supplied valuations are explicitly synthetic assumptions. Stage 5 remains
an evidence gate and no scenario produces a legal conclusion.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research" / "stage8"))

from research.stage8 import engine
from research.stage8.run_mapping_scenarios import evaluate


def load(rel):
    return json.loads((ROOT / rel).read_text(encoding="utf-8-sig"))


def variables_in(node):
    found = set()
    if isinstance(node, dict):
        if set(node) == {"var"}:
            found.add(node["var"])
        else:
            for value in node.values():
                found |= variables_in(value)
    elif isinstance(node, list):
        for value in node:
            found |= variables_in(value)
    return found


def evidence_row(name, value, case_id):
    return {"id": f"{case_id}:{name}", "status": "assumed",
            "formula": {"eq": [{"var": name}, value]},
            "provenance": "synthetic E2E input for solver-path verification; not an external or canonical fact"}


def dependency_links(mapping, dependencies):
    refs = mapping.get("stage7_dependency_refs", [])
    ids = [r.get("dependency_id") for r in refs if isinstance(r, dict)]
    rows = [dependencies.get(i) for i in ids]
    return {"dependency_ids": ids, "statuses": [r.get("status") if r else "missing" for r in rows],
            "records_present": all(r is not None for r in rows),
            "all_integrated": all(r is not None and r.get("status") == "integrated" for r in rows),
            "no_registry_reference": not ids}


def current_stage4_rows():
    rows = []
    for book in range(1, 8):
        rel = "review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json"
        for row in load(rel).get("provisions", []):
            rows.append({**row, "book": book})
    return rows


def source_rows_for_mapping(mapping, stage4_rows):
    output = []
    for ref in mapping.get("stage7_dependency_refs", []):
        if not isinstance(ref, dict):
            continue
        expected = {ref.get("source_rule"), *ref.get("target_rules", [])} - {None}
        canons = {ref.get("source_canon"), ref.get("target_canon")} - {None}
        matched = []
        context = []
        for row in stage4_rows:
            if int(row.get("canon", -1)) not in canons:
                continue
            names = set(row.get("lean_declarations", [])) | set(row.get("proved_theorem_declarations", []))
            names |= {d.get("name") for d in row.get("declaration_locations", [])}
            witness = row.get("source_witness") or row.get("source_provenance") or {}
            context.append({"canon": row.get("canon"), "clause": row.get("clause"),
                            "stable_id": row.get("stable_id"),
                            "source_url": witness.get("source_url"),
                            "source_clause_hash": witness.get("clause_text_sha256")})
            if expected & names:
                matched.append({"canon": row.get("canon"), "clause": row.get("clause"),
                                "stable_id": row.get("stable_id"), "matched_declarations": sorted(expected & names),
                                "source_witness": row.get("source_witness"),
                                "source_provenance": row.get("source_provenance")})
        output.append({"dependency_id": ref.get("dependency_id"),
                       "source_canon": ref.get("source_canon"), "target_canon": ref.get("target_canon"),
                       "expected_stage4_declarations": sorted(expected),
                       "matched_stage4_source_rows": matched,
                       "source_row_match_count": len(matched),
                       "same_canon_source_context_rows": context,
                       "source_link_scope": "exact declaration link" if matched else "same-canon context only; exact clause-to-dependency identity is not established"})
    return output


def stage5_gate_for(mapping, stage5_by_canon):
    canons = set()
    for ref in mapping.get("stage7_dependency_refs", []):
        if isinstance(ref, dict):
            canons |= {ref.get("source_canon"), ref.get("target_canon")}
    canons.discard(None)
    records = []
    for canon in sorted(canons):
        row = stage5_by_canon.get(int(canon))
        records.append({"canon": canon,
                        "stage5_record_present": row is not None,
                        "fully_integrated": bool(row and row.get("fully_integrated")),
                        "stage5_status": row.get("stage5_status") if row else None,
                        "unresolved_applicability": row.get("unresolved_applicability", []) if row else ["record_missing"]})
    open_gate = any(not r["fully_integrated"] for r in records) or not records
    return {"affected_canons": records, "applicability_gate_open": open_gate,
            "external_or_canonical_facts_injected": False}


def choose_premises(mapping):
    premise_vars = set()
    for premise in mapping.get("solver_premises", []):
        premise_vars |= variables_in(premise)
    specs = mapping["solver_variables"]
    values = {}
    for name in premise_vars:
        spec = specs.get(name, {})
        values[name] = True if spec.get("type") == "bool" else 3
    return premise_vars, values


def identity_variable(mapping, premise_vars):
    for atom in mapping.get("atoms", []):
        expression = atom.get("lean_expression", "")
        variable = atom.get("variable")
        if variable in premise_vars and " = " in expression and not expression.strip().endswith("= true") and not expression.strip().endswith("= false"):
            return variable, expression
    return None, None


def run_case(mapping, scenario_id, kind, deps, stage4_rows, stage5_by_canon):
    premise_vars, values = choose_premises(mapping)
    specs = mapping["solver_variables"]
    rule = {"id": mapping["mapping_id"], "formula": mapping["formula"],
            "source": mapping["declaration"], "verification": "lean_verified"}
    evidence = []
    identity_var = None
    identity_expression = None
    if kind == "positive-premises" and mapping.get("solver_conclusion") is False:
        kind = "contradictory-premises-rejected"
        evidence = [evidence_row(name, value, scenario_id) for name, value in sorted(values.items())]
        expected_behavior = "the theorem concludes False under the contradictory input; the solver should find no model"
    elif kind == "positive-premises":
        evidence = [evidence_row(name, value, scenario_id) for name, value in sorted(values.items())]
        expected_behavior = "source theorem entails its mapped conclusion under all supplied premises"
    elif kind == "negative-near-miss":
        if not premise_vars:
            kind = "no-source-premises-abstention"
            expected_behavior = "no supported premise input; retain both query possibilities"
        else:
            non_identity = [name for name in sorted(premise_vars)
                            if not any(a.get("variable") == name and " = " in a.get("lean_expression", "")
                                       and not a.get("lean_expression", "").strip().endswith("= true")
                                       and not a.get("lean_expression", "").strip().endswith("= false")
                                       for a in mapping.get("atoms", []))]
            missing = (non_identity or sorted(premise_vars))[-1]
            values[missing] = False if specs.get(missing, {}).get("type") == "bool" else 0
            evidence = [evidence_row(name, value, scenario_id) for name, value in sorted(values.items())]
            expected_behavior = "one premise is absent or false; the mapped conclusion must not be inferred as an unconditional fact"
    elif kind == "unknown-applicability":
        evidence = []
        expected_behavior = "no input facts; unknown premises remain unconstrained rather than becoming false"
    elif kind == "identity-or-event-mismatch":
        identity_var, identity_expression = identity_variable(mapping, premise_vars)
        if identity_var is None:
            identity_var = sorted(premise_vars)[0] if premise_vars else None
            identity_expression = None
        if identity_var is None:
            kind = "identity-mismatch-not-represented"
            expected_behavior = "the mapping has no explicit premise variable for a mismatch; no identity fact is invented"
        else:
            values[identity_var] = False if specs.get(identity_var, {}).get("type") == "bool" else 0
            evidence = [evidence_row(name, value, scenario_id) for name, value in sorted(values.items())]
            expected_behavior = "a synthetic unequal-identity or failed-joint-condition input blocks the conditional conclusion"
    else:
        raise ValueError(kind)

    scenario = {"id": scenario_id, "variables": specs, "evidence": evidence, "rules": [rule]}
    result = engine.solve(scenario, mapping.get("solver_conclusion") or mapping["formula"])
    links = dependency_links(mapping, deps)
    premise_report = stage5_gate_for(mapping, stage5_by_canon)
    source_report = source_rows_for_mapping(mapping, stage4_rows)
    return {"scenario_id": scenario_id, "kind": kind, "declaration": mapping["declaration"],
            "mapping_id": mapping["mapping_id"], "stage7_certificate": mapping.get("proof_correspondence"),
            "stage7_exact_endpoint_valid": mapping.get("declaration_inventory", {}).get("endpoint_validation", {}).get("valid"),
            "stage7_dependency_links": links, "stage4_source_condition_links": source_report,
            "stage5_gate": premise_report, "synthetic_assumptions": values,
            "assumed_evidence_ids": [e["id"] for e in evidence],
            "identity_variable": identity_var, "identity_expression": identity_expression,
            "expected_behavior": expected_behavior,
            "solver_result": result,
            "solver_query_outcome": result.get("query"),
            "all_scenario_facts_synthetic_or_missing": True,
            "legal_conclusion": None,
            "legal_conclusion_status": "withheld; Stage 5 applicability/law-in-force and independent canonical review remain incomplete",
            "handoff_executed": (result.get("solver_status") in ("sat", "unsat") and
                                 mapping.get("proof_correspondence") == "lean_kernel_verified" and
                                 mapping.get("declaration_inventory", {}).get("endpoint_validation", {}).get("valid")),
            "epistemic_scope": "A solver result over an abstract formula and synthetic inputs; not external facts, source interpretation, or law-in-force evidence."}


def main():
    old = load("research/spot-check/end-to-end-results.json")
    stage7 = load("research/stage8/results/stage7-mappings.json")
    current = {m["declaration"]: m for m in stage7["mappings"]}
    by_id = {m["mapping_id"]: m for m in stage7["mappings"]}
    registry = load("review/stage7/integration-registry.json")
    dependencies = {r["dependency_id"]: r for r in registry["dependencies"]}
    stage4_rows = current_stage4_rows()
    stage5_records = load("review/stage5/progress.json")["records"]
    stage5_by_canon = {int(r["canon"]): next((p for p in r.get("provisions", [])
                       if p.get("fully_integrated") or p.get("stage5_status") != "assessed_pending_integration"),
                       r.get("provisions", [{}])[0] if r.get("provisions") else None)
                       for r in stage5_records}
    legacy = []
    for row in old["records"]:
        declaration = row["theorems"][0]
        mapping = current.get(declaration)
        if mapping is None:
            raise SystemExit(f"old Stage 7 endpoint lacks current Stage 8 mapping: {declaration}")
        case = run_case(mapping, row["scenario_id"], row["scenario"], dependencies,
                        stage4_rows, stage5_by_canon)
        legacy.append({**case, "baseline_scenario": row["scenario"],
                       "baseline_status": row["status"],
                       "sampled_stage7_dependency_id": row["sampled_stage7_dependency_id"],
                       "canons": row["canons"], "same_canon_baseline_stage4_rows": row.get("stage4_same_canon_sample_rows", []),
                       "same_canon_baseline_stage5_rows": row.get("stage5_same_canon_sample_rows", [])})
    manifest = load("research/spot-check-v2/sample-manifest.json")
    selected = manifest["stage7"]["random"] + manifest["stage7"]["high_risk"]
    distinct, seen_deps = [], set()
    for sample in selected:
        mapping = by_id.get(sample["mapping_id"])
        if not mapping:
            continue
        refs = [r.get("dependency_id") for r in mapping.get("stage7_dependency_refs", []) if isinstance(r, dict)]
        if not refs:
            continue
        dep_id = refs[0]
        if dep_id in seen_deps:
            continue
        seen_deps.add(dep_id)
        distinct.append(mapping)
        if len(distinct) == 5:
            break
    if len(distinct) < 5:
        raise SystemExit(f"need five distinct sampled Stage 7 dependency scenarios; got {len(distinct)}")
    new = []
    kinds = ("positive-premises", "negative-near-miss", "unknown-applicability", "identity-or-event-mismatch")
    for ix, mapping in enumerate(distinct, 1):
        for kind in kinds:
            new.append(run_case(mapping, f"NEW-E2E-{ix}-{kind}", kind, dependencies,
                                stage4_rows, stage5_by_canon))
    if len(legacy) != 20 or len(new) != 20:
        raise SystemExit(f"expected 20 old and 20 new E2E cases; got {len(legacy)} and {len(new)}")
    result = {
        "schema_version": 1,
        "old_scenarios": {"planned": 20, "rerun": len(legacy),
                          "handoff_executed": sum(r["handoff_executed"] for r in legacy),
                          "records": legacy},
        "new_scenarios": {"planned": 20, "run": len(new),
                          "handoff_executed": sum(r["handoff_executed"] for r in new),
                          "records": new},
        "total_handoff_executed": sum(r["handoff_executed"] for r in legacy + new),
        "legal_conclusions": 0,
        "limitations": ["All scenario evidence is explicit synthetic assumptions or absent; it is not canonical fact.",
                        "Stage 5 applicability and law-in-force gates remain incomplete; no legal conclusion is emitted.",
                        "An unsatisfiable query means the queried abstract outcome cannot hold under those supplied assumptions; it does not mean the source law is false.",
                        "The E2E run verifies source-linked endpoint handoff and abstract solver behavior, not external source transcription or legal interpretation."],
    }
    path = HERE / "end-to-end-results.json"
    path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"old_rerun": result["old_scenarios"]["rerun"],
                      "old_handoff_executed": result["old_scenarios"]["handoff_executed"],
                      "new_run": result["new_scenarios"]["run"],
                      "new_handoff_executed": result["new_scenarios"]["handoff_executed"],
                      "legal_conclusions": 0, "output": path.relative_to(ROOT).as_posix()}, indent=2))


if __name__ == "__main__":
    main()
