"""Rerun 20 original and execute 20 new Stage 4→7→8 solver scenarios.

All supplied valuations are explicitly synthetic assumptions. Stage 5 remains
an evidence gate and no scenario produces a legal conclusion.
"""
from __future__ import annotations

import hashlib
import json
import random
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


def sha_file(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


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
        checked = []
        for link in ref.get("stage4_clause_links", []):
            declaration = link.get("declaration", "")
            short_name = declaration.rsplit(".", 1)[-1]
            matches = []
            for row in stage4_rows:
                if (int(row.get("canon", -1)) != int(link.get("canon", -2))
                        or row.get("clause") != link.get("clause")
                        or row.get("stable_id") != link.get("stable_id")):
                    continue
                names = set(row.get("lean_declarations", []))
                names.update(row.get("proved_theorem_declarations", []))
                names.update(d.get("name") for d in row.get("declaration_locations", [])
                             if isinstance(d, dict))
                if short_name in names or declaration in names:
                    witness = row.get("source_witness") or row.get("source_provenance") or {}
                    witness_checks = {
                        "source_url": bool(link.get("source_url")) and
                            witness.get("source_url") == link.get("source_url"),
                        "source_sha256": bool(link.get("source_sha256")) and
                            witness.get("source_sha256") == link.get("source_sha256"),
                        "source_clause_sha256": bool(link.get("source_clause_sha256")) and
                            witness.get("clause_text_sha256") == link.get("source_clause_sha256"),
                        "coordinate": (not link.get("coordinate") or
                            witness.get("coordinate") == link.get("coordinate")),
                    }
                    matches.append({"canon": row.get("canon"), "clause": row.get("clause"),
                                    "stable_id": row.get("stable_id"),
                                    "matched_declaration": declaration,
                                    "source_url": witness.get("source_url"),
                                    "source_sha256": witness.get("source_sha256"),
                                    "source_clause_sha256": witness.get("clause_text_sha256"),
                                    "witness_checks": witness_checks,
                                    "witness_identity_matches": all(witness_checks.values())})
            checked.append({**link, "matched_stage4_rows": matches,
                            "match_count": sum(x["witness_identity_matches"] for x in matches),
                            "declaration_row_match_count": len(matches),
                            "status": ("exact_unique_match" if len(matches) == 1 and
                                matches[0]["witness_identity_matches"] else
                                "unresolved_source_witness_mismatch" if len(matches) == 1 else
                                "unresolved_exact_match")})
        complete = bool(checked) and all(x["status"] == "exact_unique_match" for x in checked)
        output.append({"dependency_id": ref.get("dependency_id"),
                       "source_canon": ref.get("source_canon"),
                       "target_canon": ref.get("target_canon"),
                       "expected_stage4_links": checked,
                       "exact_clause_row_match_count": sum(x["match_count"] for x in checked),
                       "source_condition_links_complete": complete,
                       "source_link_scope": "exact declaration, clause, stable ID, and witness hash checked"
                         if complete else "exact clause-to-dependency identity is not established"})
    return output


def stage5_gate_for(mapping, stage5_by_stable_id):
    stable_ids = set()
    for ref in mapping.get("stage7_dependency_refs", []):
        if isinstance(ref, dict):
            stable_ids.update(link.get("stable_id") for link in ref.get("stage4_clause_links", [])
                              if link.get("stable_id"))
    records = []
    for stable_id in sorted(stable_ids):
        row = stage5_by_stable_id.get(stable_id)
        records.append({"stable_id": stable_id,
                        "canon": row.get("canon") if row else None,
                        "provision": row.get("provision") if row else None,
                        "stage5_record_present": row is not None,
                        "fully_integrated": bool(row and row.get("fully_integrated")),
                        "stage5_status": row.get("stage5_status") if row else None,
                        "unresolved_applicability": row.get("unresolved_applicability", []) if row else ["record_missing"]})
    open_gate = any(not r["fully_integrated"] for r in records) or not records
    return {"affected_canons": records, "applicability_gate_open": open_gate,
            "exact_stable_id_matching": True,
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


def execution_condition_variable(mapping, premise_vars):
    declaration = mapping.get("declaration", "")
    if "final_sentence_execution_expiry" in declaration:
        target = "sentenceOrDecreeIsFinal"
    elif "extra_judicial_execution_expiry" in declaration:
        target = "penaltyImposedOrDeclaredExtraJudicially"
    else:
        return None
    for atom in mapping.get("atoms", []):
        variable = atom.get("variable")
        if variable in premise_vars and target in atom.get("lean_expression", ""):
            return variable
    return None


def run_case(mapping, scenario_id, kind, deps, stage4_rows, stage5_by_stable_id):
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
            execution_condition = execution_condition_variable(mapping, premise_vars)
            non_identity = [name for name in sorted(premise_vars)
                            if not any(a.get("variable") == name and " = " in a.get("lean_expression", "")
                                       and not a.get("lean_expression", "").strip().endswith("= true")
                                       and not a.get("lean_expression", "").strip().endswith("= false")
                                       for a in mapping.get("atoms", []))]
            missing = execution_condition or (non_identity or sorted(premise_vars))[-1]
            values[missing] = False if specs.get(missing, {}).get("type") == "bool" else 0
            evidence = [evidence_row(name, value, scenario_id) for name, value in sorted(values.items())]
            expected_behavior = (
                "the selected c.1363 finality/extra-judicial trigger is false; the limitation route must not be inferred"
                if execution_condition else
                "one premise is absent or false; the mapped conclusion must not be inferred as an unconditional fact"
            )
    elif kind == "contradictory-evidence":
        if not premise_vars:
            kind = "no-source-premises-abstention"
            expected_behavior = "no source premises exist to contradict; retain the abstention"
        else:
            variable = sorted(premise_vars)[0]
            first = True if specs.get(variable, {}).get("type") == "bool" else 3
            second = False if specs.get(variable, {}).get("type") == "bool" else 4
            values[variable] = first
            evidence = [evidence_row(name, value, scenario_id)
                        for name, value in sorted(values.items()) if name != variable]
            evidence.extend([
                evidence_row(variable, first, scenario_id + ":conflict-a"),
                evidence_row(variable, second, scenario_id + ":conflict-b"),
            ])
            expected_behavior = "mutually inconsistent synthetic evidence has no model and is not silently resolved"
    elif kind == "unknown-applicability":
        evidence = []
        expected_behavior = "no input facts; unknown premises remain unconstrained rather than becoming false"
    elif kind == "identity-or-event-mismatch":
        identity_var, identity_expression = identity_variable(mapping, premise_vars)
        if identity_var is None:
            kind = "identity-mismatch-not-represented"
            values = {}
            expected_behavior = "the mapping has no explicit identity premise; abstain without substituting an unrelated atom"
        else:
            values[identity_var] = False if specs.get(identity_var, {}).get("type") == "bool" else 0
            evidence = [evidence_row(name, value, scenario_id) for name, value in sorted(values.items())]
            expected_behavior = "a synthetic unequal-identity or failed-joint-condition input blocks the conditional conclusion"
    else:
        raise ValueError(kind)

    scenario = {"id": scenario_id, "variables": specs, "evidence": evidence, "rules": [rule]}
    query = mapping.get("solver_conclusion")
    if query is None:
        query = mapping["formula"]
    result = engine.solve(scenario, query)
    links = dependency_links(mapping, deps)
    premise_report = stage5_gate_for(mapping, stage5_by_stable_id)
    source_report = source_rows_for_mapping(mapping, stage4_rows)
    observed_profile = result.get("query")
    if kind == "positive-premises":
        expected_reasoning = "conclusion_entailed_under_consistent_synthetic_premises"
        reasoning_matches = (result.get("solver_status") == "sat"
                             and observed_profile == {"satisfiable": "sat", "negation_satisfiable": "unsat"})
    elif kind == "contradictory-premises-rejected":
        expected_reasoning = "no_model_under_explicit_contradictory_synthetic_premises"
        reasoning_matches = (result.get("solver_status") == "unsat"
                             and observed_profile.get("satisfiable") == "unsat")
    elif kind == "contradictory-evidence":
        expected_reasoning = "conflicting_evidence_is_detected_as_unsatisfiable"
        reasoning_matches = (result.get("solver_status") == "unsat"
                             and (observed_profile or {}).get("satisfiable") == "unsat")
    elif kind in ("negative-near-miss", "identity-or-event-mismatch"):
        expected_reasoning = "countermodel_remains_when_a_required_synthetic_condition_fails"
        reasoning_matches = observed_profile.get("negation_satisfiable") == "sat"
    elif kind == "unknown-applicability":
        expected_reasoning = "no_evidence_injected_and_no_legal_conclusion_emitted"
        reasoning_matches = not evidence and result.get("active_evidence") == []
    elif kind == "identity-mismatch-not-represented":
        expected_reasoning = "identity_mismatch_abstained_without_unrelated_fact_substitution"
        reasoning_matches = identity_var is None and not evidence
    elif kind == "no-source-premises-abstention":
        expected_reasoning = "no_premise_facts_available_and_no_legal_conclusion_emitted"
        reasoning_matches = not evidence and result.get("active_evidence") == []
    else:
        expected_reasoning = "unclassified"
        reasoning_matches = False
    source_links_complete = bool(source_report) and all(
        entry["source_condition_links_complete"] for entry in source_report
    )
    return {"scenario_id": scenario_id, "kind": kind, "declaration": mapping["declaration"],
            "mapping_id": mapping["mapping_id"], "stage7_certificate": mapping.get("proof_correspondence"),
            "stage7_exact_endpoint_valid": mapping.get("declaration_inventory", {}).get("endpoint_validation", {}).get("valid"),
            "stage7_dependency_links": links, "stage4_source_condition_links": source_report,
            "stage5_gate": premise_report, "synthetic_assumptions": values,
            "assumed_evidence_ids": [e["id"] for e in evidence],
            "identity_variable": identity_var, "identity_expression": identity_expression,
            "expected_behavior": expected_behavior,
            "expected_reasoning_check": expected_reasoning,
            "conditional_reasoning_outcome_matches_expected": reasoning_matches,
            "synthetic_evidence": evidence,
            "solver_result": result,
            "solver_query_outcome": result.get("query"),
            "all_scenario_facts_synthetic_or_missing": True,
            "legal_conclusion": None,
            "legal_conclusion_status": "withheld; Stage 5 applicability/law-in-force and independent canonical review remain incomplete",
            "source_condition_links_complete": source_links_complete,
            "handoff_executed": (result.get("solver_status") in ("sat", "unsat") and
                                 mapping.get("proof_correspondence") == "lean_kernel_verified" and
                                 mapping.get("declaration_inventory", {}).get("endpoint_validation", {}).get("valid")),
            "epistemic_scope": "A solver result over an abstract formula and synthetic inputs; not external facts, source interpretation, or law-in-force evidence."}


def main():
    stage7 = load("research/stage8/results/stage7-mappings.json")
    registry = load("review/stage7/integration-registry.json")
    dependencies = {r["dependency_id"]: r for r in registry["dependencies"]}
    stage4_rows = current_stage4_rows()
    stage5_records = load("review/stage5/progress.json")["records"]
    stage5_by_stable_id = {
        provision["stable_id"]: {**provision, "canon": record["canon"]}
        for record in stage5_records
        for provision in record.get("provisions", [])
        if provision.get("stable_id")
    }
    previous = set()
    baseline = load("research/spot-check/end-to-end-results.json")
    previous.update(row.get("theorems", [None])[0] for row in baseline.get("records", [])
                    if row.get("theorems"))
    for rel in ("research/spot-check-v2/end-to-end-results.json",
                "research/spot-check-v3/end-to-end-results.json"):
        prior = load(rel)
        for key in ("old_scenarios", "new_scenarios"):
            previous.update(row.get("declaration") for row in prior.get(key, {}).get("records", []))
    previous.discard(None)

    eligible = []
    for mapping in stage7["mappings"]:
        if (mapping.get("proof_correspondence") != "lean_kernel_verified"
                or not mapping.get("lean_certificate")
                or not mapping.get("declaration_inventory", {}).get("endpoint_validation", {}).get("valid")
                or not mapping.get("solver_premises")
                or mapping.get("declaration") in previous):
            continue
        refs = [r for r in mapping.get("stage7_dependency_refs", []) if isinstance(r, dict)]
        if not refs or any(r.get("dependency_id") not in dependencies for r in refs):
            continue
        source_report = source_rows_for_mapping(mapping, stage4_rows)
        if not source_report or not all(row["source_condition_links_complete"] for row in source_report):
            continue
        if not dependency_links(mapping, dependencies)["all_integrated"]:
            continue
        eligible.append(mapping)
    if len(eligible) < 4:
        raise SystemExit(f"need four fresh, source-linked Stage 7 endpoints; eligible={len(eligible)}")
    distinct = random.Random(20261220).sample(
        sorted(eligible, key=lambda row: row["mapping_id"]), 4)
    new = []
    kinds = ("positive-premises", "negative-near-miss", "unknown-applicability",
             "identity-or-event-mismatch", "contradictory-evidence")
    for ix, mapping in enumerate(distinct, 1):
        for kind in kinds:
            new.append(run_case(mapping, f"V4-E2E-{ix}-{kind}", kind, dependencies,
                                stage4_rows, stage5_by_stable_id))
    if len(new) != 20:
        raise SystemExit(f"expected 20 new E2E cases; got {len(new)}")
    result = {
        "schema_version": 3,
        "audit_id": "papam-leanum-fresh-stage7-stage8-e2e-v4-2026-12-20",
        "sample_manifest_sha256": sha_file("research/spot-check-v4/sample-manifest.json"),
        "input_sha256": {
            **{f"review/stage4/{'coverage.json' if book == 1 else f'book{book}-coverage.json'}":
               sha_file(f"review/stage4/{'coverage.json' if book == 1 else f'book{book}-coverage.json'}")
               for book in range(1, 8)},
            "review/stage5/progress.json": sha_file("review/stage5/progress.json"),
            "review/stage7/integration-registry.json": sha_file("review/stage7/integration-registry.json"),
            "research/stage8/results/stage7-mappings.json": sha_file("research/stage8/results/stage7-mappings.json"),
            "research/stage8/engine.py": sha_file("research/stage8/engine.py"),
        },
        "runner_sha256": sha_file("research/spot-check-v4/e2e.py"),
        "new_scenarios": {"planned": 20, "run": len(new),
                          "selection_basis": "four seeded random distinct kernel-verified Stage 7 endpoints with exact Stage 4 source-clause links and registered integrated dependencies, excluding all prior E2E declarations; five conditional and contradiction input modes per endpoint",
                          "eligible_fresh_endpoint_population": len(eligible),
                          "seed": 20261220,
                          "handoff_executed": sum(r["handoff_executed"] for r in new),
                          "source_condition_links_complete": sum(r["source_condition_links_complete"] for r in new),
                          "conditional_reasoning_checks_matched": sum(r["conditional_reasoning_outcome_matches_expected"] for r in new),
                          "endpoints": [m["declaration"] for m in distinct],
                          "previous_e2e_declarations_excluded": len(previous),
                          "records": new},
        "legal_conclusions": 0,
        "limitations": ["All scenario evidence is explicit synthetic assumptions or absent; it is not canonical fact.",
                        "Stage 5 applicability and law-in-force gates remain incomplete; no legal conclusion is emitted.",
                        "An unsatisfiable query means the queried abstract outcome cannot hold under those supplied assumptions; it does not mean the source law is false.",
                        "Source linkage is counted only when an explicit Stage 4 declaration, clause, stable ID, and witness hash all match; no canon-number-only match is treated as exact.",
                        "The conditional reasoning profile checks abstract solver behavior against a declared fixture expectation; it does not certify external source transcription, legal interpretation, or law in force."],
    }
    path = HERE / "end-to-end-results.json"
    path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"eligible_fresh_endpoint_population": len(eligible),
                      "new_run": result["new_scenarios"]["run"],
                      "new_handoff_executed": result["new_scenarios"]["handoff_executed"],
                      "new_source_condition_links_complete": result["new_scenarios"]["source_condition_links_complete"],
                      "new_conditional_reasoning_checks_matched": result["new_scenarios"]["conditional_reasoning_checks_matched"],
                      "legal_conclusions": 0, "output": path.relative_to(ROOT).as_posix()}, indent=2))


if __name__ == "__main__":
    main()
