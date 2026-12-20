"""Rebuild Stage 8 logical-fragment, abstention, and coverage audit records."""
from __future__ import annotations

import json
import hashlib
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def run() -> dict:
    artifact = json.loads((RESULTS / "definition-mappings.json").read_text(encoding="utf-8"))
    mappings = artifact["definition_mappings"]
    rows = artifact["provision_mappings"]
    reasons = Counter(m.get("reason", "no reason recorded") for m in rows
                      if m.get("status") == "abstained_unsupported")
    no_export = [m for m in rows if m.get("status") == "no_elaborated_definition_export"]
    atoms = {a["id"]: a for m in mappings for a in m.get("atoms", [])}
    atom_mentions = sum(len(m.get("atoms", [])) for m in mappings)
    nat_projection_vars = {name: spec for m in mappings for name, spec in
                           m.get("solver_variables", {}).items() if spec.get("abstract_source_term")}
    feature_mappings = Counter(f for m in mappings for f in set(m.get("logical_features", [])))
    conditional_numeric = [m for m in mappings if "conditional_source_nat_term_equalities" in m.get("logical_features", [])]
    numeric_premises = [p for m in conditional_numeric for p in m.get("abstraction_premises", [])]
    proof_records = [m for m in mappings if m.get("lean_certificate")]
    solver_records = [m for m in mappings if m.get("solver_check", {}).get("status") in {"sat", "unsat"}]
    proof_log = (RESULTS / "lean-correspondence-compile.log").read_text(encoding="utf-8", errors="replace")
    result = {
        "mapping_coverage": artifact["coverage"],
        "logical_fragment": {
            "supported_proposition_operators": ["and", "or", "not", "iff", "implication via proposition-domain forall"],
            "supported_numeric_fragment": ["Nat equality/order", "Nat successor", "Nat addition", "Nat multiplication by a constant", "Nat-to-Int nonnegative representation", "theorem Nat source terms under explicit source-equality correspondence premises; realizability not inferred"],
            "not_semantically_inferred_from_labels": ["permission", "prohibition", "exception", "temporal relation", "identity relation", "authority relation", "procedure state"],
            "unsupported_or_abstaining": ["existential quantifiers", "data-universal quantifiers", "dependent or proof-dependent matches", "Nat subtraction", "nonlinear multiplication", "non-proposition declarations", "unrenderable correspondence proofs"],
        },
        "opaque_assumptions": {
            "unique_opaque_atoms": len(atoms), "atom_mentions_across_mappings": atom_mentions,
            "all_atoms_unasserted": all(a.get("fact_asserted") is False for a in atoms.values()),
            "abstract_nat_source_terms": len(nat_projection_vars),
            "abstract_nat_source_terms_are_typed": all(x.get("type") == "nat" and x.get("origin") for x in nat_projection_vars.values()),
            "theorem_mappings_with_required_source_nat_equalities": len(conditional_numeric),
            "required_theorem_source_nat_equality_mentions": len(numeric_premises),
            "all_source_nat_equalities_unasserted_and_realizability_unproved": all(
                p.get("fact_asserted") is False and p.get("realizability_proved") is False for p in numeric_premises),
            "all_abstract_theorem_nat_terms_have_explicit_equality_premises": all(
                {name for name, spec in m["solver_variables"].items() if spec.get("abstract_source_term")} ==
                {p["solver_variable"] for p in m.get("abstraction_premises", [])}
                for m in conditional_numeric),
            "all_required_source_nat_equalities_present_in_certificates": all(
                f"h_{p['solver_variable']} : {p['solver_variable']} = ({p['lean_source_term']})" in m["lean_certificate"]
                for m in conditional_numeric for p in m.get("abstraction_premises", [])),
            "limitation": "distinct opaque atoms and Nat projections are independent unless their exact Lean expressions are shared or an explicit correspondence premise is provided",
        },
        "feature_mapping_counts": dict(sorted(feature_mappings.items())),
        "numeric_translation_by_role": {
            "definitions": sum(m.get("role") == "definition" and "numeric_threshold" in m.get("logical_features", []) for m in mappings),
            "theorem_schemas": sum(m.get("role") == "source_theorem_rule_schema" and "numeric_threshold" in m.get("logical_features", []) for m in mappings),
            "theorem_schemas_requiring_source_nat_equalities": len(conditional_numeric),
            "note": "legacy mapping-coverage numeric_threshold_definition_mappings counts all rule roles; use this breakdown for definition-only counts"},
        "abstentions": {
            "provision_rows_by_reason": dict(sorted(reasons.items())),
            "non_proposition_or_unexported_rows": len(no_export),
            "unsupported_rows": sum(reasons.values()),
            "unique_declarations": sorted({m.get("declaration") for m in rows
                if m.get("status") in {"abstained_unsupported", "no_elaborated_definition_export"}}),
        },
        "verification_audit": {
            "lean_certificate_count": len(proof_records),
            "lean_error_lines": sum("error:" in line for line in proof_log.splitlines()),
            "all_solver_checked_mappings_have_lean_certificate": all(bool(m.get("lean_certificate")) for m in solver_records),
            "all_solver_checked_mappings_have_compiled_correspondence": all(m.get("proof_correspondence") == "lean_kernel_verified" for m in solver_records),
            "solver_checked_mapping_count": len(solver_records),
            "solver_sat_count": sum(m.get("solver_check", {}).get("status") == "sat" for m in solver_records),
            "solver_unsat_count": sum(m.get("solver_check", {}).get("status") == "unsat" for m in solver_records),
            "abstract_formula_tautology_count": sum(m.get("solver_check", {}).get("query", {}).get("negation_satisfiable") == "unsat" for m in solver_records),
            "abstract_formula_tautologies": [m["declaration"] for m in solver_records if
                m.get("solver_check", {}).get("query", {}).get("negation_satisfiable") == "unsat"],
            "tautology_interpretation": "formula is true in all abstract valuations under type domains; structural correspondence still does not establish a substantive legal finding",
        },
        "result_classes": {"solver": "Z3 satisfiability only", "Lean": "kernel proof for generated correspondence theorem", "legislative_certification": "separate Stage5 evidence gate", "legal_conclusion": "none inferred"},
    }
    try:
        from .mapping import all_provisions, Translator, lean_type, Unsupported
    except ImportError:
        from mapping import all_provisions, Translator, lean_type, Unsupported
    failed_names = {row["declaration"] for row in rows
                    if row.get("reason") == "no_renderable_correspondence_certificate"}
    extracted = {}
    for filename in ["lean-definitions.json", "stage4-linked-theorems.json", "book7-lean-theorems.json"]:
        extracted.update({record["name"]: record for record in
                          json.loads((RESULTS / filename).read_text(encoding="utf-8"))})
    stale_exports = []
    for mapping in mappings:
        record = extracted.get(mapping["declaration"])
        if record is None:
            stale_exports.append({"declaration": mapping["declaration"], "reason": "source_export_missing"})
            continue
        definition = mapping.get("role") == "definition"
        ast = record["value" if definition else "body"]
        current_hash = hashlib.sha256(json.dumps(ast, sort_keys=True).encode()).hexdigest()
        recorded_hash = mapping["source"].get("lean_ast_sha256" if definition else "ast_sha256")
        current_type_text = record["type_text"]
        recorded_type_text = mapping["source"].get("type" if definition else "type_text")
        if current_hash != recorded_hash or current_type_text != recorded_type_text:
            stale_exports.append({"declaration": mapping["declaration"], "reason": "expression_or_full_type_export_changed"})
    result["source_export_checkpoint"] = {
        "mappings_checked": len(mappings), "all_mapping_exports_current": not stale_exports,
        "stale_or_missing_exports": stale_exports,
        "scope": "current exported expression fingerprints and full type texts; production source files and legislative witnesses require separate verification"}
    result["source_normalization"] = {
        "policies": sorted({policy for mapping in mappings for policy in mapping["source"].get("extraction_normalization_policy", [])}),
        "mappings_with_recorded_policy": sum(bool(m["source"].get("extraction_normalization_policy")) for m in mappings),
        "original_binder_names_retained_in_exports": "lambda nodes retain original_name alongside the certificate binder name",
        "correspondence_basis": "source declaration applied to normalized parameters; certificates kernel-checked; no legal/source interpretation certified"}
    rendering_blockers = []
    for name in sorted(failed_names):
        translated = Translator(extracted[name]).translate()
        params = translated["lean_params"]
        reasons = []
        invalid_names = [p["name"] for p in params
                         if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", p["name"])]
        if invalid_names:
            reasons.append({"kind": "unrendered_hygienic_source_parameter_names", "names": invalid_names})
        elided = [a["lean_expression"] for a in translated["atoms"] if "⋯" in a["lean_expression"]]
        if elided:
            reasons.append({"kind": "source_pretty_printer_elides_proof_fields", "expressions": elided})
        if name.endswith(".classifiedHome"):
            reasons.append({"kind": "proof_dependent_source_match", "evidence": "explicit certificate_text guard in mapping.py"})
        env = {p["fvar_id"]: p["name"] for p in params}
        for param in params:
            try:
                lean_type(param["type"], env)
            except Unsupported as exc:
                reasons.append({"kind": "unrendered_binder_type", "parameter": param["name"], "reason": str(exc)})
        rendering_blockers.append({"declaration": name, "blockers": reasons or [
            {"kind": "unclassified_certificate_failure", "requires_further_inspection": True}]})
    result["certificate_rendering_blockers"] = rendering_blockers
    def provision_key(row):
        return (row.get("stage8_book", row.get("book")), row.get("stable_id") or
                (row.get("canon"), row.get("clause"), row.get("version_track")))
    mapped_provisions = {provision_key(row) for row in rows
                         if row.get("mapping_id") and not row.get("supplementary_authority_effect_id")}
    blocked = []
    for provision in all_provisions():
        key = provision_key(provision)
        if (provision.get("mathematical_formalization") not in
                {"complete", "complete_relative_to_local_witness"} or key in mapped_provisions):
            continue
        linked_rows = [row for row in rows if provision_key(row) == key]
        blocked.append({"book": key[0], "stable_id": provision.get("stable_id"),
            "canon": provision.get("canon"), "clause": provision.get("clause"),
            "version_track": provision.get("version_track"),
            "claimed_declarations": provision.get("lean_declarations", []),
            "source_witness": provision.get("source_witness") or provision.get("source"),
            "mapping_blockers": [{k: row[k] for k in
                ["declaration", "status", "reason"] if k in row} for row in linked_rows]})
    if len(blocked) != artifact["coverage"]["unmapped_eligible_provisions"]:
        raise AssertionError("unmapped provision audit and coverage disagree")
    result["unmapped_eligible_provisions"] = blocked
    # A result from a previous mapping batch must not certify the current
    # checkpoint. Publish its summary together with an explicit freshness flag.
    sweep_path = RESULTS / "mapping-scenario-checks.json"
    if sweep_path.exists():
        sweep = json.loads(sweep_path.read_text(encoding="utf-8"))
        current_hash = hashlib.sha256((RESULTS / "definition-mappings.json").read_bytes()).hexdigest()
        result["generated_mapping_scenarios"] = {
            "current_mapping_artifact": sweep.get("mapping_artifact_sha256") == current_hash,
            "distinct_mappings": sweep.get("distinct_mappings"),
            "summary": sweep.get("summary"), "limitations": sweep.get("limitations")}
    axiom_path = RESULTS / "lean-correspondence-axioms.json"
    if axiom_path.exists():
        ax = json.loads(axiom_path.read_text(encoding="utf-8"))
        current_hash = hashlib.sha256((HERE / "generated/LeanCorrespondenceCertificates.lean").read_bytes()).hexdigest()
        result["transitive_axiom_audit"] = {k: v for k, v in ax.items() if k != "records"}
        result["transitive_axiom_audit"]["current_certificate_artifact"] = ax.get("certificate_sha256") == current_hash
    analysis_path = RESULTS / "analysis.json"
    if analysis_path.exists():
        analysis = json.loads(analysis_path.read_text(encoding="utf-8"))
        checkpoint = analysis.get("source_mapping_checkpoint", {})
        result["aggregate_analysis_checkpoint"] = {
            "current_mapping_coverage": checkpoint.get("sha256") == hashlib.sha256((RESULTS / "mapping-coverage.json").read_bytes()).hexdigest(),
            "current_mapping_formulas": checkpoint.get("formula_artifact_sha256") == hashlib.sha256((RESULTS / "definition-mappings.json").read_bytes()).hexdigest(),
            "book_solver_mapping_counts": {book: row.get("typed_solver_rules") for book, row in analysis.get("book_coverage", {}).items()},
            "stage7_solver_rules_from_registry": analysis.get("adapters", {}).get("stage7", {}).get("solver_rules_from_registry")}
    (RESULTS / "stage8-logical-fragment-audit.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return result


if __name__ == "__main__":
    out = run()
    print(json.dumps({"mapping_coverage": out["mapping_coverage"],
        "opaque_assumptions": out["opaque_assumptions"],
        "abstention_rows": out["abstentions"]["unsupported_rows"],
        "verification_audit": out["verification_audit"]}, ensure_ascii=False, indent=2))
