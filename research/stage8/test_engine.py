from __future__ import annotations

import unittest

from research.stage8 import engine


class Stage8EngineTests(unittest.TestCase):
    def test_supplementary_authority_mapping_is_source_specific_and_single_anchor(self):
        from research.stage8.mapping import provision_declarations, supplementary_link, supplementary_source_reference
        from hashlib import sha256
        module = "CanonLaw.Stage4.ReligiousDismissal"
        file = "CanonLaw/Stage4/ReligiousDismissal.lean"
        primary, supplemental = module + ".PrimaryRule", module + ".SupplementalRule"
        provision = {"lean_module": module, "lean_declarations": [primary],
            "supplementary_authority_declarations": [supplemental],
            "supplementary_authority_effect_id": "rescript_699_2026", "supplementary_authority_mapping_anchor": True}
        by_file = {(file, name.rsplit(".", 1)[-1]): [{"kind": "def", "name": name}]
                   for name in (primary, supplemental)}
        self.assertEqual(set(provision_declarations(provision, by_file)), {primary, supplemental})
        archive = {**provision, "supplementary_authority_mapping_anchor": False}
        self.assertEqual(provision_declarations(archive, by_file), [primary])
        self.assertEqual(supplementary_link(provision, primary), {})
        self.assertEqual(supplementary_link(provision, supplemental)["supplementary_authority_effect_id"], "rescript_699_2026")
        source = supplementary_source_reference("rescript_699_2026")
        self.assertIn("Superior maior monasterii", source["latin_text"])
        self.assertEqual(sha256(source["latin_text"].encode("utf-8")).hexdigest(), source["source_witness"]["clause_text_sha256"])
        self.assertEqual(source["legislative_applicability"], "not_certified")

    def test_legislative_unknowns_are_distinct_from_explicit_negative_evidence(self):
        from research.stage8.legislative_certification import _field_evidence, _applicability_blockers, _source_witness_complete
        missing = _field_evidence({}, "fully_integrated")
        unknown = _field_evidence({"fully_integrated": None}, "fully_integrated")
        negative = _field_evidence({"fully_integrated": False}, "fully_integrated")
        self.assertNotEqual(missing, unknown)
        self.assertNotEqual(unknown, negative)
        self.assertNotEqual(missing, negative)
        for value in [None, False, "unknown"]:
            self.assertEqual(_applicability_blockers({"unresolved_applicability": value}),
                ["applicability_resolution_evidence_missing_or_invalid"])
        self.assertEqual(_applicability_blockers({}), ["applicability_resolution_evidence_missing_or_invalid"])
        self.assertEqual(_applicability_blockers({"unresolved_applicability": []}), [])
        self.assertEqual(_applicability_blockers({"unresolved_applicability": ["external premise"]}),
                         ["unresolved_applicability_items"])
        witness = {"source": {"latin_url": "https://example.invalid/source", "latin_sha256": "fixture",
            "source_text_sha256": "fixture"}, "latin_excerpt_sha256": "fixture",
            "alignment_status": "reviewed", "source_span_present": "unknown"}
        self.assertFalse(_source_witness_complete(witness))

    def test_source_conditionals_preserve_active_and_inactive_branches(self):
        import json
        from pathlib import Path
        from research.stage8.run_mapping_scenarios import valuations, evaluate
        mappings = json.loads((Path(__file__).with_name("results") / "definition-mappings.json").read_text(encoding="utf-8"))["definition_mappings"]
        mapping = next(m for m in mappings if m["declaration"] ==
            "CanonLaw.Stage4.PenalLaw.PenaltyRemittedByCanon1359")
        self.assertEqual(mapping["proof_correspondence"], "lean_kernel_verified")
        self.assertIn("proposition_conditional", mapping["logical_features"])
        membership = mapping["formula"]["and"][0]["var"]
        branches = mapping["formula"]["and"][1]["or"]
        condition = branches[0]["and"][0]["var"]
        omitted = branches[0]["and"][1]["not"][0]["var"]
        named = branches[1]["and"][1]["var"]
        for active, omission, naming, expected in [(True, False, False, True),
                (True, True, True, False), (False, True, True, True), (False, False, False, False)]:
            values = {membership: True, condition: active, omitted: omission, named: naming}
            self.assertEqual(evaluate(mapping["formula"], values), expected)
            scenario = {"variables": mapping["solver_variables"], "rules": [], "evidence": [
                {"id": key, "status": "assumed", "formula": {"eq": [{"var": key}, value]},
                 "provenance": "synthetic conditional branch test; no legal fact asserted"}
                for key, value in values.items()]}
            self.assertEqual(engine.solve(scenario, mapping["formula"])["query"]["satisfiable"],
                             "sat" if expected else "unsat")
        self.assertEqual(len(list(valuations(mapping))), 2 ** len(mapping["solver_variables"]))
        nested = next(m for m in mappings if m["declaration"] ==
            "CanonLaw.Stage4.PiousFoundations.OrdinaryForFiduciaryGoodsByCanon1302p3")
        self.assertIn("proposition_conditional", nested["logical_features"])
        self.assertEqual(nested["proof_correspondence"], "lean_kernel_verified")
        self.assertEqual(len(list(valuations(nested))), 2 ** len(nested["solver_variables"]))

    def test_certificate_rendering_is_independent_of_dictionary_order(self):
        import copy
        import json
        from pathlib import Path
        from research.stage8.mapping import certificate_text
        mappings = json.loads((Path(__file__).with_name("results") / "definition-mappings.json").read_text(encoding="utf-8"))["definition_mappings"]
        mapping = next(m for m in mappings if m["declaration"] ==
            "CanonLaw.Stage4.TemporalLawNorms.established_status_persists")
        reversed_mapping = copy.deepcopy(mapping)
        reversed_mapping["solver_variables"] = dict(reversed(list(mapping["solver_variables"].items())))
        self.assertEqual(certificate_text(mapping), certificate_text(reversed_mapping))
        self.assertEqual(certificate_text(mapping), mapping["lean_certificate"])

    def test_extractor_normalization_retains_source_and_cleans_hygienic_binders(self):
        import json
        from pathlib import Path
        results = Path(__file__).with_name("results")
        definitions = json.loads((results / "lean-definitions.json").read_text(encoding="utf-8"))
        record = next(r for r in definitions if r["name"] ==
            "CanonLaw.Stage4.PenalLaw.EffectPermittedByCanon1338p2")
        self.assertEqual(record["value"]["name"], "stage8_param_0")
        self.assertNotEqual(record["value"]["name"], record["value"]["original_name"])
        self.assertTrue(record["value_text"])
        self.assertIn("hygienic lambda binder alpha-renaming", record["normalization_policy"])
        theorems = json.loads((results / "stage4-linked-theorems.json").read_text(encoding="utf-8"))
        reduced = next(r for r in theorems if r["name"] ==
            "CanonLaw.Stage4.PenalLaw.canon1348_acquittal_does_not_itself_establish_guilt")
        def contains_let(node):
            if isinstance(node, dict):
                return node.get("tag") == "let" or any(contains_let(v) for v in node.values())
            return isinstance(node, list) and any(contains_let(v) for v in node)
        self.assertFalse(contains_let(reduced["body"]))
        self.assertTrue(reduced["type_text"])
        self.assertIn("capture-avoiding zeta reduction", reduced["normalization_policy"])
        mappings = json.loads((results / "definition-mappings.json").read_text(encoding="utf-8"))["definition_mappings"]
        for name in [record["name"], reduced["name"],
                     "CanonLaw.Stage4.JuridicAggregates.unequal_decision_weights_do_not_alter_collegial_classification"]:
            mapping = next(m for m in mappings if m["declaration"] == name)
            self.assertEqual(mapping["proof_correspondence"], "lean_kernel_verified")
            self.assertTrue(mapping["source"]["extraction_normalization_policy"])
            self.assertNotIn("⋯", mapping["lean_certificate"])

    def test_seven_book_analysis_uses_source_mapping_checkpoint(self):
        import contextlib
        import io
        import json
        from research.stage8 import analyze
        with contextlib.redirect_stdout(io.StringIO()):
            analyze.run()
        report = json.loads((analyze.OUT / "analysis.json").read_text(encoding="utf-8"))
        mappings = json.loads((analyze.OUT / "definition-mappings.json").read_text(encoding="utf-8"))["definition_mappings"]
        self.assertEqual(set(report["book_coverage"]), {str(b) for b in range(1, 8)})
        for book, row in report["book_coverage"].items():
            expected = sum(m.get("solver_check", {}).get("status") in {"sat", "unsat"} and
                any(str(ref["book"]) == book for ref in m["provision_refs"]) for m in mappings)
            self.assertEqual(row["typed_solver_rules"], expected)
            self.assertEqual(row["source_mapping_coverage"], report["source_mapping_checkpoint"]["coverage"]["per_book"][book])
            self.assertGreater(expected, 0)
        self.assertEqual(report["adapters"]["stage7"]["status"],
                         "available_proof_backed_theorem_schemas")
        self.assertEqual(report["adapters"]["stage7"]["solver_rules_from_registry"],
                         len(json.loads((analyze.OUT / "adapters.json").read_text(encoding="utf-8"))[
                             "stage7_solver_rules"]))

    def test_theorem_numeric_projection_equalities_are_explicit_unasserted_premises(self):
        import json
        from pathlib import Path
        artifact = json.loads((Path(__file__).with_name("results") / "definition-mappings.json").read_text(encoding="utf-8"))
        mapping = next(m for m in artifact["definition_mappings"] if m["declaration"] ==
            "CanonLaw.Stage4.DecreeResponseTime.default_deadline_is_later_than_receipt_date")
        self.assertEqual(mapping["proof_correspondence"], "lean_kernel_verified")
        premises = mapping["abstraction_premises"]
        self.assertEqual(len(premises), 2)
        self.assertTrue(all(p["fact_asserted"] is False and p["realizability_proved"] is False for p in premises))
        for premise in premises:
            self.assertIn(f"h_{premise['solver_variable']} : {premise['solver_variable']} = ({premise['lean_source_term']})",
                          mapping["lean_certificate"])
        # This is an abstract source-theorem instance under assumed values;
        # no concrete ResponseCase or calendar witness has been constructed.
        left, right = [node["var"] for node in mapping["formula"]["lt"]]
        for before, after, expected in [(0, 1, "sat"), (1, 0, "unsat")]:
            scenario = {"variables": mapping["solver_variables"], "evidence": [
                {"id": name, "status": "assumed", "formula": {"eq": [{"var": name}, value]},
                 "provenance": "synthetic numeric projection test; realizability unproved"}
                for name, value in [(left, before), (right, after)]], "rules": []}
            self.assertEqual(engine.solve(scenario, mapping["formula"])["query"]["satisfiable"], expected)

    def test_nat_boundary_sweep_distinguishes_domain_inconsistency(self):
        scenario = {"variables": {"n": {"type": "nat"}}, "evidence": [], "rules": []}
        sweep = engine.boundary_sweep("n", [-1, 0, 1], {"ge": [{"var": "n"}, 1]}, scenario)
        self.assertEqual([r["solver_status"] for r in sweep["cases"]], ["unsat", "sat", "sat"])
        self.assertEqual(sweep["cases"][0]["domain_status"], "outside_nat_domain")
        self.assertEqual([r["query"]["satisfiable"] for r in sweep["cases"]], ["unsat", "unsat", "sat"])
        with self.assertRaises(engine.Unsupported):
            engine.boundary_sweep("n", [True], True, scenario)

    def test_source_parameter_rendering_preserves_indices_and_rejects_dependence(self):
        from research.stage8.mapping import lean_type
        nat = {"tag": "const", "name": "Nat"}
        predicate = {"tag": "forall", "domain_is_prop": False,
            "type": nat, "body": {"tag": "sort", "level": "0"}}
        self.assertEqual(lean_type(predicate), "(Nat → Prop)")
        indexed = {"tag": "app", "fn": {"tag": "const", "name": "Source.Indexed"},
            "args": [{"tag": "fvar", "id": "scope"}, nat]}
        self.assertEqual(lean_type(indexed, {"scope": "s"}), "(@Source.Indexed s Nat)")
        with self.assertRaises(engine.Unsupported):
            lean_type(indexed, {})
        with self.assertRaises(engine.Unsupported):
            lean_type({**predicate, "body": {"tag": "bvar", "index": 0}})
        with self.assertRaises(engine.Unsupported):
            lean_type({**predicate, "domain_is_prop": True})

    def test_mapping_scenario_evaluator_detects_false_conditionals_and_boundaries(self):
        from research.stage8.run_mapping_scenarios import evaluate, valuations
        formula = {"implies": [{"var": "p"}, {"eq": [{"var": "n"}, 3]}]}
        mapping = {"formula": formula, "solver_variables": {"p": {"type": "bool"}, "n": {"type": "nat"}}}
        cases = list(valuations(mapping))
        self.assertTrue(any(v["p"] and v["n"] == 3 for _, v in cases))
        self.assertTrue(any(v["p"] and v["n"] == 2 for _, v in cases))
        for _, values in cases:
            scenario = {"variables": mapping["solver_variables"], "rules": [], "evidence": [
                {"id": key, "status": "assumed", "formula": {"eq": [{"var": key}, value]},
                 "provenance": "synthetic test"} for key, value in values.items()]}
            result = engine.solve(scenario, formula)
            self.assertEqual(result["query"]["satisfiable"], "sat" if evaluate(formula, values) else "unsat")
        with self.assertRaises(ValueError):
            evaluate({"unsupported": []}, {})

    def test_equivalence_translation_in_both_directions(self):
        from research.stage8.run_mapping_scenarios import evaluate
        formula = {"iff": [{"var": "p"}, {"not": [{"var": "q"}]}]}
        for p in [False, True]:
            for q in [False, True]:
                self.assertEqual(evaluate(formula, {"p": p, "q": q}), p != q)

    def scenario(self):
        return {"id": "test", "variables": {"p": {"type": "bool"}, "q": {"type": "bool"},
            "n": {"type": "int"}}, "evidence": [], "rules": []}

    def test_unknown_is_free_and_never_encoded_as_false(self):
        s = self.scenario()
        s["evidence"] = [{"id": "unknown-p", "status": "unknown", "formula": {"var": "p"}, "provenance": "fixture"}]
        r = engine.solve(s, {"var": "p"})
        self.assertEqual(r["solver_status"], "sat")
        self.assertEqual(r["query"]["satisfiable"], "sat")
        self.assertEqual(r["query"]["negation_satisfiable"], "sat")
        self.assertEqual(r["active_evidence"], [])

    def test_established_explicit_fact_constrains_query(self):
        s = self.scenario()
        s["evidence"] = [{"id": "known-p", "status": "established", "formula": {"var": "p"}, "provenance": "fixture"}]
        r = engine.solve(s, {"var": "p"})
        self.assertEqual(r["query"]["negation_satisfiable"], "unsat")

    def test_explicit_contradiction_is_unsatisfiable(self):
        s = self.scenario()
        s["evidence"] = [
            {"id": "p", "status": "established", "formula": {"var": "p"}, "provenance": "fixture"},
            {"id": "not-p", "status": "assumed", "formula": {"not": [{"var": "p"}]}, "provenance": "fixture"}]
        self.assertEqual(engine.solve(s)["solver_status"], "unsat")

    def test_integer_linear_fragment_and_constant_multiply(self):
        s = self.scenario()
        q = {"gt": [{"mul": [2, {"var": "n"}]}, 3]}
        self.assertEqual(engine.solve(s, q)["query"]["satisfiable"], "sat")
        self.assertEqual(engine.solve(s, q)["query"]["negation_satisfiable"], "sat")

    def test_nat_is_encoded_as_nonnegative_integer(self):
        s = {"variables": {"years": {"type": "nat"}}, "evidence": [], "rules": []}
        self.assertEqual(engine.solve(s, {"lt": [{"var": "years"}, 0]})["query"]["satisfiable"], "unsat")
        self.assertEqual(engine.solve(s, {"ge": [{"var": "years"}, 0]})["query"]["negation_satisfiable"], "unsat")

    def test_generated_mapping_artifact_keeps_opaque_props_unasserted(self):
        import json
        from pathlib import Path
        artifact = Path(__file__).with_name("results") / "definition-mappings.json"
        result = json.loads(artifact.read_text(encoding="utf-8"))
        self.assertEqual(result["coverage"]["lean_compilation"], "passed")
        self.assertTrue(all(atom["fact_asserted"] is False
                            for mapping in result["definition_mappings"]
                            for atom in mapping["atoms"]))
        self.assertEqual(result["coverage"]["solver_sat_checked_definition_mappings"],
                         result["coverage"]["total_mapped_rules"])
        self.assertEqual(result["coverage"]["lean_verified_correspondence_certificates"],
                         sum(bool(m.get("lean_certificate")) for m in result["definition_mappings"]))
        numeric_schema = next(m for m in result["definition_mappings"]
            if m["declaration"] == "CanonLaw.BookVII.ProceduralRules.canon1425_reserved_panel_requires_three_judges")
        self.assertIn("theorem_numeric_nat_int_bridge", numeric_schema["logical_features"])
        self.assertEqual(numeric_schema["proof_correspondence"], "lean_kernel_verified")

    def test_source_linked_scenario_suite_has_positive_negative_and_boundary_cases(self):
        from research.stage8.run_scenario_checks import run
        result = run()
        by_id = {x["id"]: x for x in result["cases"]}
        self.assertEqual(by_id["canon1400-positive-alternative"]["solver_status"], "sat")
        self.assertEqual(by_id["canon1400-boundary-trigger-absent"]["solver_status"], "sat")
        self.assertEqual(by_id["canon1400-contradictory-evidence"]["solver_status"], "unsat")
        self.assertEqual([x["predicate_satisfiability"] for x in result["numeric_boundary_cases"]],
                         ["unsat", "sat"])
        self.assertEqual([x["solver_status"] for x in result["source_numeric_schema_cases"]],
                         ["sat", "unsat"])

    def test_legislative_certification_fails_closed_on_stage5_evidence(self):
        from research.stage8.legislative_certification import certify
        result = certify()
        self.assertEqual(result["provisions_evaluated"], 3770)
        self.assertEqual(result["legislative_certifications"], 0)
        self.assertGreater(result["blocker_counts_nonexclusive"].get("law_in_force_not_certified_by_stage5", 0), 0)
        self.assertEqual(result["blocker_counts_nonexclusive"].get("source_linked_stage8_rule_missing", 0), 0)
        self.assertEqual(result["blocker_counts_nonexclusive"].get("stage4_source_scope_context_only", 0), 1)
        context = next(row for row in result["records"]
                       if row["stable_id"] == "CIC:1283:main@archive-3a448a0dce8d")
        self.assertEqual(context["source_scope_status"], "context_only_not_an_operative_rule")
        self.assertEqual(context["status"], "not_certified")

    def test_rejects_unsupported_and_nonlinear_translation(self):
        s = self.scenario()
        with self.assertRaises(engine.Unsupported): engine.solve(s, {"forall": []})
        with self.assertRaises(engine.Unsupported): engine.solve(s, {"gt": [
            {"mul": [{"var": "n"}, {"var": "n"}]}, 1]})

    def test_missing_provenance_and_undeclared_symbol_fail_closed(self):
        s = self.scenario()
        s["evidence"] = [{"id": "bad", "status": "assumed", "formula": {"var": "p"}}]
        with self.assertRaises(ValueError): engine.solve(s)
        with self.assertRaises(engine.Unsupported): engine.solve(self.scenario(), {"var": "undeclared"})

    def test_implication_returns_conditional_counterexample(self):
        s = self.scenario()
        r = engine.implies(s, {"var": "p"}, {"var": "q"})
        self.assertEqual(r["solver_status"], "sat")
        self.assertEqual(r["counterexample"]["p"], True)
        self.assertEqual(r["counterexample"]["q"], False)

    def test_deontic_conflicts_require_same_act_and_joint_model(self):
        s = self.scenario()
        s["rules"] = [
            {"id": "o", "source": "fixture", "verification": "research_assumption", "deontic": "obligation", "act": "x", "formula": {"var": "p"}},
            {"id": "p", "source": "fixture", "verification": "research_assumption", "deontic": "prohibition", "act": "x", "formula": {"var": "q"}}]
        self.assertEqual(len(engine.detect_deontic_conflicts(s)), 1)
        s["evidence"] = [{"id": "exclusive", "status": "established", "formula": {"not": [{"and": [{"var": "p"}, {"var": "q"}]}]}, "provenance": "fixture"}]
        self.assertEqual(engine.detect_deontic_conflicts(s), [])

    def test_implication_and_redundancy(self):
        s = self.scenario()
        s["rules"] = [
            {"id": "strong", "source": "fixture", "verification": "research_assumption", "formula": {"and": [{"var": "p"}, {"var": "q"}]}},
            {"id": "weak", "source": "fixture", "verification": "research_assumption", "formula": {"var": "p"}}]
        rows = engine.redundancy_and_implications(s)
        self.assertTrue(any(x["from"] == "strong" and x["implies"] == "weak" for x in rows))

    def test_unverified_registered_rule_is_not_solver_premise(self):
        s = self.scenario()
        s["rules"] = [{"id": "unverified", "source": "registry", "verification": "registered_unverified", "formula": {"var": "p"}}]
        r = engine.solve(s, {"var": "p"})
        self.assertEqual(r["unsupported_rules"], ["unverified"])
        self.assertEqual(r["query"]["negation_satisfiable"], "sat")

    def test_prerequisite_cycles_exclude_citations(self):
        r = engine.dependency_analysis([
            {"from": "a", "to": "b", "kind": "prerequisite", "evidence_status": "reviewed_assumption"},
            {"from": "b", "to": "a", "kind": "prerequisite", "evidence_status": "reviewed_assumption"},
            {"from": "c", "to": "d", "kind": "citation", "evidence_status": "lean_verified"}], ["a"])
        self.assertEqual(r["circular_prerequisites"], [["a", "b"]])
        self.assertEqual(r["reachable_dead_ends"], ["a", "b"])

    def test_boundary_sweep_and_enum_schema(self):
        s = self.scenario()
        rows = engine.boundary_sweep("n", [0, 1], {"ge": [{"var": "n"}, 1]}, s)
        self.assertEqual([x["value"] for x in rows["cases"]], [0, 1])
        e = {"variables": {"color": {"type": "enum", "values": ["red", "blue"]}}, "evidence": [], "rules": []}
        q = {"eq": [{"var": "color"}, {"enum_value": ["color", "blue"]}]}
        result = engine.solve(e, q)
        self.assertEqual(result["solver_status"], "sat")
        self.assertEqual(result["query_witness"]["color"], "blue")

    def test_book1_majority_adapter_boundary_query_is_the_count_predicate(self):
        from research.stage8.analyze import build_examples
        scenario = build_examples()
        majority = {"gt": [{"mul": [2, {"var": "votes"}]}, {"var": "electorate"}]}
        result = engine.solve(scenario, majority)
        self.assertEqual(result["query"]["satisfiable"], "sat")
        self.assertEqual(result["query"]["negation_satisfiable"], "sat")
        fixed = dict(scenario)
        fixed["evidence"] = scenario["evidence"] + [{"id": "three-two", "status": "assumed",
            "formula": {"and": [{"eq": [{"var": "votes"}, 2]}, {"eq": [{"var": "electorate"}, 3]}]},
            "provenance": "finite boundary test"}]
        self.assertEqual(engine.solve(fixed, majority)["query"]["negation_satisfiable"], "unsat")

    def test_stage5_metadata_and_proof_backed_stage7_schemas_are_adapted(self):
        from research.stage8.analyze import adapt_registries
        summary, records = adapt_registries()
        self.assertEqual(summary["stage7"]["status"], "available_proof_backed_theorem_schemas")
        self.assertEqual(summary["stage7"]["dependency_counts"]["integrated"],
                         sum(x["status"] == "integrated" for x in records["stage7_dependencies"]))
        self.assertEqual(len(records["stage7_dependencies"]),
                         sum(summary["stage7"]["dependency_counts"].values()))
        self.assertTrue(summary["stage7"]["mapping_registry_hash_matches"])
        self.assertEqual(summary["stage7"]["solver_rules_from_registry"],
                         len(records["stage7_solver_rules"]))
        self.assertGreater(summary["stage7"]["solver_rules_from_registry"], 0)
        self.assertGreaterEqual(summary["stage7"]["proof_backed_dependency_rows"], 48)
        self.assertTrue(all(rule["verification"] == "lean_verified"
                            for rule in records["stage7_solver_rules"]))
        self.assertTrue(all(rule["atom_namespaced"] for rule in records["stage7_solver_rules"]))
        self.assertEqual(len(records["stage5_provisions"]), 3770)
        self.assertTrue(any((x.get("legislative_version") or {}).get("instrument_id")
                            for x in records["stage5_provisions"]))
        self.assertTrue(any(x.get("stage5_status") == "partially_integrated_recorded_version_only"
                            for x in records["stage5_provisions"]))
        self.assertTrue(all(not x["fully_integrated"] for x in records["stage5_provisions"]))


if __name__ == "__main__": unittest.main()
