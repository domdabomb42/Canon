from __future__ import annotations

import csv
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import analyze


class Book1ResearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = ROOT / "review/stage4/coverage.json"
        cls.witness = ROOT / "data/processed/reconciled-candidate-inventory.json"

    def test_all_clauses_and_canons_are_enumerated(self):
        _, provisions, witness = analyze.load_inventory(self.coverage, self.witness)
        self.assertEqual(len(provisions), 367)
        self.assertEqual(len(witness), 367)
        self.assertEqual({int(p["canon"]) for p in provisions}, set(range(1, 204)))

    def test_missing_or_duplicated_clause_fails(self):
        original = json.loads(self.coverage.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "coverage.json"
            for mutation in ("missing", "duplicate"):
                copy = json.loads(json.dumps(original))
                if mutation == "missing":
                    copy["provisions"].pop()
                else:
                    copy["provisions"][-1] = copy["provisions"][0]
                path.write_text(json.dumps(copy), encoding="utf-8")
                with self.subTest(mutation=mutation):
                    with self.assertRaises(ValueError):
                        analyze.load_inventory(path, self.witness)

    def test_missing_local_witness_fails_without_substitution(self):
        with tempfile.TemporaryDirectory() as directory:
            missing = Path(directory) / "missing-source.json"
            with self.assertRaisesRegex(FileNotFoundError, "will not fetch or invent"):
                analyze.load_inventory(self.coverage, missing)

    def test_reference_resolution_is_explicit(self):
        _, provisions, witness = analyze.load_inventory(self.coverage, self.witness)
        edges, external, unresolved = analyze.textual_references(provisions, witness)
        self.assertEqual((len(edges), len(external), len(unresolved)), (39, 9, 0))
        self.assertEqual({e["target_canon"] for e in edges if e["source"] == "c158.p2"},
                         set(range(165, 180)))
        c176 = [e for e in edges if e["source"] == "c176.main"]
        self.assertTrue(any(e["target"] == "c119.maini1" and
                            e["resolution"] == "exact_clause" for e in c176))
        self.assertTrue(any(e["source"] == "c198.main" and
                            e["target_canon"] == 1362 for e in external))

    def test_scc_does_not_promote_a_reference_cycle_to_law(self):
        nodes = ["c1.main", "c2.main", "c3.main"]
        edges = [{"source": "c1.main", "target": "c2.main"},
                 {"source": "c2.main", "target": "c1.main"}]
        self.assertEqual(analyze.strongly_connected(nodes, edges), [["c1.main", "c2.main"]])
        self.assertEqual(analyze.strongly_connected(nodes, edges[:1]), [])

    def test_bounded_cases_change_one_count_only(self):
        cases = analyze.bounded_cases()
        self.assertEqual(len(cases), 16)
        for case in cases:
            self.assertEqual(case["changed_facts"], 1)
            self.assertFalse(case["before"])
            self.assertTrue(case["after"])
            self.assertIn("gate_only", case["scope"])

    def test_generated_linear_graph_keeps_all_nodes_and_distance_scaling(self):
        nodes = [f"c{i}.main" for i in range(1, 5)]
        edges = [{"source": "c1.main", "target": "c2.main",
                  "surface": "near", "resolution": "canon_anchor"},
                 {"source": "c1.main", "target": "c4.main",
                  "surface": "far", "resolution": "canon_anchor"}]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "graph.svg"
            analyze.render_line_graph(nodes, edges, path)
            svg = path.read_text(encoding="utf-8")
            self.assertEqual(svg.count("<circle "), 4)
            self.assertEqual(svg.count("<path "), 2)
            self.assertIn("near", svg)
            self.assertIn("far", svg)
            self.assertTrue(path.with_suffix(".html").exists())

    def test_saved_results_are_complete_and_conservative(self):
        summary = json.loads((HERE / "results/summary.json").read_text(encoding="utf-8"))
        graph = json.loads((HERE / "results/dependencies.json").read_text(encoding="utf-8"))
        with (HERE / "results/coverage.csv").open(encoding="utf-8", newline="") as stream:
            coverage = list(csv.DictReader(stream))
        with (HERE / "results/findings.csv").open(encoding="utf-8", newline="") as stream:
            findings = list(csv.DictReader(stream))
        self.assertEqual(summary["counts"]["clauses"], 367)
        self.assertTrue(summary["production_lean_unchanged"])
        self.assertEqual(len(coverage), 367)
        self.assertEqual(len({r["clause_id"] for r in coverage}), 367)
        self.assertEqual(len(graph["nodes"]), 367)
        self.assertEqual(graph["validated_legal_prerequisite_edges"], [])
        self.assertEqual(graph["potential_circular_legal_prerequisites"], [])
        self.assertTrue(all(r["status"] in {"verified", "conditional", "candidate", "unsupported"}
                            for r in findings))
        self.assertTrue(any(r["id"] == "B1-MODEL-001" for r in findings))
        reversal = next(r for r in findings if r["id"] == "B1-REVERSAL-001")
        self.assertEqual(reversal["status"], "verified")
        self.assertEqual(reversal["canons"], "119;176")
        outcomes = json.loads((HERE / "results/outcome-coverage.json").read_text(encoding="utf-8"))
        self.assertEqual(outcomes["legal_gap_claims"], [])
        self.assertEqual([x["clause"] for x in outcomes["incomplete_models"]], ["c158.p2"])

    def test_research_lean_probes_compile(self):
        for name in ("ResearchWitnesses.lean", "GeneratedBoundaries.lean"):
            with self.subTest(name=name):
                result = subprocess.run(["lake", "env", "lean", f"research/book1/proofs/{name}"],
                                        cwd=ROOT, capture_output=True, text=True,
                                        encoding="utf-8", errors="replace", timeout=120)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_research_proofs_have_no_forbidden_admissions_or_axioms(self):
        for path in (HERE / "proofs").glob("*.lean"):
            with self.subTest(path=path.name):
                from audit import inspect_source
                self.assertEqual(inspect_source(path.read_text(encoding="utf-8")), [])


if __name__ == "__main__":
    unittest.main()
