import json
import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class BookVInventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory = json.loads(
            (ROOT / "review/stage4/book5-coverage.json").read_text(encoding="utf-8")
        )
        cls.rows = cls.inventory["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}

    def test_archive_parser_and_version_reconciliation_counts_are_explicit(self):
        structure = self.inventory["structural_reconciliation"]
        self.assertEqual(structure["archived_parser_entries"], 114)
        self.assertEqual(structure["reconciled_candidate_clause_count"], 112)
        self.assertEqual(structure["registered_2022_replacement_clauses"], 6)
        self.assertEqual(structure["total_versioned_clause_witnesses"], 120)
        self.assertEqual(len(structure["archived_clauses_not_in_registered_replacement_text"]), 8)
        self.assertEqual(len(structure["archived_clause_labels_absent_from_replacement"]), 2)
        self.assertEqual(len(structure["archived_labels_reused_with_different_latin_text"]), 6)
        self.assertFalse(structure["parser_structure_and_versioned_structure_are_identical"])
        self.assertEqual(len(self.by_id), len(self.rows))

    def test_each_clause_has_an_exact_hashed_source_span(self):
        for row in self.rows:
            with self.subTest(stable_id=row["stable_id"]):
                span = row["source_witness"]
                self.assertIsNotNone(span["source_url"])
                self.assertRegex(span["source_sha256"], r"^[0-9a-f]{64}$")
                self.assertGreater(span["end"], span["start"])
                self.assertRegex(span["clause_text_sha256"], r"^[0-9a-f]{64}$")
                if row["english_text"] is not None:
                    translation = row["translation_witness"]
                    self.assertIsNotNone(translation)
                    self.assertGreater(translation["end"], translation["start"])
                    self.assertRegex(translation["clause_text_sha256"], r"^[0-9a-f]{64}$")

    def test_canon_1310_archive_and_amendment_versions_are_separate(self):
        old = self.by_id["CIC:1310:p3@archive-3a448a0dce8d"]
        amended = self.by_id["CIC:1310:p2@CIC:1310:whole:competentias_2022"]
        self.assertEqual(old["version_track"], "archived_edition_witness")
        self.assertEqual(old["reconciliation_status"], "historical_archive_clause_excluded_from_selected_amendment_witness")
        self.assertEqual(amended["version_track"], "registered_amendment_witness")
        self.assertEqual(amended["source_version"]["effective_date_recorded"], "2022-02-15")
        self.assertFalse(amended["source_version"]["law_in_force_certified"])
        self.assertNotEqual(old["stable_id"], amended["stable_id"])
        old_p1 = self.by_id["CIC:1310:p1@archive-3a448a0dce8d"]
        new_p1 = self.by_id["CIC:1310:p1@CIC:1310:whole:competentias_2022"]
        self.assertEqual(old_p1["reconciliation_status"], "same_clause_label_different_version_text")
        self.assertEqual(old_p1["candidate_replacement_version_id"], new_p1["source_version"]["id"])
        self.assertNotEqual(old_p1["latin_text"], new_p1["latin_text"])

    def test_canon_1308_amendment_witness_is_not_merged_with_archive(self):
        archived = self.by_id["CIC:1308:p5@archive-3a448a0dce8d"]
        replacement = self.by_id["CIC:1308:p4@CIC:1308:whole:competentias_2022"]
        self.assertEqual(archived["version_track"], "archived_edition_witness")
        self.assertEqual(replacement["version_track"], "registered_amendment_witness")
        self.assertNotEqual(archived["latin_text"], replacement["latin_text"])

    def test_complete_rows_have_clause_specific_compiled_theorem_witnesses(self):
        complete = [
            row for row in self.rows
            if row["mathematical_formalization"] == "complete"
        ]
        self.assertEqual(len(complete), 119)
        context_only = self.by_id["CIC:1283:main@archive-3a448a0dce8d"]
        self.assertEqual(context_only["mathematical_formalization"], "context_only")
        self.assertEqual(context_only["source_scope_status"], "heading_context_only")
        self.assertEqual(context_only["substantive_theorem_declarations"], [])
        self.assertEqual(context_only["lean_declarations"], [])
        for row in complete:
            with self.subTest(stable_id=row["stable_id"]):
                substantive = row["substantive_theorem_declarations"]
                self.assertTrue(substantive)
                self.assertTrue(any(name.startswith("canon") for name in substantive))
                if row["version_track"] == "registered_amendment_witness":
                    self.assertTrue(any(name.endswith("_2022_substantive") for name in substantive))
                self.assertIn("CanonLaw/Stage4/BookVSubstantive.lean", row["supporting_lean_modules"])
                locations = {x["name"]: x for x in row["declaration_locations"]}
                self.assertTrue(set(row["proved_theorem_declarations"]).issubset(locations))
                for theorem in row["proved_theorem_declarations"]:
                    module = locations[theorem]["module"]
                    self.assertIn(module, row["supporting_lean_modules"])
                    source = (ROOT / module).read_text(encoding="utf-8")
                    names = re.findall(r"^[ \t]*(?:theorem|lemma)[ \t\n]+([\w'!?]+)", source, re.M)
                    self.assertIn(theorem, names)
                if row["version_track"] == "archived_edition_witness":
                    self.assertTrue(
                        row["blocker"] is None
                        or row.get("reconciliation_status") == "same_clause_label_different_version_text"
                        or row.get("reconciliation_status") == "historical_archive_clause_excluded_from_selected_amendment_witness"
                    )
                else:
                    self.assertIsNone(row["blocker"])

    def test_primary_model_and_substantive_theorem_modules_are_distinguished(self):
        row = self.by_id["CIC:1279:p1@archive-3a448a0dce8d"]
        locations = {x["name"]: x["module"] for x in row["declaration_locations"]}
        self.assertEqual(row["lean_module"], "CanonLaw/Stage4/EcclesiasticalAdministration.lean")
        self.assertEqual(locations["canon1279_p1_substantive"],
                         "CanonLaw/Stage4/BookVSubstantive.lean")


if __name__ == "__main__":
    unittest.main()
