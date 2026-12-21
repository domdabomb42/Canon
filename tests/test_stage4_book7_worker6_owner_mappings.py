import json
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class Worker6OwnerMappingIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = json.loads(
            (ROOT / "review/audit/comprehensive-semantic/integration/worker-6-batch-001-mapping-registry.json")
            .read_text(encoding="utf-8")
        )
        cls.coverage = json.loads(
            (ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8")
        )
        cls.coverage_by_id = {row["stable_id"]: row for row in cls.coverage["provisions"]}

    def test_owner_mappings_are_exact_and_zero_credit(self):
        self.assertEqual(self.registry["primary_credit"], 0)
        self.assertEqual(self.registry["unique_provisions"], 45)
        self.assertEqual(len(self.registry["entries"]), 45)
        self.assertEqual(len({row["stable_id"] for row in self.registry["entries"]}), 45)
        for entry in self.registry["entries"]:
            coverage = self.coverage_by_id[entry["stable_id"]]
            expected = [item["name"] for item in entry["declarations"]]
            self.assertEqual(coverage["lean_declarations"], expected, entry["stable_id"])
            self.assertEqual(coverage["mathematical_formalization"], "complete", entry["stable_id"])
            self.assertTrue(coverage["source_linked_clause_model"], entry["stable_id"])

    def test_canon_1572_items_have_distinct_exact_source_spans(self):
        item3 = self.coverage_by_id["CIC:1572:maini3@archive-7eb4bdf06c28"]
        item4 = self.coverage_by_id["CIC:1572:maini4@archive-7eb4bdf06c28"]
        self.assertEqual((item3["source_witness"]["start"], item3["source_witness"]["end"]), (53892, 53980))
        self.assertEqual((item4["source_witness"]["start"], item4["source_witness"]["end"]), (53981, 54066))
        self.assertLess(item3["source_witness"]["end"], item4["source_witness"]["start"])
        self.assertNotEqual(item3["source_witness"]["clause_text_sha256"], item4["source_witness"]["clause_text_sha256"])

    def test_canon_1575_translation_scope_issue_stays_out_of_formal_mapping_claim(self):
        row = self.coverage_by_id["CIC:1575:main@archive-7eb4bdf06c28"]
        self.assertIsNotNone(row["translation_witness"])
        self.assertEqual(row["english_language_status"], "language_unverified")
        self.assertEqual(row["alignment_status"], "translation_scope_discrepancy_open")
        self.assertEqual(
            row["translation_scope_disposition"]["status"],
            "open_category2_translation_scope_discrepancy",
        )
        self.assertIn("vel", row["translation_scope_disposition"]["latin_witness"]["text"])
        self.assertIn("and their suggestions", row["translation_scope_disposition"]["english_witness"]["text"])
        self.assertIn("ExpertSelectionReviewByCanon1575", row["lean_declarations"])


if __name__ == "__main__":
    unittest.main()
