import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from audit_legislative_mappings import (
    target_covers_provision,
    formatting_diagnostic
)

class LegislativeMappingTests(unittest.TestCase):

    def test_whole_canon_scope(self):
        target = {"paragraph": None, "item": None}
        self.assertTrue(target_covers_provision(target, "main"))
        self.assertTrue(target_covers_provision(target, "p3i2"))

    def test_paragraph_scope(self):
        target = {"paragraph": 2, "item": None}
        self.assertTrue(target_covers_provision(target, "p2"))
        self.assertTrue(target_covers_provision(target, "p2i1"))
        self.assertFalse(target_covers_provision(target, "p1"))
        self.assertFalse(target_covers_provision(target, "p20"))

    def test_item_scope(self):
        target = {"paragraph": 1, "item": 2}
        self.assertTrue(target_covers_provision(target, "p1i2"))
        self.assertFalse(target_covers_provision(target, "p1"))
        self.assertFalse(target_covers_provision(target, "p1i1"))

    def test_spacing_is_not_certification(self):
        self.assertEqual(
            formatting_diagnostic("declaration", "de claration"),
            "spacing_only_pending_visual_collation"
        )

    def test_substantive_differences_preserved(self):
        self.assertEqual(
            formatting_diagnostic("ten days", "thirty days"),
            "wording_difference"
        )


    def test_terminal_period_classification(self):
        from audit_legislative_mappings import formatting_category

        self.assertEqual(
            formatting_category({
                "en": "terminal_period_difference"
            }),
            "punctuation_or_unicode_only_difference"
        )

    def test_pdf_spacing_classification(self):
        from audit_legislative_mappings import formatting_category

        self.assertEqual(
            formatting_category({
                "la": "exact_match",
                "en": "spacing_only_pending_visual_collation"
            }),
            "formatting_only_pending_visual_collation"
        )

    def test_wording_discrepancy_not_hidden(self):
        from audit_legislative_mappings import formatting_category

        self.assertIsNone(
            formatting_category({
                "la": "wording_difference",
                "en": "terminal_period_difference"
            })
        )

    def test_missing_witness_not_hidden(self):
        from audit_legislative_mappings import formatting_category

        self.assertIsNone(
            formatting_category({
                "en": "missing_witness"
            })
        )


if __name__ == "__main__":
    unittest.main()
