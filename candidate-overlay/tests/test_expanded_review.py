import json, unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
class ExpandedReviewTests(unittest.TestCase):
    def test_review_scope(self):
        rows=json.loads((ROOT/'review/provision-ledger.json').read_text())
        self.assertEqual(len({(r['canon'],r['provision']) for r in rows}),len(rows))
        self.assertEqual({r['canon'] for r in rows},set(range(1,1753)))
        explicit=[r for r in rows if r['source_linkage_status'].startswith('explicit_')]
        self.assertTrue(set(range(1,204)) <= {r['canon'] for r in explicit})
        self.assertTrue(all(any(a <= r['canon'] <= b for r in explicit) for a,b in [(204,746),(747,833),(834,1253),(1254,1310),(1311,1399),(1400,1752)]))
        for r in rows:
            self.assertFalse(r['all_consequences_formalized'])
            self.assertFalse(r['kernel_verified'])
    def test_mutation_counts(self):
        r=json.loads((ROOT/'review/translation-mutation-report.json').read_text())
        self.assertEqual(r['syntactic_mutants'],r['killed_by_existing_vectors']+r['survived_original_vectors']+r['no_difference_on_test_grid'])
        self.assertEqual(r['survived_original_vectors'],r['killed_after_augmentation'])
        self.assertGreater(r['additional_witnesses'],0)
    def test_statement_check_counts(self):
        r=json.loads((ROOT/'review/generated-proposition-checks.json').read_text()); e=json.loads((ROOT/'review/enumeration.json').read_text());m=json.loads((ROOT/'review/translation-mutation-report.json').read_text())
        self.assertEqual(r['named_generated_statements_checked'],e['named_boolean_lemmas'])
        self.assertEqual(r['actual_fixture_statements_checked'],e['fixture_examples']+m['additional_witnesses'])
