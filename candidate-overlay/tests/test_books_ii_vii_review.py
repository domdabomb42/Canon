import csv,json,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];R=ROOT/'review'
class BooksReviewTests(unittest.TestCase):
    def test_triage(self):
        with (R/'books-ii-vii-provision-triage.csv').open() as f:rows=list(csv.DictReader(f))
        self.assertEqual({int(r['canon']) for r in rows},set(range(204,1753)))
        self.assertEqual(len(rows),len({(r['canon'],r['provision']) for r in rows}))
        self.assertTrue(all(r['all_consequences_formalized']=='False' for r in rows))
        self.assertTrue(all(r['status'].startswith('explicit_') for r in rows if r['book']=='5'))
    def test_rule_triage(self):
        with (R/'books-ii-vii-rule-triage.csv').open() as f:rows=list(csv.DictReader(f))
        self.assertEqual(len(rows),sum(len(r['rules']) for r in json.loads((R/'semantic-index.json').read_text()) if r['canon']>=204))
        self.assertEqual(len(rows),len({(r['canon'],r['rule']) for r in rows}))
    def test_scenarios(self):
        r=json.loads((R/'books-ii-vii-scenario-checks.json').read_text());self.assertEqual(r['independent_case_checks'],sum(r['by_canon'].values()))
        self.assertEqual(r['independent_case_checks'],sum(l.startswith('example :') for l in (ROOT/'tests/fixtures/books_ii_vii_cases.lean').read_text().splitlines()))
