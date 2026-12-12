import csv,json,unittest,shutil,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
class BookIIVIReviewTests(unittest.TestCase):
    def test_explicit_candidate_coverage(self):
        with (ROOT/'review/books-ii-vi-provision-assessment.csv').open() as f: rows=list(csv.DictReader(f))
        self.assertEqual(len(rows),len({(r['canon'],r['provision']) for r in rows}))
        self.assertEqual({int(r['canon']) for r in rows},set(range(204,747))|set(range(1311,1400)))
        self.assertTrue(all(r['candidate_rules'] and r['source_linkage_status'].startswith('explicit_') for r in rows))
    def test_uncertainty(self):
        s=json.loads((ROOT/'review/books-ii-vi-scenario-checks.json').read_text())
        self.assertFalse(s['exhaustive_semantic_certification']);self.assertEqual(s['new_kernel_verified'],0)
        self.assertEqual(s['independent_case_checks'],sum(s['by_canon'].values()))
        self.assertEqual(s['independent_case_checks'],sum(l.startswith('example :') for l in (ROOT/'tests/fixtures/books_ii_vi_cases.lean').read_text().splitlines()))
    def test_lean(self):
        if not shutil.which('lake'):self.skipTest('Lean/Lake unavailable')
        for target in ['CanonLaw/Review/BooksIIVI.lean','tests/fixtures/books_ii_vi_cases.lean']:
            r=subprocess.run(['lake','env','lean',target],cwd=ROOT,capture_output=True,text=True)
            self.assertEqual(r.returncode,0,r.stdout+r.stderr)
