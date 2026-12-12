import csv,json,unittest,shutil,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
class BookIVVIIReviewTests(unittest.TestCase):
    def test_coverage_is_honest(self):
        with (ROOT/'review/books-iv-vii-provision-assessment.csv').open() as f: rows=list(csv.DictReader(f))
        s=json.loads((ROOT/'review/books-iv-vii-scenario-checks.json').read_text())
        self.assertEqual(len(rows),len({(r['canon'],r['provision']) for r in rows}))
        self.assertEqual({int(r['canon']) for r in rows},set(range(834,1254))|set(range(1400,1753)))
        self.assertEqual(len(rows),sum(b['provisions'] for b in s['book_coverage'].values()))
        self.assertEqual(sum(b['unmapped'] for b in s['book_coverage'].values()),sum(r['source_linkage_status']=='unreviewed' for r in rows))
        self.assertFalse(s['exhaustive_semantic_certification']);self.assertEqual(s['new_kernel_verified'],0)
        self.assertEqual(s['independent_case_checks'],sum(l.startswith('example :') for l in (ROOT/'tests/fixtures/books_iv_vii_cases.lean').read_text().splitlines()))
    def test_lean(self):
        if not shutil.which('lake'):self.skipTest('Lean/Lake unavailable')
        for target in ['CanonLaw/Review/BooksIVVII.lean','tests/fixtures/books_iv_vii_cases.lean']:
            r=subprocess.run(['lake','env','lean',target],cwd=ROOT,capture_output=True,text=True)
            self.assertEqual(r.returncode,0,r.stdout+r.stderr)
