import csv,json,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
class BookIIIIIReviewTests(unittest.TestCase):
    def test_every_provisional_record_has_candidate(self):
        with (ROOT/'review/books-ii-iii-provision-assessment.csv').open() as f:rows=list(csv.DictReader(f))
        self.assertEqual(len(rows),len({(r['canon'],r['provision']) for r in rows}))
        self.assertEqual(set(map(lambda x:int(x['canon']),rows)),set(range(204,834)))
        self.assertTrue(all(r['candidate_rules'] for r in rows))
        self.assertTrue(all(r['source_linkage_status'].startswith('explicit_') for r in rows if r['book']=='3'))
    def test_source_status_not_certified(self):
        s=json.loads((ROOT/'review/books-ii-iii-scenario-checks.json').read_text())
        self.assertFalse(s['exhaustive_semantic_certification']);self.assertEqual(s['new_kernel_verified'],0)
        self.assertEqual(s['independent_case_checks'],sum(s['by_canon'].values()))
        self.assertEqual(s['independent_case_checks'],sum(l.startswith('example :') for l in (ROOT/'tests/fixtures/books_ii_iii_cases.lean').read_text().splitlines()))
    def test_lean(self):
        import shutil,subprocess
        if not shutil.which('lake'):self.skipTest('Lean/Lake unavailable')
        r=subprocess.run(['lake','env','lean','tests/fixtures/books_ii_iii_cases.lean'],cwd=ROOT,capture_output=True,text=True)
        self.assertEqual(r.returncode,0,r.stdout+r.stderr)
