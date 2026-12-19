import unittest, subprocess, json, shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
class CandidateBatchTests(unittest.TestCase):
    def test_fixtures(self):
        if not shutil.which("lake"): self.skipTest("Lean/Lake unavailable; full verifier remains fail-closed")
        for fixture in ['canon4_semantics.lean','canon_rule_cases.lean','mutation_witnesses.lean',
                        'books_ii_vii_cases.lean','book6_versioned_remediation_cases.lean']:
            with self.subTest(fixture=fixture):
                r=subprocess.run(['lake','env','lean','tests/fixtures/'+fixture],cwd=ROOT,capture_output=True,text=True,encoding='utf-8')
                self.assertEqual(r.returncode,0,r.stdout+r.stderr)
    def test_inventory(self):
        rows=json.loads((ROOT/'review/all-canons.json').read_text(encoding='utf-8'))
        self.assertEqual([r['canon'] for r in rows],list(range(1,1753)))
        for r in rows:
            self.assertTrue(r['semantic_module'],r['canon'])
            if r['semantic_module']:
                self.assertTrue((ROOT/r['semantic_module']).is_file(),r['semantic_module'])
            self.assertFalse(r['full_canon_certified'])
