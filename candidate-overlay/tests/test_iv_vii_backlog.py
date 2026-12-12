import json, shutil, subprocess, sys, unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
class IVVIIBacklogTests(unittest.TestCase):
    def test_review_baseline_and_new_cases(self):
        r=subprocess.run([sys.executable,'tools/verify_iv_vii_backlog.py'],cwd=ROOT,capture_output=True,text=True)
        self.assertEqual(r.returncode,0,r.stdout+r.stderr)
        s=json.loads((ROOT/'review/iv-vii-backlog-checks.json').read_text())
        self.assertEqual(s['original_automatic_records_reviewed'],404)
        self.assertEqual(s['genuine_unmapped_provisions_addressed'],82)
        self.assertEqual(s['spurious_records_replaced'],2)
        self.assertFalse(s['complete_semantics_certified'])
    def test_lean(self):
        if not shutil.which('lake'): self.skipTest('Lean/Lake unavailable')
        for target in ['CanonLaw/Review/BacklogIVVII.lean','tests/fixtures/iv_vii_backlog_cases.lean']:
            r=subprocess.run(['lake','env','lean',target],cwd=ROOT,capture_output=True,text=True)
            self.assertEqual(r.returncode,0,r.stdout+r.stderr)
