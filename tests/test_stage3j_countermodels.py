import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

class Stage3JCountermodelTests(unittest.TestCase):
    def test_targeted_rejections_and_pilot_bridges_compile(self):
        result = subprocess.run(
            ['lake', 'env', 'lean', 'results/Stage3JCountermodelRegression.lean'],
            cwd=ROOT, capture_output=True, text=True, encoding='utf-8', errors='replace'
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

if __name__ == '__main__':
    unittest.main()
