import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

class Stage3ICountermodelTests(unittest.TestCase):
    def test_original_shapes_and_corrected_rejections_compile(self):
        result = subprocess.run(
            ['lake', 'env', 'lean', 'results/Stage3ICountermodelRegression.lean'],
            cwd=ROOT, capture_output=True, text=True, encoding='utf-8', errors='replace'
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

if __name__ == '__main__':
    unittest.main()
