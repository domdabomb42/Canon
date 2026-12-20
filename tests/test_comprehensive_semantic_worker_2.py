import subprocess
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class ComprehensiveSemanticWorker2Tests(unittest.TestCase):
    def test_clause_specific_regressions_compile(self):
        fixture = ROOT / "review/audit/comprehensive-semantic/worker-2/Regression.lean"
        result = subprocess.run(
            ["lake", "env", "lean", "-j", "1", str(fixture)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
