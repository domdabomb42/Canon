import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Stage4SourceOmissionCaseTests(unittest.TestCase):
    def test_targeted_boundary_cases_compile(self):
        if not shutil.which("lake"):
            self.skipTest("Lean/Lake unavailable; fail closed")
        result = subprocess.run(
            ["lake", "env", "lean", "tests/fixtures/stage4_source_omission_cases.lean"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
