import json
import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class Stage4DeclarationProvenanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        audit = json.loads(
            (ROOT / "research/spot-check/stage4-link-audit.json").read_text(encoding="utf-8-sig")
        )
        cls.affected = [row for row in audit["items"] if row.get("missing_declaration_count")]
        cls.coverage_by_id = {}
        for book in range(2, 8):
            path = ROOT / f"review/stage4/book{book}-coverage.json"
            if path.exists():
                coverage = json.loads(path.read_text(encoding="utf-8"))
                cls.coverage_by_id.update(
                    {row["stable_id"]: row for row in coverage.get("provisions", [])}
                )
        stage5 = json.loads((ROOT / "review/stage5/progress.json").read_text(encoding="utf-8"))
        cls.current_source_id = {
            row["prior_stable_id"]: row["replacement_stable_id"]
            for row in stage5.get("stage4_source_identity_migrations", [])
        }

    def test_baseline_link_failures_now_have_explicit_current_module_locations(self):
        self.assertEqual(len({row["audit_id"] for row in self.affected}), 33)
        self.assertEqual(sum(row["missing_declaration_count"] for row in self.affected), 37)
        for baseline_row in self.affected:
            stable_id = baseline_row["audit_id"]
            with self.subTest(stable_id=stable_id):
                current_id = self.current_source_id.get(stable_id, stable_id)
                row = self.coverage_by_id[current_id]
                self.assertEqual(row["mathematical_formalization"], "complete")
                self.assertEqual(row["legislative_applicability"], "not_certified")
                self.assertTrue(row["proved_theorem_declarations"])
                locations = {item["name"]: item for item in row["declaration_locations"]}
                self.assertTrue(set(row["proved_theorem_declarations"]).issubset(locations))
                for theorem in row["proved_theorem_declarations"]:
                    location = locations[theorem]
                    self.assertIn(location["module"], row["supporting_lean_modules"])
                    source_path = ROOT / location["module"]
                    self.assertTrue(source_path.exists(), location["module"])
                    source = source_path.read_text(encoding="utf-8")
                    declarations = re.findall(
                        r"^[ \t]*(theorem|lemma)[ \t\n]+([\w'!?]+)", source, re.M
                    )
                    self.assertIn((location["kind"], theorem), declarations)


if __name__ == "__main__":
    unittest.main()
