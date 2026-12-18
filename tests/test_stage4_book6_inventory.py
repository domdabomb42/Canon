import hashlib
import json
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize  # noqa: E402
from stage4_book6_coverage import registered_clauses  # noqa: E402


class Book6InventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = json.loads(
            (ROOT / "review/stage4/book6-coverage.json").read_text(encoding="utf-8")
        )
        cls.rows = cls.coverage["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}
        cls.manifest = {
            row["url"]: row
            for row in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        }
        cls.registry = json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
        cls.versions = [
            version
            for version in json.loads((ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))
            if 1311 <= int(version["target"]["canon"]) <= 1399
        ]

    def test_revised_and_archive_clause_counts_and_versions_are_distinct(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 89)
        self.assertEqual(structure["archive_clause_witness_count"], 261)
        self.assertEqual(structure["registered_2021_replacement_canon_count"], 89)
        self.assertEqual(structure["registered_2021_replacement_clause_count"], 261)
        self.assertEqual(structure["versioned_witness_count"], 522)
        self.assertFalse(structure["inventory_snapshot_verified"])
        self.assertEqual(len(self.by_id), 522)

    def test_every_archived_clause_span_matches_locked_page_text(self):
        page_cache = {}
        for row in self.rows:
            if row["version_track"] != "pinned_1983_archive_witness":
                continue
            with self.subTest(stable_id=row["stable_id"]):
                witness = row["source_witness"]
                self.assertIsNotNone(witness)
                source = self.manifest[witness["source_url"]]
                raw = (ROOT / source["cache"]).read_bytes()
                actual = hashlib.sha256(raw).hexdigest()
                self.assertEqual(actual, source["sha256"])
                self.assertEqual(actual, source["lock_sha256"])
                if witness["source_url"] not in page_cache:
                    page_cache[witness["source_url"]] = normalize(
                        BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True)
                    )
                text = page_cache[witness["source_url"]][witness["start"]:witness["end"]]
                self.assertEqual(text, row["latin_text"])
                self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), witness["clause_text_sha256"])
        repeated = [r for r in self.rows if r.get("repeated_text_span_resolution")]
        self.assertEqual({(r["canon"], r["clause"]) for r in repeated}, {(1336, "p2i1"), (1336, "p3i1")})

    def test_each_2021_replacement_rebuilds_from_registered_slices(self):
        replacement_rows = {
            (row["canon"], row["clause"]): row
            for row in self.rows if row["version_track"] == "registered_2021_replacement_witness"
        }
        self.assertEqual(len(replacement_rows), 261)
        for version in self.versions:
            rebuilt = registered_clauses(version, self.registry)
            for clause in rebuilt:
                row = replacement_rows[(int(version["target"]["canon"]), clause["clause"])]
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["latin_text"], clause["latin_text"])
                    self.assertEqual(row["source_witness"], clause["source_witness"])
                    pieces = clause["source_witness"]["slices"]
                    self.assertTrue(pieces)
                    self.assertEqual(hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest(),
                                     clause["source_witness"]["clause_text_sha256"])

    def test_2022_c695_amendment_is_separate_external_dependency(self):
        dependency = self.coverage["external_cross_book_dependencies"][0]
        self.assertEqual(dependency["stable_id"], "CIC:695:p1@CIC:695:p1:recognitum_2022")
        self.assertTrue(dependency["source_text_difference"])
        self.assertEqual(dependency["relevant_book_vi_references"], [1395, 1397, 1398])
        self.assertEqual(dependency["amendment_witness"]["source_version"]["effective_date"], "2022-04-26")
        self.assertFalse(dependency["amendment_witness"]["source_version"]["law_in_force_certified"])
        self.assertNotIn(dependency["stable_id"], self.by_id)

    def test_completion_requires_substantive_theorem_and_only_revised_rows_qualify(self):
        complete = [r for r in self.rows if r["mathematical_formalization"] == "complete"]
        self.assertEqual(
            len(complete), self.coverage["mathematical_coverage"]["complete_clause_witnesses"]
        )
        self.assertGreater(len(complete), 0)
        self.assertTrue(all(r["version_track"] == "registered_2021_replacement_witness" for r in complete))
        for row in complete:
            with self.subTest(stable_id=row["stable_id"]):
                self.assertTrue(row["substantive_theorem_declarations"])
                self.assertTrue(set(row["substantive_theorem_declarations"]).issubset(row["proved_theorem_declarations"]))

    def test_book6_penalty_catalogue_has_exhaustive_typed_classification(self):
        rows = [r for r in self.rows if r["version_track"] == "registered_2021_replacement_witness" and r["canon"] == 1336]
        self.assertEqual(len(rows), 19)
        self.assertTrue(all(r["source_linked_clause_model"] for r in rows))
        self.assertTrue(all(r["mathematical_formalization"] == "complete" for r in rows))
        self.assertTrue(all(r["substantive_theorem_declarations"] for r in rows))


if __name__ == "__main__":
    unittest.main()
