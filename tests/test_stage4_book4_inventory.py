import hashlib
import json
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize  # noqa: E402


class Book4InventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = json.loads(
            (ROOT / "review/stage4/book4-coverage.json").read_text(encoding="utf-8")
        )
        cls.rows = cls.coverage["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}
        cls.manifest = {
            row["url"]: row
            for row in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        }

    def test_archive_and_amendment_witnesses_are_separate(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 420)
        self.assertEqual(structure["archive_clause_witness_count"], 724)
        self.assertEqual(structure["registered_amendment_witness_count"], 17)
        self.assertEqual(structure["versioned_witness_count"], 741)
        self.assertFalse(structure["inventory_snapshot_verified"])
        self.assertEqual(len(self.by_id), len(self.rows))

    def test_archive_clause_spans_match_pinned_bytes(self):
        pages = {}
        for row in self.rows:
            if row["version_track"] != "pinned_archive_page_witness":
                continue
            with self.subTest(stable_id=row["stable_id"]):
                witness = row["source_witness"]
                if witness is None:
                    self.assertEqual(row["source_transcription_status"], "unverified_clause_span")
                    continue
                source = self.manifest[witness["source_url"]]
                raw = (ROOT / source["cache"]).read_bytes()
                digest = hashlib.sha256(raw).hexdigest()
                self.assertEqual(digest, source["sha256"])
                self.assertEqual(digest, source["lock_sha256"])
                if witness["source_url"] not in pages:
                    page = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
                    pages[witness["source_url"]] = normalize(page.get_text(" ", strip=True))
                text = pages[witness["source_url"]][witness["start"]:witness["end"]]
                self.assertEqual(text, row["latin_text"])
                self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), witness["clause_text_sha256"])

    def test_registered_amendment_slices_remain_hash_verified_and_unmerged(self):
        amendments = [r for r in self.rows if r["version_track"] == "registered_amendment_witness"]
        self.assertEqual(len(amendments), 17)
        for row in amendments:
            with self.subTest(stable_id=row["stable_id"]):
                self.assertNotIn("@archive-", row["stable_id"])
                self.assertEqual(row["source_transcription_status"], "registered_slice_and_clause_hash_verified")
                self.assertFalse(row["source_version"]["law_in_force_certified"])
                self.assertRegex(row["source_witness"]["source_sha256"], r"^[0-9a-f]{64}$")
                self.assertRegex(row["source_witness"]["clause_text_sha256"], r"^[0-9a-f]{64}$")

    def test_complete_archive_witnesses_have_declared_theorems(self):
        for row in self.rows:
            if row["mathematical_formalization"] == "complete":
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertTrue(row["proved_theorem_declarations"])
                    self.assertTrue(set(row["proved_theorem_declarations"]).issubset(row["lean_declarations"]))


if __name__ == "__main__":
    unittest.main()
