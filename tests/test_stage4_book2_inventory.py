import hashlib
import json
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize  # noqa: E402
from stage4_book2_coverage import registered_replacement  # noqa: E402


class Book2InventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))
        cls.rows = cls.coverage["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}
        cls.manifest = {row["url"]: row for row in json.loads(
            (ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))}

    def test_inventory_keeps_archive_and_registered_amendments_distinct(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 543)
        self.assertEqual(structure["archive_clause_witness_count"], 1103)
        self.assertEqual(structure["separately_retained_registered_amendment_witness_count"], 24)
        self.assertEqual(structure["versioned_witness_count"], 1127)
        self.assertEqual(len(self.by_id), len(self.rows))
        self.assertNotIn("CIC:604:p3@archive-unspanned", self.by_id)
        amendment = self.by_id["CIC:604:p3@CIC:604:p3:competentias_2022"]
        self.assertEqual(amendment["version_track"], "registered_amendment_witness")
        self.assertEqual(amendment["source_version"]["effective_date"], "2022-02-15")
        self.assertFalse(amendment["source_version"]["earlier_history_complete"])
        self.assertFalse(amendment["source_version"]["law_in_force_certified"])

    def test_archive_page_spans_match_locked_bytes_and_clause_hashes(self):
        pages = {}
        for row in self.rows:
            witness = row.get("source_witness")
            if row["version_track"] != "pinned_archive_page_witness" or not witness:
                continue
            with self.subTest(stable_id=row["stable_id"]):
                source = self.manifest[witness["source_url"]]
                raw = (ROOT / source["cache"]).read_bytes()
                digest = hashlib.sha256(raw).hexdigest()
                self.assertEqual(digest, source["sha256"])
                self.assertEqual(digest, source["lock_sha256"])
                if witness["source_url"] not in pages:
                    soup = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
                    pages[witness["source_url"]] = normalize(soup.get_text(" ", strip=True))
                text = pages[witness["source_url"]][witness["start"]:witness["end"]]
                source_text = row["latin_text"] if witness["source_url"].endswith("_la.html") else row["english_text"]
                self.assertEqual(text, source_text)
                self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), witness["clause_text_sha256"])

    def test_c279_split_recovery_is_exactly_verified_against_pinned_parent(self):
        row = self.by_id["CIC:279:p2@archive-be259afe3e25"]
        recovery = row["source_split_recovery"]
        self.assertEqual(recovery["method"], "explicit_sequential_paragraph_markers_in_pinned_parent_latin_witness")
        self.assertFalse(recovery["legal_alignment_reviewed"])
        witness = row["source_witness"]
        source = next(x for x in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
                      if x["url"] == witness["source_url"])
        raw = (ROOT / source["cache"]).read_bytes()
        soup = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
        page = normalize(soup.get_text(" ", strip=True))
        self.assertEqual(page[witness["start"]:witness["end"]], row["latin_text"])
        self.assertEqual(recovery["recovered_text_sha256"], witness["clause_text_sha256"])

    def test_registered_c604_insert_matches_source_slices_and_maps_to_a_theorem(self):
        versions = json.loads((ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))
        registry = json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
        version = next(v for v in versions if v["id"] == "CIC:604:p3:competentias_2022")
        rebuilt = registered_replacement(version, registry)
        row = self.by_id["CIC:604:p3@CIC:604:p3:competentias_2022"]
        self.assertEqual(len(rebuilt["clauses"]), 1)
        self.assertEqual(rebuilt["clauses"][0]["latin_text"], row["latin_text"])
        self.assertEqual(rebuilt["clauses"][0]["source_witness"]["clause_text_sha256"],
                         row["source_witness"]["clause_text_sha256"])
        self.assertEqual(row["mathematical_formalization"], "complete")
        self.assertTrue(row["proved_theorem_declarations"])

    def test_complete_witnesses_have_theorem_mappings_and_interpretation_stays_separate(self):
        for row in self.rows:
            if row["mathematical_formalization"] == "complete":
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertTrue(row["proved_theorem_declarations"])
                    self.assertTrue(set(row["proved_theorem_declarations"]).issubset(row["lean_declarations"]))
        self.assertEqual(self.coverage["mathematical_coverage"]["partial_clause_witnesses"], 0)
        for row in self.rows:
            if row["canon"] in range(694, 704):
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["mathematical_formalization"], "complete")
                    self.assertTrue(row["proved_theorem_declarations"])
            if row["canon"] == 729:
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["mathematical_formalization"], "complete")
                    self.assertTrue(row["proved_theorem_declarations"])
            if row["canon"] == 746:
                self.assertEqual(row["mathematical_formalization"], "complete")
                self.assertIn("canon746_missing_retained_defense_blocks_compliant_dismissal",
                              row["proved_theorem_declarations"])
                self.assertTrue(row["unresolved_interpretation"])

    def test_religious_dismissal_batch_keeps_amended_authority_and_deadlines_separate(self):
        for stable_id in (
            "CIC:699:p2@CIC:699:p2:competentias_2022",
            "CIC:700:main@CIC:700:whole:competentias_2022",
            "CIC:700:main@CIC:700:whole:expedit_2023",
        ):
            with self.subTest(stable_id=stable_id):
                row = self.by_id[stable_id]
                self.assertEqual(row["mathematical_formalization"], "complete")
                self.assertTrue(row["proved_theorem_declarations"])
                self.assertFalse(row["source_version"]["law_in_force_certified"])
        archive = self.by_id["CIC:699:p2@archive-be259afe3e25"]
        amended = self.by_id["CIC:699:p2@CIC:699:p2:competentias_2022"]
        self.assertNotEqual(archive["latin_text"], amended["latin_text"])
        self.assertNotEqual(archive["proved_theorem_declarations"], amended["proved_theorem_declarations"])

    def test_2022_changes_have_distinct_archive_and_amendment_models(self):
        for canon, clause, version in (
            (237, "p2", "CIC:237:p2:competentias_2022"),
            (242, "p1", "CIC:242:p1:competentias_2022"),
            (265, "main", "CIC:265:whole:competentias_2022"),
        ):
            rows = [r for r in self.rows if r["canon"] == canon and r["clause"] == clause]
            self.assertEqual(len(rows), 2)
            old = next(r for r in rows if r["version_track"] == "pinned_archive_page_witness")
            new = self.by_id[f"CIC:{canon}:{clause}@{version}"]
            self.assertNotEqual(old["latin_text"], new["latin_text"])
            self.assertTrue(set(old["lean_declarations"]).isdisjoint(new["lean_declarations"]))
            self.assertEqual(new["mathematical_formalization"], "complete")
            self.assertTrue(new["version_specific_model"]["registered_slice_hash_verified"])
            self.assertFalse(new["source_version"]["law_in_force_certified"])


if __name__ == "__main__":
    unittest.main()
