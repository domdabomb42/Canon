import hashlib
import json
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize  # noqa: E402
from stage4_book3_coverage import amendment_spans  # noqa: E402


class Book3InventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = json.loads((ROOT / "review/stage4/book3-coverage.json").read_text(encoding="utf-8"))
        cls.rows = cls.coverage["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}
        cls.manifest = {row["url"]: row for row in json.loads(
            (ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))}

    def test_clause_and_version_counts_are_explicit(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 87)
        self.assertEqual(structure["archive_clause_witness_count"], 153)
        self.assertEqual(structure["registered_c750_amendment_clause_count"], 2)
        self.assertEqual(structure["versioned_witness_count"], 156)
        self.assertEqual(len(self.by_id), len(self.rows))

    def test_archive_source_and_clause_spans_are_exact(self):
        archive_rows = [r for r in self.rows if r["version_track"] == "pinned_archive_page_witness"]
        pages = {}
        for row in archive_rows:
            with self.subTest(stable_id=row["stable_id"]):
                witness = row["source_witness"]
                source = self.manifest[witness["source_url"]]
                raw = (ROOT / source["cache"]).read_bytes()
                digest = hashlib.sha256(raw).hexdigest()
                self.assertEqual(digest, source["sha256"])
                self.assertEqual(digest, source["lock_sha256"])
                if witness["source_url"] not in pages:
                    page = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
                    pages[witness["source_url"]] = normalize(page.get_text(" ", strip=True))
                text = pages[witness["source_url"]][witness["start"]:witness["end"]]
                self.assertEqual(text, row["latin_text"] if witness["source_url"].endswith("_la.html") else row["english_text"])
                self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), witness["clause_text_sha256"])

    def test_canon750_archive_and_amendment_witnesses_remain_separate(self):
        structure = self.coverage["structural_reconciliation"]
        version_id = structure["c750_amendment_witness_id"]
        old = self.by_id["CIC:750:p2@archive-9184880a33a2"]
        amended = self.by_id[f"CIC:750:p2@{version_id}"]
        self.assertEqual(old["version_track"], "pinned_archive_page_witness")
        self.assertEqual(amended["version_track"], "registered_amendment_witness")
        self.assertNotEqual(old["stable_id"], amended["stable_id"])
        self.assertEqual(amended["source_version"]["signed_date"], "1998-05-18")
        self.assertIsNone(amended["source_version"]["effective_date"])
        self.assertFalse(amended["source_version"]["law_in_force_certified"])

        version = next(v for v in json.loads((ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))
                       if v["id"] == version_id)
        registry = json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
        rebuilt = amendment_spans(version, registry, "la")
        expected = {c["id"]: c["text"] for c in rebuilt["clauses"]}
        self.assertEqual(expected["p2"], amended["latin_text"])

    def test_canon771p1_uses_pastoral_care_deficit_condition(self):
        row = next(r for r in self.rows if r["canon"] == 771 and r["clause"] == "p1"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("ob vitae suae condicionem", row["latin_text"])
        self.assertIn("non satis fruantur", row["latin_text"])
        self.assertIn("GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1",
                      row["lean_declarations"])
        self.assertNotIn("MissionToNonbelieversSatisfied", row["lean_declarations"])

    def test_canon819_preserves_good_condition_and_all_candidate_qualifications(self):
        row = next(r for r in self.rows if r["canon"] == 819 and r["clause"] == "main"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("bonum id requirat", row["latin_text"])
        self.assertIn("indole, virtute et ingenio praestantes", row["latin_text"])
        self.assertIn("HigherStudyDutyByCanon819", row["lean_declarations"])
        self.assertNotIn("SuitableStudentsForHigherStudy", row["lean_declarations"])

    def test_canon827p4_scope_uses_religion_or_morals_topic_condition(self):
        row = next(r for r in self.rows if r["canon"] == 827 and r["clause"] == "p4"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("religionis aut morum tractantia", row["latin_text"])
        self.assertIn("ReligiousWorkInChurchGateFromFacts", row["lean_declarations"])
        self.assertIn("canon827p4_religion_or_moral_publication_in_church_needs_approval",
                      row["proved_theorem_declarations"])

    def test_every_complete_witness_maps_to_an_elaborated_theorem(self):
        for row in self.rows:
            with self.subTest(stable_id=row["stable_id"]):
                if row["mathematical_formalization"] == "complete":
                    self.assertTrue(row["proved_theorem_declarations"])
                    self.assertTrue(set(row["proved_theorem_declarations"]).issubset(row["lean_declarations"]))
        self.assertEqual(self.coverage["mathematical_coverage"]["partial_clause_witnesses"], 0)

    def test_c775_archive_approval_and_2022_confirmation_are_separate(self):
        old = self.by_id["CIC:775:p2@archive-9184880a33a2"]
        new = self.by_id["CIC:775:p2@CIC:775:p2:competentias_2022"]
        self.assertIn("approbatione", old["latin_text"])
        self.assertIn("confirmatione", new["latin_text"])
        self.assertTrue(set(old["lean_declarations"]).isdisjoint(new["lean_declarations"]))
        self.assertEqual(new["mathematical_formalization"], "complete")
        self.assertTrue(new["version_specific_model"]["registered_slice_hash_verified"])


if __name__ == "__main__":
    unittest.main()
