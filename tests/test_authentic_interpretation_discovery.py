"""Guard source discovery against missing or silently applied interpretations."""
import hashlib
import json
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "data/amendments/authentic_interpretation_discovery_2002.json"


class AuthenticInterpretationDiscoveryTests(unittest.TestCase):
    def test_official_compilation_rows_have_locked_coordinates_and_exclusive_assignment(self):
        data = json.loads(INVENTORY.read_text(encoding="utf-8"))
        rows = data["interpretations"]
        self.assertEqual(len(rows), 26)
        self.assertIn((119, 1), {(canon, row["assigned_worker"]) for row in rows
                                     for canon in row["affected_cic_canons"]})
        self.assertIn((127, 1), {(canon, row["assigned_worker"]) for row in rows
                                     for canon in row["affected_cic_canons"]})
        self.assertFalse(data["legal_or_effective_date_conclusion"])
        assignment = json.loads((ROOT / "review/audit/comprehensive-semantic/assignments.json").read_text(encoding="utf-8"))
        for row in rows:
            self.assertFalse(row["law_in_force_certified"])
            self.assertEqual(row["status"], "discovered_not_yet_individually_collated_or_applied")
            for canon in row["affected_cic_canons"]:
                owners = [worker["worker"] for worker in assignment["workers"]
                          if any(stable.startswith(f"CIC:{canon}:") for stable in worker["provision_ids"])]
                self.assertEqual(owners, [row["assigned_worker"]])
        cache = ROOT / data["source_cache_path"]
        if cache.is_file():
            raw = cache.read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), data["source_sha256"])
            page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
            self.assertEqual(hashlib.sha256(page.encode()).hexdigest(), data["normalized_page_text_sha256"])
            for row in rows:
                heading = page[row["start"]:row["end"]]
                self.assertEqual(heading, row["heading"])
                self.assertEqual(hashlib.sha256(heading.encode()).hexdigest(), row["heading_sha256"])
        current = data["current_dicastery_index"]
        self.assertEqual(len(current["interpretations"]), 27)
        self.assertEqual(current["additional_since_2002_compilation"][0]["affected_cic_canons"], [1041])
        self.assertEqual(current["additional_since_2002_compilation"][0]["assigned_worker"], 2)
        self.assertFalse(current["law_in_force_certified"])
        current_cache = ROOT / current["source_cache_path"]
        if current_cache.is_file():
            current_raw = current_cache.read_bytes()
            self.assertEqual(hashlib.sha256(current_raw).hexdigest(), current["source_sha256"])
            current_page = " ".join(BeautifulSoup(current_raw.decode("utf-8"), "html.parser")
                                    .get_text(" ", strip=True).split())
            self.assertEqual(hashlib.sha256(current_page.encode()).hexdigest(),
                             current["normalized_page_text_sha256"])
            for row in current["interpretations"]:
                heading = current_page[row["start"]:row["end"]]
                self.assertEqual(heading, row["heading"])
                self.assertEqual(hashlib.sha256(heading.encode()).hexdigest(), row["heading_sha256"])


if __name__ == "__main__":
    unittest.main()
