import json
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import candidates, normalize, select


class SourceParserTests(unittest.TestCase):
    def test_canon_1685_uses_the_revised_process_heading_translation(self):
        sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        source = next(row for row in sources if row["url"].endswith(
            "cic_lib7-cann1671-1716_en.html"))
        raw = (ROOT / source["cache"]).read_bytes()
        self.assertEqual(__import__("hashlib").sha256(raw).hexdigest(), source["sha256"])
        page = normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"),
            "html.parser").get_text(" ", strip=True))
        variants = candidates(raw, 1671, 1716, "en")["1685"]

        selected = select(variants, "en", "1685")

        self.assertEqual(selected["selection_basis"], "source_heading_identifies_revised_canon")
        self.assertIn("by the same decree which determines the formula of the doubt",
                      selected["text"])
        self.assertNotIn("As soon as the sentence is executed", selected["text"])
        self.assertIn("briefer matrimonial process before the bishop",
                      selected["hierarchy"]["article"].lower())
        start, end = selected["source_span"]["start"], selected["source_span"]["end"]
        self.assertIn(selected["text"], page[start:end])


if __name__ == "__main__":
    unittest.main()
