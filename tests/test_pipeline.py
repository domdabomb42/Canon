import copy
import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from analyze import analyze  # noqa: E402
from ingest import soup_for, normalize, split_clauses, refs  # noqa: E402


class CorpusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((ROOT / "data/processed/corpus.json").read_text(encoding="utf-8"))

    def test_complete_source_editions(self):
        canons = self.corpus["canons"]
        self.assertEqual([int(c["id"]) for c in canons], list(range(1, 1753)))
        self.assertTrue(all(c["latin"] and c["english"] for c in canons))
        self.assertTrue(all(c["latin"]["text"] for c in canons))
        self.assertGreaterEqual(sum(bool(c["english"]["text"]) for c in canons), 1750)

    def test_all_clauses_traceable(self):
        for canon in self.corpus["canons"]:
            self.assertTrue(canon["clauses"])
            self.assertTrue(canon["latin"]["url"] and canon["english"]["url"])
            ids = [clause["id"] for clause in canon["clauses"]]
            self.assertEqual(len(ids), len(set(ids)), canon["id"])

    def test_selected_text_occurs_in_cached_source(self):
        sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        for row in sources:
            self.assertEqual(hashlib.sha256((ROOT / row["cache"]).read_bytes()).hexdigest(), row["sha256"])
        bodies = {row["url"]: normalize(soup_for((ROOT / row["cache"]).read_bytes()).get_text(" ", strip=True))
                  for row in sources}
        for canon in self.corpus["canons"]:
            for language in ("latin", "english"):
                edition = canon[language]
                if edition["text"]:
                    self.assertIn(edition["text"], bodies[edition["url"]], (canon["id"], language))

    def test_amended_text_is_not_mislabelled_translation(self):
        canons = {c["id"]: c for c in self.corpus["canons"]}
        self.assertIsNone(canons["112"]["english"]["text"])
        self.assertEqual(canons["295"]["english_translation_status"], "earlier_version_English")

    def test_paragraph_parser(self):
        parts = split_clauses("§ 1. First. 1° One. 2° Two. § 2. Second.")
        self.assertEqual([part["id"] for part in parts], ["p1", "p1i1", "p1i2", "p2"])

    def test_reference_parser(self):
        self.assertEqual(refs("See cann. 7-9 and can. 20 § 2.")[0]["target"], "7")
        self.assertEqual(refs("See can. 20 § 2.")[-1]["paragraph"], "2")

    def test_mutation_broken_citation(self):
        sample = copy.deepcopy(self.corpus)
        sample["canons"][0]["latin"]["text"] += " See can. 9999."
        result = analyze(sample)
        self.assertTrue(any(f["category"] == "missing_canon" and "9999" in f["canons"] for f in result["findings"]))

    def test_mutation_missing_paragraph(self):
        sample = copy.deepcopy(self.corpus)
        sample["canons"][0]["latin"]["text"] += " See can. 97 § 99."
        result = analyze(sample)
        self.assertTrue(any(f["category"] == "missing_paragraph_candidate" and "97" in f["canons"] for f in result["findings"]))


if __name__ == "__main__":
    unittest.main()
