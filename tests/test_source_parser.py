import json
import re
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import candidates, normalize, select
from ingest import apply_recorded_source_correction, corrective_clause_metadata, exact_raw_clause_witness, parse_canons
from subdivisions import split_clauses
from aas_erratum_witness import verify_composite_aas_witness
from source_witness_slices import verify_pdf_slices


class SourceParserTests(unittest.TestCase):
    def test_duplicate_canon_span_corrections_are_idempotent_and_preserve_both_ids(self):
        registered = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        rows = [row for row in registered if row["id"] in {"WEB-833-MAINI1", "WEB-833-I1"}]
        self.assertEqual(len(rows), 2)
        source = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        web = next(row for row in source if row["url"] == rows[0]["web_source"])
        parsed = parse_canons((ROOT / web["cache"]).read_bytes(), web["url"])
        witness = dict(parsed["833"])
        raw = witness["text"]
        apply_recorded_source_correction("833", witness)
        self.assertEqual(witness["raw_selected_text"], raw)
        expected_ids = {row["id"] for row in registered if row["canon"] == "833" and row.get("language") == "latin"}
        self.assertEqual(expected_ids, set(witness["editorial_corrections"]))
        self.assertEqual(witness["text"].count(rows[0]["editorial_reading"]), 1)
        self.assertNotIn(rows[0]["observed"], witness["text"])

    def test_canon20_two_page_print_witness_omits_running_header_without_losing_text(self):
        corrections = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        rule = next(row for row in corrections if row["id"] == "WEB-20-MAIN")
        witness = rule["controlling_witness_coordinates"]
        latin = rule["controlling_witness_latin_text"]
        pdf = ROOT / "data/editions/book6_1983_aas.pdf"
        self.assertTrue(verify_pdf_slices(witness, latin, pdf))
        self.assertEqual([item["page_zero_based"] for item in witness["slices"]], [33, 34])
        self.assertNotIn("L I B . I", latin)
        altered = json.loads(json.dumps(witness))
        altered["slices"][1]["start"] += 1
        self.assertFalse(verify_pdf_slices(altered, latin, pdf))

    def test_ocr_supported_editorial_corrections_preserve_web_witnesses(self):
        sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        registered = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        corrections = [row for row in registered if row.get("controlling_witness_coordinates")
                       and row.get("active") is not False]
        self.assertTrue({"WEB-36-P1", "WEB-38-MAIN", "WEB-659-P2", "WEB-52-MAIN"} <= {row["id"] for row in corrections})
        parsed_sources = {}
        normalized_pages = {}
        for correction in corrections:
            identifier = correction["canon"]
            correction_id = correction["id"]
            with self.subTest(canon=identifier):
                source = next(row for row in sources if row["url"] == correction["web_source"])
                if source["url"] not in parsed_sources:
                    raw = (ROOT / source["cache"]).read_bytes()
                    self.assertEqual(__import__("hashlib").sha256(raw).hexdigest(), source["sha256"])
                    parsed_sources[source["url"]] = parse_canons(raw, source["url"])
                    normalized_pages[source["url"]] = normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"),
                        "html.parser").get_text(" ", strip=True))
                witness = dict(parsed_sources[source["url"]][identifier])
                original = witness["text"]
                source_span = dict(witness["source_span"])
                self.assertIn(correction["observed"], original)
                normalize_spacing = lambda text: re.sub(r" +(?=[;:,])", "", text)
                self.assertIn(normalize_spacing(correction["editorial_reading"]),
                              normalize_spacing(correction["controlling_witness_latin_text"]))
                apply_recorded_source_correction(identifier, witness)
                self.assertEqual(witness["raw_selected_text"], original)
                self.assertEqual(witness["source_span"], source_span)
                self.assertIn(correction_id, witness["editorial_corrections"])
                self.assertIn(correction["editorial_reading"], witness["text"])
                self.assertNotIn(correction["observed"], witness["text"])
                raw_clauses = {row["id"]: row for row in split_clauses(original)}
                metadata = corrective_clause_metadata(identifier, correction["provision"], raw_clauses, correction)
                self.assertEqual(metadata["raw_latin_text"], raw_clauses[correction["provision"]]["text"])
                self.assertEqual(metadata["controlling_latin_text"], correction["controlling_witness_latin_text"])
                self.assertEqual(metadata["controlling_source_witness"], correction["controlling_witness_coordinates"])
                page = normalized_pages[source["url"]]
                raw_witness = exact_raw_clause_witness(metadata["raw_latin_text"], source_span, page,
                                                       source["url"], source["sha256"])
                self.assertEqual(page[raw_witness["start"]:raw_witness["end"]], metadata["raw_latin_text"])
                self.assertEqual(raw_witness["clause_text_sha256"], __import__("hashlib").sha256(
                    metadata["raw_latin_text"].encode("utf-8")).hexdigest())

    def test_composite_erratum_verifies_two_exact_witnesses_without_contiguous_span(self):
        registry = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        composite = [row for row in registry if (row.get("controlling_witness_coordinates") or {}).get("coordinate")
                     == "official_erratum_composite"]
        self.assertIn("WEB-688-P2", {row["id"] for row in composite})
        for row in composite:
            coordinates = row["controlling_witness_coordinates"]
            corrected = row["controlling_witness_latin_text"]
            pdf_path = ROOT / "data/editions/book6_1983_aas.pdf"
            self.assertTrue(verify_composite_aas_witness(coordinates, corrected, pdf_path))
            self.assertNotEqual(coordinates["slices"][0]["text"], corrected)
            self.assertNotIn("start", coordinates)
            self.assertFalse(verify_composite_aas_witness(coordinates, coordinates["slices"][0]["text"], pdf_path))
            altered = json.loads(json.dumps(coordinates))
            altered["slices"][1]["start"] += 1
            self.assertFalse(verify_composite_aas_witness(altered, corrected, pdf_path))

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
