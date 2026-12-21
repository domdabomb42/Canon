import hashlib
import json
import sys
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch
from pathlib import Path

import pymupdf
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book6_coverage import (registered_clauses, registered_translation,
    REVISED_SPACING_RECOVERY, REVISED_ENGLISH_SPACING_RECOVERY,
    ORIGINAL_AUTHENTIC_INTERPRETATION_WITNESSES, verified_original_authentic_interpretation_witness)  # noqa: E402
from book6_1983_witnesses import (SOURCE, SOURCE_SHA256, PAGE_RANGE, digest,
    normalize_fragment, AGENT_VISUALLY_COLLATED, EDITORIALLY_NORMALIZED_TEXT)  # noqa: E402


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
            and version["instrument_id"] == "pascite_gregem_dei_2021"
        ]

    def test_revised_and_archive_clause_counts_and_versions_are_distinct(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 89)
        self.assertEqual(structure["archive_clause_witness_count"], 201)
        self.assertEqual(structure["registered_2021_replacement_canon_count"], 89)
        self.assertEqual(structure["registered_2021_replacement_clause_count"], 261)
        self.assertEqual(structure["versioned_witness_count"], 463)
        self.assertEqual(structure["frozen_primary_witness_count"], 462)
        self.assertEqual(structure["registered_1998_intermediate_changed_clause_count"], 1)
        self.assertEqual(structure["registered_1998_unchanged_concordance_count"], 2)
        self.assertEqual(structure["candidate_primary_assignment_pending_count"], 1)
        self.assertFalse(structure["inventory_snapshot_verified"])
        self.assertFalse(structure["historical_OCR_visual_collation_complete"])
        self.assertEqual(len(self.by_id), 463)

    def test_original_1983_clauses_rebuild_from_pinned_aas_ocr(self):
        self.assertEqual(digest(SOURCE.read_bytes()), SOURCE_SHA256)
        document = pymupdf.open(SOURCE)
        text = "".join(document[i].get_text() + "\n" for i in PAGE_RANGE)
        original = []
        for row in self.rows:
            if row["version_track"] != "pinned_1983_archive_witness":
                continue
            original.append(row)
            with self.subTest(stable_id=row["stable_id"]):
                witness = row["source_witness"]
                self.assertIsNotNone(witness)
                self.assertEqual(witness["source_sha256"], SOURCE_SHA256)
                excerpt = text[witness["ocr_clause_start"]:witness["ocr_clause_end"]]
                self.assertEqual(digest(excerpt), witness["ocr_clause_fragment_sha256"])
                extracted = normalize_fragment(excerpt)
                correction = witness.get("visual_correction") or witness.get("editorial_correction")
                if correction:
                    self.assertEqual(digest(extracted), correction["ocr_normalized_clause_sha256"])
                    self.assertEqual(extracted.count(correction["replacement_from"]), 1)
                    extracted = extracted.replace(correction["replacement_from"],
                                                  correction["replacement_to"])
                    for extra in correction.get("additional_replacements", []):
                        self.assertEqual(extracted.count(extra["replacement_from"]), 1)
                        extracted = extracted.replace(extra["replacement_from"],
                                                      extra["replacement_to"])
                self.assertEqual(extracted, row["latin_text"])
                self.assertEqual(digest(row["latin_text"]), witness["clause_text_sha256"])
                visually_collated = (row["canon"], row["clause"]) in AGENT_VISUALLY_COLLATED
                if visually_collated:
                    self.assertIn("agent_visual_collation_complete", row["source_transcription_status"])
                    self.assertEqual(row["agent_visual_collation"]["normalized_clause_sha256"],
                                     witness["clause_text_sha256"])
                    self.assertEqual(row["agent_visual_collation"]["pdf_page_zero_based"],
                                     witness["pdf_page_start_zero_based"])
                    self.assertEqual(row["agent_visual_collation"]["printed_page"],
                                     witness["pdf_page_start_zero_based"] - 30)
                elif (row["canon"], row["clause"]) in EDITORIALLY_NORMALIZED_TEXT:
                    self.assertIn("editorial_normalization", row["source_transcription_status"])
                    self.assertIsNone(row["agent_visual_collation"])
                    self.assertIsNone(witness["visual_correction"])
                    self.assertFalse(correction["original_print_verified"])
                    self.assertEqual(correction["independent_review_pending"],
                                     (row["canon"], row["clause"]) != (1342, "p3"))
                    self.assertEqual(correction["raw_observed_reading"], correction["replacement_from"])
                    self.assertFalse(row["historical_direct_proof"]["agent_visual_collation_complete"])
                    self.assertTrue(row["historical_direct_proof"]["editorially_normalized_witness"])
                    self.assertTrue(row["historical_direct_proof"]["source_qualification"])
                else:
                    self.assertIn("visual_collation_pending", row["source_transcription_status"])
                if (row["canon"], row["clause"]) in {(1373, "main"), (1374, "main"), (1375, "main"), (1376, "main"), (1377, "main")}:
                    self.assertIsNotNone(row["english_text"])
                    self.assertEqual(row["translation_witness"]["language_status"],
                                     "verified_historical_comparative_translation")
                else:
                    self.assertIsNone(row["english_text"])
                    self.assertIsNone(row["translation_witness"])
        self.assertEqual(len(original), 201)
        self.assertEqual(sum(row["agent_visual_collation"] is not None for row in original),
                         len(AGENT_VISUALLY_COLLATED))
        self.assertEqual(self.coverage["mathematical_coverage"]["historical_agent_visually_collated_witnesses"], len(AGENT_VISUALLY_COLLATED))
        self.assertEqual(self.coverage["mathematical_coverage"]["revised_agent_visually_collated_witnesses"], 14)
        self.assertEqual(sum(bool(row["source_witness"].get("editorial_correction")) for row in original), len(EDITORIALLY_NORMALIZED_TEXT))
        self.assertEqual([r["clause"] for r in original if r["canon"] == 1311], ["main"])
        self.assertIn("delinquentes", next(r for r in original if r["canon"] == 1311)["latin_text"])

    def test_canon1373_historical_comparative_translation_rebuilds_exactly(self):
        row = next(r for r in self.rows if r["stable_id"] ==
                   "CIC:1373:main@1983-aas-85cd71a9fcf1")
        witness = row["translation_witness"]
        self.assertEqual(witness["source_sha256"],
                         "da11ef4f9d0b6664baf221cd3043df98794188b4b39015b222e713a3d4087f3b")
        self.assertEqual(witness["page_zero_based"], 25)
        self.assertEqual(witness["printed_page"], 26)
        self.assertEqual(witness["column"], "CIC 1983 historical right comparison column")
        self.assertEqual(row["alignment_status"],
                         "original_1983_Latin_agent_visually_collated;_verified_historical_English_witness_scope_review_pending")
        self.assertEqual(row["english_language_status"],
                         "verified_historical_comparative_translation")
        self.assertEqual(witness["semantic_scope_review"]["status"],
                         "genuine_conditional_category1_uncertainty_independently_reviewed; qualified penal-law review required before selecting a single reading")
        self.assertEqual(digest(row["english_text"]), witness["text_sha256"])
        entry = json.loads((ROOT / "data/historical_translation_witnesses.json")
                           .read_text(encoding="utf-8"))["witnesses"][0]
        source = ROOT / entry["source_path"]
        self.assertEqual(digest(source.read_bytes()), entry["source_sha256"])
        with pymupdf.open(source) as pdf:
            raw = pdf[entry["page_zero_based"]].get_text(
                clip=pymupdf.Rect(entry["clause_bbox"]), sort=False)
        self.assertEqual(raw, entry["raw_text"])
        self.assertEqual(digest(raw), entry["raw_text_sha256"])
        self.assertEqual(normalize_fragment(raw), row["english_text"])

    def test_canon1374_historical_comparative_translation_rebuilds_exactly(self):
        row = next(r for r in self.rows if r["stable_id"] ==
                   "CIC:1374:main@1983-aas-85cd71a9fcf1")
        witness = row["translation_witness"]
        self.assertEqual(witness["page_zero_based"], 26)
        self.assertEqual(witness["printed_page"], 27)
        self.assertEqual(row["alignment_status"],
                         "original_1983_Latin_and_official_historical_English_witness_verified")
        self.assertEqual(digest(row["english_text"]),
                         "b5c4c548dc0fcf7457a5b774c1ebb68a155faf847ef76f430528b894087c2249")
        self.assertIn("promotes or directs", row["english_text"])
        self.assertIn("takes office", next(r for r in self.rows
                                            if r["canon"] == 1374 and
                                            r["version_track"] == "registered_2021_replacement_witness")
                      ["english_text"])

    def test_canon1375_historical_comparative_translation_keeps_source_differences(self):
        row = next(r for r in self.rows if r["stable_id"] ==
                   "CIC:1375:main@1983-aas-85cd71a9fcf1")
        self.assertEqual(digest(row["english_text"]),
                         "a10122b1bb7f98395853515e1e0b9e23e1e057d8da37bbfa22d574d014a6af44")
        self.assertIn("can be punished", row["english_text"])
        self.assertIn("greatly intimidate", row["english_text"])
        self.assertEqual(row["translation_witness"]["translation_difference"]["status"],
                         "source_wording_difference_documented; original Latin controls the source-based model")
        self.assertEqual(row["alignment_status"],
                         "original_1983_Latin_and_historical_English_witness_verified;_translation_differences_documented")

    def test_canon1376_historical_source_normalization_and_translation_rebuild_exactly(self):
        row = self.by_id["CIC:1376:main@1983-aas-85cd71a9fcf1"]
        correction = row["source_witness"]["editorial_correction"]
        self.assertEqual(correction["raw_observed_reading"], "profanât")
        self.assertEqual(correction["normalized_reading"], "profanat")
        self.assertFalse(correction["original_print_verified"])
        self.assertFalse(correction["independent_review_pending"])
        self.assertEqual(row["latin_text"],
                         "Qui rem sacram, mobilem vel immobilem, profanat iusta poena puniatur.")
        self.assertEqual(row["english_text"],
                         "A person who profanes a movable or immovable sacred object is to be punished with a just penalty.")
        self.assertEqual(row["translation_witness"]["text_sha256"],
                         "1cc0ff0261fe134877c50e1acd18abd5f84d3e79fab9e3160cac580ff718d71b")

    def test_canon1377_historical_source_normalization_and_translation_rebuild_exactly(self):
        row = self.by_id["CIC:1377:main@1983-aas-85cd71a9fcf1"]
        correction = row["source_witness"]["editorial_correction"]
        self.assertEqual(correction["raw_observed_reading"], "ali\u00e9n\u00e2t")
        self.assertEqual(correction["normalized_reading"], "alienat")
        self.assertFalse(correction["original_print_verified"])
        self.assertFalse(correction["independent_review_pending"])
        self.assertEqual(row["latin_text"],
                         "Qui sine praescripta licentia bona ecclesiastica alienat, iusta poena puniatur.")
        self.assertEqual(row["english_text"],
                         "A person who alienates ecclesiastical goods without the prescribed permission is to be punished with a just penalty.")
        self.assertEqual(row["translation_witness"]["text_sha256"],
                         "4a4000eebaf11d43e7daff64eea6629804abf7f9db883983dac75a9b46014056")

    def test_revised_canon1376p2_source_spacing_and_translation_omission_are_separate(self):
        row = self.by_id["CIC:1376:p2@CIC:1376:whole:pascite_gregem_dei_2021"]
        self.assertEqual(row["latin_text"],
                         "Iusta poena puniatur, non exclusa officii privatione, firma damnum reparandi obligatione:")
        self.assertEqual(row["source_witness"]["source_sha256"],
                         "20fad041addd151afa37792efe1569b1ceffab55dbe93b849d229cf5cd2c6ef9")
        self.assertEqual(row["source_witness"]["page_zero_based"], 11)
        self.assertEqual(row["source_witness"]["clause_text_sha256"],
                         "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553")
        self.assertEqual(row["source_anomaly"]["previous_extraction_text"],
                         "Iusta poena puniatur, non exclusa officii privatione , firma damnum reparandi obligatione:")
        discrepancy = row["translation_semantic_discrepancy"]
        self.assertEqual(discrepancy["status"], "documented_translation_omission")
        self.assertIn("Latin expressly specifies a just penalty", discrepancy["source_based_reading"])

    def test_canon1355_official_1983_erratum_is_separate_from_original_witness(self):
        proposal = ROOT / "review/audit/comprehensive-semantic/worker-3/official_errata_witnesses_006.json"
        entry = json.loads(proposal.read_text(encoding="utf-8"))["official_errata_witnesses"][0]
        self.assertEqual(entry["stable_id"], "CIC:1355:p1@1983-aas-85cd71a9fcf1")
        self.assertEqual(entry["source_sha256"], digest(SOURCE.read_bytes()))
        with pymupdf.open(SOURCE) as pdf:
            for key in ("original_text", "erratum", "erratum_row_anchor"):
                witness = entry[key]
                page = pdf[witness["page_zero_based"]].get_text()
                self.assertEqual(digest(page), witness["page_text_sha256"])
                text = page[witness["start"]:witness["end"]]
                self.assertEqual(text, witness["text"])
                self.assertEqual(digest(text), witness["clause_text_sha256"])
        row = self.by_id[entry["stable_id"]]
        self.assertEqual(row["latin_text"], entry["original_normalized_clause_text"])
        self.assertEqual(row["source_witness"]["clause_text_sha256"],
                         entry["original_normalized_clause_sha256"])
        self.assertEqual(entry["original_normalized_clause_text"].replace(
            entry["original_reading"], entry["corrected_reading"]), entry["corrected_normalized_clause_text"])
        self.assertEqual(digest(entry["corrected_normalized_clause_text"]), entry["corrected_normalized_clause_sha256"])
        self.assertNotEqual(entry["original_normalized_clause_sha256"], entry["corrected_normalized_clause_sha256"])
        self.assertFalse(entry["current_law_certified"])

    def test_original_canon1312_p1_parent_span_includes_its_numbered_classes(self):
        row = self.by_id["CIC:1312:p1@1983-aas-85cd71a9fcf1"]
        self.assertIn("1\u00b0 poenae medicinales", row["latin_text"])
        self.assertIn("2\u00b0 poenae expiatoriae", row["latin_text"])
        self.assertEqual(row["source_witness"]["clause_text_sha256"],
                         "5854129d05d98d7208f89f3533b07700a1b8352f94202d3cab196367ca62aa6b")
        self.assertEqual(row["source_witness"]["visual_correction"]["replacement_from"], "I o")
        self.assertEqual(row["source_witness"]["visual_correction"]["replacement_to"], "1\u00b0")
        self.assertIn("canon1312p1_1983_two_principal_classes_distinct",
                      row["proved_theorem_declarations"])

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
                    if row["source_witness"]["coordinate"] == "normalized_pymupdf_page_text":
                        witness = row["source_witness"]
                        source = self.registry["sources"][witness["source_id"]]
                        self.assertEqual(witness["source_url"], source["url"])
                        self.assertEqual(witness["source_sha256"], source["sha256"])
                        with pymupdf.open(ROOT / source["cache_path"]) as pdf:
                            page = normalize_fragment(pdf[witness["page_zero_based"]].get_text())
                        self.assertEqual(digest(page), witness["page_text_sha256"])
                        text = page[witness["start"]:witness["end"]]
                        self.assertEqual(text, row["latin_text"])
                        self.assertEqual(digest(text), witness["clause_text_sha256"])
                        continue
                    pieces = clause["source_witness"]["slices"]
                    self.assertTrue(pieces)
                    self.assertEqual(hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest(),
                                     clause["source_witness"]["clause_text_sha256"])

    def test_revised_internal_spaces_use_exact_alternate_pdf_span(self):
        for canon, clause, page_index, old, new in (
            (1317, "main", 1, "constitu antur", "constituantur"),
            (1325, "main", 2, "a ffectata", "affectata"),
            (1335, "p2", 4, "i d", "id"),
            (1337, "p2", 5, "te rritorio", "territorio"),
            (1338, "p1", 5, "expiatoriae ,", "expiatoriae,"),
            (1343, "main", 6, "expostula nt iustitiae restitutio ,", "expostulant iustitiae restitutio,"),
            (1354, "p1", 7, "1355 -1356", "1355-1356"),
            (1355, "p1i2", 8, "versatur ,", "versatur,"),
            (1356, "p2", 8, "circums tantias", "circumstantias"),
            (1357, "p1", 8, "in terno", "interno"),
            (1362, "p1i1", 9, "reservatis ,", "reservatis,"),
            (1362, "p3", 9, "cessati onis", "cessationis"),
            (1368, "main", 10, "conte mptumve", "contemptumve"),
        ):
            row = self.by_id[f"CIC:{canon}:{clause}@CIC:{canon}:whole:pascite_gregem_dei_2021"]
            with self.subTest(stable_id=row["stable_id"]):
                anomaly = row["source_anomaly"]
                self.assertEqual(row["source_witness"]["coordinate"], "normalized_pymupdf_page_text")
                self.assertEqual(row["source_witness"]["page_zero_based"], page_index)
                self.assertEqual(anomaly["previous_extraction_text"].replace(old, new), row["latin_text"])
                self.assertEqual(digest(anomaly["previous_extraction_text"]),
                                 anomaly["previous_extraction_witness"]["clause_text_sha256"])
                self.assertEqual(anomaly["raw_observed_extraction"], old)
                self.assertEqual(anomaly["alternate_visual_reading"], new)
                self.assertFalse(anomaly["semantic_effect_identified"])
                self.assertEqual(anomaly["agent_visual_collation"]["normalized_clause_sha256"],
                                 row["source_witness"]["clause_text_sha256"])

    def test_revised_english_spacing_uses_exact_registered_pdf_page(self):
        for canon, clause, page_index, old, new in (
            (1335, "p2", 6, "reas on", "reason"),
            (1337, "p2", 7, "qu estion", "question"),
            (1338, "p1", 7, "insign ia", "insignia"),
            (1342, "p1", 8, "a n extra -judicial", "an extra-judicial"),
            (1347, "p2", 9, "an d", "and"),
            (1350, "p2", 10, "dis missed", "dismissed"),
            (1357, "p2", 11, "to t he extent", "to the extent"),
            (1367, "main", 13, "non -Catholic", "non-Catholic"),
        ):
            row = self.by_id[f"CIC:{canon}:{clause}@CIC:{canon}:whole:pascite_gregem_dei_2021"]
            witness = row["translation_witness"]
            anomaly = witness["source_anomaly"]
            self.assertEqual(anomaly["previous_extraction_text"].replace(old, new),
                             row["english_text"])
            self.assertEqual(digest(anomaly["previous_extraction_text"]),
                             anomaly["previous_extraction_witness"]["text_sha256"])
            self.assertEqual(witness["coordinate"], "normalized_pymupdf_page_text")
            self.assertEqual(witness["page_zero_based"], page_index)
            source = ROOT / "data/raw/instruments/pascite_2021_en.pdf"
            self.assertEqual(digest(source.read_bytes()), witness["source_sha256"])
            with pymupdf.open(source) as pdf:
                page = normalize_fragment(pdf[page_index].get_text())
            self.assertEqual(digest(page), witness["page_text_sha256"])
            self.assertEqual(page[witness["start"]:witness["end"]], row["english_text"])
            self.assertEqual(digest(row["english_text"]), witness["text_sha256"])

    def test_revised_bilingual_spacing_recovery_rejects_tampered_hashes(self):
        for canon, clause in ((1335, 'p2'), (1337, 'p2'), (1338, 'p1')):
            version_id = f"CIC:{canon}:whole:pascite_gregem_dei_2021"
            version = next(v for v in self.versions if v["id"] == version_id)
            key = (version_id, clause)
            for table, build in (
                (REVISED_SPACING_RECOVERY, lambda: registered_clauses(version, self.registry)),
                (REVISED_ENGLISH_SPACING_RECOVERY, lambda: registered_translation(
                    version, self.registry, {"clause": clause})),
            ):
                original = table[key]
                for hash_index in (3, 4):
                    tampered = list(original)
                    tampered[hash_index] = "0" * 64
                    with patch.dict(table, {key: tuple(tampered)}):
                        with self.assertRaisesRegex(ValueError, "spacing-recovery source anchor changed|Exact alternate"):
                            build()

    def test_canon1342p3_translation_scope_difference_retains_pinned_text(self):
        row = self.by_id["CIC:1342:p3@CIC:1342:whole:pascite_gregem_dei_2021"]
        discrepancy = row["translation_semantic_discrepancy"]
        self.assertEqual(discrepancy["status"], "documented_source_scope_difference")
        self.assertIn("in lege vel praecepto", row["latin_text"])
        self.assertIn("the law or decree", row["english_text"])
        self.assertEqual(digest(row["latin_text"]), discrepancy["latin_text_sha256"])
        self.assertEqual(digest(row["english_text"]), discrepancy["english_text_sha256"])
        self.assertEqual(discrepancy["english_pdf_pages_zero_based"], [8, 9])
        witness = row["translation_witness"]
        self.assertEqual(witness["coordinate"], "normalized_registered_block_text_slices")
        self.assertEqual([(p["paragraph_index"], p["start"], p["end"]) for p in witness["slices"]],
                         [(8, 2572, 2753), (9, 0, 133)])
        self.assertEqual([p["text_sha256"] for p in witness["slices"]],
                         ["edb32f9253c55b6a0946ad6f06df70323ba0410d1b6eed8ec3e0594c55b5b6cb",
                          "785c572125ff21c321e2b96196c5201d1ec3a01ef0a4deba3bbe0f865786cd7e"])

        self.assertIn("law/precept", discrepancy["qualification"])

    def test_single_language_spacing_recoveries_reject_tampered_hashes(self):
        for canon, clause, table in ((1342, "p1", REVISED_ENGLISH_SPACING_RECOVERY),
                                     (1343, "main", REVISED_SPACING_RECOVERY),
                                     (1347, "p2", REVISED_ENGLISH_SPACING_RECOVERY),
                                     (1350, "p2", REVISED_ENGLISH_SPACING_RECOVERY),
                                     (1354, "p1", REVISED_SPACING_RECOVERY),
                                     (1355, "p1i2", REVISED_SPACING_RECOVERY),
                                     (1356, "p2", REVISED_SPACING_RECOVERY),
                                     (1357, "p1", REVISED_SPACING_RECOVERY),
                                     (1357, "p2", REVISED_ENGLISH_SPACING_RECOVERY),
                                     (1367, "main", REVISED_ENGLISH_SPACING_RECOVERY),
                                     (1362, "p1i1", REVISED_SPACING_RECOVERY),
                                     (1362, "p3", REVISED_SPACING_RECOVERY),
                                     (1368, "main", REVISED_SPACING_RECOVERY)):
            version_id = f"CIC:{canon}:whole:pascite_gregem_dei_2021"
            version = next(v for v in self.versions if v["id"] == version_id)
            key = (version_id, clause)
            original = table[key]
            for hash_index in (3, 4):
                tampered = list(original)
                tampered[hash_index] = "0" * 64
                with patch.dict(table, {key: tuple(tampered)}):
                    with self.assertRaisesRegex(ValueError, "spacing-recovery source anchor changed|Exact alternate"):
                        if table is REVISED_ENGLISH_SPACING_RECOVERY:
                            registered_translation(version, self.registry, {"clause": clause})
                        else:
                            registered_clauses(version, self.registry)

    def test_canon1336_p3i6_uses_correct_word_from_visual_pdf_source(self):
        row = self.by_id["CIC:1336:p3i6@CIC:1336:whole:pascite_gregem_dei_2021"]
        self.assertIn("partem habendi", row["latin_text"])
        self.assertNotIn("pa rtem", row["latin_text"])
        self.assertEqual(row["source_witness"]["coordinate"], "normalized_pymupdf_page_text")
        self.assertEqual(row["agent_visual_collation"]["pdf_page_zero_based"], 4)
        anomaly = row["source_anomaly"]
        self.assertIn("pa rtem", anomaly["previous_extraction_text"])
        self.assertIn("independent transcription and canonical review remain pending",
                      anomaly["agent_visual_collation"]["limit"])

    def test_2022_c695_amendment_is_separate_external_dependency(self):
        dependency = self.coverage["external_cross_book_dependencies"][0]
        self.assertEqual(dependency["stable_id"], "CIC:695:p1@CIC:695:p1:recognitum_2022")
        self.assertTrue(dependency["source_text_difference"])
        self.assertEqual(dependency["relevant_book_vi_references"], [1395, 1397, 1398])
        self.assertEqual(dependency["amendment_witness"]["source_version"]["effective_date"], "2022-04-26")
        self.assertFalse(dependency["amendment_witness"]["source_version"]["law_in_force_certified"])
        self.assertNotIn(dependency["stable_id"], self.by_id)

    def test_completion_requires_substantive_theorem_and_exact_historical_reuse(self):
        complete = [r for r in self.rows if r["mathematical_formalization"] == "complete"]
        self.assertEqual(
            len(complete), self.coverage["mathematical_coverage"]["complete_clause_witnesses"]
        )
        self.assertGreater(len(complete), 0)
        pastoral = self.by_id[
            "CIC:1311:p2@CIC:1311:whole:pascite_gregem_dei_2021"]
        self.assertEqual(pastoral["mathematical_formalization"], "complete")
        self.assertIn(
            "canon1311p2_necessity_adds_penalty_requirement",
            pastoral["substantive_theorem_declarations"])
        self.assertIn(
            "canon1311p2_unlawful_penalty_response_cannot_conform",
            pastoral["substantive_theorem_declarations"])
        self.assertFalse(pastoral["assumed_consequence_theorem_declarations"])
        historical = [r for r in complete if r["version_track"] == "pinned_1983_archive_witness"]
        reused = [r for r in historical if "historical_proof_reuse" in r]
        direct = [r for r in historical if "historical_direct_proof" in r]
        self.assertEqual(len(reused), 11)
        self.assertEqual(len(reused), self.coverage["mathematical_coverage"][
            "historical_exact_text_proof_reuse_witnesses"])
        self.assertEqual(len(direct), 190)
        self.assertEqual(len(direct), self.coverage["mathematical_coverage"][
            "historical_direct_version_specific_witnesses"])
        clause_reuse = [r for r in self.rows if "historical_clause_proof_reuse" in r]
        self.assertEqual(len(clause_reuse), 6)
        self.assertEqual(len(clause_reuse), self.coverage["mathematical_coverage"][
            "historical_clause_exact_text_proof_reuse_witnesses"])
        for row in clause_reuse:
            self.assertEqual(row["historical_clause_proof_reuse"]["original_clause_sha256"],
                             row["historical_clause_proof_reuse"]["registered_clause_sha256"])
            self.assertFalse(row["historical_clause_proof_reuse"]["law_in_force_certified"])
            self.assertFalse(row["assumed_consequence_theorem_declarations"])
        self.assertEqual(len(historical), len(reused) + len(direct))
        for row in historical:
            if 1390 <= row["canon"] <= 1395:
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["mathematical_formalization"], "complete")
                    self.assertTrue(row["substantive_theorem_declarations"])
                    self.assertFalse(row.get("assumed_consequence_theorem_declarations", []))
            if 1396 <= row["canon"] <= 1398:
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["mathematical_formalization"], "complete")
                    self.assertTrue(row["substantive_theorem_declarations"])
        original_choice = self.by_id["CIC:1315:p2@1983-aas-85cd71a9fcf1"]
        for row in direct:
            self.assertEqual(row["historical_direct_proof"]["original_clause_sha256"],
                             row["source_witness"]["clause_text_sha256"])
            self.assertFalse(row["historical_direct_proof"]["law_in_force_certified"])
            self.assertFalse(row["historical_direct_proof"]["contextual_legal_review_complete"])
        revised_choice = self.by_id[
            "CIC:1315:p3@CIC:1315:whole:pascite_gregem_dei_2021"]
        self.assertEqual(revised_choice["mathematical_formalization"], "complete")
        self.assertFalse(revised_choice["assumed_consequence_theorem_declarations"])
        self.assertNotEqual(original_choice["latin_text"], revised_choice["latin_text"])

        by_canon = {}
        for row in self.rows:
            by_canon.setdefault(row["canon"], {}).setdefault(row["version_track"], {})[
                row["clause"]] = row
        for row in reused:
            with self.subTest(stable_id=row["stable_id"]):
                paired = by_canon[row["canon"]]
                original = paired["pinned_1983_archive_witness"]
                revised = paired["registered_2021_replacement_witness"]
                self.assertEqual(set(original), set(revised))
                self.assertTrue(all(original[key]["latin_text"] == revised[key]["latin_text"]
                                    for key in original))
                self.assertFalse(row["historical_proof_reuse"]["contextual_legal_review_complete"])
                self.assertFalse(row["historical_proof_reuse"]["law_in_force_certified"])
                self.assertTrue(set(row["proved_theorem_declarations"]).issubset(
                    revised[row["clause"]]["substantive_theorem_declarations"]))
        for row in complete:
            with self.subTest(stable_id=row["stable_id"]):
                self.assertTrue(row["substantive_theorem_declarations"])
                self.assertTrue(set(row["substantive_theorem_declarations"]).issubset(row["proved_theorem_declarations"]))

    def test_revised_1372_through_1382_batch_has_substantive_source_linked_witnesses(self):
        batch = [
            row for row in self.rows
            if row["version_track"] == "registered_2021_replacement_witness"
            and 1372 <= row["canon"] <= 1382
        ]
        self.assertEqual(len(batch), 28)
        for row in batch:
            with self.subTest(stable_id=row["stable_id"]):
                self.assertEqual(row["mathematical_formalization"], "complete")
                self.assertTrue(row["source_witness"]["clause_text_sha256"])
                self.assertTrue(row["substantive_theorem_declarations"])
                self.assertFalse(row["assumed_consequence_theorem_declarations"])
        self.assertEqual(
            sum(row["mathematical_formalization"] == "complete" for row in self.rows),
            self.coverage["mathematical_coverage"]["complete_clause_witnesses"],
        )

    def test_supplied_penalty_rules_receive_no_substantive_credit(self):
        from stage4_book6_coverage import (
            _assumed_rule_theorems, ADDITIONAL_ASSUMED_CONSEQUENCE_PROJECTIONS,
        )

        supplied_rule_theorems = _assumed_rule_theorems()
        supplied_consequence_theorems = (
            supplied_rule_theorems | ADDITIONAL_ASSUMED_CONSEQUENCE_PROJECTIONS)
        # The inventory can shrink when an assumed-consequence wrapper is
        # replaced with a directly derived clause model.
        self.assertNotIn(
            "canon1324p3_listed_mitigation_removes_latae_binding_but_allows_other_response",
            supplied_rule_theorems)
        self.assertNotIn(
            "canon1326p1_established_listed_circumstance_requires_more_severe_penalty",
            supplied_rule_theorems)
        for row in self.rows:
            with self.subTest(stable_id=row["stable_id"]):
                self.assertFalse(set(row["substantive_theorem_declarations"]) & supplied_consequence_theorems)
                self.assertEqual(
                    set(row.get("assumed_rule_theorem_declarations", [])),
                    set(row["proved_theorem_declarations"]) & supplied_rule_theorems,
                )
                self.assertEqual(
                    set(row.get("assumed_consequence_theorem_declarations", [])),
                    set(row["proved_theorem_declarations"]) & supplied_consequence_theorems,
                )
                if row["version_track"] == "registered_2021_replacement_witness" and row[
                        "mathematical_formalization"] == "complete":
                    self.assertFalse(row["assumed_consequence_theorem_declarations"])
        revised = next(row for row in self.rows if row["canon"] == 1396
                       and row["version_track"] == "registered_2021_replacement_witness")
        self.assertEqual(revised["mathematical_formalization"], "complete")
        self.assertFalse(revised["assumed_consequence_theorem_declarations"])
        revised = next(row for row in self.rows if row["canon"] == 1371
                       and row["version_track"] == "registered_2021_replacement_witness")
        self.assertEqual(revised["mathematical_formalization"], "complete")
        for row in self.rows:
            if row["canon"] == 1371 and row["version_track"] == "registered_2021_replacement_witness":
                self.assertTrue(row["substantive_theorem_declarations"])
                self.assertFalse(row["assumed_consequence_theorem_declarations"])
        revised = next(row for row in self.rows if row["canon"] == 1399
                       and row["version_track"] == "registered_2021_replacement_witness")
        self.assertEqual(revised["mathematical_formalization"], "complete")

    def test_book6_penalty_catalogue_has_exhaustive_typed_classification(self):
        rows = [r for r in self.rows if r["version_track"] == "registered_2021_replacement_witness" and r["canon"] == 1336]
        self.assertEqual(len(rows), 19)
        self.assertTrue(all(r["source_linked_clause_model"] for r in rows))
        self.assertTrue(all(r["mathematical_formalization"] == "complete" for r in rows))
        self.assertTrue(all(r["substantive_theorem_declarations"] for r in rows))

    def test_original_and_revised_mitigation_aggravation_routes_stay_distinct(self):
        for canon in range(1324, 1330):
            for row in (r for r in self.rows if r["canon"] == canon):
                self.assertEqual(row["mathematical_formalization"], "complete", row["stable_id"])
        original_aggravation = self.by_id["CIC:1326:p1@1983-aas-85cd71a9fcf1"]
        revised_aggravation = self.by_id[
            "CIC:1326:p1@CIC:1326:whole:pascite_gregem_dei_2021"]
        self.assertTrue(any("MayIncrease" in name for name in original_aggravation["lean_declarations"]))
        self.assertTrue(any("MustIncrease" in name for name in revised_aggravation["lean_declarations"]))
        self.assertFalse(original_aggravation["historical_direct_proof"]["law_in_force_certified"])
        original_mitigation = self.by_id["CIC:1324:p1i5@1983-aas-85cd71a9fcf1"]
        self.assertTrue(any("with_excluded_act" in name
                            for name in original_mitigation["substantive_theorem_declarations"]))
        for canon, clause, method, observed, normalized in (
            (1323, "maini4", "corroborated_editorial_normalization", "maius", "malus"),
            (1326, "p1i3", "editorial_punctuation_normalization", "sit,' eventum", "sit, eventum"),
            (1327, "main", "editorial_diacritic_normalization", "atténuent", "attenuent"),
            (1342, "p3", "corroborated_editorial_normalization", "alitfer", "aliter"),
            (1354, "p3", "editorial_punctuation_normalization", "reservaverit.,", "reservaverit,"),
            (1356, "p1i1", "editorial_punctuation_normalization", "Ordinarius'", "Ordinarius"),
        ):
            original = self.by_id[f"CIC:{canon}:{clause}@1983-aas-85cd71a9fcf1"]
            correction = original["source_witness"]["editorial_correction"]
            self.assertEqual(correction["correction_method"], method)
            self.assertEqual(correction["raw_observed_reading"], observed)
            self.assertEqual(correction["normalized_reading"], normalized)
            printed = correction["printed_edition_corroboration"]
            self.assertEqual(printed["publisher"], "Libreria Editrice Vaticana")
            self.assertEqual(printed["publication_year"], 1983)
            self.assertTrue(printed["agent_visual_collation_complete"])
            self.assertEqual(printed["independent_review_pending"], canon != 1342)
            self.assertEqual(printed["observed_corrected_reading"], normalized)
            self.assertIn("distinct_authoritative_printed_edition_collated",
                          original["source_transcription_status"])
            expected_page = {1323: 229, 1326: 230, 1327: 230, 1342: 234, 1354: 235, 1356: 236}[canon]
            page = printed["clause_page"]
            self.assertEqual(page["printed_page"], expected_page)
            self.assertEqual(page["leaf_number"], expected_page + 31)
            for evidence in (printed["title_page"], printed["colophon_page"], page):
                raw = (ROOT / "review/audit/comprehensive-semantic" /
                       f"printed-1983-n{evidence['leaf_number']}.jpg")
                if not raw.exists():
                    raw = ROOT / "data/raw/historical_1983_lev" / (
                        f"leaf{evidence['leaf_number']}.jpg")
                self.assertEqual(hashlib.sha256(raw.read_bytes()).hexdigest(),
                                 evidence["image_sha256"])
            raw_pix = pymupdf.Pixmap(str(ROOT / "data/raw/historical_1983_lev" /
                                         f"leaf{page['leaf_number']}.jpg"))
            self.assertEqual([raw_pix.width, raw_pix.height], page["image_dimensions_px"])
            x0, y0, x1, y1 = page["clause_crop_xyxy_px"]
            self.assertTrue(0 <= x0 < x1 <= page["image_dimensions_px"][0])
            self.assertTrue(0 <= y0 < y1 <= page["image_dimensions_px"][1])
            if canon == 1342:
                independently_reviewed = ROOT / "review/audit/comprehensive-semantic/printed-1983-n265.jpg"
                self.assertEqual(hashlib.sha256(independently_reviewed.read_bytes()).hexdigest(),
                                 page["image_sha256"])

    def test_original_censure_catalogue_and_public_stage_mapping(self):
        originals = [r for r in self.rows if 1331 <= r["canon"] <= 1335
                     and r["version_track"] == "pinned_1983_archive_witness"]
        self.assertEqual(len(originals), 24)
        self.assertTrue(all(r["mathematical_formalization"] == "complete" for r in originals))
        original_invalidity = self.by_id["CIC:1331:p2i2@1983-aas-85cd71a9fcf1"]
        self.assertTrue(any("public_stage" in name
                            for name in original_invalidity["substantive_theorem_declarations"]))
        original_restoration = self.by_id["CIC:1333:p4@1983-aas-85cd71a9fcf1"]
        self.assertTrue(any("even_in_good_faith" in name
                            for name in original_restoration["substantive_theorem_declarations"]))
        revised_addition = self.by_id["CIC:1335:p1@CIC:1335:whole:pascite_gregem_dei_2021"]
        self.assertEqual(revised_addition["mathematical_formalization"], "complete")
        self.assertFalse(revised_addition["assumed_consequence_theorem_declarations"])

    def test_expiatory_and_application_versions_preserve_distinct_routes(self):
        for canon in range(1336, 1345):
            for row in (r for r in self.rows if r["canon"] == canon):
                self.assertEqual(row["mathematical_formalization"], "complete", row["stable_id"])
        original_catalogue = self.by_id["CIC:1336:p1@1983-aas-85cd71a9fcf1"]
        self.assertTrue(any("five_listed_kinds" in name
                            for name in original_catalogue["substantive_theorem_declarations"]))
        original_emergency = self.by_id["CIC:1338:p3@1983-aas-85cd71a9fcf1"]
        self.assertIn("OriginalExpiatoryProhibitionEmergencyByCanon1338p3",
                      original_emergency["lean_declarations"])
        original_procedure = self.by_id["CIC:1341:main@1983-aas-85cd71a9fcf1"]
        revised_procedure = self.by_id[
            "CIC:1341:main@CIC:1341:whole:pascite_gregem_dei_2021"]
        self.assertIn("OriginalProcedurePromotionConditionByCanon1341",
                      original_procedure["lean_declarations"])
        self.assertIn("RevisedProcedurePromotionDutyByCanon1341",
                      revised_procedure["lean_declarations"])
        corrected = self.by_id["CIC:1342:p3@1983-aas-85cd71a9fcf1"]
        self.assertIsNone(corrected["source_witness"]["visual_correction"])
        self.assertIsNotNone(corrected["source_witness"]["editorial_correction"])
        self.assertFalse(corrected["source_witness"]["editorial_correction"]["original_print_verified"])
        self.assertIn("aliter", corrected["latin_text"])

    def test_original_remission_roles_do_not_inherit_revised_precept_author(self):
        for canon in range(1345, 1357):
            for row in (r for r in self.rows if r["canon"] == canon):
                self.assertEqual(row["mathematical_formalization"], "complete", row["stable_id"])
        original = self.by_id["CIC:1356:p1@1983-aas-85cd71a9fcf1"]
        self.assertIn("OriginalPreceptRemissionRoleByCanon1356", original["lean_declarations"])
        self.assertTrue(any("both_listed_routes" in name
                            for name in original["substantive_theorem_declarations"]))
        revised = self.by_id["CIC:1356:p1@CIC:1356:whole:pascite_gregem_dei_2021"]
        self.assertNotIn("OriginalPreceptRemissionRoleByCanon1356", revised["lean_declarations"])
        original_c1345 = self.by_id["CIC:1345:main@1983-aas-85cd71a9fcf1"]
        revised_c1345 = self.by_id["CIC:1345:main@CIC:1345:whole:pascite_gregem_dei_2021"]
        self.assertIn("OriginalAbstentionCaseByCanon1345", original_c1345["lean_declarations"])
        self.assertIn("RevisedPunishmentRequiredByCanon1345", revised_c1345["lean_declarations"])

    def test_original_prescription_and_renumbered_offenses_are_version_specific(self):
        for canon in range(1357, 1367):
            originals = (r for r in self.rows if r["canon"] == canon
                         and r["version_track"] == "pinned_1983_archive_witness")
            self.assertTrue(all(r["mathematical_formalization"] == "complete"
                                for r in originals), canon)
        original_period = self.by_id["CIC:1362:p1i2@1983-aas-85cd71a9fcf1"]
        revised_period = self.by_id[
            "CIC:1362:p1i2@CIC:1362:whole:pascite_gregem_dei_2021"]
        self.assertTrue(any("five_year" in name
                            for name in original_period["substantive_theorem_declarations"]))
        self.assertNotIn("OriginalPrescriptionClassByCanon1362",
                         revised_period["lean_declarations"])
        original_1365 = self.by_id["CIC:1365:main@1983-aas-85cd71a9fcf1"]
        revised_1365 = self.by_id[
            "CIC:1365:main@CIC:1365:whole:pascite_gregem_dei_2021"]
        self.assertIn("OriginalForbiddenSacredCommunicationByCanon1365",
                      original_1365["lean_declarations"])
        self.assertIn("RevisedDoctrinePenaltyDutyByCanon1365",
                      revised_1365["lean_declarations"])
        revised_1357_p1 = self.by_id[
            "CIC:1357:p1@CIC:1357:whole:pascite_gregem_dei_2021"]
        self.assertEqual(revised_1357_p1["mathematical_formalization"], "complete")
        self.assertIn(
            "canon1357p1_undeclared_excommunication_with_faculty_and_hardship_permits_remission",
            revised_1357_p1["substantive_theorem_declarations"])
        self.assertIn("canon1357p1_suspension_has_no_confessional_exception_route",
                      revised_1357_p1["substantive_theorem_declarations"])

    def test_original_c1367_authentic_interpretation_preserves_distinct_source(self):
        original = self.by_id["CIC:1367:main@1983-aas-85cd71a9fcf1"]
        revised = self.by_id["CIC:1367:main@CIC:1367:whole:pascite_gregem_dei_2021"]
        witness = original["authentic_interpretation_witness"]
        self.assertEqual(witness, verified_original_authentic_interpretation_witness((1367, "main")))
        self.assertTrue(witness["source_snapshot_verified"])
        self.assertEqual(witness["pdf_page_zero_based"], 917)
        self.assertEqual(witness["printed_page"], 918)
        self.assertFalse(witness["law_in_force_certified"])
        self.assertNotEqual(witness["source_sha256"], original["source_witness"]["source_sha256"])
        self.assertIn("OriginalAbicereScopeByCanon1367", original["lean_declarations"])
        self.assertNotIn("authentic_interpretation_witness", revised)
        self.assertNotIn("OriginalAbicereScopeByCanon1367", revised["lean_declarations"])
        with TemporaryDirectory() as directory:
            source = Path(directory) / "wrong.pdf"
            self.assertFalse(verified_original_authentic_interpretation_witness((1367, "main"), source)["source_snapshot_verified"])
            source.write_bytes(b"unrelated source")
            with self.assertRaisesRegex(ValueError, "file hash differs"):
                verified_original_authentic_interpretation_witness((1367, "main"), source)
        changed = {**ORIGINAL_AUTHENTIC_INTERPRETATION_WITNESSES[(1367, "main")], "start": 1145}
        with patch.dict(ORIGINAL_AUTHENTIC_INTERPRETATION_WITNESSES, {(1367, "main"): changed}):
            with self.assertRaisesRegex(ValueError, "page or span differs"):
                verified_original_authentic_interpretation_witness((1367, "main"))

    def test_original_c1371_n1_source_and_intermediate_witness_proposal_are_distinct(self):
        # This source proposal does not create a primary inventory identity.
        proposal = json.loads((ROOT / "review/audit/comprehensive-semantic/worker-3/1998-c1371n1-source-inventory-proposal.json").read_text(encoding="utf-8"))
        original = self.by_id["CIC:1371:maini1@1983-aas-85cd71a9fcf1"]
        witness = proposal["source_witness"]
        self.assertNotEqual(original["source_witness"]["clause_text_sha256"], witness["clause_text_sha256"])
        self.assertNotIn(proposal["proposed_intermediate_version_identity"], self.by_id)
        candidate = self.by_id["CIC:1371:maini1@CIC:1371:whole:ad_tuendam_fidem_1998"]
        self.assertEqual(candidate["version_track"], "registered_1998_intermediate_witness")
        self.assertTrue(candidate["candidate_primary_pending_manifest_review"])
        self.assertEqual(candidate["primary_assessment_status"], "not_assessed_pending_coordinator_assignment")
        self.assertIsNone(candidate["source_version"]["effective_date"])
        self.assertFalse(candidate["source_version"]["law_in_force_certified"])
        self.assertEqual(candidate["latin_text"], witness["latin_text"])
        self.assertEqual(candidate["english_text"], proposal["official_english_witness"]["text"])
        self.assertIn("AmendedDoctrineOffenseByCanon1371i1", candidate["lean_declarations"])
        concordance = self.coverage["intermediate_1998_concordance"]
        self.assertEqual(concordance["changed_clause_candidate_id"], candidate["stable_id"])
        self.assertFalse(concordance["primary_scope_change_certified"])
        self.assertEqual(len(concordance["unchanged_heading_and_item2"]), 2)
        for entry in concordance["unchanged_heading_and_item2"]:
            self.assertFalse(entry["new_primary_candidate"])
            self.assertEqual(entry["original_latin_text"].replace(" :", ":"), entry["intermediate_latin_text"])
            self.assertEqual(digest(entry["intermediate_latin_text"]), entry["intermediate_source_witness"]["clause_text_sha256"])
        self.assertFalse(proposal["law_in_force_certified"])
        pdf_path = ROOT / "data/raw/instruments/aas_90_1998.pdf"
        self.assertEqual(digest(pdf_path.read_bytes()), witness["source_sha256"])
        with pymupdf.open(pdf_path) as pdf:
            page = pdf[witness["pdf_page_zero_based"]].get_text()
        self.assertEqual(digest(page), witness["page_text_sha256"])
        fragment = page[witness["start"]:witness["end"]]
        self.assertEqual(digest(fragment), witness["raw_fragment_sha256"])
        self.assertEqual(normalize_fragment(fragment), witness["latin_text"])
        self.assertEqual(digest(witness["latin_text"]), witness["clause_text_sha256"])
        for label, filename in (
            ("official_parallel_latin_witness", "ad_tuendam_fidem_1998_la.html"),
            ("official_english_witness", "ad_tuendam_fidem_1998.html"),
        ):
            source = proposal[label]
            raw = (ROOT / "data/raw/instruments" / filename).read_bytes()
            self.assertEqual(digest(raw), source["source_sha256"])
            normalized = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
            self.assertEqual(digest(normalized), source["page_text_sha256"])
            self.assertEqual(normalized[source["start"]:source["end"]], source["text"])
            self.assertEqual(digest(source["text"]), source["clause_text_sha256"])
        self.assertIn("can. 750 § 2", witness["latin_text"])
        self.assertNotIn("can. 750", original["latin_text"])
        self.assertIn("OriginalDoctrineOffenseByCanon1371i1", original["lean_declarations"])

    def test_original_offense_routes_keep_sacramental_penalties_and_source_separate(self):
        original = [r for r in self.rows if 1367 <= r["canon"] <= 1385
                    and r["version_track"] == "pinned_1983_archive_witness"]
        self.assertEqual(len(original), 28)
        self.assertTrue(all(r["mathematical_formalization"] == "complete" for r in original))
        p2 = self.by_id["CIC:1378:p2@1983-aas-85cd71a9fcf1"]
        self.assertIn("OriginalPenaltyByCanon1378", p2["lean_declarations"])
        self.assertTrue(any("status_selects_suspension_over_interdict" in name
                            for name in p2["substantive_theorem_declarations"]))
        original_1379 = self.by_id["CIC:1379:main@1983-aas-85cd71a9fcf1"]
        self.assertIn("sacramentum", original_1379["latin_text"])
        self.assertIsNotNone(original_1379["source_witness"]["visual_correction"])
        original_1383 = self.by_id["CIC:1383:main@1983-aas-85cd71a9fcf1"]
        self.assertEqual(len(original_1383["substantive_theorem_declarations"]), 2)

    def test_revised_1383_has_source_guarded_non_circular_penalty_model(self):
        row = self.by_id["CIC:1383:main@CIC:1383:whole:pascite_gregem_dei_2021"]
        self.assertEqual(row["mathematical_formalization"], "complete")
        self.assertEqual(row["source_witness"]["clause_text_sha256"],
                         "127536505e077f111e4cb014bd937e15d14f3302b18fab5cf2e01dd32ecee680")
        self.assertFalse(row["assumed_consequence_theorem_declarations"])
        self.assertTrue({
            "MassStipendProfitByCanon1383", "PenalTriggerByCanon1383",
            "MassStipendPenaltyResponseByCanon1383", "MassStipendPenaltyChoiceByCanon1383",
        } <= set(row["lean_declarations"]))
        self.assertTrue({
            "canon1383_illicit_mass_stipend_profit_enters_penalty_range",
            "canon1383_no_mass_stipend_source_blocks_this_penal_route",
            "canon1383_exemption_blocks_this_penal_route",
            "canon1383_selected_censure_or_c1336_penalty_requires_competent_ferendae_route",
        } <= set(row["substantive_theorem_declarations"]))

    def test_original_1399_residual_route_has_two_independent_gates(self):
        original = self.by_id["CIC:1399:main@1983-aas-85cd71a9fcf1"]
        self.assertEqual(original["mathematical_formalization"], "complete")
        self.assertIn("OriginalGeneralExternalViolationByCanon1399",
                      original["lean_declarations"])
        self.assertEqual(len(original["substantive_theorem_declarations"]), 2)
        self.assertTrue(original["source_witness"]["agent_visual_collation"]
                        if "agent_visual_collation" in original["source_witness"] else
                        original["agent_visual_collation"] is not None)

    def test_original_1386_through_1389_use_offense_derived_consequences(self):
        keys = [(1386, "main"), (1387, "main"), (1388, "p1"),
                (1388, "p2"), (1389, "p1"), (1389, "p2")]
        for canon, clause in keys:
            row = self.by_id[f"CIC:{canon}:{clause}@1983-aas-85cd71a9fcf1"]
            self.assertEqual(row["mathematical_formalization"], "complete")
            self.assertTrue(row["substantive_theorem_declarations"])

    def test_historical_1386_to_1388_and_1392_keep_the_original_numbering(self):
        expected = {
            (1386, "main"): {
                "OriginalEcclesiasticalBriberyByCanon1386",
                "OriginalBriberyConsequenceByCanon1386",
            },
            (1387, "main"): {
                "OriginalConfessionalSolicitationByCanon1387",
                "OriginalSolicitationPenaltyConsequenceByCanon1387",
                "OriginalSolicitationDismissalConsequenceByCanon1387",
            },
            (1388, "p1"): {
                "OriginalConfessionalSealOffenseByCanon1388",
                "OriginalSealConsequenceByCanon1388p1",
            },
            (1388, "p2"): {
                "OriginalConfessionalSealOffenseByCanon1388",
                "OriginalSecretViolationConsequenceByCanon1388p2",
            },
            (1392, "main"): {
                "OriginalClericalCommerceByCanon1392",
                "OriginalCommerceConsequenceByCanon1392",
            },
        }
        forbidden = {
            (1386, "main"): {"ConfessionalSealOffenseByCanon1386"},
            (1387, "main"): {"EpiscopalConsecrationOffenseByCanon1387"},
            (1388, "p1"): {"OrdinationJurisdictionOffenseByCanon1388"},
            (1388, "p2"): {"OrdinationJurisdictionOffenseByCanon1388"},
            (1392, "main"): {"ClericalMinistryAbandonmentByCanon1392"},
        }
        original_rows = {
            (row["canon"], row["clause"]): row for row in self.rows
            if row["version_track"] == "pinned_1983_archive_witness"
        }
        for key, declarations in expected.items():
            row = original_rows[key]
            with self.subTest(canon_clause=key):
                self.assertTrue(declarations <= set(row["lean_declarations"]))
                self.assertTrue(row["substantive_theorem_declarations"])
                self.assertTrue(row.get("interpretive_review_note"))
                self.assertFalse(forbidden[key] & set(row["lean_declarations"]))

        for key, theorem in {
            (1387, "main"): "canon1387_1983_solicitation_has_gravity_selected_penalty_route",
            (1388, "p1"): "canon1388p1_1983_indirect_seal_violation_has_gravity_based_penalty_route",
            (1392, "main"): "canon1392_1983_prohibited_clerical_commerce_has_gravity_based_penalty_route",
        }.items():
            row = original_rows[key]
            premises = {item["theorem"]: item for item in row["external_judgment_premises"]}
            self.assertIn(theorem, premises)
            self.assertEqual(premises[theorem]["epistemic_status"],
                             "explicit premise; not derived or certified by Lean")

        revised_rows = {
            (row["canon"], row["clause"]): row for row in self.rows
            if row["version_track"] == "registered_2021_replacement_witness"
        }
        self.assertIn("Canon1387Directive", revised_rows[(1387, "main")]["lean_declarations"])
        self.assertIn("Canon1388ParticipantCases",
                      revised_rows[(1388, "p1")]["lean_declarations"])
        self.assertIn("ClericalMinistryAbandonmentByCanon1392",
                      revised_rows[(1392, "main")]["lean_declarations"])

    def test_revised_book_six_has_no_unfinished_mathematical_rows(self):
        self.assertEqual(len(self.rows), 463)
        for row in self.rows:
            self.assertEqual(row["mathematical_formalization"], "complete", row["stable_id"])
            self.assertTrue(row["substantive_theorem_declarations"], row["stable_id"])
            self.assertFalse(row.get("assumed_consequence_theorem_declarations", []),
                             row["stable_id"])
            self.assertIsNone(row["blocker"], row["stable_id"])

        for canon, clause in ((1384, "main"), (1386, "p3"), (1390, "p3"),
                              (1394, "p1"), (1397, "p2"), (1398, "p1i3")):
            row = next(r for r in self.rows if r["canon"] == canon
                       and r["clause"] == clause
                       and r["version_track"] == "registered_2021_replacement_witness")
            self.assertIsNotNone(row["interpretive_review_note"])
            self.assertEqual(row["external_legal_certification"],
                             "pending_individual_amendment_and_effective_date_review")

    def test_original_canon1355p1i1_models_both_ordinary_authority_routes(self):
        row = self.by_id["CIC:1355:p1i1@1983-aas-85cd71a9fcf1"]
        self.assertIn("promovit vel decreto eam per se vel per alium irrogavit vel declaravit",
                      row["latin_text"])
        self.assertIn(
            "canon1355p1i1_1983_decree_imposing_ordinary_has_separate_remission_route",
            row["proved_theorem_declarations"],
        )
        module = (ROOT / "CanonLaw/Stage4/PenalLaw.lean").read_text(encoding="utf-8")
        self.assertIn("decreeImposingOrdinary", module)
        self.assertIn(
            "DecreeingOrdinaryForPenaltyByCanon1355p1i1",
            module,
        )
        revised = self.by_id["CIC:1355:p1i1@CIC:1355:whole:pascite_gregem_dei_2021"]
        self.assertIn("promovit vel decreto eam per se vel per alium irrogavit vel declaravit",
                      revised["latin_text"])
        self.assertIn("canon1355p1_decree_imposing_ordinary_has_separate_remission_route",
                      revised["proved_theorem_declarations"])
        self.assertIn("canon1355p1_promoter_route_requires_promoting_ordinary_to_promote",
                      revised["proved_theorem_declarations"])


if __name__ == "__main__":
    unittest.main()
