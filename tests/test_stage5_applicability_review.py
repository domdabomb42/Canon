"""Regression checks for the resumable Stage 5 evidence inventory."""
import json
import hashlib
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage5_applicability_review import (BOUNDARIES, assess_clause, book_of,
    registered_version_rows, source_ref, sync_translation_metadata, verify_official_erratum)


class Stage5ApplicabilityReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.state = json.loads((ROOT / "review/stage5/progress.json").read_text(encoding="utf-8"))
        cls.inventory = json.loads((ROOT / "data/processed/reconciled-candidate-inventory.json").read_text(encoding="utf-8"))["canons"]

    def test_every_canon_and_provision_has_an_individual_record(self):
        rows = self.state["records"]
        self.assertEqual([r["canon"] for r in rows], list(range(1, 1753)))
        self.assertEqual(self.state["current_canon"], 1752)
        self.assertTrue(all(r["individually_assessed"] for r in rows))
        self.assertTrue(all(p["individual_applicability_screen_complete"]
                            for r in rows for p in r["provisions"]))
        for row, source in zip(rows, self.inventory):
            self.assertEqual(row["book"], book_of(row["canon"]))
            self.assertFalse({p["id"] for p in source["clauses"]} -
                             {p["provision"] for p in row["provisions"]})

    def test_source_ref_preserves_registered_translation_hash_fallback(self):
        coverage = json.loads((ROOT / "review/stage4/book6-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        row = next(row for row in coverage
                   if row.get("stable_id") == "CIC:1342:p3@CIC:1342:whole:pascite_gregem_dei_2021")
        ref = source_ref(row, {})
        self.assertEqual(ref["english_text_sha256"], row["translation_witness"]["text_sha256"])

    def test_c861p2_separates_exact_statute_from_conflicting_article11_example(self):
        provision = next(p for record in self.state["records"]
                         for p in record["provisions"]
                         if p["stable_id"] == "CIC:861:p2@archive-853b93dd0ad7")
        conflict = provision["supplementary_authority_source_conflict"]
        self.assertEqual(conflict["minister_role_translation_status"],
                         "conflicting_in_example_paragraph")
        self.assertEqual(conflict["example_paragraph_model_declarations"], [])
        self.assertFalse(conflict["example_translation_usable_for_model"])
        self.assertFalse(conflict["law_in_force_certified"])
        self.assertNotIn("source_transcription_review_pending",
                         provision["unresolved_applicability"])
        self.assertNotIn("source_witness_conflict_review_pending",
                         provision["unresolved_applicability"])
        self.assertIn("authority_requires_case_review", provision["unresolved_applicability"])

    def test_c835p4_published_erratum_restores_archive_text_without_applicability_claim(self):
        provision = next(p for record in self.state["records"]
                         for p in record["provisions"]
                         if p["stable_id"] == "CIC:835:p4@archive-853b93dd0ad7")
        coverage = json.loads((ROOT / "review/stage4/book4-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        row = next(r for r in coverage if r["stable_id"] == provision["stable_id"])
        registry = json.loads((ROOT / "data/source_corrections.json")
                              .read_text(encoding="utf-8"))
        erratum = next(e for e in registry["official_errata_witnesses"]
                       if e["id"] == "AAS-1983-ERRATUM-835-P4")
        self.assertTrue(verify_official_erratum(erratum, 835, "p4", row["latin_text"],
                                                row["source_witness"]))
        self.assertTrue(provision["official_erratum_span_verified"])
        self.assertEqual(provision["latin_excerpt_sha256"],
                         hashlib.sha256(row["latin_text"].encode("utf-8")).hexdigest())
        self.assertEqual(provision["source"]["source_text_sha256"],
                         row["source_witness"]["clause_text_sha256"])
        self.assertEqual(provision["withdrawn_editorial_source_correction"]["correction_id"],
                         "WEB-835-P4")
        self.assertNotIn("editorial_source_correction", provision)
        self.assertNotIn("source_transcription_review_pending", provision["unresolved_applicability"])
        self.assertNotIn("source_witness_conflict_review_pending", provision["unresolved_applicability"])
        self.assertIn("official_erratum_applicability_review_pending",
                      provision["unresolved_applicability"])
        self.assertIn("legislative_history_and_effective_scope_unverified",
                      provision["unresolved_applicability"])
        self.assertFalse(provision["fully_integrated"])

    def test_c835p4_erratum_rejects_a_changed_official_span(self):
        registry = json.loads((ROOT / "data/source_corrections.json")
                              .read_text(encoding="utf-8"))
        erratum = next(e for e in registry["official_errata_witnesses"]
                       if e["id"] == "AAS-1983-ERRATUM-835-P4")
        coverage = json.loads((ROOT / "review/stage4/book4-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        row = next(r for r in coverage if r["stable_id"] == "CIC:835:p4@archive-853b93dd0ad7")
        tampered = json.loads(json.dumps(erratum))
        tampered["erratum"]["text"] += " X"
        self.assertFalse(verify_official_erratum(tampered, 835, "p4", row["latin_text"],
                                                 row["source_witness"]))

    def test_c881_c882_published_errata_are_separate_historical_provenance(self):
        coverage = json.loads((ROOT / "review/stage4/book4-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        for canon, expected_sha in (
            (881, "0c05dc800669d7be3f824227c5f757cd4a8ef15fccfe4aeac93534fc91c16cd3"),
            (882, "aba90f47f060d607ab16422940555ec53d8607727ea2c917a262569c3ef836ee"),
        ):
            with self.subTest(canon=canon):
                stable = f"CIC:{canon}:main@archive-853b93dd0ad7"
                row = next(r for r in coverage if r["stable_id"] == stable)
                provision = next(p for record in self.state["records"]
                                 for p in record["provisions"] if p["stable_id"] == stable)
                erratum = row["official_erratum_witness"]
                self.assertTrue(verify_official_erratum(erratum, canon, "main", row["latin_text"],
                                                        row["source_witness"]))
                self.assertTrue(provision["official_erratum_span_verified"])
                self.assertEqual(provision["latin_excerpt_sha256"], expected_sha)
                self.assertEqual(provision["source"]["source_text_sha256"], expected_sha)
                self.assertFalse(erratum["current_law_certified"])
                self.assertIn("official_erratum_applicability_review_pending",
                              provision["unresolved_applicability"])
                self.assertFalse(provision["fully_integrated"])
                tampered = json.loads(json.dumps(erratum))
                tampered["erratum"]["start"] += 1
                self.assertFalse(verify_official_erratum(tampered, canon, "main",
                                                         row["latin_text"], row["source_witness"]))
                tampered_visual = json.loads(json.dumps(erratum))
                tampered_visual["visual_evidence"][0]["sha256"] = "0" * 64
                self.assertFalse(verify_official_erratum(tampered_visual, canon, "main",
                                                         row["latin_text"], row["source_witness"]))

    def test_c1386p3_english_omission_is_retained_without_latin_scope_loss(self):
        provision = next(p for record in self.state["records"]
                         for p in record["provisions"]
                         if p["stable_id"] == "CIC:1386:p3@CIC:1386:whole:pascite_gregem_dei_2021")
        discrepancy = provision["translation_semantic_discrepancy"]
        self.assertEqual(discrepancy["status"], "documented_translation_omission")
        self.assertIn("malitiose", discrepancy["latin_phrase"])
        self.assertNotIn("maliciously", discrepancy["english_phrase"])
        self.assertIn("translation_semantic_discrepancy_requires_review",
                      provision["unresolved_applicability"])
        self.assertFalse(provision["fully_integrated"])

    def test_recovered_source_spans_are_distinct_from_independent_review(self):
        rows = self.state["records"]
        self.assertTrue(all(not r["fully_integrated"] for r in rows))
        self.assertTrue(all(not p["fully_integrated"] for r in rows for p in r["provisions"]))
        gaps = [(r["canon"], p) for r in rows for p in r["provisions"]
                if not p["mechanically_assessed"]]
        self.assertEqual(gaps, [])
        p3i6 = next(p for p in rows[1335]["provisions"] if p["provision"] == "p3i6")
        self.assertEqual(p3i6["source_witness_status"],
                         "exact_clause_span_verified_in_locked_pdf")
        self.assertEqual(p3i6["stage4_source_text_reconciliation"]["resolution_status"],
                         "stage4_alternate_extraction_selected_from_same_locked_pdf")
        self.assertIn("source_transcription_review_pending", p3i6["unresolved_applicability"])
        self.assertEqual(self.state["book4_7_revisit"]["4"]["stage4_complete"], 741)
        self.assertEqual(self.state["book4_7_revisit"]["7"]["stage4_complete"], 786)
        self.assertEqual(self.state["book4_7_revisit"]["7"]["stage4_pending"], 0)
        self.assertFalse(self.state["book4_7_revisit"]["7"]["stage5_law_in_force_certified"])
        self.assertEqual(len(self.state["book4_7_revisit"]["7"]["merged_parallel_modules"]), 7)
        self.assertEqual(self.state["book4_7_revisit"]["7"]["merged_proof_evidence"], {
            "merged_locally_reviewed_pending_central_mapping": 567,
            "merged_source_or_proof_blocked": 6,
            "merged_candidate_adequacy_review_pending": 5,
        })
        book7 = [p for r in rows if r["book"] == 7 for p in r["provisions"]]
        self.assertTrue(all(any(p["provision"] == clause and
                                p["stable_id"].startswith(f"CIC:{canon}:{clause}@archive-") and
                                p["stage4_formalization_status"] == "complete"
                                for p in self.state["records"][canon - 1]["provisions"])
                            for canon, clause in ((1572, "maini4"), (1622, "maini6"), (1641, "maini4"))))
        self.assertTrue(all(p.get("merged_stage4_proof") or
                            p["stage4_formalization_status"] == "complete"
                            for p in book7))
        self.assertFalse(any("stage4_coverage_mapping_pending" in p["unresolved_applicability"]
                             for r in rows if r["book"] == 7 for p in r["provisions"]))

    def test_focused_book_iv_vii_links_are_partial_and_source_specific(self):
        for canon, clause, version_id in (
            (1071, "p1", None), (1630, "p1", None),
            (1675, "main", "CIC:1675:whole:mitis_iudex_2015"),
        ):
            matches = [p for p in self.state["records"][canon - 1]["provisions"]
                       if p["provision"] == clause and
                       (p.get("legislative_version") or {}).get("id") == version_id]
            self.assertEqual(len(matches), 1)
            row = matches[0]
            self.assertEqual(row["stage5_status"], "partially_integrated_focused_rule")
            self.assertTrue(row["stage5_proof_scope"])
            self.assertFalse(row["fully_integrated"])
            self.assertIn("legislative_history_and_effective_scope_unverified",
                          row["unresolved_applicability"])

    def test_recorded_amendments_keep_version_provenance(self):
        row = self.state["records"][699]
        versions = [p["legislative_version"] for p in row["provisions"]
                    if p.get("legislative_version")]
        self.assertEqual({v["id"] for v in versions}, {
            "CIC:700:whole:competentias_2022",
            "CIC:700:whole:expedit_2023",
        })
        new = next(v for v in versions if v["instrument_id"] == "expedit_2023")
        self.assertEqual(new["effective_date"], "2023-05-07")
        self.assertEqual(new["supersedes"], ["CIC:700:whole:competentias_2022"])
        self.assertFalse(new["law_in_force_certified"])
        self.assertEqual(sum(p["stage5_status"].startswith("partially")
                             for p in row["provisions"]), 2)

    def test_stage4_sync_preserves_distinct_applicability_status(self):
        self.assertEqual(self.state["stage4_coverage_sync"]["identities"], 3770)
        self.assertFalse(self.state["stage4_coverage_sync"]["legal_applicability_certified"])
        migration = self.state["book6_historical_source_migration"]
        self.assertEqual(migration["misidentified_live_page_identities_removed"], 261)
        self.assertEqual(migration["original_1983_AAS_OCR_identities_added"], 201)
        self.assertFalse(migration["visual_transcription_collation_complete"])
        book6 = [p for record in self.state["records"][1310:1399]
                 for p in record["provisions"]]
        self.assertEqual(len(book6), 462)
        self.assertFalse(any("@archive-8a85a5ec741d" in p["stable_id"] for p in book6))
        self.assertIn("CIC:1311:main@1983-aas-85cd71a9fcf1",
                      {p["stable_id"] for p in book6})
        original = [p for p in book6 if "@1983-aas-" in p["stable_id"]]
        self.assertEqual(len(original), 201)
        c1373 = next(p for p in original if p["stable_id"] ==
                     "CIC:1373:main@1983-aas-85cd71a9fcf1")
        self.assertEqual(c1373["source"]["english_url"],
                         "https://www.delegumtextibus.va/content/dam/testilegislativi/TESTI%20NORMATIVI/Testi%20Norm%20CIC/Libro%20VI/LibroVI_Sinossi/EN%20libro%20VI_4col.pdf")
        self.assertEqual(c1373["source"]["english_sha256"],
                         "da11ef4f9d0b6664baf221cd3043df98794188b4b39015b222e713a3d4087f3b")
        self.assertTrue(c1373["english_text_present"])
        c1374 = next(p for p in original if p["stable_id"] ==
                     "CIC:1374:main@1983-aas-85cd71a9fcf1")
        self.assertEqual(c1374["source"]["english_sha256"],
                         "da11ef4f9d0b6664baf221cd3043df98794188b4b39015b222e713a3d4087f3b")
        c1375 = next(p for p in original if p["stable_id"] ==
                     "CIC:1375:main@1983-aas-85cd71a9fcf1")
        self.assertEqual(c1375["source"]["english_text_sha256"],
                         "a10122b1bb7f98395853515e1e0b9e23e1e057d8da37bbfa22d574d014a6af44")
        self.assertEqual(c1375["english_language_status"],
                         "verified_historical_comparative_translation")
        c1376 = next(p for p in original if p["stable_id"] ==
                     "CIC:1376:main@1983-aas-85cd71a9fcf1")
        self.assertEqual(c1376["source"]["english_text_sha256"],
                         "1cc0ff0261fe134877c50e1acd18abd5f84d3e79fab9e3160cac580ff718d71b")
        self.assertEqual(c1376["english_language_status"],
                         "verified_historical_comparative_translation")
        c1377 = next(p for p in original if p["stable_id"] ==
                     "CIC:1377:main@1983-aas-85cd71a9fcf1")
        self.assertEqual(c1377["source"]["english_text_sha256"],
                         "4a4000eebaf11d43e7daff64eea6629804abf7f9db883983dac75a9b46014056")
        self.assertEqual(c1377["english_language_status"],
                         "verified_historical_comparative_translation")
        revised_c1376p2 = next(p for p in self.state["records"][1375]["provisions"]
                               if p["stable_id"] == "CIC:1376:p2@CIC:1376:whole:pascite_gregem_dei_2021")
        self.assertEqual(revised_c1376p2["source"]["source_text_sha256"],
                         "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553")
        self.assertEqual(revised_c1376p2["source"]["source_repair_review"]["status"],
                         "central_exact_source_recovery_reviewed")
        historical_ids = {
            entry["stable_id"] for entry in json.loads(
                (ROOT / "data/historical_translation_witnesses.json").read_text(encoding="utf-8")
            )["witnesses"]
        }
        self.assertEqual(len(historical_ids), 21)
        self.assertTrue(all(p["english_language_status"] == "verified_historical_comparative_translation"
                            and p["source"]["english_url"] for p in original
                            if p["stable_id"] in historical_ids))
        self.assertTrue(all(p["source"]["english_url"] is None
                            for p in original if p["stable_id"] not in historical_ids))
        self.assertEqual(self.state["stage4_coverage_sync"]["supplemental_historical_candidates_without_primary_credit"], 1)
        supplement = self.state["supplemental_historical_candidates"][0]
        self.assertEqual(supplement["stable_id"],
                         "CIC:1371:maini1@CIC:1371:whole:ad_tuendam_fidem_1998")
        self.assertEqual(supplement["primary_credit"], 0)
        self.assertFalse(supplement["law_in_force_certified"])
        self.assertEqual({r["stable_id"] for r in self.state["book6_historical_OCR_corrections"]}, {
            "CIC:1358:p2@1983-aas-85cd71a9fcf1",
            "CIC:1372:main@1983-aas-85cd71a9fcf1",
            "CIC:1390:p1@1983-aas-85cd71a9fcf1",
            "CIC:1323:maini4@1983-aas-85cd71a9fcf1",
            "CIC:1326:p1i3@1983-aas-85cd71a9fcf1",
            "CIC:1327:main@1983-aas-85cd71a9fcf1",
            "CIC:1342:p3@1983-aas-85cd71a9fcf1",
            "CIC:1354:p3@1983-aas-85cd71a9fcf1",
            "CIC:1356:p1i1@1983-aas-85cd71a9fcf1",
            "CIC:1376:main@1983-aas-85cd71a9fcf1",
            "CIC:1377:main@1983-aas-85cd71a9fcf1",
            "CIC:1379:main@1983-aas-85cd71a9fcf1",
            "CIC:1381:p1@1983-aas-85cd71a9fcf1",
        })
        for canon, clause, version in (
            (295, "p1", "CIC:295:p1:prelatures_2023"),
            (295, "p2", "CIC:295:p2:prelatures_2023"),
            (296, "main", "CIC:296:whole:prelatures_2023"),
            (535, "p2", "CIC:535:p2:de_concordia_2016"),
        ):
            rows = [p for p in self.state["records"][canon - 1]["provisions"]
                    if p["provision"] == clause and
                    (p.get("legislative_version") or {}).get("id") == version]
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["stage4_formalization_status"], "complete")
            self.assertFalse(rows[0]["fully_integrated"])
        election = next(p for p in self.state["records"][174]["provisions"]
                        if p["provision"] == "maini2")
        self.assertEqual(election["stage4_formalization_status"],
                         "complete_relative_to_local_witness")
        self.assertIn("CanonLaw.Stage4.ElectionCompromise.unmet_lawful_condition_returns_electoral_right",
                      election["stage4_theorems"])
        universal_scope = next(p for p in self.state["records"][11]["provisions"]
                               if p["provision"] == "p1")
        self.assertEqual(universal_scope["stage4_formalization_status"],
                         "complete_relative_to_local_witness")
        self.assertIn(
            "CanonLaw.Stage4.TerritorialLawScope.universal_law_binds_its_intended_subject_where_in_force",
            universal_scope["stage4_theorems"])
        self.assertFalse(universal_scope["fully_integrated"])

    def test_checkpoint_sequence_and_book_percentages(self):
        checkpoints = self.state["checkpoints"]
        self.assertEqual(checkpoints[0]["start"], 1)
        self.assertEqual(checkpoints[-1]["end"], 1752)
        self.assertTrue(all(a["end"] + 1 == b["start"]
                            for a, b in zip(checkpoints, checkpoints[1:])))
        for book, (lo, hi) in enumerate(BOUNDARIES, 1):
            summary = self.state["books"][str(book)]
            self.assertEqual(summary["individually_assessed_canons"], hi - lo + 1)
            self.assertEqual(summary["assessment_percentage"], 100.0)
            self.assertEqual(summary["fully_integrated_canons"], 0)

    def test_latin_assessment_requires_direct_text_and_clause_bound_evidence(self):
        latin = "Actus canonici probandi."
        digest = hashlib.sha256(latin.encode("utf-8")).hexdigest()
        roster = {"canon": 10, "latin_url": "https://example.invalid/latin"}
        exact = {
            "source_url": roster["latin_url"],
            "source_sha256": "a" * 64,
            "source_lock_sha256": "a" * 64,
            "coordinate": "normalized_page_text",
            "start": 12,
            "end": 12 + len(latin),
            "clause_text_sha256": digest,
        }
        accepted = assess_clause({"id": "main", "latin_text": latin,
            "source_witness": exact}, roster, 1)
        self.assertTrue(accepted["mechanically_assessed"])
        self.assertTrue(accepted["source_span_present"])
        self.assertEqual(accepted["source"]["source_text_sha256"], digest)

        page_only = assess_clause({"id": "main", "latin_text": latin,
            "source_witness": {"source_url": roster["latin_url"],
                "source_sha256": "a" * 64}}, roster, 1)
        self.assertFalse(page_only["mechanically_assessed"])
        self.assertFalse(page_only["source_span_present"])

        wrong_hash = assess_clause({"id": "main", "latin_text": latin,
            "source_witness": {**exact, "clause_text_sha256": "b" * 64}}, roster, 1)
        self.assertFalse(wrong_hash["mechanically_assessed"])

        english_fallback = assess_clause({"id": "main", "text": latin,
            "english_text": latin, "source_witness": exact}, roster, 1)
        self.assertFalse(english_fallback["latin_text_present"])
        self.assertFalse(english_fallback["mechanically_assessed"])

    def test_book_one_source_corrections_use_exact_pdf_text_and_retain_review_gaps(self):
        corrections = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        for correction in corrections:
            if not correction.get("controlling_witness_coordinates") or book_of(int(correction["canon"])) != 1:
                continue
            canon = int(correction["canon"])
            clause = correction["provision"]
            raw = next(row for row in self.inventory[canon - 1]["clauses"] if row["id"] == clause)
            with self.subTest(canon=canon, clause=clause):
                row = {
                    **raw, "canon": canon, "clause": clause,
                    "latin_text": correction["controlling_witness_latin_text"],
                    "source_witness": correction["controlling_witness_coordinates"],
                    "source_correction_id": correction["id"],
                    "source_provenance": {"latin_source_span": raw["latin_source_span"]},
                    "source_anomaly": correction["review_limit"],
                }
                reviewed = assess_clause(row, roster[canon - 1], 1)
                self.assertEqual(reviewed["stable_id"], f"CIC:{canon}:{clause}@reconciled")
                self.assertEqual(reviewed["source_witness_status"], "exact_clause_span_verified_in_locked_pdf")
                self.assertTrue(reviewed["source_span_present"])
                self.assertEqual(reviewed["editorial_source_correction"]["correction_id"], correction["id"])
                self.assertIn("source_transcription_review_pending", reviewed["unresolved_applicability"])
                if correction.get("central_source_review", {}).get("decision") == "accepted":
                    self.assertNotIn("source_witness_conflict_review_pending", reviewed["unresolved_applicability"])
                else:
                    self.assertIn("source_witness_conflict_review_pending", reviewed["unresolved_applicability"])
                self.assertFalse(reviewed["independent_legal_review"])
                self.assertFalse(reviewed["fully_integrated"])
                # Rendered AAS spacing before punctuation is preserved in the
                # actual source span, even when the web correction is spelled
                # without that print spacing.
                pattern = re.sub(r"(\\ )?([;:,])", lambda match: r"\s*" + match[2],
                                 re.escape(correction["editorial_reading"]))
                uncorrected = re.sub(pattern, lambda _: correction["observed"], row["latin_text"], count=1)
                self.assertNotEqual(uncorrected, row["latin_text"])
                mismatched = assess_clause({**row, "latin_text": uncorrected}, roster[canon - 1], 1)
                # The pinned archive's original clause remains an exact
                # source witness even when it disagrees with the separately
                # collated AAS witness. Keep the identity mechanically
                # assessed and retain the source conflict for review.
                self.assertTrue(mismatched["mechanically_assessed"])
                self.assertEqual(mismatched["stable_id"], f"CIC:{canon}:{clause}@reconciled")
                self.assertIn("source_transcription_review_pending", mismatched["unresolved_applicability"])
                self.assertIn("source_witness_conflict_review_pending", mismatched["unresolved_applicability"])
                rebuilt = assess_clause({
                    **row,
                    "raw_latin_text": raw.get("raw_latin_text") or raw["latin_text"],
                    "controlling_latin_text": correction["controlling_witness_latin_text"],
                    "controlling_source_witness": correction["controlling_witness_coordinates"],
                }, roster[canon - 1], 1)
                self.assertEqual(rebuilt["source"], reviewed["source"])
                raw_provenance = rebuilt["editorial_source_correction"]["raw_web_provenance"]
                self.assertEqual(raw_provenance["raw_web_witness"]["source_url"], correction["web_source"])
                self.assertEqual(raw_provenance["raw_web_latin_sha256"],
                                 hashlib.sha256((raw.get("raw_latin_text") or raw["latin_text"]).encode()).hexdigest())

    def test_book_two_corrective_witnesses_preserve_original_html_identity(self):
        corrections = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        for correction in corrections:
            canon = int(correction["canon"])
            if not correction.get("controlling_witness_coordinates") or book_of(canon) != 2:
                continue
            with self.subTest(canon=canon, clause=correction["provision"]):
                original = next(row for row in coverage if row["canon"] == canon and row["clause"] == correction["provision"]
                                and row["version_track"] == "pinned_archive_page_witness")
                row = {
                    **original,
                    "source_correction_id": correction["id"],
                    "controlling_latin_text": correction["controlling_witness_latin_text"],
                    "controlling_source_witness": correction["controlling_witness_coordinates"],
                    "source_anomaly": correction["review_limit"],
                }
                reviewed = assess_clause(row, roster[canon - 1], 2)
                self.assertEqual(reviewed["stable_id"], original["stable_id"])
                composite = correction["controlling_witness_coordinates"]["coordinate"] == "official_erratum_composite"
                self.assertEqual(reviewed["source_witness_status"],
                    "original_and_official_erratum_composite_verified_in_locked_pdf" if composite
                    else "exact_clause_span_verified_in_locked_pdf")
                self.assertEqual(reviewed["source"]["source_text_sha256"], correction["controlling_witness_coordinates"]["clause_text_sha256"])
                raw_provenance = reviewed["editorial_source_correction"]["raw_web_provenance"]
                self.assertEqual(raw_provenance["raw_web_witness"], original["source_witness"])
                self.assertEqual(raw_provenance["raw_web_latin_sha256"], hashlib.sha256(original["latin_text"].encode()).hexdigest())
                if correction.get("central_source_review", {}).get("decision") == "accepted":
                    self.assertNotIn("source_witness_conflict_review_pending", reviewed["unresolved_applicability"])
                else:
                    self.assertIn("source_witness_conflict_review_pending", reviewed["unresolved_applicability"])
                self.assertFalse(reviewed["fully_integrated"])
                if composite:
                    self.assertIn("official_erratum_applicability_review_pending", reviewed["unresolved_applicability"])
                    self.assertEqual(len(reviewed["source_span"]["slices"]), 2)
                    self.assertNotIn("start", reviewed["source_span"])
                    changed = {**row, "controlling_source_witness": {**row["controlling_source_witness"],
                               "replacement_to": "unverified wording"}}
                    rejected = assess_clause(changed, roster[canon - 1], 2)
                    self.assertFalse(rejected["mechanically_assessed"])
                    self.assertEqual(rejected["source_witness_status"], "official_erratum_composite_witness_mismatch")

    def test_canon_713_paragraph_2_source_correction_is_exact_and_bounded(self):
        corrections = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
        rule = next(row for row in corrections if row["id"] == "WEB-713-P2")
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))["provisions"]
        row = next(row for row in coverage if row["canon"] == 713 and row["clause"] == "p2"
                   and row["version_track"] == "pinned_archive_page_witness")
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        self.assertIn("secundum Deus", row["latin_text"])
        self.assertIn("secundum Deum", row["controlling_latin_text"])
        verified = assess_clause(row, roster[712], 2)
        self.assertEqual(verified["source_witness_status"], "exact_clause_span_verified_in_locked_pdf")
        self.assertEqual(verified["source"]["source_text_sha256"],
                         rule["controlling_witness_coordinates"]["clause_text_sha256"])
        self.assertFalse(verified["fully_integrated"])
        changed = {**row, "controlling_source_witness": {
            **row["controlling_source_witness"], "end": row["controlling_source_witness"]["end"] + 1}}
        rejected = assess_clause(changed, roster[712], 2)
        self.assertFalse(rejected["mechanically_assessed"])
        self.assertEqual(rejected["source_witness_status"], "pinned_pdf_clause_coordinates_invalid")

    def test_official_erratum_preserves_corrected_archive_witness_and_original_print(self):
        registry = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        self.assertIn("AAS-1983-ERRATUM-79-MAIN", {row["id"] for row in registry["official_errata_witnesses"]})
        for erratum in registry["official_errata_witnesses"]:
            canon, clause = erratum["canon"], erratum["provision"]
            raw = next(row for row in self.inventory[canon - 1]["clauses"] if row["id"] == clause)
            row = {**raw, "canon": canon, "clause": clause, "official_erratum_witness": erratum}
            reviewed = assess_clause(row, roster[canon - 1], book_of(canon))
            self.assertTrue(reviewed["mechanically_assessed"])
            self.assertTrue(reviewed["official_erratum_span_verified"])
            self.assertEqual(reviewed["official_erratum_witness"], erratum)
            self.assertIn("official_erratum_applicability_review_pending", reviewed["unresolved_applicability"])
            self.assertFalse(reviewed["fully_integrated"])
            altered = {**erratum, "corrected_reading": "unverified text"}
            rejected = assess_clause({**row, "official_erratum_witness": altered}, roster[canon - 1], book_of(canon))
            self.assertFalse(rejected["official_erratum_span_verified"])
            self.assertIn("official_erratum_witness_verification_pending", rejected["unresolved_applicability"])

    def test_linewrapped_erratum_composition_requires_exact_reviewed_normalization(self):
        registry = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))
        erratum = next(row for row in registry["official_errata_witnesses"]
                       if row["id"] == "AAS-1983-ERRATUM-761-MAIN")
        archive = erratum["pinned_archive_source"]
        self.assertTrue(verify_official_erratum(
            erratum, 761, "main", erratum["pinned_archive_latin"], archive))
        normalization = erratum["composition_normalizations"][0]
        altered = {**erratum, "composition_normalizations": [{
            **normalization, "from": "invented split", "to": "propositio"}]}
        self.assertFalse(verify_official_erratum(
            altered, 761, "main", erratum["pinned_archive_latin"], archive))

    def test_canon_127_erratum_changes_only_the_published_comma(self):
        registry = json.loads((ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))
        erratum = next(row for row in registry["official_errata_witnesses"]
                       if row["id"] == "AAS-1983-ERRATUM-127-P2I2")
        coverage = json.loads((ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))["provisions"]
        proof_row = next(row for row in coverage if row["canon"] == 127 and row["clause"] == "p2i2")
        raw = next(row for row in self.inventory[126]["clauses"] if row["id"] == "p2i2")
        row = {**raw, **proof_row}
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        self.assertEqual(row["official_erratum_witness"], erratum)
        self.assertIn("accedendi ad", row["latin_text"])
        self.assertNotIn("accedendi, ad", row["latin_text"])
        reviewed = assess_clause(row, roster[126], 1)
        self.assertTrue(reviewed["official_erratum_span_verified"])
        changed_erratum = {**erratum, "erratum": {**erratum["erratum"], "start": 570}}
        rejected = assess_clause({**row, "official_erratum_witness": changed_erratum}, roster[126], 1)
        self.assertFalse(rejected["official_erratum_span_verified"])
        self.assertFalse(rejected["fully_integrated"])

    def test_canon_672_translation_crossreference_is_preserved_and_flagged(self):
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        row = next(row for row in coverage if row["canon"] == 672 and row["clause"] == "main"
                   and row["version_track"] == "pinned_archive_page_witness")
        self.assertIn("can. 285, § 4", row["latin_text"])
        self.assertIn("can. 255, §4", row["english_text"])
        reviewed = assess_clause(row, roster[671], 2)
        self.assertTrue(reviewed["mechanically_assessed"])
        self.assertEqual(reviewed["translation_semantic_discrepancy"], row["translation_semantic_discrepancy"])
        self.assertIn("translation_semantic_discrepancy_requires_review", reviewed["unresolved_applicability"])
        self.assertFalse(reviewed["fully_integrated"])

    def test_canon_1342_revised_p3_translation_discrepancy_is_preserved_and_flagged(self):
        coverage = json.loads((ROOT / "review/stage4/book6-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        row = next(row for row in coverage
                   if row.get("stable_id") == "CIC:1342:p3@CIC:1342:whole:pascite_gregem_dei_2021")
        discrepancy = row["translation_semantic_discrepancy"]
        self.assertEqual(discrepancy["latin_phrase"], "in lege vel praecepto")
        self.assertEqual(discrepancy["english_phrase"], "the law or decree")
        reviewed = assess_clause(row, roster[1341], 6)
        self.assertEqual(reviewed["translation_semantic_discrepancy"], discrepancy)
        self.assertIn("translation_semantic_discrepancy_requires_review", reviewed["unresolved_applicability"])
        self.assertFalse(reviewed["fully_integrated"])

    def test_stage4_translation_spans_sync_exact_slices_and_version_scope(self):
        coverage = json.loads((ROOT / "review/stage4/book6-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        revised = next(row for row in coverage if row.get("stable_id") ==
                       "CIC:1342:p3@CIC:1342:whole:pascite_gregem_dei_2021")
        stale = {"translation_span": {}, "fully_integrated": False}
        synced = sync_translation_metadata(stale, revised)
        span = synced["translation_span"]
        self.assertEqual(span["source_id"], "pascite_2021_en")
        self.assertEqual(span["source_url"],
                         "https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6_en.pdf")
        self.assertEqual(span["source_sha256"],
                         "c0ec764ca036ed56e5b2e31c0321aff8bcc2b2bec9ad86cecf7dea60b46f7583")
        self.assertEqual(span["text_sha256"], revised["translation_witness"]["text_sha256"])
        self.assertEqual([(s["paragraph_index"], s["start"], s["end"], s["text_sha256"])
                          for s in span["slices"]], [
            (8, 2572, 2753, "edb32f9253c55b6a0946ad6f06df70323ba0410d1b6eed8ec3e0594c55b5b6cb"),
            (9, 0, 133, "785c572125ff21c321e2b96196c5201d1ec3a01ef0a4deba3bbe0f865786cd7e"),
        ])
        self.assertEqual(synced["translation_semantic_discrepancy"],
                         revised["translation_semantic_discrepancy"])
        original = next(row for row in coverage if row.get("stable_id") ==
                        "CIC:1342:p3@1983-aas-85cd71a9fcf1")
        boundary = sync_translation_metadata({**stale, "translation_semantic_discrepancy": {"stale": True}},
                                             original)
        self.assertIsNone(boundary["translation_span"])
        self.assertNotIn("translation_semantic_discrepancy", boundary)

    def test_sync_preserves_prior_source_span_and_clears_reviewed_variant_flag(self):
        prior = {"translation_span": {"source_url": "https://example.test/locked"},
                 "unresolved_applicability": ["published_latin_variant_review_pending"],
                 "fully_integrated": False}
        row = {"stable_id": "CIC:242:p1@CIC:242:p1:competentias_2022",
               "published_latin_variant": {"source_review_pending": False,
                   "witness_precedence": "unselected_pending_qualified_canonical_review_if_needed_for_case"}}
        synced = sync_translation_metadata(prior, row)
        self.assertEqual(synced["translation_span"], prior["translation_span"])
        self.assertNotIn("published_latin_variant_review_pending", synced["unresolved_applicability"])
        self.assertFalse(synced["fully_integrated"])

    def test_official_aas_errata_are_bound_to_exact_provision_sources(self):
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        expected = [
            (730, "main", 2, "AAS-1983-ERRATUM-730-MAIN"),
            (749, "p3", 3, "AAS-1983-ERRATUM-749-P3"),
            (755, "p1", 3, "AAS-1983-ERRATUM-755-P1"),
        ]
        coverages = {
            2: json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))["provisions"],
            3: json.loads((ROOT / "review/stage4/book3-coverage.json").read_text(encoding="utf-8"))["provisions"],
        }
        for canon, clause, book, erratum_id in expected:
            with self.subTest(canon=canon, clause=clause):
                row = next(row for row in coverages[book]
                           if row.get("canon") == canon and row.get("clause") == clause
                           and row.get("version_track") == "pinned_archive_page_witness")
                self.assertEqual(row["official_erratum_witness"]["id"], erratum_id)
                reviewed = assess_clause(row, roster[canon - 1], book)
                self.assertTrue(reviewed["official_erratum_span_verified"])
                self.assertIn("official_erratum_applicability_review_pending",
                              reviewed["unresolved_applicability"])

    def test_registered_book1_stage4_proof_survives_source_refresh(self):
        stable = "CIC:111:p1@CIC:111:whole:de_concordia_2016"
        row = next(p for p in self.state["records"][110]["provisions"]
                   if p["stable_id"] == stable)
        source = next(p for p in json.loads(
            (ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))["provisions"]
            if p.get("stable_id") == stable)
        self.assertEqual(row["stage4_formalization_status"], "complete")
        self.assertTrue(row["stage4_theorems"])
        self.assertEqual(row["latin_excerpt_sha256"],
                         hashlib.sha256(source["latin_text"].encode("utf-8")).hexdigest())
        self.assertFalse(row["fully_integrated"])

    def test_canon_695_latin_in_english_page_is_not_counted_as_translation(self):
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        row = next(row for row in coverage if row["canon"] == 695 and row["clause"] == "p1"
                   and row["version_track"] == "pinned_archive_page_witness")
        self.assertEqual(row["latin_text"], row["english_text"])
        with_language_status = {**row, "english_language_status": "latin_text_in_english_witness_unusable"}
        reviewed = assess_clause(with_language_status, roster[694], 2)
        self.assertTrue(reviewed["english_witness_text_present"])
        self.assertFalse(reviewed["english_text_present"])
        self.assertEqual(reviewed["source"]["english_text_sha256"], row["translation_witness"]["clause_text_sha256"])
        self.assertIn("english_page_contains_latin_not_english_translation", reviewed["unresolved_applicability"])
        self.assertIn("english_translation_unavailable", reviewed["unresolved_applicability"])
        self.assertFalse(reviewed["fully_integrated"])

    def test_canon_699_rescript_is_supplementary_authority_not_replacement(self):
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        row = next(row for row in coverage if row["canon"] == 699 and row["clause"] == "p2"
                   and row["version_track"] == "pinned_archive_page_witness")
        enriched = {**row, "supplementary_authority_effect_id": "rescript_699_2026"}
        reviewed = assess_clause(enriched, roster[698], 2)
        self.assertEqual(reviewed["stable_id"], row["stable_id"])
        context = reviewed["supplementary_authority"]
        self.assertTrue(context["source_slices_verified"])
        self.assertFalse(context["legal_applicability_certified"])
        self.assertEqual(context["source_record"]["candidate_effective_date"], "2026-05-28")
        self.assertIsNone(context["source_record"]["effective_date"])
        self.assertIn("supplementary_authority_effective_scope_review_pending", reviewed["unresolved_applicability"])
        self.assertFalse(reviewed["fully_integrated"])
        rejected = assess_clause({**enriched, "supplementary_authority_effect_id": "rescript_588_2022"}, roster[698], 2)
        self.assertFalse(rejected["supplementary_authority"]["source_slices_verified"])
        self.assertIn("supplementary_authority_source_verification_pending", rejected["unresolved_applicability"])

    def test_historical_editorial_normalization_preserves_raw_ocr_distinction(self):
        coverage = json.loads((ROOT / "review/stage4/book6-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        from book6_1983_witnesses import EDITORIALLY_NORMALIZED_TEXT
        self.assertTrue({(1323, "maini4"), (1326, "p1i3")} <= set(EDITORIALLY_NORMALIZED_TEXT))
        for canon, clause in sorted(EDITORIALLY_NORMALIZED_TEXT):
            original = next(row for row in coverage if row["canon"] == canon and row["clause"] == clause
                            and row["version_track"] == "pinned_1983_archive_witness")
            with self.subTest(canon=canon, clause=clause):
                editorial = original["source_witness"]["editorial_correction"]
                self.assertIsNone(original["source_witness"]["visual_correction"])
                self.assertFalse(editorial["original_print_verified"])
                reviewed = assess_clause(original, roster[canon - 1], 6)
                self.assertEqual(reviewed["source_witness_status"], "editorially_normalized_clause_derived_from_locked_pdf_ocr")
                self.assertEqual(reviewed["historical_editorial_source_correction"], editorial)
                self.assertEqual("source_transcription_review_pending" in reviewed["unresolved_applicability"],
                                 editorial["independent_review_pending"])
                self.assertEqual("source_witness_conflict_review_pending" in reviewed["unresolved_applicability"],
                                 editorial["independent_review_pending"])
                self.assertFalse(reviewed["fully_integrated"])
                wrong = {**original, "source_witness": {**original["source_witness"],
                         "editorial_correction": {**editorial, "replacement_to": "unverified"}}}
                rejected = assess_clause(wrong, roster[canon - 1], 6)
                self.assertFalse(rejected["mechanically_assessed"])
                self.assertEqual(rejected["source_witness_status"], "historical_pdf_editorial_correction_provenance_mismatch")
                wrong = {**original, "source_witness": {**original["source_witness"],
                         "visual_correction": {"replacement_to": editorial["replacement_to"]}}}
                rejected = assess_clause(wrong, roster[canon - 1], 6)
                self.assertFalse(rejected["mechanically_assessed"])
                self.assertEqual(rejected["source_witness_status"], "historical_pdf_editorial_correction_provenance_mismatch")

    def test_parent_canon_span_is_recovered_as_unique_clause_span_from_locked_page(self):
        source = json.loads((ROOT / "data/processed/reconciled-candidate-inventory.json")
                            .read_text(encoding="utf-8"))["canons"][94]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))[94]
        clause = next(row for row in source["clauses"] if row["id"] == "p1")
        assessed = assess_clause(clause, roster, 1)
        self.assertTrue(assessed["mechanically_assessed"])
        self.assertTrue(assessed["source_span_present"])
        self.assertEqual(assessed["source_witness_status"],
                         "exact_clause_span_recovered_from_pinned_parent")

    def test_registered_amendment_clauses_retain_exact_hashed_source_slices(self):
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        rows = registered_version_rows()[112]
        rows = [row for row in rows if row["stable_id"].endswith("de_concordia_2016")]
        self.assertEqual(len(rows), 7)
        assessed = [assess_clause(row, roster[111], 1) for row in rows]
        self.assertTrue(all(row["mechanically_assessed"] and row["source_span_present"]
                            for row in assessed))
        self.assertTrue(all(row["source_witness_status"] ==
                            "exact_clause_span_recovered_from_registered_witness"
                            for row in assessed))
        self.assertTrue(all(row["source_span"]["slices"] for row in assessed))
        self.assertTrue(all(row["legislative_version"]["effective_date"] is None
                            for row in assessed))
        changed_lock = {**rows[0], "source_witness": {
            **rows[0]["source_witness"], "source_sha256": "f" * 64}}
        rejected = assess_clause(changed_lock, roster[111], 1)
        self.assertFalse(rejected["mechanically_assessed"])
        self.assertEqual(rejected["source_witness_status"],
                         "registered_witness_identity_or_source_lock_mismatch")
        all_rows = [row for canon_rows in registered_version_rows().values() for row in canon_rows]
        identities = [row["stable_id"] for row in all_rows]
        self.assertEqual(len(identities), len(set(identities)))
        self.assertTrue(all(row["latin_text"] == " ".join(row["latin_text"].split())
                            for row in all_rows if row.get("latin_text")))

    def test_original_1983_aas_clause_span_is_checked_against_locked_pdf_ocr(self):
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        coverage = json.loads((ROOT / "review/stage4/book6-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        row = next(row for row in coverage
                   if row.get("stable_id") == "CIC:1398:main@1983-aas-85cd71a9fcf1")
        assessed = assess_clause(row, roster[1397], 6)
        self.assertTrue(assessed["mechanically_assessed"])
        self.assertTrue(assessed["source_span_present"])
        self.assertEqual(assessed["source_witness_status"],
                         "exact_clause_span_verified_in_locked_pdf_ocr")
        self.assertIsNone(assessed["source"]["english_url"])
        changed_coordinate = {**row, "source_witness": {
            **row["source_witness"], "ocr_clause_start": row["source_witness"]["ocr_clause_start"] + 1}}
        rejected = assess_clause(changed_coordinate, roster[1397], 6)
        self.assertFalse(rejected["mechanically_assessed"])
        self.assertEqual(rejected["source_witness_status"],
                         "historical_pdf_ocr_fragment_hash_mismatch")

    def test_other_original_aas_pdf_coordinates_are_verified_from_pinned_bytes(self):
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        coverage_files = ("review/stage4/book4-coverage.json",
                          "review/stage4/book7-coverage.json")
        coverage = [row for filename in coverage_files for row in
                    json.loads((ROOT / filename).read_text(encoding="utf-8"))["provisions"]]
        for stable_id, canon in (
            ("CIC:877:p2@archive-85cd71a9fcf1", 877),
            ("CIC:1675:p1@archive-85cd71a9fcf1", 1675),
            ("CIC:1677:p3@archive-85cd71a9fcf1", 1677),
        ):
            row = next(row for row in coverage if row.get("stable_id") == stable_id)
            assessed = assess_clause(row, roster[canon - 1], book_of(canon))
            self.assertTrue(assessed["mechanically_assessed"])
            self.assertTrue(assessed["source_span_present"])
            self.assertEqual(assessed["source_witness_status"],
                             "exact_clause_span_verified_in_locked_pdf")
        row = next(row for row in coverage
                   if row.get("stable_id") == "CIC:877:p2@archive-85cd71a9fcf1")
        changed = {**row, "source_witness": {**row["source_witness"], "start": 140}}
        rejected = assess_clause(changed, roster[876], 4)
        self.assertFalse(rejected["mechanically_assessed"])
        self.assertEqual(rejected["source_witness_status"],
                         "pinned_pdf_clause_text_mismatch")

    def test_refresh_records_all_stage4_registered_text_mismatches_as_pending(self):
        reconciliation = self.state.get("source_witness_reconciliation")
        self.assertIsNotNone(reconciliation)
        mismatches = reconciliation["mismatches"]
        self.assertIn("CIC:1336:p3i6@CIC:1336:whole:pascite_gregem_dei_2021",
                      {item["stable_id"] for item in mismatches})
        self.assertEqual(reconciliation["text_mismatches_with_stage4_coverage"], len(mismatches))
        self.assertEqual(reconciliation["unresolved_stage4_proof_to_text_mappings"] +
                         reconciliation["alternate_extractor_disagreements_with_source_coordinates"], len(mismatches))
        self.assertEqual(reconciliation["interpretive_or_law_in_force_conclusions"], 0)
        for item in reconciliation["mismatches"]:
            self.assertNotEqual(item["stage4_latin_text_sha256"],
                                item["registered_latin_text_sha256"])
            number = int(item["stable_id"].split(":")[1])
            provision = next(p for p in self.state["records"][number - 1]["provisions"]
                             if p["stable_id"] == item["stable_id"])
            if item["resolution_status"] == "stage4_alternate_extraction_selected_from_same_locked_pdf":
                self.assertIn("source_transcription_review_pending", provision["unresolved_applicability"])
                self.assertTrue(provision["source_span_present"])
            else:
                self.assertEqual(item["resolution_status"], "stage4_proof_to_text_alignment_pending")
                self.assertIn("stage4_source_text_reconciliation_pending", provision["unresolved_applicability"])
                self.assertFalse(provision["fully_integrated"])

    def test_registered_alternate_extractions_retain_exact_previous_slices(self):
        coverage = json.loads((ROOT / "review/stage4/book6-coverage.json").read_text(encoding="utf-8"))["provisions"]
        roster = json.loads((ROOT / "review/all-canons.json").read_text(encoding="utf-8"))
        alternates = [row for row in coverage if row.get("version_track") == "registered_2021_replacement_witness"
                      and (row.get("source_anomaly") or {}).get("previous_extraction_witness")]
        self.assertIn("CIC:1336:p3i6@CIC:1336:whole:pascite_gregem_dei_2021",
                      {row["stable_id"] for row in alternates})
        for row in alternates:
            reviewed = assess_clause(row, roster[row["canon"] - 1], 6)
            self.assertEqual(reviewed["source_witness_status"], "exact_clause_span_verified_in_locked_pdf")
            self.assertTrue(reviewed["registered_prior_extraction_span_verified"], row["stable_id"])
            self.assertIn("source_transcription_review_pending", reviewed["unresolved_applicability"])
            self.assertFalse(reviewed["fully_integrated"])
            altered = {**row, "source_anomaly": {**row["source_anomaly"], "previous_extraction_text": "wrong extraction"}}
            rejected = assess_clause(altered, roster[row["canon"] - 1], 6)
            self.assertFalse(rejected["registered_prior_extraction_span_verified"])
            self.assertIn("registered_prior_extraction_witness_verification_pending", rejected["unresolved_applicability"])

    def test_canon_1685_english_is_bound_to_revised_heading_witness(self):
        provision = next(p for p in self.state["records"][1684]["provisions"]
                         if p["stable_id"] == "CIC:1685:main@archive-7eb4bdf06c28")
        coverage = json.loads((ROOT / "review/stage4/book7-coverage.json")
                              .read_text(encoding="utf-8"))["provisions"]
        source = next(p for p in coverage if p.get("stable_id") == provision["stable_id"])
        self.assertIn("same decree which determines the formula of the doubt",
                      source["english_text"])
        self.assertNotIn("As soon as the sentence is executed", source["english_text"])
        self.assertEqual(provision["source"]["english_text_sha256"],
                         source["translation_witness"]["clause_text_sha256"])
        self.assertIsNotNone(provision["translation_span"])
        self.assertEqual(provision["alignment_status"], "unreviewed_same_id")

    def test_critical_baseline_fallback_rows_now_have_exact_latin_spans(self):
        expected = {
            "CIC:1177:p3@archive-853b93dd0ad7",
            "CIC:1183:p3@archive-853b93dd0ad7",
        }
        found = {
            p["stable_id"]: p
            for record in self.state["records"]
            for p in record["provisions"]
            if p["stable_id"] in expected
        }
        self.assertEqual(set(found), expected)
        for provision in found.values():
            self.assertTrue(provision["latin_text_present"])
            self.assertTrue(provision["source_span_present"])
            self.assertTrue(provision["mechanically_assessed"])
            self.assertEqual(provision["source_witness_status"],
                             "exact_clause_span_and_hash_verified")
            self.assertEqual(provision["alignment_status"], "english_only")
            self.assertEqual(provision["english_language_status"], "unreviewed")

    def test_registered_canon_1685_uses_the_canon_1685_english_witness(self):
        versions = json.loads((ROOT / "data/processed/provision_versions.json")
                              .read_text(encoding="utf-8"))
        amendment = next(v for v in versions
                         if v["id"] == "CIC:1685:whole:mitis_iudex_2015")
        latin = next(w for w in amendment["witnesses"] if w["language"] == "la")
        english = next(w for w in amendment["witnesses"] if w["language"] == "en")
        self.assertEqual(latin["source_id"], "mitis_iudex_2015_la")
        self.assertEqual(english["source_id"], "mitis_iudex_2015")
        self.assertEqual(hashlib.sha256(english["text"].encode("utf-8")).hexdigest(),
                         english["text_sha256"])
        self.assertIn("same decree which determines the formula of the doubt",
                      english["text"])
        self.assertNotIn("As soon as the sentence is executed", english["text"])


if __name__ == "__main__":
    unittest.main()
