"""Regression checks for the resumable Stage 5 evidence inventory."""
import json
import hashlib
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage5_applicability_review import BOUNDARIES, assess_clause, book_of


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

    def test_recovered_source_spans_are_distinct_from_independent_review(self):
        rows = self.state["records"]
        self.assertTrue(all(not r["fully_integrated"] for r in rows))
        self.assertTrue(all(not p["fully_integrated"] for r in rows for p in r["provisions"]))
        gaps = [(r["canon"], p) for r in rows for p in r["provisions"]
                if not p["mechanically_assessed"]]
        self.assertEqual(gaps, [])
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
        self.assertTrue(all(p["source"]["english_url"] is None for p in original))
        self.assertEqual({r["stable_id"] for r in self.state["book6_historical_OCR_corrections"]}, {
            "CIC:1358:p2@1983-aas-85cd71a9fcf1",
            "CIC:1372:main@1983-aas-85cd71a9fcf1",
            "CIC:1390:p1@1983-aas-85cd71a9fcf1",
            "CIC:1323:maini4@1983-aas-85cd71a9fcf1",
            "CIC:1326:p1i3@1983-aas-85cd71a9fcf1",
            "CIC:1327:main@1983-aas-85cd71a9fcf1",
            "CIC:1342:p3@1983-aas-85cd71a9fcf1",
            "CIC:1379:main@1983-aas-85cd71a9fcf1",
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


if __name__ == "__main__":
    unittest.main()
