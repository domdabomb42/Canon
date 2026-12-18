"""Regression checks for the resumable Stage 5 evidence inventory."""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage5_applicability_review import BOUNDARIES, book_of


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

    def test_unresolved_source_gaps_are_not_marked_integrated(self):
        rows = self.state["records"]
        self.assertTrue(all(not r["fully_integrated"] for r in rows))
        self.assertTrue(all(not p["fully_integrated"] for r in rows for p in r["provisions"]))
        gaps = [(r["canon"], p) for r in rows for p in r["provisions"]
                if not p["mechanically_assessed"]]
        self.assertGreater(len(gaps), 0)
        self.assertTrue(all("exact_latin_clause_witness_missing" in p["unresolved_applicability"]
                            for _, p in gaps))
        self.assertEqual(len(gaps), 10)
        self.assertTrue(all(p["latin_gap_review"] and
                            not p["latin_gap_review"]["exact_clause_span_certified"]
                            for _, p in gaps))
        self.assertEqual({p["latin_gap_review"]["reason"] for _, p in gaps}, {
            "amendment_not_on_archive_page",
            "unmarked_number_joined_to_previous_item",
            "subdivision_absent_from_2015_replacement",
        })
        self.assertEqual(self.state["book4_7_revisit"]["4"]["stage4_complete"], 741)
        self.assertEqual(self.state["book4_7_revisit"]["7"]["stage4_complete"], 208)
        self.assertEqual(self.state["book4_7_revisit"]["7"]["stage4_pending"], 578)
        self.assertEqual(len(self.state["book4_7_revisit"]["7"]["merged_parallel_modules"]), 7)
        self.assertEqual(self.state["book4_7_revisit"]["7"]["merged_proof_evidence"], {
            "merged_locally_reviewed_pending_central_mapping": 567,
            "merged_source_or_proof_blocked": 6,
            "merged_candidate_adequacy_review_pending": 5,
        })
        book7 = [p for r in rows if r["book"] == 7 for p in r["provisions"]]
        self.assertEqual(sum(p.get("merged_stage4_proof", {}).get(
            "source_span_recovered_in_focused_test", False) for p in book7), 3)
        self.assertTrue(all(p.get("merged_stage4_proof") or
                            p["stage4_formalization_status"] == "complete"
                            for p in book7))
        self.assertTrue(all("stage4_coverage_mapping_pending" in
                            p["unresolved_applicability"]
                            for r in rows if r["book"] == 7 for p in r["provisions"]
                            if p["stage4_formalization_status"] != "complete"))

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


if __name__ == "__main__":
    unittest.main()
