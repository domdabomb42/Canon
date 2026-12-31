"""Regression gates for the merged versioned witness denominator."""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from reconcile_stage4_witnesses import inventory
from stage4_book4_coverage import registered_clauses


class ReconciliationTests(unittest.TestCase):
    def test_stage5_registered_versions_are_counted_once(self):
        result = inventory()
        self.assertEqual(result["witnesses"], 3770)
        self.assertEqual(result["stage4_total_witnesses_including_supplements"], 3771)
        self.assertEqual([r["stable_id"] for r in result["supplemental_historical_candidates_without_primary_credit"]],
                         ["CIC:1371:maini1@CIC:1371:whole:ad_tuendam_fidem_1998"])
        self.assertEqual(len(result["stage5_witnesses_absent_from_stage4"]), 0)
        self.assertEqual(result["stage5_registered_additions_in_stage4"], 33)
        self.assertEqual(len(result["unfinished"]), len({r["stable_id"] for r in result["unfinished"]}))

    def test_parallel_book7_mappings_and_source_recoveries(self):
        result = inventory()
        book7 = result["by_book"][6]
        self.assertEqual(book7["complete_with_verified_mapping"], 786)
        self.assertEqual(book7["unfinished_or_mapping_gap"], 0)
        coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
        by_clause = {(r["canon"], r["clause"]): r for r in coverage["provisions"]
                     if r["version_track"] == "pinned_archive_page_witness"}
        for key in ((1572, "maini4"), (1622, "maini6"), (1641, "maini4")):
            row = by_clause[key]
            self.assertIsNotNone(row["source_witness"])
            self.assertEqual(row["mathematical_formalization"], "complete")
        for key in ((1675, "p1"), (1675, "p2"), (1677, "p3"),
                    (1677, "p4"), (1684, "p1"), (1684, "p2")):
            self.assertIsNotNone(by_clause[key]["source_witness"])
            self.assertEqual(by_clause[key]["mathematical_formalization"], "complete")
            self.assertTrue(by_clause[key]["substantive_theorem_declarations"])

    def test_amendment_reuse_requires_exact_text_and_verified_slice(self):
        stage = ROOT / "review/stage4"
        rows = [r for filename in ("coverage.json", "book2-coverage.json", "book3-coverage.json")
                for r in json.loads((stage / filename).read_text(encoding="utf-8"))["provisions"]]
        by_id = {r.get("stable_id"): r for r in rows}
        added = [r for r in rows if r.get("stage5_registered_addition")]
        self.assertEqual(len(added), 33)
        self.assertEqual(sum(r["mathematical_formalization"] == "complete" for r in added), 33)
        for row in added:
            expected_status = ("registered_whole_witness_slices_and_hash_verified"
                               if row["clause"] == "main" else
                               "registered_slice_and_clause_hash_verified")
            reuse = row.get("model_reuse")
            if reuse:
                original = by_id[reuse["from_stable_id"]]
                self.assertEqual((row["canon"], row["clause"], row["latin_text"]),
                                 (original["canon"], original["clause"], original["latin_text"]))
                self.assertEqual(row["source_transcription_status"], expected_status)
                self.assertEqual(row["proved_theorem_declarations"], original["proved_theorem_declarations"])
            elif row.get("version_specific_model"):
                self.assertEqual(row["source_transcription_status"], expected_status)
                self.assertTrue(row["proved_theorem_declarations"])
                self.assertEqual(row["mathematical_formalization"], "complete")
            else:
                self.assertNotEqual(row["mathematical_formalization"], "complete")

    def test_book1_enumerated_routes_have_positive_and_boundary_proofs(self):
        result = inventory()
        self.assertEqual(result["by_book"][0]["complete_with_verified_mapping"], 378)
        coverage = json.loads((ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))
        rows = {(r["canon"], r["clause"]): r for r in coverage["provisions"]}
        for clause in ("p1", "p1i1", "p1i2", "p1i3", "p1i4"):
            self.assertTrue(any("abrogated" in name for name in rows[6, clause]["lean_declarations"]))
        for clause in ("p1", "p1i1", "p1i2", "p1i3", "p1i4"):
            self.assertTrue(any("excluded_from_vote" in name or "excludes_vote" in name
                                for name in rows[171, clause]["lean_declarations"]))
        self.assertIn("CanonLaw.Stage4.ElectionBasics.no_listed_ground_precludes_canon171_exclusion",
                      rows[171, "p1"]["lean_declarations"])
        self.assertIn(
            "CanonLaw.Stage4.GeneralDecreesAndInstructions.unpromulgated_executory_decree_has_no_canon31_force",
            rows[31, "p2"]["lean_declarations"])
        self.assertEqual(rows[158, "p2"]["mathematical_formalization"],
                         "complete_relative_to_local_witness")
        self.assertIn(
            "CanonLaw.Stage4.GroupPresentationRoutes.canon158p2_demonstrated_route_yields_presentation_and_selection",
            rows[158, "p2"]["lean_declarations"])
        self.assertIn(
            "CanonLaw.Stage4.GeneralDecreesAndInstructions.canon29_proper_legislative_decree_requires_community_capable_of_receiving_law",
            rows[29, "main"]["lean_declarations"])
        self.assertIn(
            "CanonLaw.Stage4.GovernancePowerRules.canon132p1_habitual_faculty_uses_delegated_execution_ground",
            rows[132, "p1"]["lean_declarations"])
        for canon, clause, theorem in (
                (12, "p1", "universal_law_does_not_bind_a_person_outside_its_subject_scope"),
                (13, "p2", "traveler_without_either_listed_exception_is_unbound_by_canon13p2"),
                (16, "p1", "interpreter_without_legislative_or_entrusted_power_is_not_authentic"),
                (23, "main", "no_canon23_approval_blocks_qualified_custom"),
                (25, "main", "custom_without_legal_intent_lacks_canon25_force"),
                (31, "p1", "outside_competence_blocks_executory_decree_issuance"),
                (34, "p3", "instruction_has_no_canon34p3_cessation_without_revocation_or_parent_law_end")):
            self.assertTrue(any(name.endswith("." + theorem)
                                for name in rows[canon, clause]["lean_declarations"]))

    def test_all_clause_identities_have_verified_theorem_mappings(self):
        result = inventory()
        self.assertEqual(result["unfinished_count"], 0)
        self.assertEqual(result["context_only_count"], 1)
        self.assertEqual(result["context_only"][0]["stable_id"],
                         "CIC:1283:main@archive-3a448a0dce8d")
        self.assertEqual(result["context_only"][0]["source_scope_status"],
                         "heading_context_only")
        by_id = {r["stable_id"]: r for r in result["unfinished"]}
        self.assertNotIn("CIC:1311:p2@CIC:1311:whole:pascite_gregem_dei_2021", by_id)
        self.assertNotIn("CIC:1315:p2@1983-aas-85cd71a9fcf1", by_id)
        self.assertNotIn("CIC:1315:p3@CIC:1315:whole:pascite_gregem_dei_2021", by_id)
        for canon, instrument in ((111, "de_concordia_2016"),
                                  (112, "de_concordia_2016"),
                                  (694, "communis_vita_2019")):
            stable_id = f"CIC:{canon}:main@CIC:{canon}:whole:{instrument}"
            row = by_id.get(stable_id)
            if row:
                self.assertNotIn("missing_source_evidence", row["blocker_categories"])
                self.assertEqual(row["source_transcription_status"],
                                 "registered_whole_witness_slices_and_hash_verified")
        self.assertNotIn("CIC:158:p2@reconciled", by_id)
        self.assertNotIn("CIC:746:main@archive-be259afe3e25", by_id)
        self.assertEqual(sum(r["book"] == 6 for r in result["unfinished"]), 0)
        self.assertTrue(all(r["qualified_canonical_review_required"] for r in result["unfinished"]))

    def test_whole_amendment_source_slices_reconstruct_exact_registered_text(self):
        versions = json.loads((ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))
        registry = json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
        for canon in (111, 112, 694):
            version = next(v for v in versions if v["target"]["canon"] == canon)
            latin = next(w for w in version["witnesses"] if w["language"] == "la")
            whole = next(c for c in registered_clauses(version, registry, include_whole=True)
                         if c["clause"] == "main")
            self.assertEqual(whole["latin_text"], latin["text"])
            self.assertEqual(len(whole["source_witness"]["slices"]), len(latin["slices"]))

    def test_every_registered_subclause_of_recovered_wholes_is_counted(self):
        ids = {r["stable_id"] for filename in ("coverage.json", "book2-coverage.json")
               for r in json.loads((ROOT / "review/stage4" / filename)
                                   .read_text(encoding="utf-8"))["provisions"]
               if r.get("stable_id")}
        versions = json.loads((ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))
        for canon in (111, 112, 694):
            version = next(v for v in versions if v["target"]["canon"] == canon)
            clauses = registered_clauses(version,
                json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8")))
            for clause in clauses:
                self.assertIn(f"CIC:{canon}:{clause['clause']}@{version['id']}", ids)

    def test_canon111_latin_p2_and_p3_use_distinct_models(self):
        coverage = json.loads((ROOT / "review/stage4/coverage.json").read_text(encoding="utf-8"))
        rows = {(r["canon"], r["clause"], r.get("version_track")): r
                for r in coverage["provisions"]}
        local_p2 = rows[111, "p2", None]
        local_p3 = rows[111, "p3", None]
        self.assertIn("SoleCatholicParentCase", " ".join(local_p2["lean_declarations"]))
        self.assertNotIn("fourteenth_birthday", " ".join(local_p2["lean_declarations"]))
        self.assertIn("fourteenth_birthday", " ".join(local_p3["lean_declarations"]))
        self.assertEqual(local_p2["english_language_status"],
                         "earlier_wording_unusable_for_latin_p2")
        for clause in ("p2", "p3"):
            amended = rows[111, clause, "registered_amendment_witness"]
            self.assertEqual(amended["source_transcription_status"],
                             "registered_slice_and_clause_hash_verified")
            self.assertEqual(amended["mathematical_formalization"], "complete")

    def test_canon686_archive_and_2022_limits_have_distinct_theorems(self):
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))
        rows = [r for r in coverage["provisions"] if r["canon"] == 686 and r["clause"] == "p1"]
        archive = next(r for r in rows if r["version_track"] == "pinned_archive_page_witness")
        revised = next(r for r in rows if r["version_track"] == "registered_amendment_witness")
        self.assertIn("triennium", archive["latin_text"])
        self.assertIn("quinquennium", revised["latin_text"])
        self.assertEqual(revised["source_transcription_status"],
                         "registered_slice_and_clause_hash_verified")
        self.assertIn("archive_ordinary_exclaustration_has_three_year_limit",
                      archive["proved_theorem_declarations"])
        self.assertIn("revised_four_year_request_is_new_ordinary_window",
                      revised["proved_theorem_declarations"])

    def test_canon688_2022_confirmation_scope_differs_from_archive(self):
        coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))
        rows = [r for r in coverage["provisions"] if r["canon"] == 688 and r["clause"] == "p2"]
        archive = next(r for r in rows if r["version_track"] == "pinned_archive_page_witness")
        revised = next(r for r in rows if r["version_track"] == "registered_amendment_witness")
        self.assertIn("institutis autem iuris dioecesani", archive["latin_text"])
        self.assertIn("monasterium sui iuris", revised["latin_text"])
        self.assertEqual(revised["source_transcription_status"],
                         "registered_slice_and_clause_hash_verified")
        self.assertIn("archive_diocesan_or_monastery_indult_needs_confirmation",
                      archive["proved_theorem_declarations"])
        self.assertIn("revised_diocesan_nonmonastery_route_differs_from_archive",
                      revised["proved_theorem_declarations"])
        for row in (archive, revised):
            self.assertFalse(any("GrantsIndult" in name for name in row["lean_declarations"]))


if __name__ == "__main__":
    unittest.main()
