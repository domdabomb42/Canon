import hashlib
import json
import re
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup
import pymupdf

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize  # noqa: E402
from book6_1983_witnesses import normalize_fragment  # noqa: E402


class Book4InventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = json.loads(
            (ROOT / "review/stage4/book4-coverage.json").read_text(encoding="utf-8")
        )
        cls.rows = cls.coverage["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}
        cls.manifest = {
            row["url"]: row
            for row in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        }

    def test_archive_and_amendment_witnesses_are_separate(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 420)
        self.assertEqual(structure["archive_clause_witness_count"], 724)
        self.assertEqual(structure["registered_amendment_witness_count"], 17)
        self.assertEqual(structure["versioned_witness_count"], 741)
        self.assertFalse(structure["inventory_snapshot_verified"])
        self.assertEqual(len(self.by_id), len(self.rows))

    def test_canon1174p2_rule_wrapper_is_not_counted_as_independent_proof(self):
        row = self.by_id["CIC:1174:p2@archive-853b93dd0ad7"]
        self.assertEqual(row["mathematical_formalization"], "complete")
        self.assertIn("canon1174p2_other_faithful_are_invited_as_circumstances_permit",
                      row["assumed_rule_theorem_declarations"])
        self.assertNotIn("canon1174p2_other_faithful_are_invited_as_circumstances_permit",
                         row["substantive_theorem_declarations"])
        self.assertIn("canon1174p2_missing_invitation_blocks_faithful_participation",
                      row["substantive_theorem_declarations"])

    def test_canon1125_instruction_models_full_source_instruction_content(self):
        row = self.by_id["CIC:1125:maini3@archive-853b93dd0ad7"]
        self.assertIn("finibus et proprietatibus essentialibus matrimonii", row["latin_text"])
        self.assertIn("a neutro contrahente excludendis", row["latin_text"])
        self.assertIn(
            "canon1125maini3_both_parties_are_instructed_about_ends_and_essential_properties_not_to_be_excluded",
            row["proved_theorem_declarations"],
        )
        module = (ROOT / "CanonLaw/Stage4/Matrimony.lean").read_text(encoding="utf-8")
        self.assertIn("bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded", module)
        self.assertNotIn("bothPartiesInstructedAboutEssentialProperties : Prop", module)

    def test_archive_clause_spans_match_pinned_bytes(self):
        pages = {}
        for row in self.rows:
            if row["version_track"] != "pinned_archive_page_witness":
                continue
            with self.subTest(stable_id=row["stable_id"]):
                witness = row["source_witness"]
                if witness is None:
                    self.assertEqual(row["source_transcription_status"], "unverified_clause_span")
                    continue
                if witness["coordinate"] == "normalized_pdf_page_text":
                    edition_registry = json.loads(
                        (ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
                    source = edition_registry["sources"]["cic_1983_promulgated_aas"]
                    raw = (ROOT / source["cache_path"]).read_bytes()
                    digest = hashlib.sha256(raw).hexdigest()
                    self.assertEqual(digest, source["sha256"])
                    source_lock = json.loads(
                        (ROOT / "data/source_lock.json").read_text(encoding="utf-8"))
                    self.assertEqual(source_lock["sources"][source["url"]]["sha256"], digest)
                    with pymupdf.open(ROOT / source["cache_path"]) as pdf:
                        text = normalize_fragment(pdf[witness["page_zero_based"]].get_text())
                    self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(),
                                     witness["page_text_sha256"])
                    clause = text[witness["start"]:witness["end"]]
                    self.assertEqual(clause, row["latin_text"])
                    self.assertEqual(hashlib.sha256(clause.encode("utf-8")).hexdigest(),
                                     witness["clause_text_sha256"])
                    continue
                source = self.manifest[witness["source_url"]]
                raw = (ROOT / source["cache"]).read_bytes()
                digest = hashlib.sha256(raw).hexdigest()
                self.assertEqual(digest, source["sha256"])
                self.assertEqual(digest, source["lock_sha256"])
                if witness["source_url"] not in pages:
                    page = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
                    pages[witness["source_url"]] = normalize(page.get_text(" ", strip=True))
                text = pages[witness["source_url"]][witness["start"]:witness["end"]]
                self.assertEqual(text, row["latin_text"])
                self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), witness["clause_text_sha256"])

    def test_canon877p2_uses_promulgated_text_and_records_archive_anomaly(self):
        row = next(r for r in self.rows if r["canon"] == 877 and r["clause"] == "p2"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("scripto vel coram duobus testibus, id petat", row["latin_text"])
        self.assertNotIn("Codex plerumque non definit ritus", row["latin_text"])
        self.assertEqual(row["source_witness"]["printed_page"], 160)
        self.assertEqual(row["source_transcription_status"],
                         "promulgated_AAS_page_visually_collated_clause_span_hash_verified_independent_review_pending")
        self.assertIn("Codex plerumque non definit ritus", row["source_anomaly"]["original_archive_text"])
        self.assertEqual(row["agent_visual_collation"]["pdf_page_zero_based"], 190)
        self.assertIn("independent transcription and canonical review remain pending",
                      row["agent_visual_collation"]["limit"])
        self.assertIn("canon877p2_mother_name_required_when_maternity_is_public_or_exact_request_is_made",
                      row["proved_theorem_declarations"])

    def test_registered_amendment_slices_remain_hash_verified_and_unmerged(self):
        amendments = [r for r in self.rows if r["version_track"] == "registered_amendment_witness"]
        self.assertEqual(len(amendments), 17)
        for row in amendments:
            with self.subTest(stable_id=row["stable_id"]):
                self.assertNotIn("@archive-", row["stable_id"])
                self.assertEqual(row["source_transcription_status"], "registered_slice_and_clause_hash_verified")
                self.assertFalse(row["source_version"]["law_in_force_certified"])
                self.assertRegex(row["source_witness"]["source_sha256"], r"^[0-9a-f]{64}$")
                self.assertRegex(row["source_witness"]["clause_text_sha256"], r"^[0-9a-f]{64}$")

    def test_complete_archive_witnesses_have_declared_theorems(self):
        for row in self.rows:
            if row["mathematical_formalization"] == "complete":
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertTrue(row["proved_theorem_declarations"])
                    self.assertTrue(set(row["proved_theorem_declarations"]).issubset(row["lean_declarations"]))
                    locations = {x["name"]: x for x in row["declaration_locations"]}
                    self.assertTrue(set(row["proved_theorem_declarations"]).issubset(locations))
                    for theorem in row["proved_theorem_declarations"]:
                        module = locations[theorem]["module"]
                        self.assertIn(module, row["supporting_lean_modules"])
                        source = (ROOT / module).read_text(encoding="utf-8")
                        names = re.findall(
                            r"^[ \t]*(?:theorem|lemma)[ \t\n]+([\w'!?]+)", source, re.M)
                        self.assertIn(theorem, names)

    def test_theorem_module_is_distinguished_from_primary_model_module(self):
        row = next(r for r in self.rows if r["canon"] == 1207 and r["clause"] == "main"
                   and r["version_track"] == "pinned_archive_page_witness")
        locations = {x["name"]: x["module"] for x in row["declaration_locations"]}
        self.assertEqual(row["lean_module"], "CanonLaw/Stage4/WorshipAndSacredPlaces.lean")
        self.assertEqual(locations["canon1207_missing_blessing_reservation_or_delegation_fails"],
                         "CanonLaw/Stage4/BookIVSubstantive.lean")

    def test_canon895_register_mapping_includes_baptism_parish_notice(self):
        row = next(r for r in self.rows if r["canon"] == 895 and r["clause"] == "main"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("parochum loci baptismi", row["latin_text"])
        self.assertIn("ConfirmationRegisterByCanon895", row["lean_declarations"])
        self.assertIn("canon895_register_and_baptism_parish_notice_cover_all_stated_records",
                      row["substantive_theorem_declarations"])
        self.assertIn("canon895_missing_baptism_parish_notice_blocks_complete_register",
                      row["lean_declarations"])

    def test_canon847_requires_recent_oil_unless_old_oil_is_necessary(self):
        row = next(r for r in self.rows if r["canon"] == 847 and r["clause"] == "p1"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("recenter", row["latin_text"])
        self.assertIn("nisi adsit necessitas", row["latin_text"])
        self.assertIn("canon847p1_non_old_oil_must_be_recent",
                      row["substantive_theorem_declarations"])

    def test_canon1031p1_includes_age_23_before_diaconate_for_presbyterate_candidates(self):
        row = next(r for r in self.rows if r["canon"] == 1031 and r["clause"] == "p1"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("annum vigesimum tertium", row["latin_text"])
        self.assertIn("ad diaconatus ordinem", row["latin_text"])
        for declaration in (
            "PresbyterateCandidateDiaconateAdmissionByCanon1031p1",
            "DiaconateAdmissionMinimumAgeByCanon1031p1",
        ):
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, row["lean_declarations"])
        for declaration in (
            "canon1031p1_diaconate_admission_requires_completed_twenty_third_year",
            "canon1031p1_age_twenty_two_does_not_meet_diaconate_minimum",
            "canon1031p1_age_twenty_three_meets_diaconate_minimum",
        ):
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, row["lean_declarations"])
        for declaration in (
            "canon1031p1_age_twenty_two_candidate_cannot_be_admitted",
            "canon1031p1_age_twenty_three_candidate_satisfies_admission_minimum",
        ):
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, row["substantive_theorem_declarations"])
        self.assertEqual(row["legislative_applicability"], "not_certified")

    def test_canon951_p1_source_conditions_are_separate_and_p2_has_no_extra_exception(self):
        p1 = next(r for r in self.rows if r["canon"] == 951 and r["clause"] == "p1"
                  and r["version_track"] == "pinned_archive_page_witness")
        for source_phrase in (
            "singulas applicare potest ad intentionem pro qua stips oblata est",
            "praeterquam in die Nativitatis Domini",
            "stipem pro una tantum Missa faciat suam",
            "in fines ab Ordinario praescriptos concredat",
            "retributione ex titulo extrinseco",
        ):
            with self.subTest(source_phrase=source_phrase):
                self.assertIn(source_phrase, p1["latin_text"])
        self.assertIn("MultipleMassStipendApplicationAndDestinationByCanon951p1",
                      p1["lean_declarations"])
        self.assertIn("canon951p1_missing_ordinary_destination_blocks_non_nativity_compliance",
                      p1["substantive_theorem_declarations"])
        self.assertEqual(p1["legislative_applicability"], "not_certified")
        self.assertEqual(p1["alignment_status"], "unreviewed_same_id")

        p2 = next(r for r in self.rows if r["canon"] == 951 and r["clause"] == "p2"
                  and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("nullo titulo pro ea stipem recipere potest", p2["latin_text"])
        self.assertIn("canon951p2_second_concelebration_no_stipend_direct",
                      p2["lean_declarations"])
        self.assertEqual(p2["legislative_applicability"], "not_certified")


if __name__ == "__main__":
    unittest.main()
