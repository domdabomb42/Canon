import hashlib
import json
import sys
import unittest
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize  # noqa: E402
from stage4_book2_coverage import registered_replacement  # noqa: E402


class Book2InventoryRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.coverage = json.loads((ROOT / "review/stage4/book2-coverage.json").read_text(encoding="utf-8"))
        cls.rows = cls.coverage["provisions"]
        cls.by_id = {row["stable_id"]: row for row in cls.rows}
        cls.manifest = {row["url"]: row for row in json.loads(
            (ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))}

    def test_inventory_keeps_archive_and_registered_amendments_distinct(self):
        structure = self.coverage["structural_reconciliation"]
        self.assertEqual(structure["archive_canon_count"], 543)
        self.assertEqual(structure["archive_clause_witness_count"], 1103)
        self.assertEqual(structure["separately_retained_registered_amendment_witness_count"], 24)
        self.assertEqual(structure["versioned_witness_count"], 1127)
        self.assertEqual(len(self.by_id), len(self.rows))
        self.assertNotIn("CIC:604:p3@archive-unspanned", self.by_id)
        amendment = self.by_id["CIC:604:p3@CIC:604:p3:competentias_2022"]
        self.assertEqual(amendment["version_track"], "registered_amendment_witness")
        self.assertEqual(amendment["source_version"]["effective_date"], "2022-02-15")
        self.assertFalse(amendment["source_version"]["earlier_history_complete"])
        self.assertFalse(amendment["source_version"]["law_in_force_certified"])

    def test_canon699_supplementary_authority_has_one_registered_mapping_anchor(self):
        from build_ledger import verify_nontextual_source_witnesses
        rows = [row for row in self.rows if row["canon"] == 699 and row["clause"] == "p2"]
        self.assertEqual(len(rows), 2)
        anchors = [row["stable_id"] for row in rows if row.get("supplementary_authority_mapping_anchor")]
        self.assertEqual(anchors, ["CIC:699:p2@CIC:699:p2:competentias_2022"])
        effects = json.loads((ROOT / "data/amendments/nontextual_effects.json").read_text(encoding="utf-8"))["effects"]
        effect = next(effect for effect in effects if effect["id"] == "rescript_699_2026")
        self.assertTrue(verify_nontextual_source_witnesses(effect))
        for row in rows:
            self.assertEqual(row["supplementary_authority_effect_id"], effect["id"])
            self.assertTrue(row["supplementary_authority_effect_source_verified"])
            self.assertEqual(row["supplementary_authority_effect_applicability"], "qualified_review_pending")
            declarations = row["supplementary_authority_declarations"]
            self.assertEqual(len(set(declarations)), 7)
            primary = {name.rsplit(".", 1)[-1] for name in row["lean_declarations"]}
            self.assertTrue(primary.isdisjoint(declarations))

    def test_canon463p1_headnote_maps_both_summons_and_attendance_content(self):
        row = next(r for r in self.rows if r["canon"] == 463 and r["clause"] == "p1"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("obligatione tenentur", row["latin_text"])
        complete_p1_text = " ".join(
            r["latin_text"] for r in self.rows
            if r["canon"] == 463 and (r["clause"] == "p1" or r["clause"].startswith("p1i"))
            and r["version_track"] == "pinned_archive_page_witness"
        )
        for source_requirement in (
            "a consilio pastorali eligendi",
            "modo et numero ab Episcopo dioecesano determinandis",
            "ubi hoc consilium non exstet",
            "ab omnibus qui curam animarum inibi habeant",
            "eligendi numero et modo ab Episcopo dioecesano determinatis",
        ):
            with self.subTest(source_requirement=source_requirement):
                self.assertIn(source_requirement, complete_p1_text)
        self.assertIn("canon463p1_required_members_owe_participation",
                      row["proved_theorem_declarations"])
        self.assertIn("canon463p1_member_selection_obeys_source_criteria",
                      row["proved_theorem_declarations"])
        self.assertNotIn("mandatory_synod_member_attends_unless_legitimately_impeded",
                         row["proved_theorem_declarations"])
        self.assertIn("aggregate participation-duty premise", row["source_context_note"].lower())

    def test_canon443p1i3_special_function_class_keeps_source_qualifiers(self):
        row = next(r for r in self.rows if r["canon"] == 443 and r["clause"] == "p1i3"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("peculiari munere", row["latin_text"])
        self.assertIn("Apostolica Sede", row["latin_text"])
        self.assertIn("Episcoporum conferentia", row["latin_text"])
        self.assertIn("both qualifiers", row["source_context_note"])
        self.assertIn("canon443p1i3_special_function_titular_bishops_are_deliberative_members",
                      row["proved_theorem_declarations"])
        module = (ROOT / "CanonLaw/Stage4/RegionalAndDiocesanCouncils.lean").read_text(encoding="utf-8")
        self.assertIn("specialFunctionEntrustedByApostolicSeeOrConference", module)
        self.assertIn("specialFunctionExercisedInTerritory", module)
        self.assertRegex(module, r"specialFunctionEntrustedByApostolicSeeOrConference[\s\S]{0,120}specialFunctionExercisedInTerritory[\s\S]{0,160}specialFunctionTitularBishopCalled")

    def test_archive_page_spans_match_locked_bytes_and_clause_hashes(self):
        pages = {}
        for row in self.rows:
            witness = row.get("source_witness")
            if row["version_track"] != "pinned_archive_page_witness" or not witness:
                continue
            with self.subTest(stable_id=row["stable_id"]):
                source = self.manifest[witness["source_url"]]
                raw = (ROOT / source["cache"]).read_bytes()
                digest = hashlib.sha256(raw).hexdigest()
                self.assertEqual(digest, source["sha256"])
                self.assertEqual(digest, source["lock_sha256"])
                if witness["source_url"] not in pages:
                    soup = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
                    pages[witness["source_url"]] = normalize(soup.get_text(" ", strip=True))
                text = pages[witness["source_url"]][witness["start"]:witness["end"]]
                source_text = row["latin_text"] if witness["source_url"].endswith("_la.html") else row["english_text"]
                self.assertEqual(text, source_text)
                self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), witness["clause_text_sha256"])

    def test_canon229p2_aas_spelling_correction_preserves_archive_and_exact_span(self):
        row = self.by_id["CIC:229:p2@archive-be259afe3e25"]
        self.assertEqual(row["source_correction_id"], "WEB-229-P2")
        self.assertIn("institutis scientiarium religiosarum", row["latin_text"])
        self.assertIn("institutis scientiarum religiosarum", row["controlling_latin_text"])
        witness = row["controlling_source_witness"]
        self.assertEqual(witness["coordinate"], "normalized_raw_sorted_PyMuPDF_page_text")
        source = ROOT / "data/editions/book6_1983_aas.pdf"
        self.assertEqual(hashlib.sha256(source.read_bytes()).hexdigest(), witness["source_sha256"])
        import pymupdf
        from book6_1983_witnesses import normalize_fragment
        with pymupdf.open(source) as pdf:
            page = normalize_fragment(pdf[witness["page_zero_based"]].get_text(sort=True))
        self.assertEqual(hashlib.sha256(page.encode("utf-8")).hexdigest(), witness["page_text_sha256"])
        text = page[witness["start"]:witness["end"]]
        self.assertEqual(text, row["controlling_latin_text"])
        self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(),
                         witness["clause_text_sha256"])
        correction = next(item for item in json.loads(
            (ROOT / "data/source_corrections.json").read_text(encoding="utf-8"))["corrections"]
                          if item["id"] == "WEB-229-P2")
        self.assertEqual(correction["central_source_review"]["decision"], "accepted")
        self.assertNotIn("certified", row["source_context_note"].lower())

    def test_c279_split_recovery_is_exactly_verified_against_pinned_parent(self):
        row = self.by_id["CIC:279:p2@archive-be259afe3e25"]
        recovery = row["source_split_recovery"]
        self.assertEqual(recovery["method"], "explicit_sequential_paragraph_markers_in_pinned_parent_latin_witness")
        self.assertFalse(recovery["legal_alignment_reviewed"])
        witness = row["source_witness"]
        source = next(x for x in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
                      if x["url"] == witness["source_url"])
        raw = (ROOT / source["cache"]).read_bytes()
        soup = BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser")
        page = normalize(soup.get_text(" ", strip=True))
        self.assertEqual(page[witness["start"]:witness["end"]], row["latin_text"])
        self.assertEqual(recovery["recovered_text_sha256"], witness["clause_text_sha256"])

    def test_registered_c604_insert_matches_source_slices_and_maps_to_a_theorem(self):
        versions = json.loads((ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))
        registry = json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
        version = next(v for v in versions if v["id"] == "CIC:604:p3:competentias_2022")
        rebuilt = registered_replacement(version, registry)
        row = self.by_id["CIC:604:p3@CIC:604:p3:competentias_2022"]
        self.assertEqual(len(rebuilt["clauses"]), 1)
        self.assertEqual(rebuilt["clauses"][0]["latin_text"], row["latin_text"])
        self.assertEqual(rebuilt["clauses"][0]["source_witness"]["clause_text_sha256"],
                         row["source_witness"]["clause_text_sha256"])
        self.assertEqual(row["mathematical_formalization"], "complete")
        self.assertTrue(row["proved_theorem_declarations"])

    def test_complete_witnesses_have_theorem_mappings_and_interpretation_stays_separate(self):
        for row in self.rows:
            if row["mathematical_formalization"] == "complete":
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertTrue(row["proved_theorem_declarations"])
                    self.assertTrue(set(row["proved_theorem_declarations"]).issubset(row["lean_declarations"]))
        self.assertEqual(self.coverage["mathematical_coverage"]["partial_clause_witnesses"], 0)
        for row in self.rows:
            if row["canon"] in range(694, 704):
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["mathematical_formalization"], "complete")
                    self.assertTrue(row["proved_theorem_declarations"])
            if row["canon"] == 729:
                with self.subTest(stable_id=row["stable_id"]):
                    self.assertEqual(row["mathematical_formalization"], "complete")
                    self.assertTrue(row["proved_theorem_declarations"])
            if row["canon"] == 746:
                self.assertEqual(row["mathematical_formalization"], "complete")
                self.assertIn("canon746_missing_retained_defense_blocks_compliant_dismissal",
                              row["proved_theorem_declarations"])
                self.assertTrue(row["unresolved_interpretation"])

    def test_religious_dismissal_batch_keeps_amended_authority_and_deadlines_separate(self):
        for stable_id in (
            "CIC:699:p2@CIC:699:p2:competentias_2022",
            "CIC:700:main@CIC:700:whole:competentias_2022",
            "CIC:700:main@CIC:700:whole:expedit_2023",
        ):
            with self.subTest(stable_id=stable_id):
                row = self.by_id[stable_id]
                self.assertEqual(row["mathematical_formalization"], "complete")
                self.assertTrue(row["proved_theorem_declarations"])
                self.assertFalse(row["source_version"]["law_in_force_certified"])
        archive = self.by_id["CIC:699:p2@archive-be259afe3e25"]
        amended = self.by_id["CIC:699:p2@CIC:699:p2:competentias_2022"]
        self.assertNotEqual(archive["latin_text"], amended["latin_text"])
        self.assertNotEqual(archive["proved_theorem_declarations"], amended["proved_theorem_declarations"])

    def test_2022_changes_have_distinct_archive_and_amendment_models(self):
        for canon, clause, version in (
            (237, "p2", "CIC:237:p2:competentias_2022"),
            (242, "p1", "CIC:242:p1:competentias_2022"),
            (265, "main", "CIC:265:whole:competentias_2022"),
        ):
            rows = [r for r in self.rows if r["canon"] == canon and r["clause"] == clause]
            self.assertEqual(len(rows), 2)
            old = next(r for r in rows if r["version_track"] == "pinned_archive_page_witness")
            new = self.by_id[f"CIC:{canon}:{clause}@{version}"]
            self.assertNotEqual(old["latin_text"], new["latin_text"])
            self.assertTrue(set(old["proved_theorem_declarations"]).isdisjoint(
                new["proved_theorem_declarations"]))
            self.assertEqual(new["mathematical_formalization"], "complete")
            self.assertTrue(new["version_specific_model"]["registered_slice_hash_verified"])
            self.assertFalse(new["source_version"]["law_in_force_certified"])

    def test_c580_and_c605_models_cover_the_sampled_source_conditions(self):
        c580 = self.by_id["CIC:580:main@archive-be259afe3e25"]
        self.assertIn("salva semper canonica autonomia instituti aggregati", c580["latin_text"])
        self.assertEqual(c580["mathematical_formalization"], "complete")
        self.assertIn("canon580_aggregation_is_governed_by_aggregating_institute_competence",
                      c580["proved_theorem_declarations"])
        self.assertIn("canon580_aggregation_without_preserved_autonomy_fails",
                      c580["proved_theorem_declarations"])

        c605 = self.by_id["CIC:605:main@archive-be259afe3e25"]
        for source_condition in (
            "nova vitae consecratae dona",
            "Ecclesiae concredita discernere",
            "adiuvent promotores",
            "aptisque statutis protegant",
            "generalibus normis",
        ):
            with self.subTest(source_condition=source_condition):
                self.assertIn(source_condition, c605["latin_text"])
        self.assertEqual(c605["mathematical_formalization"], "complete")
        self.assertIn("canon605_diocesan_bishop_discerns_new_entrusted_gift",
                      c605["proved_theorem_declarations"])
        self.assertIn("canon605_bishop_assists_promoters_and_protects_proposals",
                      c605["proved_theorem_declarations"])
        for row in (c580, c605):
            self.assertEqual(row["source_transcription_status"], "exact_clause_span_hash_verified")
            self.assertEqual(row["legislative_applicability"], "not_certified")
            self.assertEqual(row["english_language_status"], "language_unverified")

    def test_c455_valid_adoption_and_force_of_law_are_separate(self):
        row = next(r for r in self.rows if r["canon"] == 455 and r["clause"] == "p2"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("ut valide ferantur", row["latin_text"])
        self.assertIn("vim obligandi non obtinent", row["latin_text"])
        self.assertIn("legitime promulgata", row["latin_text"])
        self.assertIn("DecreeValidityByCanon455p2", row["lean_declarations"])
        self.assertIn("DecreeForceByCanon455p2", row["lean_declarations"])
        for declaration in (
            "conference_general_decree_valid_adoption_requires_plenary_two_thirds_vote",
            "canon455p2_force_requires_valid_vote_recognition_and_promulgation",
            "canon455p2_missing_recognition_blocks_force",
            "canon455p2_missing_promulgation_blocks_force",
        ):
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, row["proved_theorem_declarations"])
        self.assertEqual(row["legislative_applicability"], "not_certified")

    def test_c515_p2_covers_parish_suppression_change_and_prior_hearing(self):
        row = next(r for r in self.rows if r["canon"] == 515 and r["clause"] == "p2"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("Paroecias erigere, supprimere", row["latin_text"])
        self.assertIn("notabiliter innovet", row["latin_text"])
        self.assertIn("audito consilio presbyterali", row["latin_text"])
        self.assertIn("ParishChangeCompetenceAndConsultationByCanon515p2",
                      row["lean_declarations"])
        self.assertIn("canon515p2_missing_presbyteral_hearing_blocks_compliant_parish_change",
                      row["proved_theorem_declarations"])

    def test_c481_c563_and_c643_preserve_sampled_exceptions_and_conditions(self):
        c481 = next(r for r in self.rows if r["canon"] == 481 and r["clause"] == "p1"
                    and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("remotione eisdem ab Episcopo dioecesano intimata", c481["latin_text"])
        self.assertIn("salvis cann. 406 et 409", c481["latin_text"])
        self.assertIn("canon481p1_canon406409_exception_blocks_vacancy_trigger",
                      c481["proved_theorem_declarations"])
        vicar_module = (ROOT / "CanonLaw/Stage4/RegionalAndDiocesanCouncils.lean").read_text(encoding="utf-8")
        self.assertIn("removalNotifiedToVicar", vicar_module)
        self.assertIn("canon406Or409VacancyExceptionApplies", vicar_module)

        c563 = next(r for r in self.rows if r["canon"] == 563 and r["clause"] == "main"
                    and r["version_track"] == "pinned_archive_page_witness")
        for source_phrase in ("loci Ordinarius", "ex iusta causa", "pro suo prudenti arbitrio", "can. 682"):
            self.assertIn(source_phrase, c563["latin_text"])
        self.assertIn("canon563_local_ordinary_removes_rector_for_just_cause",
                      c563["proved_theorem_declarations"])
        self.assertIn("canon563_removal_preserves_canon682p2_when_applicable",
                      c563["proved_theorem_declarations"])
        rector_module = (ROOT / "CanonLaw/Stage4/ParochialMinistry.lean").read_text(encoding="utf-8")
        self.assertIn("r.localOrdinaryRemovesRector", rector_module)
        self.assertIn("r.localOrdinaryUsesPrudentJudgmentForRemoval", rector_module)
        self.assertIn("r.canon682p2Applies", rector_module)

        c643 = next(r for r in self.rows if r["canon"] == 643 and r["clause"] == "p1i3"
                    and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("salvo praescripto can. 684", c643["latin_text"])
        self.assertIn("Canon643BondImpedimentByCanon643p1i3", c643["lean_declarations"])
        self.assertIn("canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684",
                      c643["proved_theorem_declarations"])
        admission_module = (ROOT / "CanonLaw/Stage4/ReligiousFormationAndProfession.lean").read_text(encoding="utf-8")
        self.assertIn("¬ c.transferExceptionUnderCanon684", admission_module)

    def test_c216_maps_scoped_apostolic_action_right_separately_from_name_consent(self):
        row = next(r for r in self.rows if r["canon"] == 216 and r["clause"] == "main"
                   and r["version_track"] == "pinned_archive_page_witness")
        self.assertIn("ius habent", row["latin_text"])
        self.assertIn("secundum suum quisque statum et condicionem", row["latin_text"])
        self.assertIn("nomen catholicum", row["latin_text"])
        self.assertIn("ScopedApostolicActionRightByCanon216", row["lean_declarations"])
        self.assertIn("canon216_faithful_may_promote_or_sustain_scoped_apostolic_action",
                      row["proved_theorem_declarations"])
        self.assertIn("canon216_missing_consent_blocks_catholic_name_claim",
                      row["proved_theorem_declarations"])

    def test_c528p2_maps_the_full_pastoral_and_liturgical_duty_list(self):
        row = next(r for r in self.rows if r["canon"] == 528 and r["clause"] == "p2"
                   and r["version_track"] == "pinned_archive_page_witness")
        for source_phrase in (
            "centrum sit congregationis fidelium paroecialis",
            "frequenter ad sanctissimae Eucharistiae et paenitentiae sacramenta accedant",
            "orationem etiam in familiis",
            "conscie et actuose partem habeant in sacra liturgia",
            "sub auctoritate Episcopi dioecesani",
            "ne abusus irrepant",
        ):
            with self.subTest(source_phrase=source_phrase):
                self.assertIn(source_phrase, row["latin_text"])
        self.assertIn("ParishEucharisticPastoralCareByCanon528p2", row["lean_declarations"])
        self.assertIn("canon528p2_pastor_promotes_devout_sacramental_and_active_liturgical_life",
                      row["proved_theorem_declarations"])
        self.assertIn("canon528p2_missing_vigilance_against_abuses_blocks_complete_pastoral_duty",
                      row["proved_theorem_declarations"])
        self.assertEqual(row["legislative_applicability"], "not_certified")


if __name__ == "__main__":
    unittest.main()
