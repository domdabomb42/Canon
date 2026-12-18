import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "CanonLaw/BookVII/Parallel/Agent3.lean"
INVENTORY = ROOT / "review/stage4/book7-parallel/master-inventory.json"

class Agent3SourceDeclarationTests(unittest.TestCase):
    def test_canon_1636_source_witnesses_have_clause_specific_declarations(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "CIC:1636:p1@archive-7eb4bdf06c28": (
                "Appellans potest appellationi renuntiare cum effectibus, de quibus in can. 1525.",
                "canon1636p1_appellant_may_renounce",
            ),
            "CIC:1636:p2@archive-7eb4bdf06c28": (
                "Si appellatio proposita sit a vinculi defensore vel a promotore iustitiae, renuntiatio fieri potest, nisi lex aliter caveat, a vinculi defensore vel promotore iustitiae tribunalis appellationis.",
                "canon1636p2_official_renunciation_requires_appellate_office_and_no_exception",
            ),
        }
        for stable_id, (latin, declaration) in expected.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_canon_1637_source_witnesses_have_clause_specific_declarations(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        declarations = {
            "CIC:1637:p1@archive-7eb4bdf06c28": ("Appellatio facta ab actore prodest etiam convento, et vicissim.", "canon1637p1_appellant_appeal_benefits_opposite_party"),
            "CIC:1637:p2@archive-7eb4bdf06c28": ("Si plures sunt conventi vel actores et ab uno vel contra unum tantum ex ipsis sententia impugnetur, impugnatio censetur ab omnibus et contra omnes facta, quoties res petita est individua aut obligatio solidalis.", "canon1637p2_indivisibility_extends_single_party_challenge"),
            "CIC:1637:p3@archive-7eb4bdf06c28": ("Si interponatur ab una parte super aliquo sententiae capite, pars adversa, etsi fatalia appellationis fuerint transacta, potest super aliis capitibus incidenter appellare intra terminum peremptorium quindecim dierum a die, quo ipsi appellatio principalis notificata est.", "canon1637p3_incidental_appeal_accepted_at_fifteenth_day"),
            "CIC:1637:p4@archive-7eb4bdf06c28": ("Nisi aliud constet, appellatio praesumitur facta contra omnia sententiae capita.", "canon1637p4_no_contrary_evidence_presumes_all_sentence_heads"),
        }
        for stable_id, (latin, declaration) in declarations.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_canon_1638_and_1639_source_witnesses_have_declarations(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "CIC:1638:main@archive-7eb4bdf06c28": ("Appellatio exsecutionem sententiae suspendit.", "canon1638_appeal_lodged_suspends_execution"),
            "CIC:1639:p1@archive-7eb4bdf06c28": ("Salvo praescripto can. 1683, in gradu appellationis non potest admitti nova petendi causa, ne per modum quidem utilis cumulationis; ideoque litis contestatio in eo tantum versari potest, ut prior sententia vel confirmetur vel reformetur sive ex toto sive ex parte.", "canon1639p1_new_cause_excluded_without_canon1683_exception"),
            "CIC:1639:p2@archive-7eb4bdf06c28": ("Novae autem probationes admittuntur tantum ad normam can. 1600.", "canon1639p2_new_proof_excluded_without_canon1600_conditions"),
        }
        for stable_id, (latin, declaration) in expected.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_canon_1640_source_witness_has_clause_specific_declaration(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        row = next(r for r in rows if r["stable_id"] == "CIC:1640:main@archive-7eb4bdf06c28")
        self.assertEqual(row["latin_text"], "In gradu appellationis eodem modo, quo in prima instantia, congrua congruis referendo, procedendum est; sed, nisi forte complendae sint probationes, statim post litem ad normam can. 1513, \u00a7 1 et can. 1639, \u00a7 1 contestatam, ad causae discussionem deveniatur et ad sententiam.")
        self.assertIn("canon1640_joined_issue_without_remaining_proofs_proceeds_to_discussion", MODULE.read_text(encoding="utf-8"))
        self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_canon_1641_source_backed_witnesses_are_mapped(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "CIC:1641:main@archive-7eb4bdf06c28": ("Firmo praescripto can. 1643, res iudicata habetur:", "canon1641_main_each_enumerated_ground_establishes_res_iudicata"),
            "CIC:1641:maini1@archive-7eb4bdf06c28": ("si duplex intercesserit inter easdem partes sententia conformis de eodem petito et ex eadem causa petendi;", "canon1641i1_conforming_double_sentence_requires_identity_of_parties_object_and_cause"),
            "CIC:1641:maini2@archive-7eb4bdf06c28": ("si appellatio adversus sententiam non fuerit intra tempus utile proposita;", "canon1641i2_expired_useful_appeal_period_establishes_this_ground"),
            "CIC:1641:maini3@archive-7eb4bdf06c28": ("si, in gradu appellationis, instantia perempta sit vel eidem renuntiatum fuerit; 4 si lata sit sententia definitiva, a qua non datur appellatio ad normam can. 1629.", "canon1641i3_peremption_or_renunciation_closes_appellate_instance"),
        }
        for stable_id, (latin, declaration) in expected.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_canon_1641_item_four_is_recovered_by_unique_pinned_span(self):
        import sys
        sys.path.insert(0, str(ROOT / "tools"))
        from stage4_book4_coverage import exact_span, pinned_page

        sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
        source = next(s for s in sources if s["url"].endswith("cic_liberVII_la.html"))
        corpus = json.loads((ROOT / "data/processed/corpus.json").read_text(encoding="utf-8"))
        canon = next(c for c in corpus["canons"] if int(c["id"]) == 1641)
        latin = "4 si lata sit sententia definitiva, a qua non datur appellatio ad normam can. 1629."
        page = pinned_page(source)
        witness = exact_span(latin, canon["latin"]["source_span"], page, source)

        self.assertEqual(source["sha256"], "7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688")
        self.assertEqual(page.count(latin), 1)
        self.assertIsNotNone(witness)
        self.assertEqual(witness["start"], 76780)
        self.assertEqual(witness["end"], 76863)
        self.assertEqual(witness["clause_text_sha256"], "083a3a5f221b16e7d99e8270ae81df2364a0a87df41f7a0c032b5254b9407b9a")
        self.assertEqual(page[witness["start"]:witness["end"]], latin)
        self.assertIn("canon1641i4_definitive_sentence_without_canon1629_appeal_is_res_iudicata_ground", MODULE.read_text(encoding="utf-8"))

    def test_canon_1642_and_1643_source_witnesses_are_mapped(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "CIC:1642:p1@archive-7eb4bdf06c28": ("Res iudicata firmitate iuris gaudet nec impugnari potest directe, nisi ad normam can. 1645, \u00a7 1.", "canon1642p1_no_direct_challenge_outside_canon1645_route"),
            "CIC:1642:p2@archive-7eb4bdf06c28": ("Eadem facit ius inter partes et dat actionem iudicati atque exceptionem rei iudicatae, quam iudex ex officio quoque declarare potest ad impediendam novam eiusdem causae introductionem.", "canon1642p2_res_iudicata_produces_its_four_procedural_effects"),
            "CIC:1643:main@archive-7eb4bdf06c28": ("Numquam transeunt in rem iudicatam causae de statu personarum, haud exceptis causis de coniugum separatione.", "canon1643_personal_status_cause_never_becomes_res_iudicata"),
        }
        for stable_id, (latin, declaration) in expected.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_canon_1644_source_witnesses_and_deadlines(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "CIC:1644:p1@archive-7eb4bdf06c28": ("Si duplex sententia conformis in causa de statu personarum prolata sit, potest quovis tempore ad tribunal appellationis provocari, novis iisque gravibus probationibus vel argumentis intra peremptorium terminum triginta dierum a proposita impugnatione allatis. Tribunal autem appellationis intra mensem ab exhibitis novis probationibus et argumentis debet decreto statuere utrum nova causae propositio admitti debeat necne.", "canon1644p1_thirtieth_day_is_within_deadline"),
            "CIC:1644:p2@archive-7eb4bdf06c28": ("Provocatio ad superius tribunal ut nova causae propositio obtineatur, exsecutionem sententiae non suspendit, nisi aut lex aliter caveat aut tribunal appellationis ad normam can. 1650, \u00a7 3 suspensionem iubeat.", "canon1644p2_new_proposal_request_alone_does_not_suspend_execution"),
        }
        for stable_id, (latin, declaration) in expected.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")
        self.assertIn("canon1644p1_thirty_first_day_is_outside_deadline", source)
        self.assertIn("canon1644p1_missed_one_month_decision_period_is_noncompliant", source)

    def test_canon_1645_source_witnesses_are_mapped(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "CIC:1645:p1@archive-7eb4bdf06c28": ("Adversus sententiam quae transierit in rem iudicatam, dummodo de eius iniustitia manifesto constet, datur restitutio in integrum.", "canon1645p1_restitution_requires_finality_and_manifest_injustice"),
            "CIC:1645:p2@archive-7eb4bdf06c28": ("De iniustitia autem manifesto constare non censetur, nisi:", "canon1645p2_manifest_injustice_requires_an_enumerated_ground"),
            "CIC:1645:p2i1@archive-7eb4bdf06c28": ("sententia ita probationibus innitatur, quae postea falsae deprehensae sint, ut sine illis probationibus pars sententiae dispositiva non sustineatur;", "canon1645i1_false_proof_alone_is_insufficient"),
            "CIC:1645:p2i2@archive-7eb4bdf06c28": ("postea detecta fuerint documenta, quae facta nova et contrariam decisionem exigentia indubitanter probent;", "canon1645i2_indubitable_new_document_establishes_ground"),
            "CIC:1645:p2i3@archive-7eb4bdf06c28": ("sententia ex dolo partis prolata fuerit in damnum alterius;", "canon1645i3_party_fraud_harming_other_establishes_ground"),
            "CIC:1645:p2i4@archive-7eb4bdf06c28": ("legis non mere processualis praescriptum evidenter neglectum fuerit;", "canon1645i4_clearly_neglected_nonprocedural_law_establishes_ground"),
            "CIC:1645:p2i5@archive-7eb4bdf06c28": ("sententia adversetur praecedenti decisioni, quae in rem iudicatam transierit.", "canon1645i5_conflict_with_earlier_final_judgment_establishes_ground"),
        }
        for stable_id, (latin, declaration) in expected.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertIn(declaration, source)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")

    def test_marriage_jurisdiction_witnesses_are_version_specific(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        checks = {
            1671: {
                "p1": ("Causae matrimoniales baptizatorum iure proprio ad iudicem ecclesiasticum spectant.", "canon1671p1_baptized_marriage_cause_within_ecclesiastical_jurisdiction"),
                "p2": ("Causae de effectibus matrimonii mere civilibus pertinent ad civilem magistratum, nisi ius particulare statuat easdem causas, si incidenter et accessorie agantur, posse a iudice ecclesiastico cognosci ac definiri.", "canon1671p2_particular_law_exception_requires_incidental_accessory_matter"),
            },
            1672: {
                "main": ("In causis de matrimonii nullitate, quae non sint Sedi Apostolicae reservatae, competentia sunt:", "canon1672_main_reserved_case_not_within_local_forum_rule"),
                "maini1": ("tribunal loci in quo matrimonium celebratum est;", "canon1672i1_place_of_celebration_is_competent_basis"),
                "maini2": ("tribunal loci in quo alterutra vel utraque pars domicilium vel quasi-domicilium habet;", "canon1672i2_party_domicile_is_competent_basis"),
                "maini3": ("tribunal loci in quo de facto colligendae sunt pleraeque probationes.", "canon1672i3_majority_of_proofs_location_is_competent_basis"),
            },
        }
        for canon, clauses in checks.items():
            for clause, (latin, declaration) in clauses.items():
                archive_id = f"CIC:{canon}:{clause}@archive-7eb4bdf06c28"
                amendment_id = f"CIC:{canon}:{clause}@CIC:{canon}:whole:mitis_iudex_2015"
                archive, amendment = by_id[archive_id], by_id[amendment_id]
                self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
                self.assertEqual(amendment["version_track"], "registered_amendment_witness")
                archive_latin = ". " + latin if canon == 1672 and clause == "main" else latin
                self.assertEqual(archive["latin_text"], archive_latin)
                self.assertEqual(amendment["latin_text"], latin)
                self.assertIn(declaration, source)

    def test_canon_1673_source_witnesses_are_version_specific(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        archive_specs = {
            "p1": ("In unaquaque dioecesi iudex primae instantiae pro causis nullitatis matrimonii iure expresse non exceptis est Episcopus dioecesanus, qui iudicialem potestatem exercere potest per se ipse vel per alios, ad normam iuris.", "canon1673p1_excepted_cause_not_under_ordinary_bishop_route"),
            "p2": ("Episcopus pro sua dioecesi tribunal dioecesanum constituat pro causis nullitatis matrimonii, salva facultate ipsius Episcopi accedendi ad aliud dioecesanum vel interdioecesanum vicinius tribunal.", "canon1673p2_local_or_nearby_tribunal_satisfies_arrangement"),
            "p3": ("Causae de matrimonii nullitate collegio trium iudicum reservantur. Eidem praeesse debet iudex clericus, reliqui iudices etiam laici esse possunt.", "canon1673p3_three_judges_and_clerical_presider_required"),
            "p4": ("Episcopus Moderator, si tribunal collegiale constitui nequeat in dioecesi vel in viciniore tribunali ad normam \u00a7 2 electo, causas unico iudici clerico committat qui, ubi fieri possit, duos assessores probatae vitae, peritos in scientiis iuridicis vel humanis, ab Episcopo ad hoc munus approbatos, sibi asciscat; eidem iudici unico, nisi aliud constet, ea competunt quae collegio, praesidi vel ponenti tribuuntur.", "canon1673p4_single_judge_requires_both_collegial_routes_unavailable"),
            "p5": ("Tribunal secundae instantiae ad validitatem semper collegiale esse debet, iuxta praescriptum praecedentis \u00a7 3.", "canon1673p5_second_instance_must_be_three_judge_collegial"),
            "p6": ("A tribunali primae instantiae appellatur ad tribunal metropolitanum secundae instantiae, salvis praescriptis cann. 1438-1439 et 1444.", "canon1673p6_appeal_needs_metropolitan_or_canonical_exception"),
        }
        for clause, (latin, declaration) in archive_specs.items():
            aid = f"CIC:1673:{clause}@archive-7eb4bdf06c28"
            self.assertEqual(by_id[aid]["latin_text"], latin)
            self.assertEqual(by_id[aid]["version_track"], "pinned_archive_page_witness")
            self.assertIn(declaration, source)
            if clause in {"p1", "p2", "p4"}:
                rid = f"CIC:1673:{clause}@CIC:1673:whole:mitis_iudex_2015"
                self.assertEqual(by_id[rid]["latin_text"], latin)
                self.assertEqual(by_id[rid]["version_track"], "registered_amendment_witness")

    def test_canon_1674_archive_and_2015_witnesses_are_distinct(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "p1": ("Habiles sunt ad matrimonium impugnandum:", "marriageChallengeStanding"),
            "p1i1": ("coniuges;", "canon1674p1_spouse_has_challenge_standing"),
            "p1i2": ("promotor iustitiae, cum nullitas iam divulgata est, si matrimonium convalidari nequeat aut non expediat.", "canon1674p1i2_promoter_requires_publicity_and_no_suitable_convalidation"),
            "p2": ("Matrimonium quod, utroque coniuge vivente, non fuit accusatum, post mortem alterutrius vel utriusque coniugis accusari non potest, nisi quaestio de validitate sit praeiudicialis ad aliam solvendam controversiam sive in foro canonico sive in foro civili.", "canon1674p2_postdeath_nonprejudicial_case_barred"),
            "p3": ("Si autem coniux moriatur pendente causa, servetur can. 1518.", "canon1674p3_pending_case_suspends_until_successor_resumes"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1674:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:1674:{clause}@CIC:1674:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], latin)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)

    def test_canon_1675_available_main_witness_and_archive_gaps(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        main = by_id["CIC:1675:main@archive-7eb4bdf06c28"]
        self.assertEqual(main["latin_text"], "Iudex, antequam causam acceptet, certior fieri debet matrimonium irreparabiliter pessum ivisse, ita ut coniugalis convictus restitui nequeat.")
        self.assertIn("canon1675_acceptance_requires_irreparable_breakdown_and_no_restoration", MODULE.read_text(encoding="utf-8"))
        self.assertEqual(by_id["CIC:1675:p1@archive-unspanned"]["latin_text"], None)
        self.assertEqual(by_id["CIC:1675:p2@archive-unspanned"]["latin_text"], None)

    def test_canon_1676_archive_and_2015_witnesses_are_distinct(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "p1": ("Recepto libello, Vicarius iudicialis si aestimet eum aliquo fundamento niti, eum admittat et, decreto ad calcem ipsius libelli apposito, praecipiat ut exemplar notificetur defensori vinculi et, nisi libellus ab utraque parte subscriptus fuerit, parti conventae, eidem dato termino quindecim dierum ad suam mentem de petitione aperiendam.", "canon1676p1_unsigned_respondent_requires_notice_and_fifteen_days"),
            "p2": ("Praefato termino transacto, altera parte, si et quatenus, iterum monita ad suam mentem ostendendam, audito vinculi defensore, Vicarius iudicialis suo decreto dubii formulam determinet et decernat utrum causa processu ordinario an processu breviore ad mentem cann. 1683-1687 pertractanda sit. Quod decretum partibus et vinculi defensori statim notificetur.", "canon1676p2_route_selection_requires_elapsed_time_and_defender_hearing"),
            "p3": ("Si causa ordinario processu tractanda est, Vicarius iudicialis, eodem decreto, constitutionem iudicum collegii vel iudicis unici cum duobus assessoribus iuxta can. 1673, \u00a7 4 disponat.", "canon1676p3_ordinary_route_requires_panel_or_canon1673_single_judge_fallback"),
            "p4": ("Si autem processus brevior statutus est, Vicarius iudicialis agat ad normam can. 1685.", "canon1676p4_brief_route_requires_canon1685_instruction"),
            "p5": ("Formula dubii determinare debet quo capite vel quibus capitibus nuptiarum validitas impugnetur.", "canon1676p5_empty_issue_formula_invalid"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1676:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:1676:{clause}@CIC:1676:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], latin)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)

    def test_canon_1677_available_access_witnesses_are_versioned(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "p1": ("Defensori vinculi, partium patronis et, si in iudicio sit, etiam promotori iustitiae ius est:", "canon1677p1_authorized_official_or_advocate_may_attend_unless_canon1559_excludes"),
            "p1i1": ("examini partium, testium et peritorum adesse, salvo praescripto can. 1559;", "canon1677p1i1_canon1559_restriction_overrides_attendance_right"),
            "p1i2": ("acta iudicialia, etsi nondum publicata, invisere et documenta a partibus producta recognoscere.", "canon1677p1i2_unpublished_acts_and_party_documents_remain_inspectable"),
            "p2": ("Examini, de quo in \u00a7 1, n. 1, partes assistere nequeunt.", "canon1677p2_parties_cannot_attend_witness_examination"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1677:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:1677:{clause}@CIC:1677:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], latin)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)
        self.assertIsNone(by_id["CIC:1677:p3@archive-unspanned"]["latin_text"])
        self.assertIsNone(by_id["CIC:1677:p4@archive-unspanned"]["latin_text"])

    def test_canon_1678_evidence_witnesses_are_versioned(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "p1": ("In causis de matrimonii nullitate, confessio iudicialis et partium declarationes, testibus forte de ipsarum partium credibilitate sustentae, vim plenae probationis habere possunt, a iudice aestimandam perpensis omnibus indiciis et adminiculis, nisi alia accedant elementa quae eas infirment.", "canon1678p1_contrary_elements_prevent_full_proof_weight"),
            "p2": ("In iisdem causis, depositio unius testis plenam fidem facere potest, si agatur de teste qualificato qui deponat de rebus ex officio gestis, aut rerum et personarum adiuncta id suadeant.", "canon1678p2_unqualified_witness_without_supporting_circumstances_insufficient"),
            "p3": ("In causis de impotentia vel de consensus defectu propter mentis morbum vel anomaliam naturae psychicae iudex unius periti vel plurium opera utatur, nisi ex adiunctis inutilis evidenter appareat; in ceteris causis servetur praescriptum can. 1574.", "canon1678p3_targeted_cause_requires_expert_unless_evidently_useless"),
            "p4": ("Quoties in instructione causae dubium valde probabile emerserit de non secuta matrimonii consummatione, tribunal potest, auditis partibus, causam nullitatis suspendere, instructionem complere pro dispensatione super rato, ac tandem acta transmittere ad Sedem Apostolicam una cum petitione dispensationis ab alterutro vel utroque coniuge et cum voto tribunalis et Episcopi.", "canon1678p4_suspension_route_requires_high_probability_and_hearing"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1678:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:1678:{clause}@CIC:1678:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], latin)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)

    def test_canon_1679_and_1680_archive_and_2015_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        cases = {
            (1679, "main"): ("Sententia, quae matrimonii nullitatem primum declaravit, elapsis terminis a cann. 1630-1633 ordinatis, fit exsecutiva.", "canon1679_first_nullity_sentence_executable_after_appeal_periods"),
            (1680, "p1"): ("Integrum manet parti, quae se gravatam putet, itemque promotori iustitiae et defensori vinculi querelam nullitatis sententiae vel appellationem contra eandem sententiam interponere ad mentem cann. 1619-1640.", "canon1680p1_aggrieved_party_retains_review_route"),
            (1680, "p2"): ("Terminis iure statutis ad appellationem eiusque prosecutionem elapsis atque actis iudicialibus a tribunali superioris instantiae receptis, constituatur collegium iudicum, designetur vinculi defensor et partes moneantur ut animadversiones, intra terminum praestitutum, proponant; quo termino transacto, si appellatio mere dilatoria evidenter appareat, tribunal collegiale, suo decreto, sententiam prioris instantiae confirmet.", "canon1680p2_dilatory_confirmation_requires_all_screening_prerequisites"),
            (1680, "p3"): ("Si appellatio admissa est, eodem modo quo in prima instantia, congrua congruis referendo, procedendum est.", "canon1680p3_admitted_appeal_requires_adapted_first_instance_procedure"),
            (1680, "p4"): ("Si in gradu appellationis novum nullitatis matrimonii caput afferatur, tribunal potest, tamquam in prima instantia, illud admittere et de eo iudicare.", "canon1680p4_tribunal_can_admit_a_new_nullity_head_on_appeal"),
        }
        for (canon, clause), (latin, declaration) in cases.items():
            aid = f"CIC:{canon}:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:{canon}:{clause}@CIC:{canon}:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            expected_archive = ". " + latin if canon in {1679} else latin
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], expected_archive)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)

    def test_canon_1681_and_1682_archive_and_2015_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            (1681, "main"): ("Si sententia exsecutiva prolata sit, potest quovis tempore ad tribunal tertii gradus pro nova causae propositione ad normam can. 1644 provocari, novis iisque gravibus probationibus vel argumentis intra peremptorium terminum triginta dierum a proposita impugnatione allatis.", "canon1681_thirty_first_day_is_outside_peremptory_window"),
            (1682, "p1"): ("Postquam sententia, quae matrimonii nullitatem declaraverit, facta est exsecutiva, partes quarum matrimonium declaratum est nullum, possunt novas nuptias contrahere, nisi vetito ipsi sententiae apposito vel ab Ordinario loci statuto id prohibeatur.", "canon1682p1_executability_and_absence_of_prohibition_allow_new_marriage"),
            (1682, "p2"): ("Statim ac sententia facta est exsecutiva, Vicarius iudicialis debet eandem notificare Ordinario loci in quo matrimonium celebratum est. Is autem curare debet ut quam primum de decreta nullitate matrimonii et de vetitis forte statutis in matrimoniorum et baptizatorum libris mentio fiat.", "canon1682p2_executable_sentence_requires_local_ordinary_notification_and_both_annotations"),
        }
        for (canon, clause), (latin, declaration) in expected.items():
            aid = f"CIC:{canon}:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:{canon}:{clause}@CIC:{canon}:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            expected_archive = ". " + latin if canon in {1681} else latin
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], expected_archive)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)

    def test_canon_1683_brief_process_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "main": ("Ipsi Episcopo dioecesano competit iudicare causas de matrimonii nullitate processu breviore quoties:", "canon1683_main_brief_route_requires_bishop_and_both_conditions"),
            "maini1": ("petitio ab utroque coniuge vel ab alterutro, altero consentiente, proponatur;", "canon1683i1_other_spouse_consent_or_joint_petition_required"),
            "maini2": ("recurrant rerum personarumque adiuncta, testimoniis vel instrumentis suffulta, quae accuratiorem disquisitionem aut investigationem non exigant, et nullitatem manifestam reddant.", "canon1683i2_brief_route_needs_supported_manifest_facts_without_detailed_investigation"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1683:{clause}@archive-7eb4bdf06c28"
            archive = by_id[aid]
            archive_latin = ". " + latin if clause == "main" else latin
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(archive["latin_text"], archive_latin)
            self.assertIn(declaration, source)
        replacement = by_id["CIC:1683:main@CIC:1683:whole:mitis_iudex_2015"]
        self.assertEqual(replacement["version_track"], "registered_amendment_witness")
        self.assertEqual(replacement["latin_text"], expected["main"][0])

    def test_canon_1684_source_backed_libellus_witnesses_and_gaps(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "main": ("Libellus quo processus brevior introducitur, praeter ea quae in can. 1504 recensentur, debet:", "canon1684_main_brief_libellus_requires_canon1504_and_each_added_item"),
            "maini1": ("facta quibus petitio innititur breviter, integre et perspicue exponere;", "canon1684i1_unclear_or_incomplete_facts_block_brief_petition"),
            "maini2": ("probationes, quae statim a iudice colligi possint, indicare;", "canon1684i2_no_immediately_collectible_evidence_indicated_blocks_brief_petition"),
            "maini3": ("documenta quibus petitio innititur in adnexo exhibere.", "canon1684i3_unattached_supporting_documents_block_brief_petition"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1684:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:1684:{clause}@CIC:1684:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], latin)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)
        self.assertIsNone(by_id["CIC:1684:p1@archive-unspanned"]["latin_text"])
        self.assertIsNone(by_id["CIC:1684:p2@archive-unspanned"]["latin_text"])

    def test_canon_1685_through_1687_source_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            (1685, "main"): ("Vicarius iudicialis, eodem decreto quo dubii formulam determinat, instructore et assessore nominatis, ad sessionem non ultra triginta dies iuxta can. 1686 celebrandam omnes citet qui in ea interesse debent.", "canon1685_session_must_be_within_thirty_days"),
            (1686, "main"): ("Instructor una sessione, quatenus fieri possit, probationes colligat et terminum quindecim dierum statuat ad animadversiones pro vinculo et defensiones pro partibus, si quae habeantur, exhibendas.", "canon1686_fifteen_day_observations_period_required"),
            (1687, "p1"): ("Actis receptis, Episcopus dioecesanus, collatis consiliis cum instructore et assessore, perpensisque animadversionibus defensoris vinculi et, si quae habeantur, defensionibus partium, si moralem certitudinem de matrimonii nullitate adipiscitur, sententiam ferat. Secus causam ad ordinarium tramitem remittat.", "canon1687p1_moral_certainty_after_required_review_permits_sentence"),
            (1687, "p2"): ("Integer sententiae textus, motivis expressis, quam citius partibus notificetur.", "canon1687p2_all_sentence_reasons_and_prompt_notice_required"),
            (1687, "p3"): ("Adversus sententiam Episcopi appellatio datur ad Metropolitam vel ad Rotam Romanam; si autem sententia ab ipso Metropolita lata sit, appellatio datur ad antiquiorem suffraganeum; et adversus sententiam alius Episcopi qui auctoritatem superiorem infra Romanum Pontificem non habet, appellatio datur ad Episcopum ab eodem stabiliter selectum.", "canon1687p3_diocesan_bishop_appeal_routes"),
            (1687, "p4"): ("Si appellatio mere dilatoria evidenter appareat, Metropolita vel Episcopus de quo in \u00a7 3, vel Decanus Rotae Romanae, eam a limine decreto suo reiciat; si autem admissa fuerit, causa ad ordinarium tramitem in altero gradu remittatur.", "canon1687p4_non_dilatory_appeal_cannot_use_dilatory_threshold_rejection"),
        }
        for (canon, clause), (latin, declaration) in expected.items():
            aid = f"CIC:{canon}:{clause}@archive-7eb4bdf06c28"
            archive = by_id[aid]
            archive_latin = ". " + latin if canon in {1685, 1686} else latin
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(archive["latin_text"], archive_latin)
            self.assertIn(declaration, source)
            if canon == 1687 and clause in {"p2", "p3", "p4"}:
                rid = f"CIC:1687:{clause}@CIC:1687:whole:mitis_iudex_2015"
                self.assertEqual(by_id[rid]["version_track"], "registered_amendment_witness")
                self.assertEqual(by_id[rid]["latin_text"], latin)

    def test_canon_1670_and_1688_source_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        c1670 = by_id["CIC:1670:main@archive-7eb4bdf06c28"]
        self.assertEqual(c1670["latin_text"], "In ceteris quae ad rationem procedendi attinent, serventur praescripta canonum de iudicio contentioso ordinario. Tribunal autem potest suo decreto, motivis praedito, normis processualibus, quae non sint ad validitatem statutae, derogare, ut celeritati, salva iustitia, consulat.")
        self.assertIn("canon1670_derogation_requires_motivation_speed_and_justice", source)
        expected = "Recepta petitione ad normam can. 1676 proposita, Episcopus dioecesanus vel Vicarius iudicialis vel Iudex designatus potest, praetermissis sollemnitatibus ordinarii processus sed citatis partibus et cum interventu defensoris vinculi, matrimonii nullitatem sententia declarare, si ex documento, quod nulli contradictioni vel exceptioni sit obnoxium, certo constet de exsistentia impedimenti dirimentis vel de defectu legitimae formae, dummodo pari certitudine pateat dispensationem datam non esse, aut de defectu validi mandati procuratoris."
        for stable_id in ("CIC:1688:main@archive-7eb4bdf06c28", "CIC:1688:main@CIC:1688:whole:mitis_iudex_2015"):
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], (". " + expected) if "@archive" in stable_id else expected)
            self.assertIn("canon1688_documentary_sentence_requires_certain_documentary_basis_and_hearing", source)

    def test_canon_1689_archive_and_2015_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            "p1": ("Adversus hanc declarationem defensor vinculi, si prudenter existimaverit vel vitia de quibus in can. 1688 vel dispensationis defectum non esse certa, appellare debet ad iudicem secundae instantiae, ad quem acta sunt transmittenda quique scripto monendus est agi de processu documentali.", "canon1689p1_required_defender_appeal_transmits_record_and_notifies_route"),
            "p2": ("Integrum manet parti, quae se gravatam putet, ius appellandi.", "canon1689p2_aggrieved_party_retains_appeal_right"),
        }
        for clause, (latin, declaration) in expected.items():
            aid = f"CIC:1689:{clause}@archive-7eb4bdf06c28"
            rid = f"CIC:1689:{clause}@CIC:1689:whole:mitis_iudex_2015"
            archive, amendment = by_id[aid], by_id[rid]
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(amendment["version_track"], "registered_amendment_witness")
            self.assertEqual(archive["latin_text"], latin)
            self.assertEqual(amendment["latin_text"], latin)
            self.assertIn(declaration, source)

    def test_canon_1690_and_1691_source_witnesses(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        expected = {
            (1690, "main"): ("Iudex alterius instantiae, cum interventu defensoris vinculi et auditis partibus, decernet eodem modo, de quo in can. 1688, utrum sententia sit confirmanda, an potius procedendum in causa sit iuxta ordinarium tramitem iuris; quo in casu eam remittit ad tribunal primae instantiae.", "canon1690_confirmation_requires_defender_and_party_hearing"),
            (1691, "p1"): ("In sententia partes moneantur de obligationibus moralibus vel etiam civilibus, quibus forte teneantur, altera erga alteram et erga prolem, ad sustentationem et educationem praestandam.", "canon1691p1_existing_support_duties_must_be_included_in_admonition"),
            (1691, "p2"): ("Causae ad matrimonii nullitatem declarandam, processu contentioso orali, de quo in cann. 1656-1670, tractari nequeunt.", "canon1691p2_nullity_case_excludes_oral_contentious_procedure"),
            (1691, "p3"): ("In ceteris quae ad rationem procedendi attinent, applicandi sunt, nisi rei natura obstet, canones de iudiciis in genere et de iudicio contentioso ordinario, servatis specialibus normis circa causas de statu personarum et causas ad bonum publicum spectantes.", "canon1691p3_permitted_supplementation_respects_special_norms"),
        }
        for (canon, clause), (latin, declaration) in expected.items():
            aid = f"CIC:{canon}:{clause}@archive-7eb4bdf06c28"
            archive = by_id[aid]
            archive_latin = ". " + latin if canon == 1690 else latin
            self.assertEqual(archive["version_track"], "pinned_archive_page_witness")
            self.assertEqual(archive["latin_text"], archive_latin)
            self.assertIn(declaration, source)
            if (canon, clause) in {(1691, "p1"), (1691, "p3")}:
                rid = f"CIC:{canon}:{clause}@CIC:{canon}:whole:mitis_iudex_2015"
                self.assertEqual(by_id[rid]["version_track"], "registered_amendment_witness")
                self.assertEqual(by_id[rid]["latin_text"], latin)

    def test_module_has_no_holes_or_local_axioms(self):
        source = MODULE.read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"(?im)^\s*(sorry|admit|axiom)\b", source))

    def test_six_unspanned_rows_remain_blocked_after_transfer(self):
        assignment = json.loads((ROOT / "review/stage4/book7-parallel/book7-agent-1.json").read_text(encoding="utf-8"))
        ids = set(assignment["stable_ids"])
        blockers = {
            "CIC:1675:p1@archive-unspanned",
            "CIC:1675:p2@archive-unspanned", "CIC:1677:p3@archive-unspanned",
            "CIC:1677:p4@archive-unspanned", "CIC:1684:p1@archive-unspanned",
            "CIC:1684:p2@archive-unspanned",
        }
        self.assertTrue(blockers <= ids)

if __name__ == "__main__":
    unittest.main()
