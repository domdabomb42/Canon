import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INVENTORY = ROOT / "review/stage4/book7-parallel/master-inventory.json"
MODULE = ROOT / "CanonLaw/BookVII/Parallel/Agent3Transfer.lean"

DECLARATIONS = {
    "CIC:1693:p1@archive-7eb4bdf06c28": ("canon1693p1_no_ordinary_request_requires_oral_process", "Nisi qua pars vel promotor iustitiae processum contentiosum ordinarium petant, processus contentiosus oralis adhibeatur."),
    "CIC:1693:p2@archive-7eb4bdf06c28": ("canon1693p2_both_predicates_trigger_1682_route", "Si processus contentiosus ordinarius adhibitus sit et appellatio proponatur, tribunal secundi gradus ad normam can. 1682, § 2 procedat, servatis servandis."),
    "CIC:1694:main@archive-7eb4bdf06c28": ("canon1694_no_forum_outside_1673", "Quod attinet ad tribunalis competentiam, serventur praescripta can. 1673."),
    "CIC:1695:main@archive-7eb4bdf06c28": ("canon1695_required_before_acceptance", "Iudex, antequam causam acceptet et quotiescumque spem boni exitus perspicit, pastoralia media adhibeat, ut coniuges concilientur et ad coniugalem convictum restaurandum inducantur."),
    "CIC:1696:main@archive-7eb4bdf06c28": ("canon1696_absent_promoter_makes_proceeding_noncompliant", "Causae de coniugum separatione ad publicum quoque bonum spectant; ideoque iis interesse semper debet promotor iustitiae, ad normam can. 1433."),
    "CIC:1697:main@archive-7eb4bdf06c28": ("canon1697_either_spouse_may_petition_without_consent", "Soli coniuges, vel alteruter, quamvis altero invito, ius habent petendi gratiam dispensationis super matrimonio rato et non consummato."),
    "CIC:1698:p1@archive-7eb4bdf06c28": ("canon1698p1_other_authority_lacks_cognizance", "Una Sedes Apostolica cognoscit de facto inconsummationis matrimonii et de exsistentia iustae causae ad dispensationem concedendam."),
    "CIC:1698:p2@archive-7eb4bdf06c28": ("canon1698p2_only_roman_pontiff_may_grant", "Dispensatio vero ab uno Romano Pontifice conceditur."),
    "CIC:1707:p1@archive-7eb4bdf06c28": ("canon1707p1_no_document_needs_bishop_declaration", "Quoties coniugis mors authentico documento ecclesiastico vel civili comprobari nequit, alter coniux a vinculo matrimonii solutus non habeatur, nisi post declarationem de morte praesumpta ab Episcopo dioecesano prolatam."),
    "CIC:1707:p3@archive-7eb4bdf06c28": ("canon1707p3_uncertain_complex_case_requires_consultation", "In casibus incertis et implexis Episcopus Sedem Apostolicam consulat."),
    "CIC:1708:main@archive-7eb4bdf06c28": ("canon1708_ordinary_needs_subject_or_ordination_link", "Validitatem sacrae ordinationis ius habent accusandi sive ipse clericus sive Ordinarius, cui clericus subest vel in cuius dioecesi ordinatus est."),
    "CIC:1709:p1@archive-7eb4bdf06c28": ("canon1709_wrong_recipient_does_not_satisfy_referral", "Libellus mitti debet ad competentem Congregationem, quae decernet utrum causa ab ipsa Curiae Romanae Congregatione an a tribunali ab ea designato sit agenda."),
    "CIC:1709:p2@archive-7eb4bdf06c28": ("canon1709p2_filing_prohibits_exercise", "Misso libello, clericus ordines exercere ipso iure vetatur."),
    "CIC:1710:main@archive-7eb4bdf06c28": ("canon1710_remittance_without_obstacle_uses_supplementary_rules", "Si Congregatio causam ad tribunal remiserit, serventur, nisi rei natura obstet, canones de iudiciis in genere et de iudicio contentioso ordinario, salvis praescriptis huius tituli."),
    "CIC:1711:main@archive-7eb4bdf06c28": ("canon1711_equal_profile_complies", "In his causis defensor vinculi iisdem gaudet iuribus iisdemque tenetur officiis, quibus defensor vinculi matrimonialis."),
    "CIC:1712:main@archive-7eb4bdf06c28": ("canon1712_second_confirmation_triggers_both_effects", "Post secundam sententiam, quae nullitatem sacrae ordinationis confirmavit, clericus omnia iura statui clericali propria amittit et ab omnibus obligationibus liberatur."),
    "CIC:1713:main@archive-7eb4bdf06c28": ("canon1713_settlement_route_available", "Ad evitandas iudiciales contentiones transactio seu reconciliatio utiliter adhibetur, aut controversia iudicio unius vel plurium arbitrorum committi potest."),
    "CIC:1714:main@archive-7eb4bdf06c28": ("canon1714_party_choice_has_priority", "De transactione, de compromisso, deque iudicio arbitrali serventur normae a partibus selectae vel, si partes nullas selegerint, lex ab Episcoporum conferentia lata, si qua sit, vel lex civilis vigens in loco ubi conventio initur."),
    "CIC:1715:p1@archive-7eb4bdf06c28": ("canon1715p1_restricted_subjects_bar_valid_transaction", "Nequit transactio aut compromissum valide fieri circa ea quae ad bonum publicum pertinent, aliaque de quibus libere disponere partes non possunt."),
    "CIC:1715:p2@archive-7eb4bdf06c28": ("canon1715p2_required_only_when_goods_and_matter_trigger", "Si agitur de bonis ecclesiasticis temporalibus, serventur, quoties materia id postulat, sollemnitates iure statutae pro rerum ecclesiasticarum alienatione."),
}


class Agent3TransferTests(unittest.TestCase):
    def test_all_twenty_assigned_source_witnesses_have_distinct_stable_ids_and_proofs(self):
        rows = json.loads(INVENTORY.read_text(encoding="utf-8"))["clauses"]
        by_id = {row["stable_id"]: row for row in rows}
        source = MODULE.read_text(encoding="utf-8")
        self.assertEqual(len(DECLARATIONS), 20)
        for stable_id, (declaration, latin) in DECLARATIONS.items():
            row = by_id[stable_id]
            self.assertEqual(row["latin_text"], latin)
            self.assertEqual(row["source_reference"]["source_transcription_status"], "exact_clause_span_hash_verified")
            self.assertIn(declaration, source)
            self.assertIn(stable_id, source)
            self.assertEqual(row["version_track"], "pinned_archive_page_witness")
        self.assertIn("canon1709_competent_congregation_selects_one_of_two_forums", source)
        self.assertIn("canon1709_no_referral_yields_no_forum_selection", source)

    def test_no_admitted_holes_or_local_axioms(self):
        source = MODULE.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"\b(sorry|admit|axiom)\b")

    def test_transferred_work_does_not_edit_coordinator_or_agent4_modules(self):
        source = MODULE.read_text(encoding="utf-8")
        self.assertNotIn("CanonLaw.BookVII.Canon1693", source)
        self.assertIsNone(re.search(r"^import CanonLaw\.BookVII\.Canon17(?:0[0-9]|1[0-5])$", source, re.MULTILINE))


if __name__ == "__main__":
    unittest.main()
