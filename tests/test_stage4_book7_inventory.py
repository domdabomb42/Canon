import json
import re
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import digest, pinned_page, read
from book7_1983_aas_witnesses import CLAUSES, SOURCE_SHA256, build_1983_witnesses


def test_book7_inventory_has_all_canons_and_separate_2015_witnesses():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    rows = data["provisions"]
    archive = [r for r in rows if r["version_track"] == "pinned_archive_page_witness"]
    reform = [r for r in rows if r["version_track"] == "registered_amendment_witness"]
    assert {r["canon"] for r in archive} == set(range(1400, 1753))
    assert len(archive) == 727
    assert len(reform) == 59
    assert all("mitis_iudex_2015" in r["source_version"]["id"] for r in reform)
    assert all(r["source_version"]["effective_date"] == "2015-12-08" for r in reform)
    assert not any(r["stable_id"].endswith("@archive") for r in rows)


def test_archive_english_that_reflects_earlier_mitis_iudex_wording_is_not_paired():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    rows = data["provisions"]
    expected = {(1679, "main"), (1681, "main"), (1682, "p1"), (1682, "p2"), (1686, "main")}
    archive = {
        (row["canon"], row["clause"]): row for row in rows
        if row["version_track"] == "pinned_archive_page_witness"
    }
    registered = {
        row["canon"]: row for row in rows
        if row["version_track"] == "registered_amendment_witness"
    }
    for key in expected:
        row = archive[key]
        assert row["english_text"] is None
        assert row["translation_witness"] is None
        assert row["english_earlier_wording"]
        assert row["earlier_translation_witness"]
        assert row["english_language_status"] == "earlier_wording_not_aligned_to_current_latin"
        assert row["alignment_status"] == "archive_English_earlier_wording;_see_registered_current_version_translation"
        assert row["current_translation_version"] == registered[key[0]]["source_version"]["id"]
        assert registered[key[0]]["english_text"]


def test_canon1400p1_headnote_maps_both_enumerated_trial_object_classes():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    row = next(r for r in data["provisions"] if r["canon"] == 1400 and r["clause"] == "p1"
               and r["version_track"] == "pinned_archive_page_witness")
    assert "canon1400p1i1_right_and_juridic_fact_have_distinct_scope" in row["proved_theorem_declarations"]
    assert "canon1400p1i2_delict_jurisdiction_requires_penalty_object" in row["proved_theorem_declarations"]
    assert "not as an independent object category" in row["source_context_note"]


def test_canon1572_lead_in_requires_testimonial_letters_when_needed():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    row = next(r for r in data["provisions"] if r["canon"] == 1572 and
               r["clause"] == "maini1" and
               r["version_track"] == "pinned_archive_page_witness")
    context_data = json.loads(
        (ROOT / "research/remediation/fragment-context-review.json").read_text(encoding="utf-8"))
    context = next(r for r in context_data["records"]
                   if r["stable_id"] == "CIC:1572:maini1@archive-7eb4bdf06c28")
    assert "requisitis, si opus sit, testimonialibus litteris" in context["context_text"]
    assert "WitnessCredibilityFactors" in row["lean_declarations"]
    assert "credibilityAssessmentComplete" in row["lean_declarations"]
    assert "canon1572_complete_credibility_review_checks_all_factors" in row["proved_theorem_declarations"]
    module = (ROOT / "CanonLaw/BookVII/ProceduralRules.lean").read_text(encoding="utf-8")
    assert "testimonialLettersNeeded" in module
    assert "testimonialLettersObtained" in module
    assert "!f.testimonialLettersNeeded || f.testimonialLettersObtained" in module


def test_canon1445p1i1_maps_to_its_specific_signatura_route():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    row = next(r for r in data["provisions"] if r["canon"] == 1445 and
               r["clause"] == "p1i1" and
               r["version_track"] == "pinned_archive_page_witness")
    assert row["proved_theorem_declarations"] == [
        "canon1445p1i1_signatura_route_is_limited_to_rota_sentence_recourses"]
    assert "canon1445p1_signatura_competence_is_source_enumerated" not in row["proved_theorem_declarations"]


def test_canon1572_item3_and_item4_have_disjoint_exact_source_spans():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    rows = {row["clause"]: row for row in data["provisions"] if row["canon"] == 1572}
    item3 = rows["maini3"]
    item4 = rows["maini4"]

    assert item3["latin_text"] == "utrum testis constans sit et firmiter sibi cohaereat, an varius, incertus vel vacillans;"
    assert item4["latin_text"].startswith("4 utrum testimonii contestes habeat,")
    assert item3["source_witness"]["start"] == 53892
    assert item3["source_witness"]["end"] == 53980
    assert item3["source_witness"]["clause_text_sha256"] == "1f8e293dc7bae3a68b35183a3a67788eb9c56d3e0adedd6835dd57a3239928eb"
    assert item3["source_witness"]["end"] < item4["source_witness"]["start"]
    assert "testimonii contestes" not in item3["latin_text"]


def test_clause_spans_are_exact_and_mapped_theorems_exist():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    modules = {module for row in data["provisions"] for module in row.get("mapping_modules", [])}
    modules.update(row["lean_module"] for row in data["provisions"]
                   if row["proved_theorem_declarations"] and row.get("lean_module"))
    source = "\n".join((ROOT / path).read_text(encoding="utf-8") for path in modules)
    declarations = set(re.findall(r"^[ \t]*(?:theorem|lemma)[ \t]+([\w'!?]+)", source, re.M))
    rows = data["provisions"]
    sources = {item["url"]: item for item in read("data/processed/sources.json")}
    pages = {}
    for row in rows:
        for name in row["proved_theorem_declarations"]:
            assert name in declarations
        witness = row.get("source_witness")
        if witness and row["version_track"] == "pinned_archive_page_witness":
            assert witness["start"] < witness["end"]
            assert witness["source_sha256"] == witness["source_lock_sha256"]
            url = witness["source_url"]
            if witness["coordinate"] == "normalized_concatenated_page_text":
                assert url == "https://press.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf"
                continue
            if url not in pages:
                pages[url] = pinned_page(sources[url])
            exact_text = pages[url][witness["start"]:witness["end"]]
            assert exact_text == row["latin_text"]
            assert digest(exact_text) == witness["clause_text_sha256"]
    completed = [r for r in rows if r["mathematical_formalization"] == "complete"]
    archive_complete = [r for r in completed if r["version_track"] == "pinned_archive_page_witness"]
    reform_complete = [r for r in completed if r["version_track"] == "registered_amendment_witness"]
    assert {(r["canon"], r["clause"]) for r in archive_complete} >= {
        (1400, "p2"), (1401, "maini1"), (1401, "maini2"), (1404, "main"),
        (1405, "p2"), (1406, "p1"), (1410, "main"), (1412, "main"), (1414, "main"),
        (1415, "main"), (1417, "p2"), (1419, "p1"), (1421, "p2"), (1422, "main"),
        (1425, "p1"), (1426, "p1"), (1430, "main"), (1431, "p2"), (1433, "main"),
        (1437, "p1"), (1438, "maini1"), (1440, "main"), (1444, "p1i1"),
        (1444, "p1i2"), (1446, "p3"), (1447, "main"), (1448, "p1"), (1450, "main"),
        (1451, "p2"), (1452, "p1"), (1453, "main"), (1455, "p1"), (1456, "main"),
        (1458, "main"), (1460, "p3"), (1461, "main"), (1462, "p1"), (1463, "p1"),
        (1464, "main"), (1465, "p1"), (1466, "main"), (1467, "main"),
        (1470, "p1"), (1471, "main"), (1472, "p2"), (1473, "main"),
        (1474, "p1"), (1475, "p2"), (1476, "main"), (1477, "main"),
        (1478, "p1"), (1480, "p1"), (1481, "p2"), (1482, "p1"),
        (1483, "main"), (1484, "p1"), (1485, "main"), (1486, "p1"),
        (1487, "main"), (1488, "p1"), (1489, "main"), (1491, "main"),
        (1492, "p1"), (1493, "main"), (1494, "p2"), (1495, "main"),
        (1496, "p1"), (1497, "p1"), (1498, "main"), (1499, "main"),
        (1500, "main"), (1501, "main"), (1502, "main"), (1503, "p1"),
        (1503, "p2"), (1504, "maini1"), (1504, "maini2"), (1504, "maini3"),
        (1504, "maini4"), (1505, "p1"), (1505, "p2i1"), (1505, "p2i2"),
        (1505, "p2i3"), (1505, "p2i4"), (1505, "p4"), (1506, "main"),
        (1507, "p1"), (1507, "p2"), (1507, "p3"), (1508, "p1"),
        (1508, "p2"), (1509, "p1"), (1509, "p2"), (1510, "main"),
        (1511, "main"), (1512, "maini5"), (1513, "p1"), (1514, "main"),
        (1516, "main"), (1526, "p1"), (1526, "p2i1"), (1526, "p2i2"),
        (1527, "p1"), (1529, "main"), (1530, "main"), (1531, "p1"),
        (1535, "main"), (1536, "p1"), (1538, "main"), (1539, "main"),
        (1540, "p1"), (1541, "main"), (1542, "main"), (1544, "main"),
        (1546, "p1"), (1546, "p2"), (1547, "main"), (1548, "p1"),
        (1549, "main"), (1550, "p1"), (1552, "p1"), (1553, "main"),
        (1556, "main"), (1557, "main"), (1559, "main"), (1560, "p1"),
        (1561, "main"), (1562, "p1"), (1562, "p2"), (1564, "main"),
        (1565, "p1"), (1567, "p1"), (1569, "p1"), (1569, "p2"),
        (1572, "maini1"), (1572, "maini2"), (1572, "maini3"),
        (1573, "main"), (1574, "main"), (1575, "main"), (1577, "p1"),
        (1577, "p2"), (1577, "p3"), (1578, "p1"), (1578, "p2"),
        (1579, "p1"), (1579, "p2"), (1581, "p1"), (1585, "main"), (1586, "main"),
        (1587, "main"), (1588, "main"), (1589, "p1"), (1590, "p1"),
        (1591, "main"), (1592, "p1"), (1593, "p1"), (1594, "maini1"),
        (1594, "maini2"), (1595, "p1"), (1596, "p1"), (1596, "p2"),
        (1597, "main"), (1598, "p1"), (1599, "p1"), (1599, "p2"),
        (1600, "p1i1"), (1600, "p1i2"), (1600, "p1i3"), (1601, "main"),
        (1604, "p1"), (1606, "main"), (1607, "main"),
        (1608, "p1"), (1608, "p2"), (1628, "main"), (1630, "p1"), (1717, "p1"),
        (1609, "p1"), (1609, "p2"), (1609, "p3"), (1609, "p4"), (1609, "p5"),
        (1610, "p1"), (1610, "p2"), (1610, "p3"), (1611, "main"),
        (1611, "maini1"), (1611, "maini2"), (1611, "maini3"), (1611, "maini4"),
        (1612, "p1"), (1612, "p2"), (1612, "p3"), (1612, "p4"), (1613, "main"),
        (1721, "p1"), (1734, "p2"), (1740, "main"), (1742, "p1"),
        (1705, "p1"), (1705, "p2"), (1705, "p3"), (1706, "main"),
        (1707, "p1"), (1707, "p2"), (1707, "p3")
    }
    assert {(r["canon"], r["clause"]) for r in reform_complete} >= {
        (1673, "p3"), (1673, "p5"), (1673, "p6"), (1675, "main"),
        (1683, "maini1"), (1683, "maini2"), (1687, "p1"), (1691, "p2")
    }


def test_canon1445_p1i1_uses_its_clause_specific_recourses():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    row = next(r for r in data["provisions"]
               if r["version_track"] == "pinned_archive_page_witness"
               and r["canon"] == 1445 and r["clause"] == "p1i1")
    assert "canon1445p1i1_signatura_route_is_limited_to_rota_sentence_recourses" in row["proved_theorem_declarations"]
    assert "canon1445p1_signatura_competence_is_source_enumerated" not in row["proved_theorem_declarations"]

    expected = {
        "p1i2": "canon1445p1i2_signatura_recognizes_person_status_refusal_of_new_examination",
        "p1i3": "canon1445p1i3_signatura_covers_suspicion_and_other_official_act_causes",
        "p1i4": "canon1445p1i4_signatura_route_is_limited_to_canon1416_conflicts",
    }
    for clause, declaration in expected.items():
        item = next(r for r in data["provisions"]
                    if r["version_track"] == "pinned_archive_page_witness"
                    and r["canon"] == 1445 and r["clause"] == clause)
        assert item["proved_theorem_declarations"] == [declaration]
        assert "canon1445p1_signatura_competence_is_source_enumerated" not in item["proved_theorem_declarations"]


def test_procedural_framework_has_no_admitted_proofs():
    text = (ROOT / "CanonLaw/Stage4/ProceduralFramework.lean").read_text(encoding="utf-8")
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", text)
    assert "admission_requires_competence" in text
    assert "appeal_requires_available_and_timely" in text
    assert "cannot_execute_before_finality" in text


def test_book_iv_and_book_vi_merits_remain_separate_from_process():
    source = (ROOT / "CanonLaw/BookVII/ProceduralRules.lean").read_text(encoding="utf-8")
    assert "import CanonLaw.Stage4.Matrimony" in source
    assert "import CanonLaw.Stage4.PenalLaw" in source
    assert "valid_nullity_procedure_does_not_itself_establish_nullity" in source
    assert "valid_penal_judgment_requires_book_vi_liability" in source
    assert "penal_procedure_alone_cannot_create_book_vi_liability" in source


def test_recovered_original_aas_witnesses_are_separate_and_visually_collated():
    data = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8"))
    witnesses = build_1983_witnesses()
    assert set(witnesses) == set(CLAUSES)
    rows = {
        (row["canon"], row["clause"]): row
        for row in data["provisions"]
        if row["version_track"] == "pinned_archive_page_witness"
        and (row["canon"], row["clause"]) in CLAUSES
    }
    assert set(rows) == set(CLAUSES)
    for key, expected in witnesses.items():
        row = rows[key]
        assert row["mathematical_formalization"] == "complete"
        assert row["latin_text"] == expected["latin_text"]
        assert row["source_witness"] == expected["source_witness"]
        assert row["source_witness"]["source_sha256"] == SOURCE_SHA256
        assert row["english_text"] is None
        assert row["agent_visual_collation"]["normalized_clause_sha256"] == row["source_witness"]["clause_text_sha256"]
        assert row["proved_theorem_declarations"]
