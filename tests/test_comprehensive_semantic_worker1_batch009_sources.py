"""Exact source history regression checks for Worker 1 Batch 009."""
import copy
import hashlib
import json
from pathlib import Path
import sys

import pymupdf
import pytest
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from book6_1983_witnesses import normalize_fragment

AAS = ROOT / "data/editions/book6_1983_aas.pdf"
PROPOSALS = ROOT / "review/audit/comprehensive-semantic/worker-1/batch-009-source-proposals.json"


def digest(value):
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def source_cache(path):
    if not path.exists():
        pytest.skip(f"Locked source unavailable: {path.name}")
    return path.read_bytes()


def verify_pdf_span(pdf, coordinates):
    page = pdf[coordinates["page_zero_based"]]
    if coordinates["coordinate"] == "normalized_pdf_page_text":
        text = normalize_fragment(page.get_text())
    elif coordinates["coordinate"] == "normalized_pymupdf_sorted_page_text":
        text = normalize_fragment(page.get_text(sort=True))
    else:
        assert coordinates["coordinate"] == "raw_PyMuPDF_page_text"
        text = page.get_text()
    assert digest(text) == coordinates["page_text_sha256"]
    span = text[coordinates["start"]:coordinates["end"]]
    assert digest(span) == coordinates["clause_text_sha256"]
    assert span == coordinates["text"]
    return span


def verify_html_span(source):
    raw = source_cache(ROOT / source["cache"])
    assert digest(raw) == source["sha256"]
    page = normalize_fragment(BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True))
    span = page[source["span"]["start"]:source["span"]["end"]]
    assert span == source["exact_span"]
    assert span == source["text"]
    return span


def test_official_erratum_222p1_preserves_archive_and_exact_edition_history():
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    erratum = next(e for e in proposals["official_errata_witnesses"] if e["id"] == "AAS-1983-ERRATUM-222-P1")
    evidence = proposals["worker_evidence"][erratum["id"]]
    assert digest(source_cache(AAS)) == erratum["source_sha256"]
    assert not erratum["current_law_certified"]
    with pymupdf.open(AAS) as pdf:
        original = verify_pdf_span(pdf, erratum["original_text"])
        replacement = verify_pdf_span(pdf, erratum["erratum"])
        sorted_row = verify_pdf_span(pdf, evidence["sorted_appendix_row"])
        assert sorted_row.startswith("222,") and sorted_row.endswith(replacement)
    latin = verify_html_span(evidence["archive_latin_evidence"])
    english = verify_html_span(evidence["archive_english_evidence"])
    assert original.replace(erratum["original_reading"], replacement) == latin
    assert "works of the apostolate and of charity" in english


def test_shifted_or_tampered_erratum_coordinates_rejected():
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    erratum = next(e for e in proposals["official_errata_witnesses"] if e["id"] == "AAS-1983-ERRATUM-222-P1")
    source_cache(AAS)
    with pymupdf.open(AAS) as pdf:
        changed = copy.deepcopy(erratum["erratum"])
        changed["start"] += 1
        with pytest.raises(AssertionError):
            verify_pdf_span(pdf, changed)
        changed = copy.deepcopy(erratum["original_text"])
        changed["text"] = changed["text"].replace("opera apostolica", "opera apostolatus")
        with pytest.raises(AssertionError):
            verify_pdf_span(pdf, changed)

def test_c225p1_conciliar_background_locked_exact_slices():
    path = PROPOSALS.parent / "supplemental-sources/c225p1-apostolicam-evidence.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    assert evidence["provision_id"] == "CIC:225:p1@archive-be259afe3e25"
    for language, witness in evidence["witnesses"].items():
        raw = source_cache(ROOT / witness["cache_path"])
        assert digest(raw) == witness["sha256"]
        text = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
        assert digest(text) == witness["page_sha256"]
        passage = text[witness["start"]:witness["end"]]
        assert digest(passage) == witness["slice_sha256"]
        if language == "lt":
            assert "Per Baptismum" in passage and "per Confirmationem" in passage and "roborati" in passage
        else:
            assert "Baptism" in passage and "strengthened" in passage and "Confirmation" in passage

def test_c226p1_scope_sources_exact_locked_slices():
    path = PROPOSALS.parent / "supplemental-sources/c226p1-subject-scope-evidence.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    assert evidence["provision_id"] == "CIC:226:p1@archive-be259afe3e25"
    for key, witness in evidence["sources"].items():
        raw = source_cache(ROOT / witness["cache_path"])
        assert digest(raw) == witness["sha256"]
        if witness["coordinate"] == "normalized_pymupdf_sorted_page_text":
            with pymupdf.open(ROOT / witness["cache_path"]) as pdf:
                text = " ".join(pdf[witness["page_zero_based"]].get_text(sort=True).split())
        else:
            assert witness["coordinate"] == "normalized_beautifulsoup_html_text"
            text = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
        assert digest(text) == witness["page_text_sha256"]
        span = text[witness["start"]:witness["end"]]
        assert digest(span) == witness["slice_sha256"]
        if key in {"commission", "schema1982"}:
            assert span.startswith("Laici qui in statu coniugali")
        elif key == "ecclesiae1997_footnotes":
            assert "226; 227" in span and "4 8 Cfr" in span
        elif key == "directory2004":
            assert span.startswith("The married deacon") and span.endswith("family life.")

def test_c226p2_conciliar_parent_education_witnesses():
    path = PROPOSALS.parent / "supplemental-sources/c226p2-gravissimum-evidence.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    assert evidence["provision_id"] == "CIC:226:p2@archive-be259afe3e25"
    for language, witness in evidence["witnesses"].items():
        raw = source_cache(ROOT / witness["cache_path"])
        assert digest(raw) == witness["sha256"]
        text = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
        assert digest(text) == witness["page_sha256"]
        slice_text = text[witness["start"]:witness["end"]]
        assert digest(slice_text) == witness["slice_sha256"]
        if language == "lt":
            assert slice_text.startswith("Parentes, cum vitam filiis contulerint")
            assert "christiana familia" in slice_text
        else:
            assert slice_text.startswith("Since parents have given children their life")
            assert "Christian family" in slice_text

def test_c229p2_raw_spelling_and_controlling_aas_span():
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    correction = next(e for e in proposals["corrections"] if e["id"] == "WEB-229-P2")
    evidence = proposals["worker_evidence"][correction["id"]]
    assert digest(source_cache(AAS)) == correction["controlling_witness_sha256"]
    latin = verify_html_span(evidence["archive_latin_evidence"])
    english = verify_html_span(evidence["archive_english_evidence"])
    coordinates = dict(correction["controlling_witness_coordinates"])
    coordinates["text"] = correction["controlling_witness_latin_text"]
    with pymupdf.open(AAS) as pdf:
        corrected = verify_pdf_span(pdf, coordinates)
        tampered = dict(coordinates, start=coordinates["start"] + 1)
        with pytest.raises(AssertionError):
            verify_pdf_span(pdf, tampered)
    assert latin.replace(correction["observed"], correction["editorial_reading"]) == corrected
    assert "institutes of religious sciences" in english

def test_c230p1_replacement_latin_english_and_same_day_effect():
    from stage5_applicability_review import registered_source_blocks

    path = PROPOSALS.parent / "supplemental-sources/c230p1-spiritus-domini-evidence.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    assert evidence["stable_id"] == "CIC:230:p1@CIC:230:p1:spiritus_domini_2021"
    assert evidence["effective_date"] == evidence["promulgation_date"] == "2021-01-11"
    for language in ("latin", "english"):
        witness = evidence[language]
        coordinates = witness["registered_coordinates"]
        slices = coordinates["slices"]
        source_id = slices[0]["source_id"] if language == "latin" else coordinates["source_id"]
        source_cache(ROOT / witness["cache"])
        source, blocks = registered_source_blocks(source_id)
        assert not source.get("integrity_error")
        assert source["actual_sha256"] == witness["sha256"]
        pieces = []
        for portion in slices:
            piece = blocks[portion["paragraph_index"]][portion["start"]:portion["end"]]
            assert digest(piece) == portion["slice_sha256"]
            pieces.append(piece)
        assert " ".join(pieces) == witness["exact_span"] == witness["text"]
    assert evidence["latin"]["text"].startswith("Laici,")
    assert evidence["english"]["text"].startswith("Lay persons")
    for date in evidence["date_evidence"]:
        source_cache(ROOT / date["cache_path"])
        source, blocks = registered_source_blocks(date["source_id"])
        assert source["actual_sha256"] == date["source_sha256"]
        s = date["coordinates"]
        assert digest(blocks[s["paragraph_index"]][s["start"]:s["end"]]) == s["sha256"]

def test_c230p1_updated_archive_split_english_and_editorial_interruption():
    from stage4_book2_coverage import exact_c230_p1_english_split

    path = PROPOSALS.parent / "supplemental-sources/c230p1-archive-english-split-witness.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    raw = source_cache(ROOT / evidence["cache_path"])
    assert digest(raw) == evidence["source_sha256"]
    page = " ".join(BeautifulSoup(raw.decode("windows-1252"), "html.parser").get_text(" ", strip=True).split())
    assert digest(page) == evidence["full_page_sha256"]
    pieces = [page[s["start"]:s["end"]] for s in evidence["slices"]]
    assert [digest(piece) for piece in pieces] == [s["slice_sha256"] for s in evidence["slices"]]
    text = " ".join(pieces)
    assert text.startswith("Lay persons") and digest(text) == evidence["clause_text_sha256"]
    gap = evidence["editorial_interruption"]
    assert page[gap["start"]:gap["end"]] == gap["text"]
    assert digest(gap["text"]) == gap["slice_sha256"]
    source = {"url": evidence["source_url"], "sha256": digest(raw), "lock_sha256": digest(raw)}
    verified = exact_c230_p1_english_split(text, evidence["containing_canon_span"], page, source)
    assert verified and verified["slices"] == evidence["slices"]
    assert verified["editorial_interruption"] == gap
    assert not exact_c230_p1_english_split(text, evidence["containing_canon_span"], page.replace("10 January 2021)", "10 January 2022)"), source)


def test_c230p1_original_historical_version_proposal_separate_from_archive():
    path = PROPOSALS.parent / "supplemental-sources/c230p1-missing-original-version-proposal.json"
    proposal = json.loads(path.read_text(encoding="utf-8"))
    assert proposal["primary_credit"] == 0
    assert proposal["proposed_stable_id"] == "CIC:230:p1@1983-aas-85cd71a9fcf1"
    witness = proposal["controlling_witness"]
    assert digest(source_cache(AAS)) == witness["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        raw, normalized, sorted_normalized = [verify_pdf_span(pdf, c) for c in witness["coordinate_variants"]]
    assert normalize_fragment(raw) == normalized == sorted_normalized
    assert normalized.startswith("Viri laici,")
    historical = proposal["historical_english_candidate"]
    raw = source_cache(ROOT / historical["cache_path"])
    assert digest(raw) == historical["source_sha256"]
    page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
    assert digest(page) == historical["page_text_sha256"]
    span = page[historical["start"]:historical["end"]]
    assert digest(span) == historical["clause_text_sha256"]
    assert span.startswith("Lay men")


def test_c230p2_authentic_interpretation_nontextual_effect_and_conditions():
    path = PROPOSALS.parent / "supplemental-sources/c230p2-authentic-interpretation-evidence.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    assert evidence["stable_id"] == "CIC:230:p2@archive-be259afe3e25"
    assert evidence["primary_credit"] == 0
    sources = (
        (AAS, evidence["original_statute"], [evidence["original_statute"]["span"]]),
        (ROOT / "data/raw/supplemental/AAS-86-1994-ocr.pdf", evidence["authentic_interpretation"], evidence["authentic_interpretation"]["spans"]),
        (ROOT / "data/raw/instruments/redemptionis_sacramentum_2004_aas96.pdf", evidence["subsequent_instruction"], [evidence["subsequent_instruction"]["span"]]),
    )
    verified = {}
    for cache, witness, spans in sources:
        assert digest(source_cache(cache)) == witness["sha256"]
        with pymupdf.open(cache) as pdf:
            for span in spans:
                coordinates = dict(span, clause_text_sha256=span["text_sha256"])
                verified[span["label"]] = verify_pdf_span(pdf, coordinates)
                with pytest.raises(AssertionError):
                    verify_pdf_span(pdf, dict(coordinates, start=coordinates["start"] + 1))
    assert verified["1983 statutory text"].startswith("Laici ex temporanea deputatione")
    assert "sive viri sive mulieres" in verified["dubium"]
    assert verified["responsum"].startswith("R. Affirmative et iuxta instructiones")
    assert "11 Iulii 1992" in verified["pontifical approval and order of promulgation"]
    assert "15 mensis Martii a.D. 1994" in verified["March 15 1994 circular letter introduction"]
    assert "permittendi non praecipiendi" in verified["circular condition 1"]
    assert "continuentur et sustententur" in verified["circular condition 2"]
    assert "fidelibus explicari" in verified["circular condition 3"]
    assert "nullo exsistente iure" in verified["circular condition 4"]
    assert "Episcopi dioecesani et attentis normis statutis" in verified["Redemptionis Sacramentum n47 latter sentence"]


def test_c231p2_relative_clause_translation_scope_preserved():
    evidence = json.loads((PROPOSALS.parent / "supplemental-sources/c231p2-civil-law-translation-scope.json").read_text(encoding="utf-8"))
    assert evidence["status"] == "exact_translation_scope_discrepancy"
    latin = verify_html_span(evidence["latin_archive"])
    english = verify_html_span(evidence["vatican_english"])
    witness = evidence["aas"]
    assert digest(source_cache(AAS)) == witness["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        assert verify_pdf_span(pdf, dict(witness, text=latin, clause_text_sha256=witness["slice_sha256"])) == latin
    alternate = evidence["cls_gbi"]
    cache = ROOT / alternate["cache_path"]
    assert digest(source_cache(cache)) == alternate["source_sha256"]
    with pymupdf.open(cache) as pdf:
        page = " ".join(pdf[alternate["page_zero_based"]].get_text(sort=True).split())
    assert digest(page) == alternate["page_text_sha256"]
    span = page[alternate["start"]:alternate["end"]]
    assert digest(span) == alternate["slice_sha256"]
    assert latin.index("ius habent") < latin.index("qua decenter") < latin.index("servatis quoque iuris civilis")
    assert english.index("with the prescripts of civil law") < english.index("have the right")
    assert span.index("right to a worthy remuneration") < span.index("whereby, with due regard also to the provisions of the civil law")


def test_c234p1_spelling_punctuation_and_erection_translation_scope():
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    correction = next(e for e in proposals["corrections"] if e["id"] == "WEB-234-P1")
    evidence = proposals["worker_evidence"][correction["id"]]
    assert digest(source_cache(AAS)) == correction["controlling_witness_sha256"]
    latin = verify_html_span(evidence["archive_latin_evidence"])
    english = verify_html_span(evidence["archive_english_evidence"])
    coords = dict(correction["controlling_witness_coordinates"], text=correction["controlling_witness_latin_text"])
    with pymupdf.open(AAS) as pdf:
        corrected = verify_pdf_span(pdf, coords)
        with pytest.raises(AssertionError):
            verify_pdf_span(pdf, dict(coords, start=coords["start"] + 1))
    assert latin.replace(correction["observed"], correction["editorial_reading"]) == corrected
    assert "provideatur ut" in corrected and "erectioni prospiciat" in corrected
    assert "he is to erect" in english
    translation = json.loads((PROPOSALS.parent / "supplemental-sources/c234p1-translation-scope.json").read_text(encoding="utf-8"))
    alternate = translation["cls_gbi"]
    cache = ROOT / alternate["cache_path"]
    assert digest(source_cache(cache)) == alternate["source_sha256"]
    with pymupdf.open(cache) as pdf:
        page = " ".join(pdf[alternate["page_zero_based"]].get_text(sort=True).split())
    assert digest(page) == alternate["page_text_sha256"]
    span = page[alternate["start"]:alternate["end"]]
    assert digest(span) == alternate["slice_sha256"]
    assert "provide for the establishment" in span


def test_c234p2_omitted_aliud_recovered_from_exact_aas():
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    correction = next(e for e in proposals["corrections"] if e["id"] == "WEB-234-P2")
    evidence = proposals["worker_evidence"][correction["id"]]
    assert digest(source_cache(AAS)) == correction["controlling_witness_sha256"]
    latin = verify_html_span(evidence["archive_latin_evidence"])
    english = verify_html_span(evidence["archive_english_evidence"])
    normalized = dict(correction["controlling_witness_coordinates"], text=correction["controlling_witness_latin_text"])
    raw = evidence["raw_pdf_coordinates"]
    with pymupdf.open(AAS) as pdf:
        corrected = verify_pdf_span(pdf, normalized)
        assert normalize_fragment(verify_pdf_span(pdf, raw)) == corrected
        with pytest.raises(AssertionError):
            verify_pdf_span(pdf, dict(normalized, end=normalized["end"] - 1))
    assert "adiuncta suadeant" in latin and "adiuncta aliud suadeant" in corrected
    assert latin.replace(correction["observed"], correction["editorial_reading"]) == corrected
    assert "circumstances indicate otherwise" in english


def test_c236_ratio_distinct_general_duration_and_special_house_exception():
    evidence = json.loads((PROPOSALS.parent / "supplemental-sources/c236-ratio-1998-n49-51.json").read_text(encoding="utf-8"))
    aas = evidence["aas"]
    cache = ROOT / aas["cache_path"]
    assert digest(source_cache(cache)) == aas["sha256"]
    with pymupdf.open(cache) as pdf:
        for span in aas["spans"]:
            page = pdf[span["page_zero_based"]].get_text()
            assert digest(page) == span["page_text_sha256"]
            assert digest(page[span["start"]:span["end"]]) == span["slice_sha256"]
    verified = {}
    for language in ("latin_html", "english_html"):
        witness = evidence[language]
        raw = source_cache(ROOT / witness["cache_path"])
        assert digest(raw) == witness["sha256"]
        page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
        spans = {}
        for span in witness["spans"]:
            assert digest(page) == span["page_text_sha256"]
            text = page[span["start"]:span["end"]]
            assert digest(text) == span["slice_sha256"]
            spans[span["label"]] = text
        verified[language] = spans
    assert "praeter periodum propedeuticam" in verified["latin_html"]["n49"]
    assert "in addition to the propaedeutic period" in verified["english_html"]["n49"]
    assert "domo peculiari" in verified["latin_html"]["n50"] and "aliter statuerit" in verified["latin_html"]["n50"]
    assert "in a special house" in verified["english_html"]["n50"] and "grave reasons decides otherwise" in verified["english_html"]["n50"]


def test_c236n2_exact_erratum_and_distinct_longer_ratio_source():
    proposal = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    erratum = next(e for e in proposal["official_errata_witnesses"] if e["id"] == "AAS-1983-ERRATUM-236-MAINI2")
    evidence = proposal["worker_evidence"][erratum["id"]]
    assert digest(source_cache(AAS)) == erratum["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        original = verify_pdf_span(pdf, erratum["original_text"])
        reading = verify_pdf_span(pdf, erratum["erratum"])
        assert verify_pdf_span(pdf, evidence["sorted_appendix_line"]) == "236, n. 2 caelibes"
    assert original.replace(erratum["original_reading"], reading) == verify_html_span(evidence["archive_latin_evidence"])
    assert "celibate or married" in verify_html_span(evidence["archive_english_evidence"])

    longer = json.loads((PROPOSALS.parent / "supplemental-sources/c236n2-ratio-1998-longer-context.json").read_text(encoding="utf-8"))
    original_note = PROPOSALS.parent / "supplemental-sources/c236-ratio-1998-n49-51.json"
    assert digest(original_note.read_bytes()) == longer["prior_exact_n49_51_evidence_sha256"]
    for key in ("aas", "latin_html", "english_html"):
        source = longer[key]
        cache = ROOT / source["cache_path"]
        raw = source_cache(cache)
        assert digest(raw) == source["sha256"]
        if key == "aas":
            with pymupdf.open(cache) as pdf:
                page = pdf[source["page_zero_based"]].get_text()
        else:
            page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
        assert digest(page) == source["page_text_sha256"]
        passage = page[source["start"]:source["end"]]
        assert digest(passage) == source["slice_sha256"]
        if key == "english_html":
            assert "particular difficulties" in passage and "longer time period" in passage


def test_c237p2_2022_bilingual_art_one_and_effective_date_publication_witnesses():
    from stage5_applicability_review import registered_source_blocks

    evidence = json.loads((PROPOSALS.parent / "supplemental-sources/c237p2-competentias-2022-source-and-publication-evidence.json").read_text(encoding="utf-8"))
    assert evidence["stable_id"] == "CIC:237:p2@CIC:237:p2:competentias_2022"
    assert evidence["signed_date"] == "2022-02-11" and evidence["express_effective_date"] == "2022-02-15"
    for language in ("latin", "english"):
        witness = evidence[language]
        coordinates = witness["registered_coordinates"]
        slices = coordinates["slices"]
        source_id = slices[0]["source_id"] if language == "latin" else coordinates["source_id"]
        source_cache(ROOT / witness["cache"])
        source, blocks = registered_source_blocks(source_id)
        assert not source.get("integrity_error") and source["actual_sha256"] == witness["sha256"]
        pieces = []
        for span in slices:
            piece = blocks[span["paragraph_index"]][span["start"]:span["end"]]
            assert digest(piece) == span["slice_sha256"]
            pieces.append(piece)
        assert " ".join(pieces) == witness["exact_span"] == witness["text"]
    assert "confirmatio Apostolicae Sedis" in evidence["latin"]["text"]
    assert "prior confirmation" in evidence["english"]["text"]
    for witness in evidence["effective_date_evidence"]:
        source_cache(ROOT / witness["cache_path"])
        source, blocks = registered_source_blocks(witness["source_id"])
        assert source["actual_sha256"] == witness["source_sha256"]
        s = witness["coordinates"]
        assert digest(blocks[s["paragraph_index"]][s["start"]:s["end"]]) == s["sha256"]
    for witness in evidence["publication_witnesses"]:
        raw = source_cache(ROOT / witness["cache_path"])
        assert digest(raw) == witness["sha256"]
        text = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
        assert digest(text) == witness["page_sha256"]
        for span in witness["slices"]:
            reading = text[span["start"]:span["end"]]
            assert digest(reading) == span["sha256"]
            if span["label"] == "publication_date":
                assert reading == "15 febbraio 2022"
            if span["label"] == "article_1_replacement" and "press.vatican" in witness["url"]:
                assert reading == evidence["latin"]["text"]


def test_c237p2_later_aas_publication_is_distinct_from_effective_date():
    import re

    location = PROPOSALS.parent / "supplemental-sources"
    prior = location / "c237p2-competentias-2022-source-and-publication-evidence.json"
    earlier = json.loads(prior.read_text(encoding="utf-8"))
    companion = json.loads((location / "c237p2-competentias-2022-aas-publication.json").read_text(encoding="utf-8"))
    assert digest(prior.read_bytes()) == companion["prior_locked_bilingual_promulgation_evidence_sha256"]
    issue = companion["later_aas_publication"]
    assert issue["printed_date"] == "2022-03-04" and earlier["express_effective_date"] == "2022-02-15"
    witness = issue["source"]
    cache = ROOT / witness["cache_path"]
    assert digest(source_cache(cache)) == witness["sha256"]
    with pymupdf.open(cache) as pdf:
        for span in witness["spans"]:
            raw = pdf[span["page_zero_based"]].get_text()
            assert digest(raw) == span["page_text_sha256"]
            reading = raw[span["start"]:span["end"]]
            assert digest(reading) == span["sha256"]
            normalized = " ".join(re.sub("\u00ad" + r"\s*\n\s*", "", reading).split())
            if span["label"] == "Latin article 1 replacement":
                assert normalized == earlier["latin"]["text"]
            if span["label"] == "later AAS issue date":
                assert "4 Martii 2022" in normalized
            if span["label"] == "express effective date and later AAS publication":
                assert "vigere incipiant die XV mensis Februarii anno MMXXII" in normalized


def test_c237p2_archive_english_is_later_2022_wording():
    from stage4_book2_coverage import build

    path = PROPOSALS.parent / "supplemental-sources/c237p2-archive-later-english-source-evidence.json"
    evidence = json.loads(path.read_text(encoding="utf-8"))
    archive_latin = verify_html_span(evidence["latin_archive"])
    later_english = verify_html_span(evidence["english_archive_later_wording"])
    witness = evidence["aas_1983"]
    assert digest(source_cache(AAS)) == witness["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        assert verify_pdf_span(pdf, witness) == archive_latin
    assert "approbatio" in archive_latin and "prior confirmation" in later_english
    assert later_english == evidence["revised_registered_english"]["exact_span"]
    earlier = evidence["historical_english_candidate"]
    raw = source_cache(ROOT / earlier["cache_path"])
    assert digest(raw) == earlier["source_sha256"]
    page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
    assert digest(page) == earlier["page_text_sha256"]
    prior_english = page[earlier["start"]:earlier["end"]]
    assert digest(prior_english) == earlier["clause_text_sha256"]
    assert "obtained the prior approval of the Apostolic See" in prior_english
    professional = evidence["professional_english_revised"]
    cache = ROOT / professional["cache_path"]
    assert digest(source_cache(cache)) == professional["source_sha256"]
    with pymupdf.open(cache) as pdf:
        page = " ".join(pdf[professional["page_zero_based"]].get_text(sort=True).split())
    assert digest(page) == professional["page_text_sha256"]
    excerpt = page[professional["start"]:professional["end"]]
    assert digest(excerpt) == professional["clause_text_sha256"]
    assert "Revised wording according to m.p. Competentias quasdam decernere, 11.II.2022" in excerpt

    rows = {r["stable_id"]: r for r in build()["provisions"]}
    archived = rows[evidence["stable_id"]]
    revised = rows[evidence["related_revised_stable_id"]]
    assert archived["english_text"] is None and archived["translation_witness"] is None
    assert archived["english_language_status"] == "translation_unavailable"
    discrepancy = archived["translation_semantic_discrepancy"]
    assert discrepancy["later_english_text"] == revised["english_text"] == later_english
    assert discrepancy["later_english_witness"]["source_sha256"] == evidence["english_archive_later_wording"]["sha256"]
    assert revised["translation_witness"]["clause_text_sha256"] == digest(later_english)
def test_c241p2_locked_official_punctuation_erratum_already_in_archive():
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    erratum = next(e for e in proposals["official_errata_witnesses"] if e["id"] == "AAS-1983-ERRATUM-241-P2")
    evidence = proposals["worker_evidence"][erratum["id"]]
    assert digest(source_cache(AAS)) == erratum["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        original = verify_pdf_span(pdf, erratum["original_text"])
        replacement = verify_pdf_span(pdf, erratum["erratum"])
    assert original.replace(erratum["original_reading"], replacement) == verify_html_span(evidence["archive_latin_evidence"])


def test_c242p1_authoritative_archive_correction_and_later_translation():
    from stage4_book2_coverage import build
    location = PROPOSALS.parent / "supplemental-sources"
    history = json.loads((location / "c242p1-archive-later-english-source-evidence.json").read_text(encoding="utf-8"))
    proposals = json.loads(PROPOSALS.read_text(encoding="utf-8"))
    correction = next(r for r in proposals["corrections"] if r["id"] == "WEB-242-P1")
    witness = history["aas_1983"]
    raw_archive = verify_html_span(history["latin_archive"])
    assert correction["observed"] == raw_archive
    assert digest(source_cache(AAS)) == witness["source_sha256"]
    with pymupdf.open(AAS) as pdf:
        corrected = verify_pdf_span(pdf, witness)
    assert corrected == correction["editorial_reading"] == correction["controlling_witness_latin_text"]
    assert "approbanda, novis" in corrected and "approbante item" in corrected and "provinciae," in corrected
    assert "approb ante" in raw_archive and "provinciale" in raw_archive
    later_english = verify_html_span(history["english_archive_later_wording"])
    assert later_english == history["revised_registered_english"]["exact_span"]
    assert "confirmed by the Holy See" in later_english
    historical_english = history["historical_english_candidate"]
    raw = source_cache(ROOT / historical_english["cache_path"])
    assert digest(raw) == historical_english["source_sha256"]
    page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
    assert digest(page) == historical_english["page_text_sha256"]
    old_phrase = page[historical_english["start"]:historical_english["end"]]
    assert digest(old_phrase) == historical_english["clause_text_sha256"]
    assert "approval" in old_phrase and old_phrase != later_english

    rows = {r["stable_id"]: r for r in build()["provisions"]}
    archived, revised = rows[history["stable_id"]], rows[history["related_revised_stable_id"]]
    assert archived["english_text"] is None and archived["translation_witness"] is None
    assert archived["english_language_status"] == "translation_unavailable"
    assert "approbanda" in archived["latin_text"] and "confirmanda" in revised["latin_text"]
    assert "FormationProgramByCanon242p1Archive" in archived["lean_declarations"]
    assert "FormationProgramByCanon242p1Revised2022" in revised["lean_declarations"]
    discrepancy = archived["translation_semantic_discrepancy"]
    assert discrepancy["later_english_text"] == revised["english_text"] == later_english
    assert discrepancy["later_english_witness"]["source_sha256"] == history["english_archive_later_wording"]["sha256"]
    assert revised["translation_witness"]["clause_text_sha256"] == digest(later_english)


def test_c242p1_revised_art2_aas_exact_raw_span():
    location = PROPOSALS.parent / "supplemental-sources"
    evidence = json.loads((location / "c242p1-competentias-2022-aas-art2.json").read_text(encoding="utf-8"))
    cache = ROOT / evidence["raw_cache_path"]
    assert digest(source_cache(cache)) == evidence["pdf_bytes_sha256"]
    with pymupdf.open(cache) as pdf:
        page = pdf[evidence["zero_based_page"]].get_text()
    reading = page[evidence["raw_start"]:evidence["raw_end"]]
    assert digest(page) == evidence["raw_page_sha256"]
    assert digest(reading) == evidence["raw_span_sha256"]
    assert reading == evidence["raw_span_text"]
    assert " ".join(reading.replace("\u00ad\n", "").split()) == evidence["normalized_span_text"]
    assert "confirmanda" in evidence["normalized_span_text"] and "confirmante" in evidence["normalized_span_text"]
