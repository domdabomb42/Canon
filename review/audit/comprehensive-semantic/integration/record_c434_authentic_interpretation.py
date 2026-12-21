"""Record the collated c.434/c.452 authentic-interpretation witnesses."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pymupdf
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[4]
REGISTRY = ROOT / "data/amendments/authentic_interpretation_effects.json"
HTML_PATH = ROOT / "data/raw/instruments/cann434_et_452.html"
PDF_PATH = ROOT / "data/raw/instruments/aas_81_1989.pdf"
RENDER_PATH = ROOT / "review/audit/comprehensive-semantic/integration/aas-1989-page-index-387.png"


def digest(value: str | bytes) -> str:
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def normalized_html(raw: bytes) -> str:
    return " ".join(BeautifulSoup(raw.decode("utf-8"), "html.parser").get_text(" ", strip=True).split())


def normalized_pdf(raw_page: str) -> str:
    return " ".join(raw_page.split())


def witness_slice(page: str, phrase: str) -> dict:
    start = page.find(phrase)
    if start < 0:
        raise ValueError(f"Exact witness text not found: {phrase[:70]}")
    return {"start": start, "end": start + len(phrase), "slice_text": phrase, "slice_sha256": digest(phrase)}


def main() -> None:
    html_raw = HTML_PATH.read_bytes()
    html = normalized_html(html_raw)
    html_decision = html[321:886]
    html_witness = {
        "source_url": "https://www.delegumtextibus.va/content/testilegislativi/it/interpretazioni-autentiche/cann434-et-452.html",
        "cache_path": "data/raw/instruments/cann434_et_452.html",
        "source_sha256": digest(html_raw),
        "coordinates": {
            "coordinate": "normalized_page_text", "page_text_sha256": digest(html),
            "start": 321, "end": 886, "slice_text": html_decision,
            "slice_sha256": digest(html_decision),
        },
        "visual_collation": "Official Dicastery page checked against heading, questions, negative response, and papal publication order.",
    }

    with pymupdf.open(PDF_PATH) as pdf:
        page = normalized_pdf(pdf[387].get_text())
    pdf_witness = {
        "source_url": "https://www.vatican.va/archive/aas/documents/AAS-81-1989-ocr.pdf",
        "cache_path": "data/raw/instruments/aas_81_1989.pdf",
        "source_sha256": digest(PDF_PATH.read_bytes()),
        "coordinates": {
            "coordinate": "normalized_pdf_page_text", "page_index": 387, "printed_page": 388,
            "normalization": "PyMuPDF get_text() then whitespace collapse",
            "page_text_sha256": digest(page),
            "slices": [
                witness_slice(page, "Patres Pontificiae Commissionis Codici Iuris Canonici Authentice Interpretando proposito in plenario coetu diei 19 ianuarii 1988 dubio, quod sequitur, respondendum esse censuerunt ut infra :"),
                witness_slice(page, "D. Utrum Episcopus auxiliaris munere Praesidis (aut Pro-Praesi\xad dis) in Episcoporum conferentiis fungi possit. Utrum id possit in conventibus Episcoporum regionis ecclesiasticae, de quibus in can. 434. R. Negative ad utrumque."),
                witness_slice(page, "Summus Pontifex Ioannes Paulus II in Audientia diei 23 maii 1988 infrascripto impertita, de supradicta decisione certior factus, eam pu\xad blicari iussit."),
            ],
        },
        "visual_collation": {
            "render": "review/audit/comprehensive-semantic/integration/aas-1989-page-index-387.png",
            "render_sha256": digest(RENDER_PATH.read_bytes()),
            "result": "Printed AAS page 388 visibly contains the two questions and the response Negative ad utrumque.",
        },
    }

    record = {
        "id": "authentic_interpretation_434_452_1988",
        "effect_kind": "authentic_interpretation",
        "related_cic_canons": [434, 452],
        "textual_replacement": False,
        "summary": "The Pontifical Commission answered Negative ad utrumque to whether an auxiliary bishop may serve as president or pro-president of an episcopal conference or a meeting of bishops of an ecclesiastical region under canon 434.",
        "decision_date": "1988-01-19",
        "publication_order_date": "1988-05-23",
        "aas_citation": "AAS, LXXXI (1989), p. 388",
        "source_witnesses": [html_witness, pdf_witness],
        "law_in_force_certified": False,
        "effective_date_status": "The source records the 1988 decision and its 1989 AAS publication; this record does not determine an effective date or certify present law-in-force status.",
        "application_status": "Historical authentic-interpretation source is individually collated; Stage 4 modeling and present applicability remain under central review.",
    }
    data = json.loads(REGISTRY.read_text(encoding="utf-8"))
    if any(row.get("id") == record["id"] for row in data["effects"]):
        raise ValueError("Authentic-interpretation effect is already recorded")
    data["effects"].append(record)
    REGISTRY.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
