"""Recover six original Book VII clauses from the promulgated 1983 AAS PDF.

OCR-derived spans are tied to the pinned PDF hash and visually collated against
the rendered pages. This identifies source text; it does not certify its legal
interpretation or current applicability.
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

import pymupdf

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "data/editions/book7_1983_aas.pdf"
SOURCE_URL = "https://press.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf"
SOURCE_SHA256 = "85cd71a9fcf1086ec348e345201f2541cb47289ce5e7ff4a63b9da0b8a2543e3"

CLAUSES = {
    (1675, "p1"): (317, 317,
        "Matrimonium quod, utroque coniuge vivente, non fuit accusatum, post mortem alterutrius vel utriusque coniugis accusari non potest, nisi quaestio de validitate sit praeiudicialis ad aliam solvendam controversiam sive in foro canonico sive in foro civili."),
    (1675, "p2"): (317, 317,
        "Si autem coniux moriatur pendente causa, servetur can. 1518."),
    (1677, "p3"): (317, 318,
        "Formula dubii non tantum quaerat an constet de nullitate matrimonii in casu, sed determinare etiam debet quo capite vel quibus capitibus nuptiarum validitas impugnetur."),
    (1677, "p4"): (318, 318,
        "Post decem dies a notificatione decreti, si partes nihil opposuerint, praeses vel ponens novo decreto causae instructionem disponat."),
    (1684, "p1"): (319, 319,
        "Postquam sententia, quae matrimonii nullitatem primum declaravit, in gradu appellationis confirmata est vel decreto vel altera sententia, ii, quorum matrimonium declaratum est nullum, possunt novas nuptias contrahere statim ac decretum vel altera sententia ipsis notificata est, nisi vetito ipsi sententiae aut decreto apposito vel ab Ordinario loci statuto id prohibeatur."),
    (1684, "p2"): (319, 319,
        "Praescripta can. 1644 servanda sunt, etiam si sententia, quae matrimonii nullitatem declaraverit, non altera sententia sed decreto confirmata sit."),
}


def digest(text: str | bytes) -> str:
    return hashlib.sha256(text.encode("utf-8") if isinstance(text, str) else text).hexdigest()


def normalize(text: str) -> str:
    # Remove the running header on page 288, then repair the OCR's page-break
    # hyphen in "matrimonii". The witness remains tied to the pinned PDF hash.
    text = re.sub(r"(?m)^288\s*\nL I B \. VII - De processibus\s*\n.\s*\n", "", text)
    return " ".join(re.sub(r"-\s*\n\s*", "", text).split())


def build_1983_witnesses() -> dict[tuple[int, str], dict]:
    raw = SOURCE.read_bytes()
    if digest(raw) != SOURCE_SHA256:
        raise ValueError("Pinned Book VII AAS PDF hash mismatch")
    document = pymupdf.open(SOURCE)
    witnesses = {}
    for (canon, clause), (first_page, last_page, latin) in CLAUSES.items():
        page_text = "\n".join(document[n].get_text() for n in range(first_page, last_page + 1))
        normalized_page = normalize(page_text)
        normalized_clause = normalize(latin)
        starts = [m.start() for m in re.finditer(re.escape(normalized_clause), normalized_page)]
        if len(starts) != 1:
            raise ValueError(f"Expected one exact normalized AAS span for {canon}:{clause}, found {len(starts)}")
        start = starts[0]
        witnesses[(canon, clause)] = {
            "latin_text": normalized_clause,
            "source_witness": {
                "source_url": SOURCE_URL,
                "source_sha256": SOURCE_SHA256,
                "source_lock_sha256": SOURCE_SHA256,
                "coordinate": "normalized_concatenated_page_text",
                "start": start,
                "end": start + len(normalized_clause),
                "clause_text_sha256": digest(normalized_clause),
                "pdf_page_start_zero_based": first_page,
                "pdf_page_end_zero_based": last_page,
                "printed_page_start": first_page - 30,
                "printed_page_end": last_page - 30,
            },
            "agent_visual_collation": {
                "pdf_page_start_zero_based": first_page,
                "pdf_page_end_zero_based": last_page,
                "printed_page_start": first_page - 30,
                "printed_page_end": last_page - 30,
                "date": "2026-12-19",
                "normalized_clause_sha256": digest(normalized_clause),
                "limit": "Agent visual comparison against the pinned AAS PDF; independent transcription and canonical review pending",
            },
        }
    return witnesses
