"""Source-relative Book II evidence for the Batch 009 archive and 2022 witnesses."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from alternate_english_witness import REGISTRY_PATH, metadata_for, verify_witness
from bs4 import BeautifulSoup

FOLDER = Path("review/audit/comprehensive-semantic/worker-1")
PROPOSAL = FOLDER / "batch-009-source-remediation-proposal.json"
HISTORICAL_VERIFICATION = FOLDER / "batch-009-c230p1-historical-only-verification.json"
C242_VARIANT_REVIEW = Path("review/audit/comprehensive-semantic/integration/worker-1-batch-009-c242-source-variant-review.json")
C230_HISTORICAL_REVIEW = Path("review/audit/comprehensive-semantic/integration/worker-1-batch-009-c230p1-historical-review.json")


def digest(value: str | bytes) -> str:
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def locked_bytes(root: Path, path: str | Path, expected: str) -> bytes:
    source = root / path
    raw = source.read_bytes()
    if digest(raw) != expected:
        raise ValueError(f"Locked Book II source bytes mismatch: {path}")
    return raw


def exact_slice(page: str, coordinate: dict, expected: str) -> str:
    start, end = coordinate["start"], coordinate["end"]
    if type(start) is not int or type(end) is not int or not 0 <= start < end <= len(page):
        raise ValueError("Invalid Book II source coordinates")
    text = page[start:end]
    if digest(text) != expected:
        raise ValueError("Book II source slice hash mismatch")
    return text


def verify_pub_html(root: Path, witness: dict) -> dict[str, str]:
    raw = locked_bytes(root, witness["cache_path"], witness["sha256"])
    page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
    if digest(page) != witness["page_sha256"]:
        raise ValueError(f"Book II publication HTML page hash mismatch: {witness['cache_path']}")
    return {span["label"]: exact_slice(page, span, span["sha256"]) for span in witness["slices"]}


def verify_published_application_letter(root: Path, letter: dict) -> int:
    """Check separately published practice instructions at exact PDF coordinates."""
    import pymupdf

    checked = 0
    for witness in letter["source_witnesses"]:
        raw = locked_bytes(root, witness["cache_path"], witness["source_sha256"])
        coordinate = witness["coordinates"]
        if coordinate["coordinate"] != "normalized_pdf_page_text":
            raise ValueError("Unsupported Book II application letter coordinate")
        with pymupdf.open(stream=raw, filetype="pdf") as pdf:
            page = " ".join(pdf[coordinate["page_index"]].get_text().split())
        if digest(page) != coordinate["page_text_sha256"]:
            raise ValueError("Book II application letter page mismatch")
        for span in coordinate["slices"]:
            exact_slice(page, span, span["slice_sha256"])
            checked += 1
    return checked


def verify_historical_230p1(root: Path, original: dict) -> None:
    """Verify a candidate identity without emitting a new frozen audit row."""
    import pymupdf
    from book6_1983_witnesses import normalize_fragment

    witness = original["controlling_witness"]
    cache = original["extraction_method"]["locked_pdf_path"]
    raw = locked_bytes(root, cache, witness["source_sha256"])
    with pymupdf.open(stream=raw, filetype="pdf") as pdf:
        for record in witness["coordinate_variants"]:
            page = pdf[record["page_zero_based"]]
            coordinate = record["coordinate"]
            if coordinate == "raw_PyMuPDF_page_text":
                selected_page = page.get_text()
            elif coordinate in {"normalized_pdf_page_text", "normalized_pymupdf_sorted_page_text"}:
                selected_page = normalize_fragment(
                    page.get_text(sort=coordinate == "normalized_pymupdf_sorted_page_text")
                )
            else:
                raise ValueError("Unsupported historical c.230 p1 PDF coordinate")
            if digest(selected_page) != record["page_text_sha256"]:
                raise ValueError("Historical c.230 p1 PDF page mismatch")
            if exact_slice(selected_page, record, record["clause_text_sha256"]) != record["text"]:
                raise ValueError("Historical c.230 p1 PDF slice mismatch")


def verify_raw_aas_article2(root: Path, evidence: dict) -> str:
    import pymupdf

    raw = locked_bytes(root, evidence["raw_cache_path"], evidence["pdf_bytes_sha256"])
    with pymupdf.open(stream=raw, filetype="pdf") as pdf:
        page = pdf[evidence["zero_based_page"]].get_text()
    if digest(page) != evidence["raw_page_sha256"]:
        raise ValueError("Article 2 AAS raw page hash mismatch")
    coordinate = {"start": evidence["raw_start"], "end": evidence["raw_end"]}
    span = exact_slice(page, coordinate, evidence["raw_span_sha256"])
    normalized = " ".join(span.replace("\u00ad\n", "").split())
    if span != evidence["raw_span_text"] or normalized != evidence["normalized_span_text"]:
        raise ValueError("Article 2 AAS text mismatch")
    return normalized


def attach_book2_source_supplements(root: Path, rows: list[dict]) -> None:
    """Attach exact source evidence to existing IDs without selecting legal force."""
    proposal = json.loads((root / PROPOSAL).read_text(encoding="utf-8"))
    by_id = {row["stable_id"]: row for row in rows}
    alt_source = json.loads((root / REGISTRY_PATH).read_text(encoding="utf-8"))
    for stable_id, translation in proposal["translation_scope"].items():
        row = by_id[stable_id]
        alternate = metadata_for(alt_source, stable_id)
        verified, status = verify_witness(root, stable_id, alternate)
        if not verified:
            raise ValueError(f"Alternate English {stable_id}: {status}")
        row["alternate_english_witness"] = alternate
        row["translation_semantic_discrepancy"] = translation

    publication = proposal["competentias_2022"]
    witness_files = {
        filename: json.loads(locked_bytes(root, FOLDER / "supplemental-sources" / filename, expected))
        for filename, expected in publication["evidence_file_sha256"].items()
    }
    article2 = witness_files["c242p1-competentias-2022-aas-art2.json"]
    aas_latin = verify_raw_aas_article2(root, article2)
    newspaper, bulletin = [verify_pub_html(root, witness) for witness in publication["source_witnesses"]]
    if newspaper["publication_date"] != "15 febbraio 2022" or bulletin["bulletin_date"] != "15.02.2022":
        raise ValueError("Competentias named publication or Vatican bulletin date mismatch")

    for version_id, witnesses in publication["clause_versions"].items():
        identifier = version_id.removesuffix(":competentias_2022") + "@" + version_id
        row = by_id[identifier]
        attested = {w["language"]: w for w in witnesses}
        if (digest(row["latin_text"]) != attested["la"]["text_sha256"]
                or digest(row["english_text"]) != attested["en"]["text_sha256"]
                or row["translation_witness"]["clause_text_sha256"] != attested["en"]["text_sha256"]):
            raise ValueError(f"Competentias registered bilingual witness mismatch: {identifier}")
        row["instrument_publication_witnesses"] = {
            "instrument_id": publication["instrument_id"],
            "signed_date": publication["signed_date"],
            "named_publication_date": publication["named_publication_date"],
            "date_basis": publication["date_basis"],
            "express_effective_date": publication["explicated_effective_date"],
            "later_aas_issue_date": publication["later_aas_issue_date"],
            "source_witnesses": publication["source_witnesses"],
            "law_in_force_certified": False,
        }
        expected_article = "article_1_replacement" if row["canon"] == 237 else "article_2_replacement"
        if bulletin[expected_article] != row["latin_text"]:
            raise ValueError(f"Competentias registered Latin and contemporaneous bulletin disagree: {identifier}")
        if row["canon"] == 242:
            if row["latin_text"].replace("Ratio ,", "Ratio,").replace("provinciale,", "provinciae,") != aas_latin:
                raise ValueError("Article 2 later AAS mismatch beyond the collated variants")
            variant = {
                **publication["article_2_source_difference"],
                "registered_text_sha256": attested["la"]["text_sha256"],
                "later_aas_witness": article2,
                "law_in_force_certified": False,
            }
            review = json.loads((root / C242_VARIANT_REVIEW).read_text(encoding="utf-8"))
            if (review["reviewer"] != "coordinator" or review["stable_id"] != identifier
                    or review["status"] != "source_collation_complete_no_precedence_selected"
                    or review["registered_latin_clause_sha256"] != attested["la"]["text_sha256"]
                    or review["same_day_bulletin_latin_clause_sha256"] != digest(bulletin["article_2_replacement"])
                    or review["dated_publication_italian_article_sha256"] != digest(newspaper["article_2_replacement"])
                    or review["later_aas_pdf_sha256"] != article2["pdf_bytes_sha256"]
                    or review["later_aas_raw_clause_sha256"] != article2["raw_span_sha256"]
                    or review["witness_precedence"] != "unselected_pending_qualified_canonical_review_if_needed_for_case"
                    or review["individual_law_in_force_certified"] is not False):
                raise ValueError("Article 2 independent source-variant review mismatch")
            variant.update({
                "status": review["status"],
                "source_review_pending": False,
                "source_review_evidence": C242_VARIANT_REVIEW.as_posix(),
                "witness_precedence": review["witness_precedence"],
            })
            row["published_latin_variant"] = variant

    historical = proposal["historical_1983_c230p1"]
    original = json.loads(locked_bytes(root, FOLDER / historical["path"], historical["sha256"]))
    verify_historical_230p1(root, original)
    attachment = {
        "proposed_stable_id": original["proposed_stable_id"],
        "source_url": original["controlling_witness"]["source_url"],
        "source_sha256": original["controlling_witness"]["source_sha256"],
        "source_coordinates": original["controlling_witness"]["coordinate_variants"],
        "status": historical["direct_mapping_status"],
        "law_in_force_certified": False,
    }
    gate_path = root / HISTORICAL_VERIFICATION
    if gate_path.is_file():
        raw = gate_path.read_bytes()
        gate = json.loads(raw)
        source = gate["historical_source_comparison"]
        normalized_latin = next(
            witness for witness in original["controlling_witness"]["coordinate_variants"]
            if witness["coordinate"] == "normalized_pdf_page_text"
        )
        if (gate["historical_identity"] != original["proposed_stable_id"]
                or source["pdf_sha256"] != attachment["source_sha256"]
                or source["clause_sha256"] != normalized_latin["clause_text_sha256"]
                or gate["primary_credit"] != 0 or gate["law_in_force_certified"] is not False
                or gate["status"] != "kernel_verified_historical_supplement_pending_central_acceptance"):
            raise ValueError("Historical c.230 p1 supplemental verification identity mismatch")
        mappings = gate["verified_historical_mappings"]
        if len(mappings) != 6 or any(mappings.values()) or len(gate["verified_historical_regressions"]) != 14:
            raise ValueError("Historical c.230 p1 supplemental model gate mismatch")
        attachment.update({
            "status": gate["status"],
            "historical_official_english_status": source["historical_official_english_status"],
            "supplemental_model_verification": {
                "scope": "separate_historical_assignment",
                "primary_credit": 0,
                "assignment_generation": gate["assignment_generation"],
                "verified_declarations": list(mappings),
                "verified_regression_count": len(gate["verified_historical_regressions"]),
                "verified_latin_clause_sha256": source["clause_sha256"],
                "proof_model_normalized_sha256": gate["proof_model_normalized_sha256"],
                "evidence_path": HISTORICAL_VERIFICATION.as_posix(),
                "evidence_normalized_sha256": digest(raw.decode("utf-8-sig").replace("\r\n", "\n")),
                "coordinator_acceptance_pending": True,
            },
        })
        review = json.loads((root / C230_HISTORICAL_REVIEW).read_text(encoding="utf-8"))
        if (review["reviewer"] != "coordinator"
                or review["status"] != "accepted_zero_credit_historical_source_and_model"
                or review["stable_id"] != original["proposed_stable_id"]
                or review["assignment_generation"] != gate["assignment_generation"]
                or review["locked_pdf_sha256"] != source["pdf_sha256"]
                or review["normalized_latin_clause_sha256"] != source["clause_sha256"]
                or review["official_historical_english"] != "translation_unavailable"
                or review["verified_declaration_mappings"] != len(mappings)
                or review["positive_negative_boundary_regressions"] != len(gate["verified_historical_regressions"])
                or review["primary_credit"] != 0
                or review["frozen_primary_denominator"] != 3770):
            raise ValueError("Historical c.230 p1 independent review mismatch")
        attachment["status"] = review["status"]
        attachment["supplemental_model_verification"]["coordinator_acceptance_pending"] = False
        attachment["supplemental_model_verification"]["coordinator_review_evidence"] = C230_HISTORICAL_REVIEW.as_posix()
    by_id[original["archive_identity"]]["historical_source_inventory_candidate"] = attachment
