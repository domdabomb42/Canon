"""Summarize reconciled seven-book Stage 4 and Stage 5 witness coverage."""
from __future__ import annotations

import json
import datetime
from pathlib import Path

from reconcile_stage4_witnesses import ROOT, STAGE, inventory


def main() -> None:
    reconciled = inventory()
    book7 = json.loads((STAGE / "book7-coverage.json").read_text(encoding="utf-8"))
    book6 = json.loads((STAGE / "book6-coverage.json").read_text(encoding="utf-8"))
    historical_english = sum(row.get("version_track") == "pinned_1983_archive_witness"
        and row.get("english_language_status") == "verified_historical_comparative_translation"
        for row in book6["provisions"])
    books = []
    for row in reconciled["by_book"]:
        books.append({"book": "I II III IV V VI VII".split()[row["book"]-1],
            "book_number": row["book"], "versioned_clause_witnesses": row["witnesses"],
            "tracked_complete": row["tracked_complete"],
            "complete_rows_with_theorem_mappings": row["complete_with_verified_mapping"],
            "partial_or_unstarted_or_mapping_gap": row["unfinished_or_mapping_gap"]})
    result = {"title": "Stage 4 and Stage 5 reconciled seven-book mathematical formalization assessment",
        "assessment_date": datetime.date.today().isoformat(),
        "versioned_clause_witnesses": reconciled["witnesses"],
        "supplemental_historical_candidates_without_primary_credit": len(
            reconciled["supplemental_historical_candidates_without_primary_credit"]),
        "tracked_complete": sum(b["tracked_complete"] for b in books),
        "complete_rows_with_theorem_mappings_found_in_lean": sum(b["complete_rows_with_theorem_mappings"] for b in books),
        "tracked_partial_or_unstarted": reconciled["unfinished_count"],
        "stage5_additional_registered_witnesses": reconciled["stage5_registered_additions_in_stage4"],
        "stage5_additional_registered_witnesses_unfinished": sum(
            row.get("registered_addition", False) for row in reconciled["unfinished"]),
        "stage5_witnesses_still_absent": len(reconciled["stage5_witnesses_absent_from_stage4"]),
        "books": books,
        "book7_version_tracks": {"archive": sum(r["version_track"] == "pinned_archive_page_witness" for r in book7["provisions"]),
            "registered_2015": sum(r["version_track"] == "registered_amendment_witness" for r in book7["provisions"])},
        "reconciliation_file": "review/stage4/reconciled-unfinished.json",
        "global_limits": [
            "Book-local completion rubrics differ and remain source-relative. This total does not certify substantive adequacy for every mapped theorem.",
            "Declaration identity is checked against the elaborated proof dependency audit; source anchors are local witness metadata, not independent transcription review.",
            "Unfinished counts include registered amendment witnesses without a verified model and tracked-complete rows without a resolvable theorem mapping.",
            "Historical and amended versions remain separate. No law-in-force determination, English translation certification, or legal interpretation approval is implied."]}
    (STAGE / "seven-book-assessment.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lines = ["# Reconciled seven-book assessment", "", f"Updated: {result['assessment_date']}", "",
        f"The local inventories and Stage 5 contain {reconciled['witnesses']} deduplicated versioned clause witnesses. "
        f"A further {result['supplemental_historical_candidates_without_primary_credit']} historical candidate is tracked separately without primary credit. "
        f"{result['tracked_complete']} are tracked complete under their book-local rubrics; "
        f"{result['complete_rows_with_theorem_mappings_found_in_lean']} have a resolvable theorem mapping and source anchor. "
        f"The remaining {reconciled['unfinished_count']} are listed individually in `reconciled-unfinished.json`.", "",
        "| Book | Witnesses | Tracked complete | Complete with verified mapping | Unfinished or mapping gap |",
        "|---|---:|---:|---:|---:|"]
    for book in books:
        lines.append(f"| {book['book']} | {book['versioned_clause_witnesses']} | {book['tracked_complete']} | {book['complete_rows_with_theorem_mappings']} | {book['partial_or_unstarted_or_mapping_gap']} |")
    book7_open = [r for r in book7["provisions"] if r.get("mathematical_formalization") != "complete"]
    book1_mapping_gaps = books[0]["tracked_complete"] - books[0]["complete_rows_with_theorem_mappings"]
    lines += ["", "## Reconciliation", "",
        f"- The denominator includes {result['stage5_additional_registered_witnesses']} registered amendment witnesses previously absent from Stage 4; {result['stage5_additional_registered_witnesses'] - result['stage5_additional_registered_witnesses_unfinished']} have verified mappings and {result['stage5_additional_registered_witnesses_unfinished']} remain unfinished. Stage 5 witnesses still absent: {result['stage5_witnesses_still_absent']}.",
        f"- Book VI's former 261 pseudo-historical rows came from a live consolidated Code page and have been replaced with 201 OCR-derived clauses from the original 1983 AAS PDF. {book6['mathematical_coverage']['historical_agent_visually_collated_witnesses']} have agent visual collation; {book6['mathematical_coverage']['historical_editorially_normalized_source_reviews_pending']} editorial source reviews remain pending. {historical_english} historical comparative English witnesses are registered with their original Latin retained; these do not certify interpretation or current applicability.",
        f"- Book VII has {book7['mathematical_coverage']['complete_clause_witnesses']}/{len(book7['provisions'])} tracked complete witnesses after merging reviewed parallel mappings; {len(book7_open)} remain open in its current inventory.",
        "- Three Book VII item spans (1572 item 4, 1622 item 6, and 1641 item 4) were recovered from the pinned Latin page with exact offsets and clause hashes. Their Stage 5 `archive-unspanned` IDs alias the recovered archive witness; no extra legislative version was created.",
        (f"- Book I has {book1_mapping_gaps} tracked-complete rows without a theorem mapping in the current elaborated declaration registry."
         if book1_mapping_gaps else
         "- Every Book I tracked-complete row has a resolvable theorem mapping in the current elaborated declaration registry."),
        "- Mapped declarations, source transcription, mathematical adequacy, legislative applicability, and legal interpretation are separate claims. This assessment verifies declaration identity and local source anchors only.", "",
        "## Verification", "",
        "Run `python tools/stage4_book7_coverage.py`, `python tools/reconcile_stage4_witnesses.py`, and `python tools/stage4_seven_book_assessment.py` after the Lean proof audit. The full build and regression results are recorded separately in the final completion progress file.", ""]
    (STAGE / "seven-book-assessment.md").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
