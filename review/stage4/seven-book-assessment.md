# Reconciled seven-book assessment

Updated: 2026-12-31

The local inventories and Stage 5 contain 3770 deduplicated versioned clause witnesses. A further 1 historical candidate is tracked separately without primary credit. 3769 are tracked complete under their book-local rubrics; 3769 have a resolvable theorem mapping and source anchor. The remaining 0 are listed individually in `reconciled-unfinished.json`.

| Book | Witnesses | Tracked complete | Complete with verified mapping | Unfinished or mapping gap |
|---|---:|---:|---:|---:|
| I | 378 | 378 | 378 | 0 |
| II | 1127 | 1127 | 1127 | 0 |
| III | 156 | 156 | 156 | 0 |
| IV | 741 | 741 | 741 | 0 |
| V | 120 | 119 | 119 | 0 |
| VI | 462 | 462 | 462 | 0 |
| VII | 786 | 786 | 786 | 0 |

## Reconciliation

- The denominator includes 33 registered amendment witnesses previously absent from Stage 4; 33 have verified mappings and 0 remain unfinished. Stage 5 witnesses still absent: 0.
- Book VI's former 261 pseudo-historical rows came from a live consolidated Code page and have been replaced with 201 OCR-derived clauses from the original 1983 AAS PDF. 188 have agent visual collation; 7 editorial source reviews remain pending. 18 historical comparative English witnesses are registered with their original Latin retained; these do not certify interpretation or current applicability.
- Book VII has 786/786 tracked complete witnesses after merging reviewed parallel mappings; 0 remain open in its current inventory.
- Three Book VII item spans (1572 item 4, 1622 item 6, and 1641 item 4) were recovered from the pinned Latin page with exact offsets and clause hashes. Their Stage 5 `archive-unspanned` IDs alias the recovered archive witness; no extra legislative version was created.
- Every Book I tracked-complete row has a resolvable theorem mapping in the current elaborated declaration registry.
- Mapped declarations, source transcription, mathematical adequacy, legislative applicability, and legal interpretation are separate claims. This assessment verifies declaration identity and local source anchors only.

## Verification

Run `python tools/stage4_book7_coverage.py`, `python tools/reconcile_stage4_witnesses.py`, and `python tools/stage4_seven_book_assessment.py` after the Lean proof audit. The full build and regression results are recorded separately in the final completion progress file.
