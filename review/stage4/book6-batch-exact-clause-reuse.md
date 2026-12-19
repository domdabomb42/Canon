# Book VI batch: exact clause-level reuse

Updated: 2026-12-19

## Scope

Mapped six revised 2021 clause witnesses to the already formalized original-clause theorems where both the Latin clause text and clause hash match exactly: c.1391 items 1–3, c.1395 §1, c.1396, and c.1399. The gate requires a visually collated original clause, exact text and hash equality, a complete original direct proof, and an explicit theorem allowlist. It does not infer equality of neighboring text or law-in-force applicability.

## Checkpoint

- Book VI witnesses: 462.
- Complete: 395; partial: 67 (85.50%).
- Whole-canon exact-text reuse: 11; separate exact clause-level reuse: 6.
- Historical direct version-specific mappings: 190.
- Visually collated original witnesses: 194.
- Source-linked models: 462; substantive mapped theorems: 465.
- Assumed-rule mappings: 35; assumed-consequence mappings: 44.

## Targeted verification

- `lake build CanonLaw.Stage4.PenalLaw`: passed.
- `python tools/stage4_book6_coverage.py`: passed; regenerated and validated all 462 versioned rows.
- `python -m pytest -q tests/test_stage4_book6_inventory.py`: passed (15 tests).

Full repository verification and Stage 8 remain deferred until substantive work across all seven books is complete.
