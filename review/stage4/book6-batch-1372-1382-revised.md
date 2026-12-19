# Book VI revised batch: cc.1372–1382

Checkpoint: 2026-12-19.

## Scope and result

The batch covers 28 registered 2021 replacement clause witnesses across cc.1372–1382. Source-clause hashes are pinned in the coverage generator; each row maps to one or more substantive Lean theorem declarations. The theorem statements characterize the explicit offense predicates and route distinctions in the shared penalty model. They do not determine disputed facts, imputability, canonical classification, or case-specific liability.

Book VI coverage after this batch: 429/462 complete (92.86%), 33 partial; 499 substantive mapped theorem declarations, 25 assumed-rule mappings and 28 assumed-consequence mappings (both excluded from substantive credit). All 28 witnesses in this batch satisfy the substantive-proof gate.

## Targeted verification

- `lake build CanonLaw.Stage4.PenalLaw`: passed.
- `python tools/stage4_book6_coverage.py`: passed; regenerated Book VI coverage and progress inventory.
- `python -m pytest -q tests/test_stage4_book6_inventory.py`: passed (16 tests), including the batch-specific source-linked completion assertion.

## Limits and next work

Remaining partial revised witnesses concern offense classification and application questions assigned for qualified canonical review. Their conditional models do not certify legal interpretation or current law. The next work should address the remaining substantive proof gaps where predicates can be formalized without resolving those external questions, and continue across the other books. Full repository verification and Stage 8 remain deferred until substantive formalization is complete.
