# Book VI batch: revised c.1371 §§1–6

Updated: 2026-12-19

## Scope

Added one shared, source-specific penalty-duty structure for the six revised c.1371 offense routes: warned disobedience, violation of a penal obligation, perjury, pontifical-secret violation, failure to execute a final penal decision, and failure to report where a canonical reporting duty exists. Each clause has a separate constructor theorem from its explicit offense predicate. The model does not classify evidence, imputability, or case-specific liability.

## Checkpoint

- Book VI clause witnesses: 462.
- Complete: 401; partial: 61 (86.80%).
- Historical direct mappings: 190; exact clause-level reuse: 6.
- Substantive mapped theorems: 471.
- Assumed-rule mappings: 35; assumed-consequence mappings: 38.

## Targeted verification

- `lake build CanonLaw.Stage4.PenalLaw`: passed.
- `python tools/stage4_book6_coverage.py`: passed; regenerated all 462 rows and validated the six 2021 source clause hashes against their mappings.
- `python -m pytest -q tests/test_stage4_book6_inventory.py`: passed (15 tests).

Theorems are conditional on the modeled predicates. Full legal interpretation, culpability, and law-in-force review remain separate. Full repository verification and Stage 8 remain deferred.
