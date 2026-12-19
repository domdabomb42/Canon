# Book I batch: cc. 29 and 132 §1

Updated: 2026-12-19

## Scope

Added clause-specific theorems for the competent recipient of a legislative decree (c.29) and the delegated-execution ground for habitual faculties (c.132 §1). The results are conditional on the modeled juridical predicates and do not classify a real text or office relationship.

## Checkpoint

- Book I local inventory remains 367/367 complete relative to its local witnesses.
- The c.29 and c.132 §1 declarations now include named theorem evidence in the regenerated clause mappings.
- The merged seven-book reconciliation remains at its prior checkpoint because that global inventory is intentionally deferred until the final coverage regeneration.

## Targeted verification

- `lake build CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Stage4.GovernancePowerRules`: passed.
- `python tools/stage4_coverage.py`: passed.
- `python -m pytest -q tests/test_stage4_reconciliation.py`: passed (10 tests).

No full repository audit or Stage 8 run was performed.
