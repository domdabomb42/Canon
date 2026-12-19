# Book I batch: c. 158 §2

Updated: 2026-12-19

## Scope

Added a clause-specific theorem joining the three modeled designation routes (ordinary election, compromise, and an explicit contrary-rule input) to an identified presentation and route-specific selected candidate. The contrary rule's content remains an external premise, and office effects after acceptance/confirmation remain separate conditional readings.

## Checkpoint

- Book I clause witnesses: 370.
- Complete relative to local witness: 367; partial: 0; unstarted: 3.
- c.158 §2 is now linked to the composed route theorem and its source-specific election models.

## Targeted verification

- `lake build CanonLaw.Stage4.GroupPresentationRoutes`: passed.
- `python tools/stage4_coverage.py`: passed; regenerated Book I coverage.
- `python -m pytest -q tests/test_stage4_reconciliation.py`: passed (10 tests).

The remaining three unstarted rows are registered 2016 witnesses for cc.111 and 112; their models need version-specific formalization. Full repository verification and Stage 8 remain deferred.
