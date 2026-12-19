# Spot-check audit progress

Checkpoint generated 2026-12-19T17:10:44.900748+00:00. All 390 sampled items now have item-level scores.

## Frozen stages

- Stage 4: 100 random, 30 high-risk, 20 recently completed. Source-first review and frozen module links recorded.
- Stage 5: 60 random, 20 high-risk. Source, version, and unresolved-applicability fields recorded.
- Stage 7: 60 random and 20 high-risk; both blocked candidates were separately inspected.
- Stage 8: 60 random and 20 high-risk; sampled formulas have correspondence metadata and solver check fields.
- End-to-end: 20 scenario attempts are recorded; all stop at the Stage 7 to Stage 8 adapter.

## Book VI finalization update

The user has now reported Book VI complete. The frozen baseline recorded 434 complete and 28 partial clause witnesses; the current Stage 4 coverage artifact records 462 complete and 0 partial. The current Stage 8 coverage also lists 462 eligible Book VI provisions. The original 390-item sample and its intervals remain tied to the frozen near-final baseline. Current coverage does not certify transcription, interpretation, amendment completeness, or law in force. See `book6-finalization-update.json`.

## Verification boundary

The 16 frozen input hashes, 390-item sample, Stage 5 provenance checks, Stage 7 theorem links, and 321 synthetic Stage 8/Z3 comparisons passed. Stage 5 (6 tests), Stage 7 (6 tests), Stage 8 engine (28 tests), the Stage 5 Lean test, five targeted Stage 7 builds, and full `lake build` (1,986 jobs) passed. The full build reported linter warnings. The frozen Stage 8 mapping artifact has no contemporaneous Lean exports in the snapshot, so current Lean-source correspondence was not recertified. Command outcomes are recorded in `verification-results.json`.
