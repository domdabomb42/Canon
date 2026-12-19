# Book II dismissal batch: cc.694–700

Checkpoint: 2026-12-19.

## Scope and result

Completed 33 archive and registered clause witnesses across cc.694–700. Shared structures in `ReligiousDismissal.lean` encode the three c.694 grounds, declaration and confirmation routes, the c.695 offense/exception and defense sequence, c.696 cause thresholds, c.697 warning/referral sequence, direct defense, collegial review, version-specific c.699 authority, and c.700 appeal deadlines.

The archive c.699 §2 bishop route remains distinct from the 2022 major-superior/council-consent version. The c.700 30-day archive/2022 route remains distinct from the separately registered 2023 10-day text. The 2019 c.694 witness is separately mapped at whole-canon level and its clause fragments reuse a theorem only where the exact registered Latin text matches the archive witness.

Book II coverage after this batch: 1,124/1,127 complete (99.73%), 3 partial at that checkpoint. A follow-on c.729 cross-reference model completed the archive and 2019 witnesses; current coverage is 1,126/1,127 complete (99.91%), with original c.746 as the only remaining partial.

## Limits

Theorems are conditional models of explicit source conditions. They do not decide facts, imputability, proof sufficiency, proper-law content, the interpretation of dismissal grounds, or law in force. c.729's cross-reference to cc.694–695 and c.746's adaptations for definitively incorporated society members remain separate qualified-review blockers.

## Targeted verification

- `lake build CanonLaw.Stage4.ReligiousDismissal`: passed.
- `python tools/stage4_book2_coverage.py`: passed; all 1,127 versioned source-to-declaration records regenerated and checked.
- `python -m pytest -q tests/test_stage4_book2_inventory.py`: passed (7 tests), including archive/amendment distinctions and the three remaining blockers.

No full repository build, proof dependency audit, full regression suite, or Stage 8 run was performed; those remain deferred until substantive formalization across the books is complete.
