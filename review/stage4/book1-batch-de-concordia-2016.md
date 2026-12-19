# Book I batch: 2016 cc. 111–112 witnesses

Updated: 2026-12-19

## Scope

Added version-specific mappings for the 2016 c.111 whole text and §1, and the 2016 c.112 whole text. The c.111 §1 theorem preserves the three textual outcomes: both parents' Latin ascription, concordant choice of Latin Church in the mixed case, and the father's Church absent agreement. The c.112 whole witness maps the separate permission, spouse, child, non-transfer-by-rite-practice, declaration-effect, and register-duty models. These are registered text-to-theorem links, not law-in-force findings.

## Checkpoint

- Book I local clause inventory: 367/367 complete relative to its local witnesses; no partial or unstarted local rows.
- Registered amendment additions complete: 21/33 across Books I–III, up from 18.
- Versioned merged inventory: Book I has 375 complete with verified mappings and 3 remaining unfinished witnesses.

## Targeted verification

- `lake build CanonLaw.Stage4.BaptismalAscription`: passed.
- `python tools/stage4_coverage.py`: passed; source-slice hashes and version-specific declaration names validated.
- `python -m pytest -q tests/test_stage4_reconciliation.py`: passed (10 tests).

Applicability, source-history completeness, and contextual canonical review remain open. Full verification and Stage 8 remain deferred.
