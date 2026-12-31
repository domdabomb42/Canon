# Stage 4F Book IV progress

Updated: 2026-12-18

## Scope and provenance

- Canons 834-1253: 420 canons, 724 archived clause witnesses.
- Separately retained registered amendment clause witnesses: 17.
- Archive and amendment texts are not merged. Source hashes and exact text spans/slices are checked from pinned local bytes.
- Law-in-force status, translation alignment, theological interpretation, and source retrieval time are not certified.
- Reuse planned/implemented: existing kinship validation, adoption, personhood, jurisdiction, temporal conditions, office, dispensation, and legal-validity foundations.

## Coverage

- Versioned clause witnesses: 741.
- Complete: 741/741 (100.0%); partial: 0.
- Source-linked typed clause models: 729 archive models; registered amendment witnesses use separate version-specific theorem links.
- Substantive mapped theorem declarations: 768.
- Stage 4 theorem declarations: 1350; distinct mapped theorem names: 1306.

Completion requires an exact Latin witness span and a substantive derived theorem. Theorem wrappers that only return an assumed rule hypothesis count as source-linked models, not completed mathematical formalizations. Amendment witnesses require explicit version-specific theorem links and never inherit archive mappings. See `book4-blockers.json` for source and legal certification limitations.

## Verification

- Full `lake build`: passed (1,952 jobs).
- `python tools/audit.py`: passed (22,800 declarations, 10,076 theorems, zero violations).
- `python -m pytest tests -q`: passed (102 tests).
- `python tools/stage4_book4_coverage.py`: passed source-hash/span and source-to-declaration checks for all 741 clause witnesses; split archive fragments are recovered from their pinned containing-canon witnesses and recorded in the coverage JSON.
