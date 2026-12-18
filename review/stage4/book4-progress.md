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
- Complete: 9/741 (1.2%); partial: 732.
- Source-linked typed clause models: 486.
- Substantive mapped theorem declarations: 12.
- Stage 4 theorem declarations: 502; distinct mapped theorem names: 478.

Completion requires an exact Latin witness span and a substantive derived theorem. Theorem wrappers that only return an assumed rule hypothesis count as source-linked models, not completed mathematical formalizations. Amendment witnesses require explicit version-specific theorem links and never inherit archive mappings. See `book4-blockers.json` for each remaining clause.

## Verification

- Full `lake build`: passed (1,944 jobs).
- `python tools/audit.py`: passed (13,712 declarations, 5,991 theorems, zero violations).
- `python -m pytest tests -q`: passed (87 tests).
- `python tools/stage4_book4_coverage.py`: passed source-hash/span and source-to-declaration checks; nine archive clause labels have no exact recoverable source span and remain partial.
