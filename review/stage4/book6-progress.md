# Stage 4G Book VI progress

Updated: 2026-12-18

## Scope and source versions

- Canons 1311-1399: 89 canons.
- 1983 archive clause witnesses: 261.
- Registered 2021 replacement clauses: 261.
- Versioned source witnesses: 522; the 1983 text and 2021 revision remain separate.
- The revised Book VI was promulgated on 1 June 2021 and entered into force on 8 December 2021. The local registry also records the 2022 amendment to Book II c.695 §1 as an external cross-reference dependency for cc.1395, 1397, and 1398.
- No later Book VI-specific amendment appears in the local version inventory; that inventory is not a complete certification of current law.

## Formalization and coverage

- Source-linked clause models: 261.
- Complete under the substantive-proof gate: 239/522 (45.8%); partial: 283.
- Revised 2021 clauses mathematically complete: 239/261 (91.6%); remaining revised clauses partial: 22. Archive witnesses remain distinct and are not counted as revised-law implementations.
- Substantive mapped theorem declarations: 245.
- Wrappers that merely restate an assumed norm are tracked as source-linked, not complete.
- Penal procedure is kept dependent on explicit Book VII predicates; no procedural validity is assumed.

## Verification

Verified: `lake build` passed (1,949 jobs); `python tools/audit.py` checked 14,732 declarations with 0 violations; the full regression suite passed (97 tests in 424.04 seconds); the Book VI source-to-declaration validator regenerated 522 versioned witness rows and verified all registered revised clause mappings. Standalone `lake env lean CanonLaw/Stage4/PenalLaw.lean` also compiled. See `book6-blockers.json` for the exact partial clauses and source, interpretation, and procedure blockers.

These checks establish kernel-checked consequences relative to the identified local witnesses. They do not certify transcription beyond the verified hashes/spans, English translation, offense facts, culpability, applicable law in an individual case, or Book VII procedural validity.
