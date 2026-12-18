# Stage 4H Book VII progress

Updated: 2026-12-18

## Scope and source witnesses

- Canons 1400-1752: 353 canons; 727 archive clause witnesses and 59 separately registered replacement witnesses.
- Clause spans are recovered only by exact unique matches within hash-verified pinned Latin page spans. Unmatched clauses remain explicit source blockers.
- The 2015 *Mitis Iudex Dominus Iesus* replaces canons 1671-1691 effective 8 December 2015. Archive and replacement text remain distinct; applicability is not certified.

## Formalization status

- Versioned clause witnesses: 786 (727 pinned archive rows plus 59 separately registered 2015 replacement rows).
- Unique `(canon, clause)` identities across those rows: 727; every registered replacement clause ID overlaps an archive clause ID. The requested total of 756 does not reconcile to these verified local inventories; no clauses are fabricated to bridge the 29-row discrepancy.
- Complete: 208; partial (clause-mapped but blocked by source witness): 0; unstarted (no clause-specific mapping): 578.
- Complete count requires a clause-specific substantive theorem mapping. Existing per-canon candidate gates are not counted as complete.
- A reusable typed procedural model now represents case types, parties, states, acts, jurisdiction, petition adequacy, citation, evidence, deadlines, appeals, finality, execution, and separated judgment assessments. Its proved transition checks are infrastructure, not clause coverage credit.

## Verification and blockers

- `lake build`: passed, 1,952 jobs.
- `python tools/audit.py`: passed, 15,879 declarations and 7,343 theorems; zero violations. The audit permits only `propext` and Lean kernel `Quot.sound`; no local axioms, `sorry`, or `admit`.
- `python -m pytest tests/test_stage4_book7_inventory.py -q`: passed, 4 tests. The full regression suite has not been rerun since the latest Book VII edits.
- `python tools/stage4_book7_coverage.py`: regenerated hash-checked source rows and resolved declaration mappings; nine archive labels have no unique exact clause span.
- `book7-blockers.json` records each unmapped clause and legislative/source limitations.
- Targeted Vatican official-source review confirms the 2015 replacement and checks the catalogued 2016, 2021, and 2022 Code amendment instruments; this is not a complete law-in-force or particular-law determination.
- Checkpoint status: 208/786 versioned clause witnesses complete, 0 partial, 578 unstarted. Preserve archive and 2015 replacement records separately; do not treat duplicate clause IDs as the same source witness.
- This is not a claim of complete Book VII formalization.
