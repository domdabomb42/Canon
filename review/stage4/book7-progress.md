# Stage 4H Book VII progress

Updated: 2026-12-18

## Scope and source witnesses

- Canons 1400-1752: 353 canons; 727 archive clause witnesses and 59 separately registered replacement witnesses.
- Clause spans are recovered only by exact unique matches within hash-verified pinned Latin page spans. Unmatched clauses remain explicit source blockers.
- The 2015 *Mitis Iudex Dominus Iesus* replaces canons 1671-1691 effective 8 December 2015. Archive and replacement text remain distinct; applicability is not certified.

## Formalization status

- Versioned clause witnesses: 786.
- Complete: 786; partial (clause-mapped but blocked by source witness): 0; unstarted (no clause-specific mapping): 0.
- Complete count requires a clause-specific substantive theorem mapping. Existing per-canon candidate gates are not counted as complete.
- A reusable typed procedural model now represents case types, parties, states, acts, jurisdiction, petition adequacy, citation, evidence, deadlines, appeals, finality, execution, and separated judgment assessments. Its proved transition checks are infrastructure, not clause coverage credit.

## Verification and blockers

- Verification is recorded by the coordinator for the current checkpoint; prior build and regression counts are not carried forward after source changes.
- `python tools/stage4_book7_coverage.py`: regenerated hash-checked source rows and resolved declaration mappings; nine archive labels have no unique exact clause span.
- `book7-blockers.json` records each unmapped clause and legislative/source limitations.
- Targeted Vatican official-source review confirms the 2015 replacement and checks the catalogued 2016, 2021, and 2022 Code amendment instruments; this is not a complete law-in-force or particular-law determination.
- Next batches: adjudicative jurisdiction and tribunal roles; ordinary contentious process and proof; appeal/finality; 2015 matrimonial process by its separate witnesses; penal process; administrative recourse; pastor removal and transfer.
- This is not a claim of complete Book VII formalization.
