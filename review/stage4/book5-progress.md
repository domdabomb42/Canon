# Stage 4C Book V progress

## Source dependency and structural reconciliation

The missing reconciled inventory was regenerated from the repository's pinned
local Vatican corpus with the existing pipeline. `tools/ingest.py --offline`
verified the cached page hashes against `data/source_lock.json` and rebuilt
1,752 Latin and 1,752 English canon records. `tools/edition_registry.py
--offline`, `tools/audit_provisions.py`, and
`tools/build_reconciled_inventory.py` rebuilt the registered version records
and clause inventory. The pipeline reported 3,442 / 3,442 candidate provisions
matching the reconciled inventory.

Book V contains 57 canons. Its archived page parser emits 114 entries, including
20 numbered subclauses nested under six parent entries. The registered
reconciliation has 112 selected clause entries. The two counts differ because
the 2022 replacement witnesses for cc.1308 and 1310 use different clause
structures and wording. The Stage 4 inventory retains the 114 archived entries
and adds six amendment clauses as separate versioned witnesses, for 120 rows.
All 120 Latin and English clause spans are mapped to exact normalized source
text and have hashes tied to locked source bytes or registered evidence
slices.

Eight archived clauses from cc.1308 and 1310 are not the same text as the
registered 2022 replacement: six reuse clause labels with different Latin
text; two old labels are absent from the replacement. They remain separate
rows. The amendment record gives 15 February 2022 as its effective date, but
the amendment history is marked incomplete and no case-specific law-in-force
certification is made.

## Formalization work

New typed Stage 4 models cover the source-scoped rules for acquisition and
ownership, public and private goods, offerings and their designated purposes,
fundraising and collections, administration and financial oversight,
alienation permissions and safeguards, and pious dispositions and foundations.
The c.1308 and c.1310 models distinguish archived wording from the 2022
registered amendment. Tests include counterexamples for diverted purpose-bound
offerings, stable-patrimony gifts outside the modeled c.1285 permission,
liability cases left open by supplied conditions, and the changed c.1308 and
c.1310 routes. External law, threshold values, facts, and authority findings
remain explicit inputs.

Implementation batches:

1. Cc.1254-1272: goods capacity, ownership, offerings, collections, sacred
   goods, prescription links, and diocesan support.
2. Cc.1273-1289: administration assignment, consultation and consent,
   inventory, diligence, accounting, liability, employment, and resignation.
3. Cc.1290-1298: civil-contract dependencies, alienation permission,
   valuation, proceeds, remedies, leases, and conflict transactions.
4. Cc.1299-1310: pious dispositions, fiduciaries, foundations, Mass
   obligations, and versioned c.1310 modification routes.

## Coverage status

- Canons with clause-level source records: 57 / 57.
- Versioned clause-witness rows: 120 (114 archived plus 6 amendment clauses).
- Provisional Stage 4 declaration mappings: 120 / 120.
- Mathematically complete clauses: 0 / 120. Every row remains partial until
  clause adequacy is reviewed against the exact witness and the relevant
  exception and cross-canon structure.
- Source byte and clause-span hash correspondence: verified for all 120 rows.
- Source transcription, translation, interpretation, and legislative
  applicability certification: open.
- Full `lake build`: passed (1,916 jobs).
- Proof audit: 10,019 declarations and 4,329 theorems inspected; 0 violations.
- Full regression suite: 74 tests passed.
- No implementation edits were made in `canon_local`; the full repository test
  suite did run its existing `tests/test_canon_local.py` regression tests.

## Remaining blockers

1. Qualified review of Latin transcription and English translation, including
   all nested source subdivisions.
2. Proof adequacy review of the provisional clause-to-declaration mappings;
   no row is counted complete based on a generic predicate or a trivial result.
3. Qualified version and applicability review for cc.1308 and 1310, with the
   archived and 2022 witnesses kept distinct.
4. Supply and review of civil law, particular law, conference thresholds,
   statutes, custom, donor terms, and adjudicated facts wherever a rule depends
   on them.

All available clause witnesses have been addressed with provisional mappings
and source-scoped models. The work is not certified as complete mathematical
formalization or qualified legal review; each row remains partial pending the
reviews listed above.
