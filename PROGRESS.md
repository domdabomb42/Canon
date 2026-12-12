# Progress — 2026-12-11

| Measure | Current result |
|---|---:|
| Canon IDs and selected Latin page witnesses | 1,752 / 1,752 |
| Selected English-page witnesses (some historical or mixed) | 1,752 / 1,752 |
| Structural clause records | 3,454 |
| Citation mentions / directed edges | 1,674 / 759 |
| External legal-source phrase mentions | 82 |
| Candidate findings / citation cycles | 18 / 8 |
| Semantic canons / complete canons | 6 partial / 0 complete |
| Semantic fragments / substantive legal theorems | 10 / 0 |
| Semantic canon coverage | 0.342466% partial; 0% complete |
| Provision-version records / source witnesses | 14 / 26 |
| Canons with provision-version evidence | 13 / 1,752 |
| General version-selection proofs / boundary scenarios | 8 / 11 |
| Persistent findings / verified legal inconsistencies | 19 / 0 |
| Verified 2026-12-10 law-in-force snapshot | No |

The original audit baseline had 1,751 selected English texts, 3,133 clause records, 1,313 citation mentions, 680 edges, 17 candidates and seven cycles. These are parser output counts, not certified legal totals. The full offline verifier passes 25 tests, rebuilds Lean, and inspects 136 declarations (65 theorems) with zero unapproved dependencies. The [correction report](SOL_CORRECTION_REPORT.md) records the previous checkpoint; the [version-selection milestone](milestones/ASTRA-001-VERSION-SELECTION.md) describes the continuation.

`ASTRA-001.1` (provision evidence) and `ASTRA-001.2` (recorded-history selection) are complete. `ASTRA-001` remains in progress. The additional `ASTRA-001.3.1` milestone added Magnum Principium and its canon 838 witnesses. Source-history work `ASTRA-001.3.2` remains open. At the user's request, offline witness-scoped semantic tasks now precede it; global law-in-force completeness is not required to prove a clearly delimited local model. The next sequential task is `SEMANTIC-0004` (canon 4). Edition evidence and selection proofs are reported separately and do not increase semantic canon coverage.

The publication-date review for canon 695 paragraph 1 is complete. The registry now cites the newspaper issue dated 26 April 2022 and the instrument's same-day effect clause. Earlier-wording collation and the scope of the canon 699 rescript remain open. [Dated newspaper publication](https://www.osservatoreromano.va/it/news/2022-04/quo-094/recognitum-librum-vi.html)

The offline kinship model covers the counting rules in canon 108 and both directions of affinity in canon 109. Its inputs supply the genealogy, blood relationship and valid marriage. The model proves six properties, including second-degree siblings and fourth-degree first cousins.

Sequential offline milestone: canons 1, 2 and 3 now have individual Lean modules, thirteen proofs, cached Latin fingerprints and independent scope/preservation scenarios. This is 3/1,752 (0.171233%) of the new numerical pass, in addition to existing fragments for 97, 108 and 109. All six remain in the conservative partial semantic category. Completed implementation tasks do not mean complete canonical interpretation or substantive legal certification. See [model boundaries](milestones/SEMANTIC-0001-0003.md).
