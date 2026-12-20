# Worker 2 batch 001

Scope covers 50 individually assessed provisions in inventory order from canon 641 through canon 659 paragraph 1.

Initial grades are {'MAJOR': 33, 'MINOR': 3, 'PASS': 1, 'UNRESOLVED': 1, 'CRITICAL': 12}.

Final grades are {'PASS': 45, 'UNRESOLVED': 5}. 48 provision receipts report a correction, with 46 distinct recorded repair IDs (including additional child-specific corrections). Shared necessity-direction repairs at canons 656 and 658 remain one repair per parent direction, with independent child assessments.

Observed rate between the first and last receipts was 0.97 provisions per minute (50.3 minutes). The resulting estimated 20.5 hours remaining is conditional on that observed rate and excludes batch integration, downstream rebuild and independent assessment; later books may be substantially more complex.

## Verification

- lake build CanonLaw.Stage4.ReligiousFormationAndProfession passed (107 jobs).
- Worker cumulative regression compiled with 137 explicit Lean examples; pytest -q tests/test_comprehensive_semantic_worker_2.py tests/test_stage4_book2_inventory.py tests/test_stage4_source_omission_cases.py passed all 17 tests.
- audit_batch_proofs.py 2 1 checked 122 declarations with no source-token violations, missing inspections, unresolved declaration mappings or unapproved axiom dependencies.
- Book II coverage generator built 1,127 rows in memory; all 50 batch source-to-declaration rows matched the expected mapping, exact pinned Latin source and complete coverage status. 124 declaration links were checked. Derived reports are regenerated on integration.

## Unresolved

- CIC:643:p1i3@archive-be259afe3e25 - Qualified canonical review of the actual canon 684 exception and its application to both status categories, including the scope of an existing sacred bond where the target institute may be the same. AGENTS.md reserves difficult exceptions and cross-canon interpretation.
- CIC:648:p1@archive-be259afe3e25 - Qualified canonical review needed for time reckoning and actual credit toward novitiate community months under canon 647 paragraph 3, including the relationship between authorized alternate-house group residence and the community-time requirement. The amended gate accepts independently established credit and preservation evidence.
- CIC:649:p1@archive-be259afe3e25 - Qualified canonical review of legal duration reckoning, treatment of interrupted absence for make-up (the text expressly aggregates for invalidity), and exclusion or credit of canon 647 paragraph 3 and canon 648 paragraph 2 periods. The corrected model uses externally established counted absence and explicit preserved-provision evidence instead of deciding those exceptional cases.
- CIC:653:p2@archive-be259afe3e25 - Qualified review remains necessary for the meaning of a doubtful suitability judgment, actual proper-law and competent-authority conditions, calendrical six-month calculation and interaction between this probation extension and canon 648 paragraph 3's overall novitiate limit. The model gives a scoped clause-specific authorization, not a complete extension or profession-validity judgment.
- CIC:658:maini2@archive-be259afe3e25 - Qualified canonical review needed for the actual ordinary professing date, legal duration calculation, just-cause determination and precise application of the canon 657 paragraph 3 exception to the three-year prerequisite (including continuity and identity of the temporary profession). The gate uses independently established ordinary-date evidence rather than inferring those legal facts.

Every PASS is a scoped comparison of the corrected mathematical representation to its identified pinned source witness. The five unresolved rows include corrected defects whose remaining cross-canon, calendrical or interpretive claims require qualified review. Source hashes, proof integrity and tests do not establish legal interpretation, factual compliance or law-in-force status.

## Checkpoint

Next provision is CIC:659:p2@archive-be259afe3e25. Continue with batch 002.
