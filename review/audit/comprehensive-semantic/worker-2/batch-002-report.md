# Worker 2 batch 002

Scope includes 50 individually assessed provisions in inventory order from canon 659 paragraph 2 through canon 684 paragraph 2.

Initial grades are {'MAJOR': 35, 'MINOR': 4, 'CRITICAL': 9, 'PASS': 2}. Final grades are {'PASS': 35, 'UNRESOLVED': 15}. There are 48 mathematically corrected provision receipts and 48 distinct mathematical repair IDs. Correction kinds are 24 substantive model and 24 combined model/mapping or model/provenance repairs. Two scoped mathematical PASS receipts needed no model correction, including canon 667 paragraph 2, whose separate transcription correction is graded MINOR to PASS for the source provenance artifact.

Four AAS alternate-source records preserve the original archive coordinates and text. WEB-659-P2 replaces the consequential conjunction at canon 659 paragraph 2, WEB-667-P4 restores assent at canon 667 paragraph 4, and WEB-667-P2/P3 address lexical spelling or punctuation only. The latter provenance corrections are separate from the count of mathematical defects. Canon 672's pinned English incorrectly cites canon 255 paragraph 4; Latin canon 285 paragraph 4 controls the corrected faculty and the exact English remains recorded with mismatch metadata.

Supplemental official 22 September 1983 appendix verification of corrections for canons 652 paragraph 5, 657 paragraph 3, 664 and 666 found the indicated corrected readings in the pinned Latin archive. See batch-002-errata-supplement.json and aas-errata-p353.png. The OCR labels of some paragraph numbers are indistinct, and source fragment matches are recorded with explicit coordinates. No additional semantic change follows from this comparison.

Elapsed receipt time was 51.9 minutes (0.94 provisions per minute). At that observed rate, remaining 1,151 provisions would take approximately 20.3 hours, excluding batch integration, downstream rebuild and independent validation. This is a conditional rate estimate and not a completion prediction.

## Verification

- Private targeted lake build CanonLaw.Stage4.ReligiousFormationAndProfession CanonLaw.Stage4.ReligiousGovernanceAndTransfer passed (111 jobs).
- Cumulative regression fixture has 282 explicit Lean examples. pytest -q tests/test_comprehensive_semantic_worker_2.py tests/test_stage4_book2_inventory.py tests/test_stage4_source_omission_cases.py passed all 17 tests, including the revised c683 paragraph 1 shared fixture.
- audit_batch_proofs.py 2 2 checked 282 declarations with no source-token violations, unresolved mappings, missing inspections or unapproved axiom dependencies.
- In-memory Book II coverage produced 1,127 rows; all 50 batch rows matched expected declaration mappings, pinned raw Latin source and complete coverage status. 138 source-declaration links checked. Four alternate-source coverage rows also matched exactly before and after simulated corrected ingestion metadata. Canon 672 translation mismatch metadata matched the receipt.
- The coordinator regenerates derived files after integration; corrected mapping coverage is technical coverage rather than a source-law certification.

## Unresolved

- CIC:665:p1@archive-be259afe3e25 - Qualified canonical review is required to determine whether an actual absence constitutes lengthy outside-institute residence, the applicable calendrical year calculation and legal qualification of just cause, council consent and each duration-cap exception. The model expressly preserves these inputs and does not derive them.
- CIC:666:main@archive-be259afe3e25 - Qualified canonical review needed to settle whether the paired descriptors joined by et apply jointly to a category of prohibited media or are independently sufficient prohibitions, and to assess particular vocation and chastity risks. Both possibilities remain explicit.
- CIC:667:p4@archive-be259afe3e25 - Qualified interpretation of the scope of diocesan faculty, specific just and grave causes, competent superior assent, and precise applicability of ad tempus vere necessarium to the entry and exit permissions remains needed. The implementation conservatively treats both permissions as cause-, assent- and necessary-period-bound, and does not assert an independent legal interpretation.
- CIC:668:p1@archive-be259afe3e25 - Determining applicable constitutional exception and civil-law validity of a particular testament requires qualified canonical and civil-law review. Formal rule takes these facts as explicit inputs.
- CIC:668:p3@archive-be259afe3e25 - Applicability and content of the contrary proper-law rule and qualification of particular benefits require review; the repair represents the explicit source wording conditionally.
- CIC:668:p4@archive-be259afe3e25 - Qualified review of scope of idem faciat for the later renunciation effective date, role of the expressed wish, and feasibility of civil-law form in particular cases. No later deadline or retrospective effect inferred.
- CIC:669:p1@archive-be259afe3e25 - The interaction with paragraph 2, proper-law habit requirements and any permitted absence of a distinct habit for nonclerical religious needs qualified cross-canon review. No general dispensation inferred.
- CIC:672:main@archive-be259afe3e25 - Qualified review of the substantive constraints of each referenced canon, status of pontifical-right lay institute and proper major superior, and formal cross-canon coherence. Faculty is a sufficient source-specific route, without deciding other possible authorities.
- CIC:677:p1@archive-be259afe3e25 - Determining when prudent adaptation calls for new/opportune means and what faithfulness to the proper mission requires is a canonical prudential judgment. The source phrase does not establish mandatory novelty regardless of context.
- CIC:678:p2@archive-be259afe3e25 - Interpretation of warranted cases and interaction of paragraph 1 bishop's authority with paragraph 2 own-superior obligations in possible conflicting directions requires qualified cross-canon review.
- CIC:679:main@archive-be259afe3e25 - Case-specific judgment of urgent gravissima causa, warning and adequate provision, and procedural effects of referral require qualified canonical review. No inference of automatic removal/dismissal.
- CIC:681:p1@archive-be259afe3e25 - Concrete scope of rights preserved under canon 678 paragraphs 2 and 3, including conflicts between bishop's direction and religious superiors, requires qualified cross-canon review.
- CIC:683:p1@archive-be259afe3e25 - Qualified review of grammatical applicability of religiosis commissa to churches and oratories, separate visitation faculties under other canons, and actual determination of entrustment or necessity. No global exclusion of other lawful visitation authority asserted.
- CIC:683:p2@archive-be259afe3e25 - Qualified review of Quod si contextual scope (including discoveries through delegated visitation), what constitutes futile warning, and permissible remedies. Other legal powers not adjudicated.
- CIC:684:p2@archive-be259afe3e25 - Qualified interpretation of effective secularization indult, definitive competent nonadmission and exact chronology where refusal occurs before completion. Source-specific explicit refusal/denial and obtained indult facts remain supplied premises.

Every scoped PASS concerns the mathematical representation relative to the identified and compared source witness. Qualified canonical review remains necessary for the separately recorded unresolved items and concrete legal application, and current-law status has not been certified.

## Checkpoint

Next provision is CIC:684:p3@archive-be259afe3e25. Continue batch 003.
