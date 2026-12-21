# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T01:13:38.102033+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1251/3770 primary assessments with individual compile evidence recorded.** 2519 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 987. Unresolved: 460.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 460, 'MINOR': 45}.
Distinct reported repair identifiers: 867 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 562, 'substantive_model': 326, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 456, 'substantive_model': 299, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 758.
Integrated and main-verified batch provisions: 950.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 637. Corrected and reverified within that scope: 583.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 637, 'integrated_corrected_reverified_provisions': 583, 'CATEGORY_3_review_pending_issues': 117, 'CATEGORY_1_review_pending_issues': 30, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 38, 'CATEGORY_1_accepted_uncertainty_issues': 14, 'CATEGORY_3_resolved_issues': 53, 'CATEGORY_2_resolved_issues': 42, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 124}. Unclassified or otherwise blocked records: 505; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 111, 'MAJOR': 959, 'UNRESOLVED': 37, 'CRITICAL': 103}. Final grades: {'PASS': 746, 'UNRESOLVED': 460, 'MINOR': 45}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 350 | 307 | 214 | 7 | 29.28 | 15.09 |
| 2 | 796 | 393 | 383 | 69 | 7 | 32.88 | 12.26 |
| 3 | 762 | 334 | 296 | 49 | 6 | 27.94 | 15.32 |
| 4 | 473 | 59 | 1 | 45 | 0 | 4.94 | 83.87 |
| 5 | 473 | 46 | 0 | 34 | 0 | 3.85 | 110.95 |
| 6 | 474 | 69 | 0 | 49 | 0 | 5.77 | 70.16 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
