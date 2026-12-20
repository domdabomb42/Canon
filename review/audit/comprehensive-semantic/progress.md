# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T23:54:31.686370+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1118/3770 primary assessments with individual compile evidence recorded.** 2652 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 914. Unresolved: 416.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 416, 'MINOR': 42}.
Distinct reported repair identifiers: 805 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 523, 'substantive_model': 292, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 425, 'substantive_model': 268, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 696.
Integrated and main-verified batch provisions: 900.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 589. Corrected and reverified within that scope: 536.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 589, 'integrated_corrected_reverified_provisions': 536, 'CATEGORY_3_review_pending_issues': 140, 'CATEGORY_1_review_pending_issues': 31, 'unclassified_residual_provisions': 193, 'CATEGORY_2_review_pending_issues': 49, 'CATEGORY_1_accepted_uncertainty_issues': 11, 'CATEGORY_3_resolved_issues': 23, 'CATEGORY_2_resolved_issues': 29, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 82}. Unclassified or otherwise blocked records: 499; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 93, 'MAJOR': 872, 'UNRESOLVED': 37, 'CRITICAL': 75}. Final grades: {'PASS': 660, 'UNRESOLVED': 416, 'MINOR': 42}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 339 | 296 | 213 | 6 | 31.88 | 14.21 |
| 2 | 796 | 356 | 347 | 69 | 7 | 33.48 | 13.14 |
| 3 | 762 | 308 | 270 | 48 | 6 | 28.96 | 15.68 |
| 4 | 473 | 38 | 1 | 30 | 0 | 3.57 | 121.74 |
| 5 | 473 | 27 | 0 | 24 | 0 | 2.54 | 175.67 |
| 6 | 474 | 50 | 0 | 32 | 0 | 4.7 | 90.18 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
