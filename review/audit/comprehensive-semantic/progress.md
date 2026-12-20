# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T23:21:59.628226+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**982/3770 primary assessments with individual compile evidence recorded.** 2788 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 892. Unresolved: 330.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 330, 'MINOR': 40}.
Distinct reported repair identifiers: 787 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 76, 'combined': 513, 'substantive_model': 281, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 67, 'combined': 419, 'substantive_model': 257, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 679.
Integrated and main-verified batch provisions: 900.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 589. Corrected and reverified within that scope: 536.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 589, 'integrated_corrected_reverified_provisions': 536, 'CATEGORY_3_review_pending_issues': 139, 'CATEGORY_1_review_pending_issues': 28, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 42, 'CATEGORY_1_accepted_uncertainty_issues': 11, 'CATEGORY_3_resolved_issues': 23, 'CATEGORY_2_resolved_issues': 29, 'CATEGORY_2_blocked_source_issues': 2}. Unclassified or otherwise blocked records: 403; journal errors: 0.
Explicitly structured translation discrepancies: 31. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 40, 'PASS': 56, 'MAJOR': 784, 'UNRESOLVED': 34, 'CRITICAL': 68}. Final grades: {'PASS': 612, 'UNRESOLVED': 330, 'MINOR': 40}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 332 | 289 | 213 | 6 | 32.9 | 13.98 |
| 2 | 796 | 350 | 341 | 69 | 7 | 34.68 | 12.86 |
| 3 | 762 | 300 | 262 | 48 | 6 | 29.73 | 15.54 |
| 4 | 473 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |
| 5 | 473 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |
| 6 | 474 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
