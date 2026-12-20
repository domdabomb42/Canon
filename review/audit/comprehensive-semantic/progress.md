# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T22:56:46.558773+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**969/3770 primary assessments with individual compile evidence recorded.** 2801 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 879. Unresolved: 329.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 329, 'MINOR': 39}.
Distinct reported repair identifiers: 776 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 76, 'combined': 503, 'substantive_model': 278, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 67, 'combined': 415, 'substantive_model': 255, 'source_provenance': 19, 'declaration_mapping': 18, 'mixed_classification': 2}. Distinct substantive-model repair IDs with explicit type: 672.
Integrated and main-verified batch provisions: 850.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 540. Corrected and reverified within that scope: 487.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 540, 'integrated_corrected_reverified_provisions': 487, 'CATEGORY_3_review_pending_issues': 138, 'CATEGORY_1_review_pending_issues': 28, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 44, 'CATEGORY_1_accepted_uncertainty_issues': 10, 'CATEGORY_3_resolved_issues': 22, 'CATEGORY_2_resolved_issues': 20, 'CATEGORY_2_blocked_source_issues': 2}. Unclassified or otherwise blocked records: 404; journal errors: 0.
Explicitly structured translation discrepancies: 31. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 40, 'PASS': 56, 'MAJOR': 774, 'UNRESOLVED': 34, 'CRITICAL': 65}. Final grades: {'PASS': 601, 'UNRESOLVED': 329, 'MINOR': 39}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 331 | 288 | 213 | 6 | 34.22 | 13.47 |
| 2 | 796 | 350 | 341 | 69 | 7 | 36.19 | 12.32 |
| 3 | 762 | 288 | 250 | 47 | 5 | 29.78 | 15.92 |
| 4 | 473 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |
| 5 | 473 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |
| 6 | 474 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
