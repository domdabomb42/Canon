# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T21:45:24.392821+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**929/3770 primary assessments with individual compile evidence recorded.** 2841 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 839. Unresolved: 328.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 328, 'MINOR': 33}.
Distinct reported repair identifiers: 736 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 76, 'combined': 486, 'substantive_model': 255, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 67, 'combined': 398, 'substantive_model': 232, 'source_provenance': 19, 'declaration_mapping': 18, 'mixed_classification': 2}. Distinct substantive-model repair IDs with explicit type: 632.
Integrated and main-verified batch provisions: 800.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 496. Corrected and reverified within that scope: 443.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 496, 'integrated_corrected_reverified_provisions': 443, 'CATEGORY_3_review_pending_issues': 131, 'CATEGORY_1_review_pending_issues': 26, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 34, 'CATEGORY_1_accepted_uncertainty_issues': 11, 'CATEGORY_3_resolved_issues': 22, 'CATEGORY_2_resolved_issues': 19, 'CATEGORY_2_open_issues': 3, 'CATEGORY_2_blocked_source_issues': 2}. Unclassified or otherwise blocked records: 388; journal errors: 1.
Explicitly structured translation discrepancies: 30. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 40, 'PASS': 56, 'MAJOR': 742, 'UNRESOLVED': 34, 'CRITICAL': 57}. Final grades: {'PASS': 568, 'UNRESOLVED': 328, 'MINOR': 33}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 318 | 275 | 212 | 6 | 37.49 | 12.64 |
| 2 | 796 | 323 | 314 | 69 | 6 | 38.08 | 12.42 |
| 3 | 762 | 288 | 250 | 47 | 5 | 33.95 | 13.96 |
| 4 | 473 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |
| 5 | 473 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |
| 6 | 474 | 0 | 0 | 0 | 0 | 0.0 | Unavailable |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
