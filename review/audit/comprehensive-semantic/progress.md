# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T04:40:42.596520+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1457/3770 primary assessments with individual compile evidence recorded.** 2313 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 1079. Unresolved: 536.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 536, 'MINOR': 51}.
Distinct reported repair identifiers: 958 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 587, 'substantive_model': 393, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 477, 'substantive_model': 364, 'source_provenance': 28, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 844.
Integrated and main-verified batch provisions: 1100.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 782. Corrected and reverified within that scope: 725.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 782, 'integrated_corrected_reverified_provisions': 725, 'CATEGORY_3_resolved_issues': 94, 'CATEGORY_1_accepted_uncertainty_issues': 20, 'CATEGORY_3_review_pending_issues': 87, 'unclassified_residual_provisions': 192, 'CATEGORY_2_resolved_issues': 71, 'CATEGORY_2_review_pending_issues': 31, 'CATEGORY_1_review_pending_issues': 28, 'CATEGORY_2_blocked_source_issues': 5, 'CATEGORY_3_blocked_external_issues': 197}. Unclassified or otherwise blocked records: 540; journal errors: 0.
Explicitly structured translation discrepancies: 33. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 151, 'MAJOR': 1081, 'UNRESOLVED': 58, 'CRITICAL': 126}. Final grades: {'PASS': 870, 'UNRESOLVED': 536, 'MINOR': 51}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 401 | 357 | 216 | 7 | 26.03 | 15.02 |
| 2 | 796 | 417 | 406 | 69 | 8 | 27.07 | 14.0 |
| 3 | 762 | 353 | 315 | 49 | 7 | 22.92 | 17.85 |
| 4 | 473 | 96 | 1 | 75 | 0 | 6.23 | 60.49 |
| 5 | 473 | 86 | 0 | 58 | 0 | 5.58 | 69.32 |
| 6 | 474 | 104 | 0 | 69 | 0 | 6.75 | 54.8 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
