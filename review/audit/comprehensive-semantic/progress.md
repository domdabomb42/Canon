# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T00:39:00.374943+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1214/3770 primary assessments with individual compile evidence recorded.** 2556 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 974. Unresolved: 443.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 443, 'MINOR': 45}.
Distinct reported repair identifiers: 856 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 557, 'substantive_model': 318, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 451, 'substantive_model': 293, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 747.
Integrated and main-verified batch provisions: 900.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 589. Corrected and reverified within that scope: 536.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 589, 'integrated_corrected_reverified_provisions': 536, 'CATEGORY_3_review_pending_issues': 146, 'CATEGORY_1_review_pending_issues': 32, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 51, 'CATEGORY_1_accepted_uncertainty_issues': 12, 'CATEGORY_3_resolved_issues': 23, 'CATEGORY_2_resolved_issues': 29, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 107}. Unclassified or otherwise blocked records: 532; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 104, 'MAJOR': 938, 'UNRESOLVED': 37, 'CRITICAL': 94}. Final grades: {'PASS': 726, 'UNRESOLVED': 443, 'MINOR': 45}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 350 | 307 | 214 | 7 | 30.77 | 14.37 |
| 2 | 796 | 385 | 376 | 69 | 7 | 33.84 | 12.14 |
| 3 | 762 | 328 | 290 | 49 | 6 | 28.83 | 15.05 |
| 4 | 473 | 52 | 1 | 41 | 0 | 4.57 | 92.1 |
| 5 | 473 | 38 | 0 | 29 | 0 | 3.34 | 130.22 |
| 6 | 474 | 61 | 0 | 41 | 0 | 5.36 | 77.02 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
