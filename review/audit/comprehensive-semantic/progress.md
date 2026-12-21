# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T00:07:47.894589+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1154/3770 primary assessments with individual compile evidence recorded.** 2616 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 938. Unresolved: 426.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 426, 'MINOR': 44}.
Distinct reported repair identifiers: 826 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 539, 'substantive_model': 300, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 438, 'substantive_model': 276, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 717.
Integrated and main-verified batch provisions: 900.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 589. Corrected and reverified within that scope: 536.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 589, 'integrated_corrected_reverified_provisions': 536, 'CATEGORY_3_review_pending_issues': 143, 'CATEGORY_1_review_pending_issues': 33, 'unclassified_residual_provisions': 194, 'CATEGORY_2_review_pending_issues': 50, 'CATEGORY_1_accepted_uncertainty_issues': 11, 'CATEGORY_3_resolved_issues': 23, 'CATEGORY_2_resolved_issues': 29, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 90}. Unclassified or otherwise blocked records: 514; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 97, 'MAJOR': 898, 'UNRESOLVED': 37, 'CRITICAL': 81}. Final grades: {'PASS': 684, 'UNRESOLVED': 426, 'MINOR': 44}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 347 | 304 | 214 | 6 | 31.96 | 13.92 |
| 2 | 796 | 364 | 355 | 69 | 7 | 33.53 | 12.88 |
| 3 | 762 | 316 | 278 | 49 | 6 | 29.11 | 15.32 |
| 4 | 473 | 42 | 1 | 32 | 0 | 3.87 | 111.4 |
| 5 | 473 | 31 | 0 | 27 | 0 | 2.86 | 154.78 |
| 6 | 474 | 54 | 0 | 35 | 0 | 4.97 | 84.43 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
