# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T00:06:48.479615+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1150/3770 primary assessments with individual compile evidence recorded.** 2620 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 935. Unresolved: 425.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 425, 'MINOR': 44}.
Distinct reported repair identifiers: 823 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 538, 'substantive_model': 298, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 437, 'substantive_model': 274, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 714.
Integrated and main-verified batch provisions: 900.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 589. Corrected and reverified within that scope: 536.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 589, 'integrated_corrected_reverified_provisions': 536, 'CATEGORY_3_review_pending_issues': 143, 'CATEGORY_1_review_pending_issues': 33, 'unclassified_residual_provisions': 194, 'CATEGORY_2_review_pending_issues': 50, 'CATEGORY_1_accepted_uncertainty_issues': 11, 'CATEGORY_3_resolved_issues': 23, 'CATEGORY_2_resolved_issues': 29, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 89}. Unclassified or otherwise blocked records: 513; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 97, 'MAJOR': 896, 'UNRESOLVED': 37, 'CRITICAL': 79}. Final grades: {'PASS': 681, 'UNRESOLVED': 425, 'MINOR': 44}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 346 | 303 | 214 | 6 | 31.92 | 13.97 |
| 2 | 796 | 363 | 354 | 69 | 7 | 33.49 | 12.93 |
| 3 | 762 | 315 | 277 | 49 | 6 | 29.06 | 15.38 |
| 4 | 473 | 42 | 1 | 32 | 0 | 3.87 | 111.23 |
| 5 | 473 | 31 | 0 | 27 | 0 | 2.86 | 154.54 |
| 6 | 474 | 53 | 0 | 34 | 0 | 4.89 | 86.1 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
