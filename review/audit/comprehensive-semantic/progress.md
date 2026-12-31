# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-31T17:49:16.912675+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**2204/3770 primary assessments with individual compile evidence recorded.** 1566 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 1231. Unresolved: 872.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 872, 'MINOR': 51}.
Distinct reported repair identifiers: 1093 (16 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 93, 'combined': 681, 'substantive_model': 435, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 570, 'substantive_model': 406, 'source_provenance': 28, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 979.
Integrated and centrally verified batch provisions: 1200.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 879. Corrected and reverified within that scope: 821.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 879, 'integrated_corrected_reverified_provisions': 821, 'CATEGORY_3_resolved_issues': 110, 'CATEGORY_1_accepted_uncertainty_issues': 22, 'CATEGORY_3_review_pending_issues': 88, 'unclassified_residual_provisions': 192, 'CATEGORY_2_resolved_issues': 88, 'CATEGORY_2_review_pending_issues': 59, 'CATEGORY_1_review_pending_issues': 36, 'CATEGORY_2_blocked_source_issues': 6, 'CATEGORY_2_open_issues': 11, 'CATEGORY_3_blocked_external_issues': 493}. Unclassified or otherwise blocked records: 992; journal errors: 0.
Explicitly structured translation discrepancies: 49. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 45, 'PASS': 452, 'MAJOR': 1384, 'UNRESOLVED': 190, 'CRITICAL': 133}. Final grades: {'PASS': 1281, 'UNRESOLVED': 872, 'MINOR': 51}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 450 | 406 | 231 | 7 | 1.68 | 204.1 |
| 2 | 796 | 458 | 446 | 70 | 8 | 1.71 | 198.19 |
| 3 | 762 | 400 | 362 | 70 | 8 | 1.49 | 243.04 |
| 4 | 473 | 400 | 1 | 280 | 0 | 1.49 | 49.01 |
| 5 | 473 | 146 | 0 | 97 | 0 | 0.54 | 601.47 |
| 6 | 474 | 350 | 16 | 124 | 0 | 1.3 | 95.14 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.

Receipt consistency checks requiring attention

- worker 5, line 147: invalid severity
- worker 5: checkpoint count 390 differs from receipt count 146
