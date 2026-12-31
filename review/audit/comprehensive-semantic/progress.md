# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-31T21:17:45.981986+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**2418/3770 primary assessments with individual compile evidence recorded.** 1352 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 1248. Unresolved: 926.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 926, 'MINOR': 51}.
Distinct reported repair identifiers: 1109 (16 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 93, 'combined': 697, 'substantive_model': 436, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 585, 'substantive_model': 407, 'source_provenance': 28, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 995.
Integrated and centrally verified batch provisions: 1300.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 982. Corrected and reverified within that scope: 922.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 982, 'integrated_corrected_reverified_provisions': 922, 'CATEGORY_3_resolved_issues': 117, 'CATEGORY_1_accepted_uncertainty_issues': 28, 'CATEGORY_3_review_pending_issues': 82, 'unclassified_residual_provisions': 192, 'CATEGORY_2_resolved_issues': 131, 'CATEGORY_2_review_pending_issues': 34, 'CATEGORY_1_review_pending_issues': 31, 'CATEGORY_2_blocked_source_issues': 5, 'CATEGORY_2_open_issues': 4, 'CATEGORY_3_blocked_external_issues': 541}. Unclassified or otherwise blocked records: 1036; journal errors: 0.
Explicitly structured translation discrepancies: 51. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 45, 'PASS': 601, 'MAJOR': 1399, 'UNRESOLVED': 238, 'CRITICAL': 135}. Final grades: {'PASS': 1441, 'UNRESOLVED': 926, 'MINOR': 51}.

| Worker | Assigned | Compile-verified receipts | Remaining | Corrected (reported) | Unresolved | Batches | Remaining hours |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 451 | 341 | 407 | 231 | 7 | Unavailable |
| 2 | 796 | 461 | 335 | 449 | 71 | 8 | Unavailable |
| 3 | 762 | 413 | 349 | 375 | 75 | 8 | Unavailable |
| 4 | 473 | 473 | 0 | 1 | 324 | 0 | 0 |
| 5 | 473 | 146 | 327 | 0 | 97 | 0 | Unavailable |
| 6 | 474 | 474 | 0 | 16 | 128 | 0 | 0 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Per-worker ETA is unavailable without active-work timing; baseline wall time includes idle and shared compiler waits.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.

Receipt consistency checks requiring attention

- worker 5, line 147: invalid severity
- worker 5: checkpoint count 473 differs from receipt count 146
