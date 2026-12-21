# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T02:24:31.384793+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1327/3770 primary assessments with individual compile evidence recorded.** 2443 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 1027. Unresolved: 483.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 483, 'MINOR': 45}.
Distinct reported repair identifiers: 905 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 568, 'substantive_model': 360, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 462, 'substantive_model': 330, 'source_provenance': 24, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 795.
Integrated and main-verified batch provisions: 1050.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 735. Corrected and reverified within that scope: 679.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 735, 'integrated_corrected_reverified_provisions': 679, 'CATEGORY_3_resolved_issues': 82, 'CATEGORY_1_accepted_uncertainty_issues': 18, 'CATEGORY_3_review_pending_issues': 89, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 33, 'CATEGORY_1_review_pending_issues': 27, 'CATEGORY_2_resolved_issues': 58, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 147}. Unclassified or otherwise blocked records: 492; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 124, 'MAJOR': 998, 'UNRESOLVED': 47, 'CRITICAL': 117}. Final grades: {'PASS': 799, 'UNRESOLVED': 483, 'MINOR': 45}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 370 | 326 | 214 | 7 | 28.17 | 14.98 |
| 2 | 796 | 400 | 389 | 69 | 8 | 30.45 | 13.0 |
| 3 | 762 | 349 | 311 | 49 | 6 | 26.57 | 15.54 |
| 4 | 473 | 70 | 1 | 55 | 0 | 5.33 | 75.62 |
| 5 | 473 | 58 | 0 | 41 | 0 | 4.42 | 93.98 |
| 6 | 474 | 80 | 0 | 55 | 0 | 6.09 | 64.69 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
