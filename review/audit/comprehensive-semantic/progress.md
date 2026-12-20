# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T18:18:20.597031+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**664/3770 primary assessments with individual compile evidence recorded.** 3106 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 575. Unresolved: 312.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 312, 'MINOR': 4}.
Distinct reported repair identifiers: 487 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 76, 'combined': 298, 'substantive_model': 179, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 67, 'combined': 236, 'substantive_model': 157, 'source_provenance': 8, 'declaration_mapping': 18, 'mixed_classification': 1}. Distinct substantive-model repair IDs with explicit type: 394.
Integrated and main-verified batch provisions: 550.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 263. Corrected and reverified within that scope: 216.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 263, 'integrated_corrected_reverified_provisions': 216, 'CATEGORY_3_review_pending_issues': 80, 'CATEGORY_1_review_pending_issues': 29, 'unclassified_residual_provisions': 205, 'CATEGORY_2_review_pending_issues': 18, 'CATEGORY_1_accepted_uncertainty_issues': 2, 'CATEGORY_2_resolved_issues': 2, 'CATEGORY_3_resolved_issues': 2, 'CATEGORY_2_blocked_source_issues': 1}. Unclassified or otherwise blocked records: 333; journal errors: 0.
Explicitly structured translation discrepancies: 25. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 38, 'PASS': 55, 'MAJOR': 496, 'UNRESOLVED': 34, 'CRITICAL': 41}. Final grades: {'PASS': 348, 'UNRESOLVED': 312, 'MINOR': 4}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1271 | 248 | 206 | 198 | 4 | 49.29 | 20.75 |
| 2 | 1251 | 214 | 205 | 68 | 4 | 42.53 | 24.38 |
| 3 | 1248 | 202 | 164 | 46 | 4 | 40.15 | 26.05 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
