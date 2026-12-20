# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T19:06:56.970048+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**734/3770 primary assessments with individual compile evidence recorded.** 3036 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 645. Unresolved: 318.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 318, 'MINOR': 4}.
Distinct reported repair identifiers: 552 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 76, 'combined': 343, 'substantive_model': 204, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 67, 'combined': 274, 'substantive_model': 182, 'source_provenance': 10, 'declaration_mapping': 18, 'mixed_classification': 1}. Distinct substantive-model repair IDs with explicit type: 457.
Integrated and main-verified batch provisions: 600.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 311. Corrected and reverified within that scope: 264.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 311, 'integrated_corrected_reverified_provisions': 264, 'CATEGORY_3_review_pending_issues': 88, 'CATEGORY_1_review_pending_issues': 28, 'unclassified_residual_provisions': 193, 'CATEGORY_2_review_pending_issues': 15, 'CATEGORY_1_accepted_uncertainty_issues': 7, 'CATEGORY_3_resolved_issues': 19, 'CATEGORY_2_resolved_issues': 11, 'CATEGORY_2_open_issues': 2, 'CATEGORY_2_blocked_source_issues': 2}. Unclassified or otherwise blocked records: 328; journal errors: 0.
Explicitly structured translation discrepancies: 27. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 38, 'PASS': 55, 'MAJOR': 566, 'UNRESOLVED': 34, 'CRITICAL': 41}. Final grades: {'PASS': 412, 'UNRESOLVED': 318, 'MINOR': 4}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1271 | 266 | 224 | 204 | 5 | 45.54 | 22.07 |
| 2 | 1251 | 241 | 232 | 68 | 4 | 41.26 | 24.48 |
| 3 | 1248 | 227 | 189 | 46 | 4 | 38.86 | 26.27 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
