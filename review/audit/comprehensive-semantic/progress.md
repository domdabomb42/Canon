# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-20T20:53:29.200542+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**856/3770 primary assessments with individual compile evidence recorded.** 2914 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 766. Unresolved: 328.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 328, 'MINOR': 24}.
Distinct reported repair identifiers: 668 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 76, 'combined': 428, 'substantive_model': 240, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 67, 'combined': 350, 'substantive_model': 217, 'source_provenance': 14, 'declaration_mapping': 18, 'mixed_classification': 2}. Distinct substantive-model repair IDs with explicit type: 569.
Integrated and main-verified batch provisions: 750.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 447. Corrected and reverified within that scope: 394.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 447, 'integrated_corrected_reverified_provisions': 394, 'CATEGORY_3_review_pending_issues': 121, 'CATEGORY_1_review_pending_issues': 27, 'unclassified_residual_provisions': 193, 'CATEGORY_2_review_pending_issues': 37, 'CATEGORY_1_accepted_uncertainty_issues': 10, 'CATEGORY_3_resolved_issues': 22, 'CATEGORY_2_resolved_issues': 13, 'CATEGORY_2_blocked_source_issues': 2}. Unclassified or otherwise blocked records: 380; journal errors: 0.
Explicitly structured translation discrepancies: 29. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 40, 'PASS': 56, 'MAJOR': 673, 'UNRESOLVED': 34, 'CRITICAL': 53}. Final grades: {'PASS': 504, 'UNRESOLVED': 328, 'MINOR': 24}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1271 | 306 | 263 | 212 | 6 | 40.17 | 24.02 |
| 2 | 1251 | 300 | 291 | 69 | 5 | 39.39 | 24.15 |
| 3 | 1248 | 250 | 212 | 47 | 5 | 32.82 | 30.41 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
