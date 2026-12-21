# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T02:32:50.836192+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1337/3770 primary assessments with individual compile evidence recorded.** 2433 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 1032. Unresolved: 486.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 486, 'MINOR': 45}.
Distinct reported repair identifiers: 914 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 571, 'substantive_model': 362, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 464, 'substantive_model': 333, 'source_provenance': 28, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 800.
Integrated and main-verified batch provisions: 1050.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 735. Corrected and reverified within that scope: 679.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 735, 'integrated_corrected_reverified_provisions': 679, 'CATEGORY_3_resolved_issues': 82, 'CATEGORY_1_accepted_uncertainty_issues': 18, 'CATEGORY_3_review_pending_issues': 90, 'unclassified_residual_provisions': 192, 'CATEGORY_2_resolved_issues': 59, 'CATEGORY_2_review_pending_issues': 35, 'CATEGORY_1_review_pending_issues': 28, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 149}. Unclassified or otherwise blocked records: 498; journal errors: 0.
Explicitly structured translation discrepancies: 33. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 127, 'MAJOR': 1003, 'UNRESOLVED': 47, 'CRITICAL': 119}. Final grades: {'PASS': 806, 'UNRESOLVED': 486, 'MINOR': 45}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 372 | 328 | 215 | 7 | 28.03 | 14.99 |
| 2 | 796 | 402 | 391 | 69 | 8 | 30.29 | 13.01 |
| 3 | 762 | 350 | 312 | 49 | 6 | 26.37 | 15.62 |
| 4 | 473 | 72 | 1 | 55 | 0 | 5.42 | 73.92 |
| 5 | 473 | 60 | 0 | 42 | 0 | 4.52 | 91.36 |
| 6 | 474 | 81 | 0 | 56 | 0 | 6.1 | 64.4 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
