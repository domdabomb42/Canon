# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-21T01:40:13.733645+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1270/3770 primary assessments with individual compile evidence recorded.** 2500 remaining, including 0 pending receipts.
Worker-reported corrected provision receipts: 995. Unresolved: 466.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 466, 'MINOR': 45}.
Distinct reported repair identifiers: 875 (0 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 77, 'combined': 565, 'substantive_model': 331, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 459, 'substantive_model': 304, 'source_provenance': 23, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 766.
Integrated and main-verified batch provisions: 1000.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 685. Corrected and reverified within that scope: 631.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 685, 'integrated_corrected_reverified_provisions': 631, 'CATEGORY_3_resolved_issues': 82, 'CATEGORY_1_accepted_uncertainty_issues': 18, 'CATEGORY_3_review_pending_issues': 88, 'unclassified_residual_provisions': 192, 'CATEGORY_2_review_pending_issues': 32, 'CATEGORY_1_review_pending_issues': 26, 'CATEGORY_2_resolved_issues': 50, 'CATEGORY_2_blocked_source_issues': 4, 'CATEGORY_3_blocked_external_issues': 130}. Unclassified or otherwise blocked records: 472; journal errors: 0.
Explicitly structured translation discrepancies: 32. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 41, 'PASS': 116, 'MAJOR': 970, 'UNRESOLVED': 39, 'CRITICAL': 104}. Final grades: {'PASS': 759, 'UNRESOLVED': 466, 'MINOR': 45}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 350 | 307 | 214 | 7 | 28.23 | 15.65 |
| 2 | 796 | 400 | 389 | 69 | 7 | 32.27 | 12.27 |
| 3 | 762 | 336 | 298 | 49 | 6 | 27.11 | 15.72 |
| 4 | 473 | 62 | 1 | 47 | 0 | 5.0 | 82.17 |
| 5 | 473 | 50 | 0 | 36 | 0 | 4.03 | 104.87 |
| 6 | 474 | 72 | 0 | 51 | 0 | 5.81 | 69.21 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.
