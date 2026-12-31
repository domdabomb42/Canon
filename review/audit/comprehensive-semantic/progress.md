# Comprehensive Stage 4 semantic audit progress

Updated 2026-12-31T16:11:00.950065+00:00. Baseline commit `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`.

**1923/3770 primary assessments with individual compile evidence recorded.** 1847 remaining, including 0 pending receipts.
This is the schema-valid lower bound. Worker 5 has 104 further compiled receipts after ordinal 146 that consolidation excludes because category names were placed in severity fields; the original records are preserved and a compatibility/remediation request is open. The two consistency errors below prevent a definitive primary total.
Worker-reported corrected provision receipts: 1183. Unresolved: 768.
Residual non-PASS grades are retained in unresolved.json: {'UNRESOLVED': 768, 'MINOR': 51}.
Distinct reported repair identifiers: 1060 (1 corrected receipts awaiting a repair identifier).
Reported primary repair kinds by receipt: {'pending_classification': 78, 'combined': 656, 'substantive_model': 427, 'source_provenance': 3, 'declaration_mapping': 19}. Distinct repair IDs, including related repair references: {'pending_classification': 68, 'combined': 545, 'substantive_model': 398, 'source_provenance': 28, 'declaration_mapping': 18, 'mixed_classification': 3}. Distinct substantive-model repair IDs with explicit type: 946.
Integrated and main-verified batch provisions: 1150.
Integrated provisions with final PASS or independently reviewed closure and no open issues: 831. Corrected and reverified within that scope: 773.
Unresolved policy issue counts: {'integrated_semantically_verified_provisions': 831, 'integrated_corrected_reverified_provisions': 773, 'CATEGORY_3_resolved_issues': 94, 'CATEGORY_1_accepted_uncertainty_issues': 20, 'CATEGORY_3_review_pending_issues': 100, 'unclassified_residual_provisions': 192, 'CATEGORY_2_resolved_issues': 71, 'CATEGORY_2_review_pending_issues': 46, 'CATEGORY_1_review_pending_issues': 37, 'CATEGORY_2_open_issues': 24, 'CATEGORY_2_blocked_source_issues': 6, 'CATEGORY_3_blocked_external_issues': 396, 'CATEGORY_3_open_issues': 1}. Unclassified or otherwise blocked records: 854; journal errors: 0.
Explicitly structured translation discrepancies: 47. Further differences are documented in individual receipt comparisons.
Initial grades: {'MINOR': 45, 'PASS': 300, 'MAJOR': 1353, 'UNRESOLVED': 94, 'CRITICAL': 131}. Final grades: {'PASS': 1104, 'UNRESOLVED': 768, 'MINOR': 51}.

| Worker | Assigned | Compile-verified receipts | Corrected (reported) | Unresolved | Batches | Provisions/hour | Remaining hours (provisional) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 792 | 439 | 395 | 228 | 7 | 1.64 | 214.62 |
| 2 | 796 | 450 | 438 | 70 | 8 | 1.69 | 205.22 |
| 3 | 762 | 386 | 348 | 65 | 7 | 1.45 | 259.99 |
| 4 | 473 | 270 | 1 | 199 | 0 | 1.01 | 200.68 |
| 5 | 473 | 146 | 0 | 97 | 0 | 0.55 | 597.8 |
| 6 | 474 | 232 | 1 | 109 | 0 | 0.87 | 278.41 |

Worker receipts are provisional until reviewed, built and integrated. Untriaged and pending Category 1 findings are completion failures. Category 2 and 3 findings require repair and re-verification. Rates include startup and interruptions.

Final integration, downstream rebuild, 30 scenarios and independent 390-item audit remain pending.

Receipt consistency checks requiring attention

- worker 5, line 147: invalid severity
- worker 5: checkpoint count 250 differs from receipt count 146
