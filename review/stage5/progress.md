# Stage 5 canon applicability progress

This is a mechanical provision-by-provision assessment of pinned source witnesses. It is not independent legal interpretation or law-in-force certification.

Current canon: **1752**; book: **7**.
Canons individually screened: **1752/1752**. Provisions screened: **3770/3770**.
Verified clause-level Latin evidence: **1752 canons, 3770 provisions**; **3770** have exact coordinates and **0** have a matching clause hash without coordinates. Source gaps remain unresolved.
Fully integrated: **0 canons, 0 provisions**. Partially integrated provisions: **6**.

| Book | Canons screened | Screening | Latin supported canons | Fully integrated | Integration | Latin supported provisions |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 203/203 | 100.00% | 203 | 0 | 0.00% | 378 |
| 2 | 543/543 | 100.00% | 543 | 0 | 0.00% | 1127 |
| 3 | 87/87 | 100.00% | 87 | 0 | 0.00% | 156 |
| 4 | 420/420 | 100.00% | 420 | 0 | 0.00% | 741 |
| 5 | 57/57 | 100.00% | 57 | 0 | 0.00% | 120 |
| 6 | 89/89 | 100.00% | 89 | 0 | 0.00% | 462 |
| 7 | 353/353 | 100.00% | 353 | 0 | 0.00% | 786 |

## Registered source text reconciliation

Stage 5 reconciles exact pinned registered-instrument Latin slices for 446 amendment identities. 12 identities have a different Latin text hash in Stage 4 coverage; 0 proof-to-text mappings remain pending, and known alternate-extractor cases are separately identified. Identity-level hashes, source URLs, and prior Stage 4 source witnesses are in `progress.json`. No interpretive or law-in-force conclusion is recorded.

## Unresolved applicability issues

- legislative_history_and_effective_scope_unverified: 3770 provision witnesses
- english_witness_status_requires_review: 3024 provision witnesses
- authority_requires_case_review: 722 provision witnesses
- exception_or_dispensation_requires_case_review: 637 provision witnesses
- jurisdiction_requires_case_review: 502 provision witnesses
- temporal_requires_case_review: 437 provision witnesses
- earlier_version_history_incomplete: 381 provision witnesses
- english_translation_unavailable: 242 provision witnesses
- precedence_or_conflict_requires_case_review: 142 provision witnesses
- source_transcription_review_pending: 105 provision witnesses
- source_witness_conflict_review_pending: 93 provision witnesses
- translation_semantic_discrepancy_requires_review: 41 provision witnesses
- official_erratum_applicability_review_pending: 23 provision witnesses
- alternate_english_witness_verification_pending: 18 provision witnesses
- supplementary_authority_effective_scope_review_pending: 2 provision witnesses
- english_page_contains_latin_not_english_translation: 1 provision witnesses

## Book IV and VII Step 5 revisit

Source and theorem status is taken from the current main-branch Stage 4 coverage files. The Book VII coverage generator now maps reviewed parallel declarations to their source witnesses. Five adequacy candidates remain uncredited.

- Book 4: 741 versioned witnesses; 741 source-linked Stage 4 mappings on main; 0 pending there; 0 exact Latin span gaps. Coverage SHA-256: `1ab526ad2aaa6066f869260cc77d2884d55a1a02f5f4fa81145d5592bba89eec`.
- Book 7: 786 versioned witnesses; 786 source-linked Stage 4 mappings on main; 0 pending there; 0 exact Latin span gaps. Coverage SHA-256: `24a5216605b22ff3943a749c73a2e30faa5ab6608d598f976413b090af35dc1e`.
- Book VII merged parallel modules imported by `CanonLaw.lean`: 7; central proof-to-witness mapping has been regenerated.
- Merged assignment evidence: 567 locally reviewed proof rows; 6 source-blocked rows; 5 adequacy-review candidates. Three source spans recovered in focused tests are now reconciled in the central Book VII inventory.

## Source inventory change review

Source inventory SHA-256 changed from `ff7696b0b9fedd880e055c4ff502d7b0c2fd2fa5659d4b49a2edf2c739e8fb56` to `192d7772ff679d2d0020eb0be56cd0a7bf19b6a2020e3875eb661b38763b9c04` after source reconciliation.
All 3770 saved identities were reassessed; Latin text hash changes: 8; Latin source page hash changes: 7.
English witness changes are recorded separately and do not certify translation quality or law in force.
- CIC:1685:main@archive-7eb4bdf06c28: English text hash `f7ba54c43bff6727f97f0dd7651737662dafbaddb2e4c96aad9b4f6c19e62732` to `92cf216d9ca2cd88d1a85275192309d7b68e27d6a878a4d45d7d77c06fe9318c`; The earlier embedded c.1685 notification/register text was replaced by the translation under the revised Briefer Process heading.

## New theorems and verification

- LegislativeApplicability.lean: confirmation requires every gate; unknown selection abstains; reviewed-case result requires explicit source/fact soundness premises.
- ApplicabilityTests.lean: synthetic and generated version boundary, negative, unresolved, and contested cases checked by decide.
- lake build and tools/audit.py passed; see review/stage5/report.md and verification-logs/stage5-proof-audit.log.
- All 71 checkpoint ranges cover canons 1-1752 without gaps; 18 additional registered amendment witnesses were screened.
- BooksIVVIIApplicability.lean: recorded c.1675 replacement boundary; conditional c.1071 license/necessity and c.1630 usable-day route; compiled in lake build.
- Current main imports all seven Book VII parallel modules; central Stage 4 coverage still needs proof-to-witness reconciliation for 578 rows.
- lake build passed: 1,953 jobs after merged Book VII imports and Step 5 changes.
- Proof audit passed: 18,099 declarations, 8,527 theorems, zero violations and zero unapproved axiom dependencies.
- Full unittest regression passed: 99 tests.
- Focused Book VII parallel pytest passed: 51 tests.
- Step 5 tracker unittest passed: 5 tests.
- Book VII merged proof inventory: 567 assigned source-relative theorem rows indexed; 6 source-blocked legacy labels and 5 adequacy candidates retained; 3 span recoveries await central coverage.
- Existing unittest regression suite passed: 94 tests; verification-logs/stage5-regression.log.
- Prior repository-wide regression checkpoint: 94 tests passed before exact-source-witness hardening; verification-logs/stage5-regression.log.
- Current source-witness regression run: 10 tests passed (9 Stage 5 evidence-gate tests and 1 source-parser test); verification-logs/stage5-source-witness-regression.log.

## 25-canon checkpoints

- Canons 1–25 (Book 1 at end): 25 mechanically assessed; 42 provisions; 20 with specific condition cues; 0 fully integrated.
- Canons 26–50 (Book 1 at end): 25 mechanically assessed; 30 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 51–75 (Book 1 at end): 25 mechanically assessed; 36 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 76–100 (Book 1 at end): 25 mechanically assessed; 38 provisions; 21 with specific condition cues; 0 fully integrated.
- Canons 101–125 (Book 1 at end): 25 mechanically assessed; 66 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 126–150 (Book 1 at end): 25 mechanically assessed; 51 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 151–175 (Book 1 at end): 25 mechanically assessed; 49 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 176–200 (Book 1 at end): 25 mechanically assessed; 60 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 201–225 (Book 2 at end): 25 mechanically assessed; 39 provisions; 5 with specific condition cues; 0 fully integrated.
- Canons 226–250 (Book 2 at end): 25 mechanically assessed; 54 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 251–275 (Book 2 at end): 25 mechanically assessed; 47 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 276–300 (Book 2 at end): 25 mechanically assessed; 56 provisions; 21 with specific condition cues; 0 fully integrated.
- Canons 301–325 (Book 2 at end): 25 mechanically assessed; 47 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 326–350 (Book 2 at end): 25 mechanically assessed; 49 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 351–375 (Book 2 at end): 25 mechanically assessed; 53 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 376–400 (Book 2 at end): 25 mechanically assessed; 57 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 401–425 (Book 2 at end): 25 mechanically assessed; 46 provisions; 23 with specific condition cues; 0 fully integrated.
- Canons 426–450 (Book 2 at end): 25 mechanically assessed; 65 provisions; 21 with specific condition cues; 0 fully integrated.
- Canons 451–475 (Book 2 at end): 25 mechanically assessed; 53 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 476–500 (Book 2 at end): 25 mechanically assessed; 58 provisions; 23 with specific condition cues; 0 fully integrated.
- Canons 501–525 (Book 2 at end): 25 mechanically assessed; 50 provisions; 20 with specific condition cues; 0 fully integrated.
- Canons 526–550 (Book 2 at end): 25 mechanically assessed; 64 provisions; 20 with specific condition cues; 0 fully integrated.
- Canons 551–575 (Book 2 at end): 25 mechanically assessed; 42 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 576–600 (Book 2 at end): 25 mechanically assessed; 39 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 601–625 (Book 2 at end): 25 mechanically assessed; 43 provisions; 19 with specific condition cues; 0 fully integrated.
- Canons 626–650 (Book 2 at end): 25 mechanically assessed; 62 provisions; 19 with specific condition cues; 0 fully integrated.
- Canons 651–675 (Book 2 at end): 25 mechanically assessed; 59 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 676–700 (Book 2 at end): 25 mechanically assessed; 67 provisions; 21 with specific condition cues; 0 fully integrated.
- Canons 701–725 (Book 2 at end): 25 mechanically assessed; 50 provisions; 8 with specific condition cues; 0 fully integrated.
- Canons 726–750 (Book 3 at end): 25 mechanically assessed; 44 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 751–775 (Book 3 at end): 25 mechanically assessed; 37 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 776–800 (Book 3 at end): 25 mechanically assessed; 46 provisions; 10 with specific condition cues; 0 fully integrated.
- Canons 801–825 (Book 3 at end): 25 mechanically assessed; 38 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 826–850 (Book 4 at end): 25 mechanically assessed; 63 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 851–875 (Book 4 at end): 25 mechanically assessed; 48 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 876–900 (Book 4 at end): 25 mechanically assessed; 39 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 901–925 (Book 4 at end): 25 mechanically assessed; 36 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 926–950 (Book 4 at end): 25 mechanically assessed; 37 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 951–975 (Book 4 at end): 25 mechanically assessed; 46 provisions; 22 with specific condition cues; 0 fully integrated.
- Canons 976–1000 (Book 4 at end): 25 mechanically assessed; 35 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 1001–1025 (Book 4 at end): 25 mechanically assessed; 41 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 1026–1050 (Book 4 at end): 25 mechanically assessed; 58 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 1051–1075 (Book 4 at end): 25 mechanically assessed; 49 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 1076–1100 (Book 4 at end): 25 mechanically assessed; 50 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 1101–1125 (Book 4 at end): 25 mechanically assessed; 57 provisions; 20 with specific condition cues; 0 fully integrated.
- Canons 1126–1150 (Book 4 at end): 25 mechanically assessed; 41 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 1151–1175 (Book 4 at end): 25 mechanically assessed; 42 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 1176–1200 (Book 4 at end): 25 mechanically assessed; 47 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1201–1225 (Book 4 at end): 25 mechanically assessed; 36 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 1226–1250 (Book 4 at end): 25 mechanically assessed; 37 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 1251–1275 (Book 5 at end): 25 mechanically assessed; 37 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 1276–1300 (Book 5 at end): 25 mechanically assessed; 54 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 1301–1325 (Book 6 at end): 25 mechanically assessed; 125 provisions; 19 with specific condition cues; 0 fully integrated.
- Canons 1326–1350 (Book 6 at end): 25 mechanically assessed; 165 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1351–1375 (Book 6 at end): 25 mechanically assessed; 110 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 1376–1400 (Book 7 at end): 25 mechanically assessed; 98 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 1401–1425 (Book 7 at end): 25 mechanically assessed; 59 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 1426–1450 (Book 7 at end): 25 mechanically assessed; 58 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 1451–1475 (Book 7 at end): 25 mechanically assessed; 42 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1476–1500 (Book 7 at end): 25 mechanically assessed; 40 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 1501–1525 (Book 7 at end): 25 mechanically assessed; 54 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1526–1550 (Book 7 at end): 25 mechanically assessed; 40 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 1551–1575 (Book 7 at end): 25 mechanically assessed; 37 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 1576–1600 (Book 7 at end): 25 mechanically assessed; 49 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 1601–1625 (Book 7 at end): 25 mechanically assessed; 61 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1626–1650 (Book 7 at end): 25 mechanically assessed; 63 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1651–1675 (Book 7 at end): 25 mechanically assessed; 71 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 1676–1700 (Book 7 at end): 25 mechanically assessed; 102 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1701–1725 (Book 7 at end): 25 mechanically assessed; 49 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1726–1750 (Book 7 at end): 25 mechanically assessed; 54 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1751–1752 (Book 7 at end): 2 mechanically assessed; 3 provisions; 1 with specific condition cues; 0 fully integrated.

Detailed canon and provision records, cue evidence, pending issues, source identifiers, and resume point are in `progress.json`.
