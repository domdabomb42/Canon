# Stage 5 canon applicability progress

This is a mechanical provision-by-provision assessment of pinned source witnesses. It is not independent legal interpretation or law-in-force certification.

Current canon: **1752**; book: **7**.
Canons individually screened: **1752/1752**. Provisions screened: **3816/3816**.
Exact Latin clause support: **1745 canons, 3806 provisions**; source gaps remain unresolved.
Fully integrated: **0 canons, 0 provisions**. Partially integrated provisions: **5**.

| Book | Canons screened | Screening | Latin supported canons | Fully integrated | Integration | Latin supported provisions |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 203/203 | 100.00% | 203 | 0 | 0.00% | 369 |
| 2 | 543/543 | 100.00% | 542 | 0 | 0.00% | 1121 |
| 3 | 87/87 | 100.00% | 87 | 0 | 0.00% | 156 |
| 4 | 420/420 | 100.00% | 420 | 0 | 0.00% | 741 |
| 5 | 57/57 | 100.00% | 57 | 0 | 0.00% | 120 |
| 6 | 89/89 | 100.00% | 89 | 0 | 0.00% | 522 |
| 7 | 353/353 | 100.00% | 347 | 0 | 0.00% | 777 |

## Unresolved applicability issues

- legislative_history_and_effective_scope_unverified: 3816 provision witnesses
- english_witness_status_requires_review: 1765 provision witnesses
- authority_requires_case_review: 720 provision witnesses
- exception_or_dispensation_requires_case_review: 636 provision witnesses
- stage4_coverage_mapping_pending: 578 provision witnesses
- merged_proof_witness_reconciliation_pending: 567 provision witnesses
- jurisdiction_requires_case_review: 501 provision witnesses
- temporal_requires_case_review: 434 provision witnesses
- earlier_version_history_incomplete: 366 provision witnesses
- precedence_or_conflict_requires_case_review: 147 provision witnesses
- exact_latin_clause_witness_missing: 10 provision witnesses
- english_translation_unavailable: 8 provision witnesses

## Book IV and VII Step 5 revisit

Source and theorem status is taken from the current main-branch Stage 4 coverage files. Seven Book VII parallel Lean modules are now imported on main; the Stage 4 coverage generator has not yet mapped their declarations. The 208 figure below measures the coverage file, not the amount of merged code.

- Book 4: 741 versioned witnesses; 741 source-linked Stage 4 mappings on main; 0 pending there; 0 exact Latin span gaps. Coverage SHA-256: `86695687421237d0e35a22b8bc4c26f33afbae6a98a8412e4fb6810ab3313bdc`.
- Book 7: 786 versioned witnesses; 208 source-linked Stage 4 mappings on main; 578 pending there; 9 exact Latin span gaps. Coverage SHA-256: `307a8b516b64d9d66356846f3f922319d6b81066abfee270f052750937a8693e`.
- Book VII merged parallel modules imported by `CanonLaw.lean`: 7; central proof-to-witness mapping remains pending for the 578 coverage rows.
- Merged assignment evidence: 567 locally reviewed proof rows; 6 source-blocked rows; 5 adequacy-review candidates. Three source spans recovered in focused tests still await central coverage reconciliation.

## Exact Latin clause-span gaps

The linked Latin text was found online where the source has a matching passage. These records still lack a verified exact clause span; no wording is invented.

Whole-corpus follow-up: `review/stage5/latin-gap-review.md`.

| Canon | Provision | Why the exact label has no Latin span |
|---:|---|---|
| 604 | p3 | [amendment_not_on_archive_page](https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html) |
| 1572 | maini4 | [unmarked_number_joined_to_previous_item](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html) |
| 1622 | maini6 | [unmarked_number_joined_to_previous_item](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html) |
| 1641 | maini4 | [unmarked_number_joined_to_previous_item](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html) |
| 1675 | p1 | [subdivision_absent_from_2015_replacement](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) |
| 1675 | p2 | [subdivision_absent_from_2015_replacement](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) |
| 1677 | p3 | [subdivision_absent_from_2015_replacement](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) |
| 1677 | p4 | [subdivision_absent_from_2015_replacement](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) |
| 1684 | p1 | [subdivision_absent_from_2015_replacement](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) |
| 1684 | p2 | [subdivision_absent_from_2015_replacement](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) |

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

## 25-canon checkpoints

- Canons 1–25 (Book 1 at end): 25 mechanically assessed; 42 provisions; 20 with specific condition cues; 0 fully integrated.
- Canons 26–50 (Book 1 at end): 25 mechanically assessed; 30 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 51–75 (Book 1 at end): 25 mechanically assessed; 36 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 76–100 (Book 1 at end): 25 mechanically assessed; 38 provisions; 21 with specific condition cues; 0 fully integrated.
- Canons 101–125 (Book 1 at end): 25 mechanically assessed; 57 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 126–150 (Book 1 at end): 25 mechanically assessed; 51 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 151–175 (Book 1 at end): 25 mechanically assessed; 49 provisions; 15 with specific condition cues; 0 fully integrated.
- Canons 176–200 (Book 1 at end): 25 mechanically assessed; 60 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 201–225 (Book 2 at end): 25 mechanically assessed; 39 provisions; 5 with specific condition cues; 0 fully integrated.
- Canons 226–250 (Book 2 at end): 25 mechanically assessed; 54 provisions; 14 with specific condition cues; 0 fully integrated.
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
- Canons 601–625 (Book 2 at end): 24 mechanically assessed; 44 provisions; 19 with specific condition cues; 0 fully integrated.
- Canons 626–650 (Book 2 at end): 25 mechanically assessed; 62 provisions; 19 with specific condition cues; 0 fully integrated.
- Canons 651–675 (Book 2 at end): 25 mechanically assessed; 59 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 676–700 (Book 2 at end): 25 mechanically assessed; 61 provisions; 21 with specific condition cues; 0 fully integrated.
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
- Canons 1301–1325 (Book 6 at end): 25 mechanically assessed; 130 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1326–1350 (Book 6 at end): 25 mechanically assessed; 190 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1351–1375 (Book 6 at end): 25 mechanically assessed; 122 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 1376–1400 (Book 7 at end): 25 mechanically assessed; 116 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 1401–1425 (Book 7 at end): 25 mechanically assessed; 59 provisions; 16 with specific condition cues; 0 fully integrated.
- Canons 1426–1450 (Book 7 at end): 25 mechanically assessed; 58 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 1451–1475 (Book 7 at end): 25 mechanically assessed; 42 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1476–1500 (Book 7 at end): 25 mechanically assessed; 40 provisions; 13 with specific condition cues; 0 fully integrated.
- Canons 1501–1525 (Book 7 at end): 25 mechanically assessed; 54 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1526–1550 (Book 7 at end): 25 mechanically assessed; 40 provisions; 11 with specific condition cues; 0 fully integrated.
- Canons 1551–1575 (Book 7 at end): 24 mechanically assessed; 37 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 1576–1600 (Book 7 at end): 25 mechanically assessed; 49 provisions; 12 with specific condition cues; 0 fully integrated.
- Canons 1601–1625 (Book 7 at end): 24 mechanically assessed; 61 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1626–1650 (Book 7 at end): 24 mechanically assessed; 63 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1651–1675 (Book 7 at end): 24 mechanically assessed; 71 provisions; 14 with specific condition cues; 0 fully integrated.
- Canons 1676–1700 (Book 7 at end): 23 mechanically assessed; 102 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1701–1725 (Book 7 at end): 25 mechanically assessed; 49 provisions; 17 with specific condition cues; 0 fully integrated.
- Canons 1726–1750 (Book 7 at end): 25 mechanically assessed; 54 provisions; 18 with specific condition cues; 0 fully integrated.
- Canons 1751–1752 (Book 7 at end): 2 mechanically assessed; 3 provisions; 1 with specific condition cues; 0 fully integrated.

Detailed canon and provision records, cue evidence, pending issues, source identifiers, and resume point are in `progress.json`.
