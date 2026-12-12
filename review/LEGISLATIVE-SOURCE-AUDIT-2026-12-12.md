# Legislative source and version audit — 12 December 2026

This is a source and candidate-mapping audit, **not** a certified consolidation or a judgment of law in force. No canon or mathematical rule has been legally certified. The Vatican's Code index is a discovery aid, not an exhaustive amendment register. The investigation identified 13 text changing instruments in the existing ledger and two additional nontextual rescripts; discovery through the requested date remains open.

## Recorded progress

| Measure | Before | After | Boundary |
|---|---:|---:|---|
| Text changing instruments reviewed in ledger | 13 | 13 | Previously recorded; provision collation incomplete |
| Separately recorded nontextual rescripts | 0 | 2 | Canons 588 §2 and 699 §2 |
| Identified affected canon numbers | 145 | 146 | Includes the two rescripts; not exhaustive |
| Registered legislative versions | 35 | 127 | 89 revised Book VI, 3 other new versions |
| Canons with registered versions | 34 | 126 | At least one provision version, not complete history |
| Registered Latin witnesses | 14 | 127 | Latin *Mitis Iudex* and revised Book VI added |
| Registered English witnesses | 33 | 124 | Revised Book VI and *Communis vita* added |
| Affected provision rows lacking resolved version identity | Not calculated | 87 | Candidate triage rows, not certified legal provisions |
| Suspected outdated mathematical mappings established by text evidence | Not calculated | 0 | 149 rule-linked rows still need semantic review |
| Production verification | Pass, 44 tests | Pass, 49 tests | Full offline build and dependency gate; no legal certification |
| Candidate verification | Pass in earlier checkpoint | Pass, 49 tests | Full candidate gate and dependency inspection |

All 1,752 canon identifiers remain represented. The reconciled candidate inventory still has 3,442 provision IDs, with 4,135 generated candidate definitions and 3,000 generated candidate theorems; this audit did not rewrite their substantive formalizations. Registered-version comparison hashes and match flags are now attached to 340 candidate provisions where a unique whole-canon witness is recorded and carried into the unified registry. The new version witnesses are available in the edition registry and local reconstructed witness output. The 2021 Book VI PDFs and the 2015 marriage instrument are independently hashed and span checked. Generated version metadata is rebuilt by the normal pipeline.

## Source findings

* [*Pascite gregem Dei*, Latin constitution](https://www.vatican.va/content/francesco/la/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html) explicitly promulgates a revised Book VI with effect from 8 December 2021 and abrogates the earlier Book VI at that point. The [Latin PDF](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.pdf) and [English PDF](https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6_en.pdf) each yield exactly 89 numbered canon entries, 1311–1399. Their byte hashes, page spans and extracted text hashes are registered. PDF text extraction has word spacing artifacts, especially in the English witness; 79 Book VI source differences still require collation before claiming exact wording agreement. The English PDF omits a period before Canon 1339 §4; the parser now recognizes that boundary without altering the stored witness text.
* [*Mitis Iudex Dominus Iesus*, Latin instrument](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) now supplies separate Latin witnesses for all 21 replacement canons, 1671–1691. The preexisting [English instrument](https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html) supplies the English witnesses. The final canon and intervening article headings have explicit extraction boundaries.
* The ten reported English discrepancies resolve into four leading punctuation artifacts (1672, 1683, 1688, 1690) and six cases where the selected Code page contains earlier English wording (1679, 1681, 1682 §1, 1682 §2, 1685, 1686). This classification concerns source versions, not the validity of their candidate rules. Raw historical page witnesses remain separate.
* [*Communis vita*](https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20190319_communis-vita.html) supplies new Latin and English records for whole Canons 694 and 729, with the instrument's express 10 April 2019 effect date. [*Authenticum charismatis*](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio-20201101_authenticum-charismatis.html) supplies a Latin replacement for Canon 579, with express effect on 10 November 2020. The Vatican page labelled English prints this replacement in Latin, so no English translation was registered from it.
* Three registered versions have no English replacement witness in the registry: *Authenticum charismatis* Canon 579, *Recognitum Librum VI* Canon 695 §1, and *Expedit ut iura* Canon 700. Earlier English Code-page wording must not be silently substituted for these missing translations.
* The [2022 Canon 588 §2 rescript](https://press.vatican.va/content/salastampa/it/bollettino/pubblico/2022/05/18/0371/00782.html) and [2026 Canon 699 §2 rescript](https://press.vatican.va/content/salastampa/en/bollettino/pubblico/2026/05/28/260528f.html) are recorded as restricted authorization effects, not statutory replacements. Their press dates are recorded separately from audience dates. Their exact effective dates remain unresolved pending publication evidence.

## Candidate mapping triage

The generated triage compares registered replacement wording with the candidate provision inventory for all 146 identified affected canons. Of 414 rows, 265 match registered replacement text after the limited comparison, 62 show a language or extraction difference, and 87 lack a resolved source or version identity. There are 149 rule-linked rows in the semantic review backlog. A text difference alone does not establish that a Lean definition is outdated. The machine-readable triage and observed language-specific text differences are in `review/legislative-mapping-triage.json` and `review/legislative-source-discrepancies.json`.

## Open work

1. Register individual replacement provisions for the other instruments in the 13-instrument ledger, especially successive amendments and added or deleted subdivisions. The 20 identified affected canons without a registered version are 111, 112, 230, 295, 296, 535, 588, 750, 868, 1008, 1009, 1086, 1108, 1109, 1111, 1112, 1116, 1117, 1124 and 1127. Canon 588 has a nontextual rescript only. Check publication dates before selecting any unresolved effective date.
2. Collate every Book VI PDF extraction against the printed pages. The two PDFs provide source witnesses, but text-layer spacing defects and subsequent amendments prevent an unqualified current-text claim.
3. Distinguish authentic interpretations, special legislation, derogations and dispensations beyond the two recorded rescripts. Compare the Vatican index with AAS and official publication records through 12 December 2026.
4. Review the 87 unresolved source or version rows and the 149 rule-linked backlog entries with qualified canonical and Astra review. Penal law and matrimonial procedure need particular care.
5. Preserve historical and current witnesses in any future consolidated inventory. Never select a version solely because it has a later date.

The source, date, scope and version questions are also listed in `review/legislative-open-questions.json` for the next audit pass.

## Verification

Targeted edition tests check source hashes, exact spans, missing/duplicate Book VI markers, effective-date boundaries, replacement links, translation gaps and the separation of rescripts from text replacements. The complete offline production and candidate logs are `verification-logs/legislative-audit-production-final.log` and `verification-logs/legislative-audit-candidate-final.log`. The production result is machine-readable in `results/verification.json`. The candidate gate initially exposed Windows default-decoding defects in three existing checkers; their UTF-8 reads were corrected before the passing rerun. A passing kernel check certifies only the generated Lean data and proofs at their stated scope.
