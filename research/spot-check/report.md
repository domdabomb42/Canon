# Independent 390-item spot-check audit

Audit ID: `lean-canon-independent-spot-check-2026-12-19`

Result: **390 items assessed** across Stages 4, 5, 7, and 8. No original implementation was modified for this audit.

## Executive findings

The strongest issues are three Stage 4 source-to-rule mismatches and a Stage 5 source-provenance bug. The random Stage 4 sample also had a high unresolved share, so its eight PASS items should not be read as an overall correctness rate. Stage 7 sampled theorem links were present and conditional, but Stage 8 does not execute the Stage 7 registry. All 20 end-to-end scenarios therefore stopped at that handoff.

The user has now reported Book VI complete. The current local Book VI coverage artifact records 462 complete and 0 partial clause witnesses; the frozen audit baseline recorded 434 complete and 28 partial. Other Stage 4 Book IV source and coverage files also changed after the freeze. The statistical results below remain tied to the frozen near-final baseline across all stages; the current Book VI source-to-rule issues noted below were rechecked after finalization. The post-freeze worktree difference is listed in [post-freeze-delta.json](post-freeze-delta.json). Mathematical completion does not establish historical source accuracy, canonical interpretation, completeness of amendment history, or law in force.

## Quantitative results

### Random samples and finite-population estimates

Confidence intervals are equal-tailed exact 95% hypergeometric intervals. They estimate only each frozen random-sample population. High-risk and recently completed strata are reported separately.

| Stage | Random result | Estimate and exact 95% interval |
|---|---|---|
| 4 | 8 PASS, 7 MINOR, 14 MAJOR, 0 CRITICAL, 71 UNRESOLVED (n=100) | Major/critical: **14.0%** (7.97–22.24%); unresolved: **71.0%** (61.21–79.52%); pass: **8.0%** (3.58–15.05%) |
| 5 | 56 PASS, 1 MAJOR, 1 CRITICAL, 2 UNRESOLVED (n=60) | Major/critical: **3.33%** (0.42–11.46%); pass: **93.33%** (83.90–98.12%) |
| 7 | 56 PASS, 4 MINOR, 0 MAJOR/CRITICAL (n=60) | One-sided exact 95% upper bound on major/critical: **4.67%** of the frozen population (at most 51 of 1,091) |
| 8 | 60 PASS, 0 MAJOR/CRITICAL (n=60) | One-sided exact 95% upper bound on major/critical: **4.85%** of the frozen mapping population (at most 344 of 7,093) |

Stage 8's PASS scores concern formula mapping structure, stored correspondence metadata, opaque-atom handling, and solver qualification. The contemporaneous Lean exports for the frozen mappings were not retained, so this is not a recertification of their correspondence to the current Lean source.

### Targeted samples

| Stage | High-risk | Recently completed |
|---|---|---|
| 4 | 23 UNRESOLVED, 3 MINOR, 3 MAJOR, 1 CRITICAL (n=30) | 17 UNRESOLVED, 1 MINOR, 2 CRITICAL (n=20) |
| 5 | 18 PASS, 1 UNRESOLVED, 1 CRITICAL (n=20) | — |
| 7 | 19 PASS, 1 MINOR (n=20) | — |
| 8 | 20 PASS (n=20) | — |

The targeted strata are not probability estimates and were not combined with the random samples.

## Findings by stage

### Stage 4

1. **CRITICAL — c. 869 §2 reverses the source direction.** The [official archived Latin text](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html) makes conditional baptism unavailable unless serious doubt remains after investigation; the encoded implication uses the doubt condition as the trigger. This was the one high-risk critical finding.
2. **CRITICAL — 1983 c. 1388 §1 is mapped to a different offense.** The [1983 AAS witness](https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf) concerns direct violation of the sacramental seal. [Current PenalLaw.lean](../../CanonLaw/Stage4/PenalLaw.lean) still models ordination without proper jurisdiction at its 1983 c. 1388 declarations. The [pinned clause record](../../review/stage4/book6-1983-source-witnesses.json) records no English translation for this historical clause; the finding rests on the Latin witness, not the paired English text.
3. **CRITICAL — 1983 c. 1392 is mapped to a different offense.** The same pinned AAS Latin witness concerns clerics or religious engaging in prohibited commerce. The current rule models abandonment of ministry for six months. This mismatch remains in the post-finalization file.
4. **MAJOR — other sampled semantic gaps** include omissions or narrowed conditions in c. 1031 §1 (minimum diaconate age), c. 455 §2 (validity versus binding force and promulgation), c. 515 §2 (suppression/alteration and consultation), c. 847 §1 (recent-oil requirement), c. 1125 §1(3) (assurances and non-exclusion), and c. 951 §§1–2 (Mass intention and stipend qualifications). Item-level entries in `stage4-results.json` contain the full selected list and per-item evidence.
5. **UNRESOLVED — source anomalies and qualified review.** One pinned c. 877 §2 capture contains unrelated embedded text. Other rows remain unresolved for historical wording, missing context, translation mismatch, or qualified canonical review. These were not counted as passes.

The Stage 4 random sample's 71 unresolved rows materially limit interpretation of its confidence intervals: the intervals estimate audit score categories for the frozen frame, not a defect-free rate for the corpus.

### Stage 5

1. **CRITICAL — English fallback can be credited as Latin support.** [Current `assess_clause`](../../tools/stage5_applicability_review.py) falls back from `latin_text` to English `text`, then treats the presence of a page-level witness object as support for a Latin witness and source span. The frozen reconciled inventory had 15 raw candidates. Exact canon/provision matching to frozen final progress confirms **13** still marked `english_only`, mechanically assessed, and source-span-present; two candidates were excluded because the final progress rows reflect a recovered split or a registered bilingual amendment. The sample directly includes c. 1177 §3 and c. 1183 §3, one random and one high-risk. No confirmed Latin clause span exists for those English-only records.
2. **MAJOR — Mitis Iudex c. 1685 has a mismatched English witness.** The registered Latin is the citation/session rule, while the paired English passage is the c. 1687 notification/register rule. The Latin version evidence remains separate; translation pairing needs repair or an unavailable-translation label.
3. **UNRESOLVED — c. 112 De concordia applicability.** The sampled registry record has no exact Latin text/span or effective date. The audit leaves applicability unresolved rather than inferring a date.

The official instruments state effective dates for Pascite gregem Dei (8 December 2021), Mitis Iudex (8 December 2015), and Competentias quasdam decernere (15 February 2022). Those date checks do not certify law in force for every sampled provision or case. [Pascite gregem Dei](https://www.vatican.va/content/francesco/la/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html), [Mitis Iudex](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html), [Competentias](https://www.vatican.va/content/francesco/en/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html).

### Stage 7

The frozen population contains 1,091 registry rows: 48 integrated, 963 partial, 78 external, and 2 blocked. The random sample contained 5 integrated rows, 7 external, and 48 partial; the high-risk sample contained 3 integrated and 17 partial. All 19 distinct sampled theorem names exist in Lean, and selected integrated rows expose their declared endpoints. Theorems remain conditional on explicit premises; their presence does not validate source meaning or case identity.

Some bridge case structures carry event or identity fields that predicates do not consume. These are MINOR modeling limitations, not evidence that the proved conditional implications are false. Both blocked rows remain blocked without inferred bridges.

### Stage 8 and end-to-end handoff

The frozen Stage 8 mapping pool contains 7,093 mapping rows. Of the 80 sampled maps, stored correspondence labels and opaque-atom constraints were intact, and **321** synthetic formula/query comparisons agreed between the Python evaluator and Z3. All SAT models are abstract witnesses only. The current Stage 8 adapter reports `available_registry_metadata_only` and imports **zero** solver rules from Stage 7.

**End-to-end: 0 of 20 completed; all 20 stopped at the Stage 7-to-Stage 8 handoff.** The case records identify available same-canon Stage 4/5 sample rows and exact Stage 8 endpoint mappings where present. Same-canon references do not prove identical provision or legislative-version scope. No production legal conclusion was emitted.

## Book VI finalization update

The user reports Book VI is now done. The current local Book VI coverage artifact states:

- 462/462 versioned clause witnesses complete; 0 partial.
- 566 substantive mapped theorems, with 0 mapped assumed rules and 0 mapped assumed consequences.
- 194/201 original 1983 clause witnesses visually collated by the project agent; independent transcription review remains pending.
- Current Stage 8 coverage lists 462 eligible Book VI provisions. Stage 7 registry integration remains metadata-only in Stage 8, with 0 solver rules.

`CanonLaw/Stage4/PenalLaw.lean` changed after the audit freeze. The two 1983 mismatch findings above were checked against the current file and remain present. The other 390-item confidence intervals remain baseline-specific; they are not presented as estimates for the post-finalization Book VI state. The separate update record is [book6-finalization-update.json](book6-finalization-update.json).

## Prioritized remediation

### P0 — correct source identity and prevent unsupported provenance

1. Correct the c. 869 §2 rule direction and separate 1983 and revised Book VI c. 1388/c. 1392 models by pinned source version. Recheck the source-to-theorem registry after correction.
2. Change Stage 5's Latin witness gate to require actual Latin text and an exact Latin clause span/hash. Keep `english_only` rows unresolved and remove unsupported `mechanically_assessed`/`source_span_present` credit. Reconcile the 13 confirmed records before using their applicability screens.

### P1 — repair translation and cross-stage execution

3. Repair c. 1685 English pairing or explicitly mark its translation unavailable; recheck neighboring amendment pairings.
4. Implement and verify an explicit Stage 7-to-Stage 8 bridge import that preserves theorem premises and unknown evidence. Until then, report Stage 7 metadata as non-executable.
5. Review the Stage 4 major-omission list against the source clauses, with independent source and canonical review for the difficult interpretations identified by repository policy.

### P2 — close source and sampling limits

6. Resolve the c. 877 §2 source capture anomaly and complete independent review of the 1983 AAS clause transcriptions. Do not treat mathematical completion as transcription approval.
7. Once the finalized Book VI population and regenerated artifacts are stable, draw a new random sample from that finalized frame if estimates for the current tree are needed. Do not reuse the old intervals for the updated population.

## Reproduction

See [methodology.md](methodology.md), [sample-manifest.json](sample-manifest.json), [findings.csv](findings.csv), [verification-results.json](verification-results.json), [execution-results.json](execution-results.json), [post-freeze-delta.json](post-freeze-delta.json), and the stage-level result files. The 16 frozen input hashes verified without mismatch. The audit's current verification limits are described in `verification-results.json` and in the Stage 8 section above.
