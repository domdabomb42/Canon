# Independent spot-check audit methodology

Audit ID: `lean-canon-independent-spot-check-2026-12-19`

Frozen input capture: 2026-12-19 11:01:43 local, repository head `23a33dc50ecd018e7391d4c8abd5366cabdc4204`

Sampling seed: `42`

## Scope and audit boundary

This audit reviewed 390 selected items across Stages 4, 5, 7, and 8. It assessed the sampled artifacts, their source and version links, their stated assumptions, and their mathematical or integration behavior. A pass does not certify that a source transcription is exact, a legal interpretation is correct, an amendment history is complete, a provision is in force for a case, or case facts are true.

The sample and population estimates use the frozen near-final baseline. The user has since reported Book VI complete. A post-finalization update is recorded in [book6-finalization-update.json](book6-finalization-update.json); it does not replace the original sample or make the confidence intervals estimates for the finalized tree. The current coverage artifact reports 462 complete and 0 partial Book VI clause witnesses, compared with 434 complete and 28 partial at the sample freeze. Other Stage 4 Book IV source and coverage files also changed after the freeze; the observed worktree delta is recorded in [post-freeze-delta.json](post-freeze-delta.json). Accordingly, all 390-item estimates remain baseline-specific across all stages.

## Sampling design

The deterministic sample is recorded item by item in [sample-manifest.json](sample-manifest.json), and the selection code is [sample.py](sample.py). Random selections are without replacement from the stage-specific frame. High-risk and recently completed selections are targeted strata, reported separately and excluded from population estimates.

| Stage | Frozen population | Random | High risk | Recently completed |
|---|---:|---:|---:|---:|
| 4 | 3,741 | 100 | 30 | 20 |
| 5 | 3,770 | 60 | 20 | — |
| 7 | 1,091 | 60 | 20 | — |
| 8 | 7,093 | 60 | 20 | — |

The high-risk selections target items with conditions that commonly affect formal meaning or applicability, including negation, exceptions, thresholds, time limits, authority, jurisdiction, version boundaries, penal consequences, cross-canon links, and unresolved source or translation status. Stage 4's recently completed stratum is a targeted regression check. Neither targeted stratum is added to the corresponding random estimate.

## Review procedures

### Stage 4: source-to-formula review

The source-first records in [source-first-stage4.json](source-first-stage4.json) were reviewed before comparing the selected rule to its frozen declaration link. Review kept Latin/English alignment status, exact source-span status, the source version, parser or extraction limits, and qualified-review deferrals separate. The audit then checked whether the rule's formal direction, conditions, exceptions, quantifiers, actor, authority, and effects preserved the reviewed source. Named theorem declarations and frozen modules were checked separately from semantic correctness.

If a canon requires qualified canonical interpretation under the repository rules, the score remains unresolved. A theorem that proves a formula cannot resolve that interpretation.

### Stage 5: applicability and provenance review

The Stage 5 sample records are in [source-first-stage5.json](source-first-stage5.json). Each row was compared with the frozen progress record for source identity, language, exact clause span, version, translation alignment, and unresolved applicability gates. Effective dates were checked only where an authoritative promulgating instrument states one. The audit did not infer effective dates or law-in-force status from a consolidated page or from a null registry field.

Official instrument checks included [Pascite gregem Dei](https://www.vatican.va/content/francesco/la/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html), [Mitis Iudex Dominus Iesus](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html), and [Competentias quasdam decernere](https://www.vatican.va/content/francesco/en/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html). The sample's De concordia inter Codices record did not supply an effective date; its applicability remains unresolved.

### Stage 7: bridge and reasoning review

The sample was drawn from the frozen integration registry. For integrated rows, the audit checked that theorem names and endpoint declarations exist and reviewed the theorem premises and resulting claims in context. A conditional theorem was not treated as proof of its premises. Blocked and external candidates remained non-integrated. Case identifiers or descriptive fields that predicates do not consume were not counted as identity checks.

### Stage 8: mapping and mathematical checks

The 80 sampled mapping records are reconstructed from the SHA-256-verified frozen mapping artifact. Their stored certificate correspondence labels, opaque-atom status, and solver-result qualifications were inspected. A small synthetic valuation set was evaluated both by the Python formula evaluator and Z3: 321 formula/query comparisons passed.

The contemporaneous Lean export files for the frozen Stage 8 mapping artifact are not part of the frozen snapshot. The current Lean source and mapping exports changed after the baseline, so this spot check does not recertify current-source correspondence. The stored `lean_kernel_verified` label is reported as metadata, not as a fresh kernel run. SAT/UNSAT outcomes are abstract formula checks, not evidence of legal or factual truth.

## Scoring

- **PASS:** sampled evidence supports the limited artifact claim under review; no material discrepancy was identified within that scope.
- **MINOR:** a bounded limitation or documentation/identity issue exists without a demonstrated material direction or consequence error in the sampled claim.
- **MAJOR:** a material omission, mismatch, or handoff limitation can change a rule's scope, completeness, or availability.
- **CRITICAL:** a demonstrated rule direction reversal, wrong source-to-rule identity, or unsafe provenance credit materially undermines the sampled claim.
- **UNRESOLVED:** source, context, version, independent review, or qualified interpretation evidence is insufficient for a pass or a definite error score.

These are audit-severity labels for the sampled artifacts. They are not legal-risk determinations.

## Statistical method

Only the random samples support estimates for their frozen finite populations. The confidence intervals use equal-tailed exact hypergeometric inversion for sampling without replacement. For a random sample with zero major/critical findings, the report also gives a one-sided exact 95% upper bound. High-risk and recently completed samples are descriptive and are never pooled with random results.

The principal Stage 4 and Stage 5 estimates combine only observed MAJOR and CRITICAL scores. UNRESOLVED is reported separately and is not counted as a pass. Exact item counts and intervals are in [summary.json](summary.json).

## Reproduction and integrity

The frozen manifest records 16 input hashes. [verify_spotcheck.py](verify_spotcheck.py) checks those hashes, sample sizes and seed, Stage 5 fallback candidates, Stage 7 theorem links, Stage 8 formulas against synthetic Z3 queries, and the Stage 7-to-Stage 8 adapter. Its latest output is [verification-results.json](verification-results.json). Test and build commands are recorded in [execution-results.json](execution-results.json). Result builders and all sample-level records are under this directory. No original implementation was edited for this audit.
