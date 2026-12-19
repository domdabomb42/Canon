# Repository-wide remediation progress

Goal: repair systematic defects identified in the immutable baseline audit, preserve qualified uncertainty, rebuild Stage 8 only after upstream repairs, and then run a fresh 390-item audit plus 40 end-to-end scenarios.

## Checkpoint 2026-12-19 17:26 UTC

- Baseline audit commit: `53c56088295e2920cd000ef4103185d14175d7bb` (`research/spot-check/` is read-only for this goal).
- Working branch: `main`; do not commit or push automatically. Existing worktree changes predate this remediation goal and are preserved.
- Read the pasted remediation specification and current `AGENTS.md`.
- Read the audit report, methodology, sample-level result files, findings CSV, quantitative summary, verification and command logs, Book VI update, post-freeze delta, and E2E records. Generated the initial per-sample remediation registry in `registry.json`.
- Confirmed current source still contains the Stage 5 `latin_text or text` fallback and treats any page-level `source_witness` object as an exact source span.
- Confirmed current c. 869 §2 definition and its test theorem encode a conditional action from the doubt predicate; source says conditional baptism is restricted to cases meeting the conditions.
- Confirmed historical c. 1388 and c. 1392 declarations still use the revised-law ordination and ministry-abandonment offense structures.
- Stage 8 currently reports registry metadata only and zero Stage 7 solver rules. Do not rebuild Stage 8 until Stage 4, Stage 5, and Stage 7 repairs are complete.
- New fresh-audit seed is `20261220`. No new sample has been drawn or inspected.

## Phase status

| Phase | Status |
|---|---|
| 1. Root-cause analysis and registry | In progress; registry generated, individual unresolved review pending |
| 2. Stage 4 repository-wide repairs | Not started |
| 3. Stage 5 provenance/applicability repair | Not started |
| 4. Stage 7 executable integration | Not started |
| 5. Stage 8 rebuild and recertification | Deferred until Phases 2–4 close |
| 6. Comprehensive verification | Deferred until upstream repair batches close |
| 7. Fresh independent audit (seed 20261220) | Not started; sample intentionally unselected |
| 8. Before/after report | Not started |

## Batch log

| Batch | Scope | Outcome | Evidence |
|---|---|---|---|
| 00 | Preserve baseline and build item registry | In progress | `registry.json`, `build_registry.py` |

## Resumption rules

- Before each repair batch, record the item IDs, root cause class, affected definitions/theorems/templates, and regression tests.
- Work in batches of 25–50 audit items; compile/test targeted modules after each batch.
- Do not edit `research/spot-check/` or draw the new seed-20261220 sample before upstream remediation is finalized.
- Record every unresolved legal/source item with the evidence needed and the qualified reviewer or authority required; do not convert unknown to false or true.
- Never commit or push automatically.
