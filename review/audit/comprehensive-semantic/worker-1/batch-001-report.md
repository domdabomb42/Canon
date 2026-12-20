# Worker 1 batch 001

50/50 assigned provisions in this batch individually assessed and compiled, beginning CIC:1:main@reconciled and ending CIC:32:main@reconciled. Next is CIC:33:p1@reconciled. Cumulative progress is 50/1271.

## Grades and repairs

| Grade | Initial | Final |
|---|---:|---:|
| PASS | 7 | 8 |
| MINOR | 5 | 0 |
| MAJOR | 23 | 0 |
| CRITICAL | 0 | 0 |
| UNRESOLVED | 15 | 42 |

28 receipts record a correction, including source/mapping documentation and confirmed implementation defects. There are 27 distinct repair identifiers for the 28 corrected provisions; c23 and c26 share the legitimacy repair. Repair identifiers group changes, so the count is neither a count of independent mathematical mistakes nor evidence of all defects detected. Final unresolved items retain precise legal and contextual blockers in their receipts. Final PASS refers only to the limited artifact claim and source version reviewed.

## Source evidence

All 50 Latin and corresponding English passages were individually matched to normalized spans in the original pinned Vatican page bytes, with page SHA-256 checked to the lock. English wording at c10 is defective for disqualification (the Vatican witness has "effected"); c12 ?3 has conjunction-scope ambiguity. Both were marked in the source coverage generator without replacing the witnesses. C20 "ili" and c26 "competendi" are pinned Latin spelling anomalies; source-level transcription review remains pending. No law-in-force or definitive interpretation is certified. All cc7-22 interpretations remain explicitly unresolved as required by repository rules.

## Affected build verification

Sequential affected target builds exited successfully (see batch-001-build.log):

- CanonLaw.Stage4.AcquiredRightsTransition
- CanonLaw.Stage4.AuthenticInterpretation
- CanonLaw.Stage4.CodeTransition
- CanonLaw.Stage4.CustomFormation
- CanonLaw.Stage4.CustomRevocation
- CanonLaw.Stage4.DoubtAndIgnorance
- CanonLaw.Stage4.GeneralDecreesAndInstructions
- CanonLaw.Stage4.LawInterpretiveMethods
- CanonLaw.Stage4.LawPromulgationAndForce
- CanonLaw.Stage4.LawSuccessionAndReception
- CanonLaw.Stage4.TerritorialLawScope
- CanonLaw.Stage4.CustomAsInterpreter
- CanonLaw.Stage4.CodeScope
- CanonLaw.Stage4.PriorLawContinuity
- CanonLaw.Stage4.ExpressInvalidity
- CanonLaw.Stage4.SubjectAndRepresentation

TemporalLawNorms was built as an imported dependency. Dependent CanonLaw.Stage5.LegislativeApplicability build also passed (batch-001-dependent-build.log).

Cumulative Lean fixture tests/fixtures/comprehensive_semantic_worker_1_batch_001.lean compiled via lake env lean -j 1, exit 0. 70 named regression proofs including 3 supplemental clause checks passed; allowed foundational axioms only (batch-001-regression.log). The 11 Python regression tests in test_stage4_reconciliation.py and test_stage4_declaration_provenance.py passed (batch-001-python-regression.log). Coverage was locally regenerated from tools/stage4_coverage.py and will be regenerated centrally after integration.

## Declaration identity and proof integrity

Coordinator audit_batch_proofs.py 1 1 inspected 282 declarations with Lean exit 0, no missing axiom inspections, no unapproved axiom dependencies and no scoped forbidden source tokens. Its wrapper exit was 1 due to 12 lexical inventory false positives (inductive constructors/projections absent from regex declaration list), detailed in batch-001-proof-inspection.json. The supplemental batch-001-source-link-check.lean directly #checked and #print axioms-checked all 248 distinct post-repair mapped names, including those 12, with exit 0 and permitted foundational axioms only. See batch-001-source-link-check.json and logs. No mapped names remain unresolved for this batch in Lean. Declaration identity and proof integrity do not certify semantic interpretation.

## Main repair patterns

- Independent actual evidence of express exceptions/revocation and explicit displacement cannot be hidden by optional selection fields (cc4, 5 ?1, 6 ?1 item 2, 13 ?1, 15 ?1, 20, 22).
- Force cannot predate promulgation; particular promulgation may use AAS if legislator determines it (c8).
- The same legal object, territory, matter, observation interval and query instant must remain linked (cc13 ?2 item 1, 22, 25, 29, 32).
- Duty or permission exists separately from actual performance (cc16 ?2, 31 ?1-2); particular judgments may bind multiple parties within their competent scope (c16 ?3).
- Legitimate observation and correct contrary-versus-beyond-law scope are required for custom formation (cc23, 24, 26); legally operative revoking sources are required (c28).
- Specific, lawful grant from competent legislator is required for the executive-only exception (c30).

Shared semantic patterns were communicated to coordinator. Exact additional source/interpretive blockers remain recorded per provision. Stage 5, 7 and 8 production regeneration, independent validation and full build are coordinator integration responsibilities.
