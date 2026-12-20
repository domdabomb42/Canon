# Worker 1 batch 002

50/50 assigned provisions independently assessed and compiled in order, from CIC:33:p1@reconciled to CIC:67:p3@reconciled. Cumulative progress is 100/1271. Next CIC:68:main@reconciled. The earlier c32 receipt has a supplemental comparison and verified shared follow-up from c33p2, without a second primary assessment.

## Grades and remediation

| Grade | Initial | Final |
|---|---:|---:|
| PASS | 4 | 4 |
| MINOR | 1 | 0 |
| MAJOR | 41 | 0 |
| CRITICAL | 0 | 0 |
| UNRESOLVED | 4 | 46 |

42 corrected receipts and 42 repair identifiers. Twenty substantive-model changes, twenty-one combined model and source/mapping changes, and one source-provenance-only correction. These are per-provision implementation repairs; their counts do not certify the number of mathematically independent defects. All 46 unresolved final grades retain specific interpretation, evidence, or factual grounding blockers. PASS refers to the narrow modeled claim and pinned source text.

## Sources

All 50 Latin and English clause passages were individually matched to their normalized spans in the pinned Vatican web bytes with lock SHA-256 checked. The seven discrepancies at cc36p1, 38, 52, 58p1, 63p1, 63p2 and 65p1 were independently visually collated against the Vatican-hosted AAS OCR retypeset PDF. The coordinator's correction registry separately preserves the exact locked source coordinates and raw archived witness. Both physical-original source review and legal applicability remain unverified. The c65p1 AAS OCR crossreference contains an additional transcription artifact; the archived and English text corroborate the intended paragraphs 2 and 3. C59p2 Latin refers separately to permission grants and orally granted favors, while the pinned English appears to scope oral mode across both. Coverage flags that divergence and qualified interpretation remains pending. No translation was invented and no provision certified as law in force.

## Build and test evidence

All sixteen affected Lean module targets built successfully in the private worktree (batch-002-build.log):

- CanonLaw.Stage4.AdministrativeActs
- CanonLaw.Stage4.AdministrativeDerogation
- CanonLaw.Stage4.AdministrativeExecution
- CanonLaw.Stage4.AdministrativeInterpretation
- CanonLaw.Stage4.AdministrativeRevocation
- CanonLaw.Stage4.DecreeEffectAndNotice
- CanonLaw.Stage4.DecreeInvestigation
- CanonLaw.Stage4.DecreeNotificationExceptions
- CanonLaw.Stage4.DecreeResponseTime
- CanonLaw.Stage4.DecreeScopeAndPriority
- CanonLaw.Stage4.DecreesAndPrecepts
- CanonLaw.Stage4.GeneralDecreesAndInstructions
- CanonLaw.Stage4.RescriptDefinitionAndPresentation
- CanonLaw.Stage4.RescriptDenialHistory
- CanonLaw.Stage4.RescriptPriorityAndRecourse
- CanonLaw.Stage4.RescriptRequestTruth

The cumulative fixture tests/fixtures/comprehensive_semantic_worker_1_batch_002.lean compiled with lake env lean -j 1, exit 0, containing 85 named regression proofs. The prior batch001 fixture also compiled with all 70 proofs. The respective logs preserve #print axioms outputs with permitted foundational dependencies only.

Coordinator audit_batch_proofs.py 1 2 inspected 403 distinct scoped names, returned exit 0, no unapproved dependencies, forbidden tokens, missing inspections or unresolved mapping names. It directly handled the LocalDenialCase.petitionCase name. Independently, the supplemental fixture directly #checked and #print axioms-checked all 303 distinct post-repair mapped declarations with exit 0 and permitted dependencies only. The structured reports and logs preserve actual names and outcomes.

Regenerated local Book I coverage using tools/stage4_coverage.py. Initial reconciliation test identified the stale pre-repair dependency inventory for c59p2 after corrected declaration names. Retested against the local overlay of actual scoped Lean axiom inspection onto the unchanged baseline dependencies, and all 12 Python tests passed (reconciliation, declaration provenance, and source-correction regression). Central full dependency regeneration, full lake build and downstream stage rebuild remain the coordinator's integration responsibility; neither the local generated coverage nor overlay is committed in this worker patch. The source registry is owned by the coordinator.

## Repair patterns

- General decree/instruction effects and duties require legally operative source, independent competent revocation, applicable law conflict, and assessed time (cc33-34; linked c32).
- Strict interpretation scope includes restrictions of personal rights; derogation, acquired rights and contrary-law evidence must be act- and matter-specific (cc36,38).
- Execution needs actual assigned or authorized executive identity, event coherence, and ordered receipt, authentication, issuance and notification. Distinct authorized execution and correction events are required where applicable (cc40-47, 54-56, 62-63).
- Decrees and precepts require the correct executive authority, particular matter and beneficiary scope, including subtype relation and explicitly ordered priority (cc48-53).
- Duties survive presumed negative recourse status, with competent authority, same requested decree, complete alternative-period exclusion, ordered deadline and same actor's damage case (c57).
- Cessation requires competent revocation or applicable law/authority ending within the sequence of events (c58).
- Prospective permission exists independently of actual application or grant, and rescript effects require same identified beneficiary (cc59-61, 65p1).
- Actual proposed reasons must be enumerated completely; denial and renewed applications are tied to same favor and beneficiary, actual prior ordinary reasons, role at relevant times, and disclosure/consent before grant (cc63-66).
- The particular-over-general priority route needs no strict issue-time ordering; equal-breadth priority needs equal specificity and tests actual earlier obtainer's culpable nonuse (c67).

A qualified review remains necessary for legal interpretation, applicability, exceptions, jurisdiction, and unresolved factual grounding. Compilation and source mapping do not certify legal correctness.
