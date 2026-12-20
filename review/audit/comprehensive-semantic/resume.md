# Audit continuation

The baseline is `a7eec678fa5d7697db50b5cfd95d1519589bd4b7`. The 3,770 versioned
witness identities and exclusive ranges are in `inventory.json` and
`assignments.json`. The three persistent roles are `/root/worker_1`,
`/root/worker_2`, and `/root/worker_3`. Each has a separate worktree and
branch named in the assignment file.

On resumption, inspect the live agent status and each worker's actual
worktree, then recover interrupted roles from their existing checkpoints.
The mirrored JSONL records are cumulative and ordered. Pending or absent
individual compile evidence is excluded from the completed count. A worker
must finish any pending provision before moving to the next.

Run `python review/audit/comprehensive-semantic/consolidate.py` to verify the
partition and refresh live counts, findings, unresolved rows, and rates.

For each new `UNRESOLVED` receipt, include `stable_id` (the provision ID),
`specific_reason` (the precise outstanding issue), `supporting_evidence`
(a nonempty list of source/verification references with what each supports),
`attempted_repairs` (a nonempty list describing each attempt and its result,
or explicitly explaining why no repair was attempted), and
`recommended_resolution` (a concrete next review or repair step). Do not
invent a legal resolution or treat a verified Lean proof as source or legal
certification. `unresolved_fields.py` audits legacy receipts; `consolidate.py`,
`review_batch.py`, and `final_pipeline.py` reject newly recorded unresolved
receipts lacking the explicit fields. Older receipts need separate human
reconciliation and are not silently filled from narrative notes.

Worker branches commit after 50 verified receipts (or their final partial
batch). Run `python review/audit/comprehensive-semantic/review_batch.py <worker> <commit>`
for each next committed batch. Inspect its code, clause comparisons, tests,
proof integrity, and mapped source identities. The patch excludes mirrored
assessment documents and includes Lean regressions. Review and apply verified
code changes in the main worktree while preserving preexisting user Stage 7
modifications and previous reports. Record integrated commits, receipt ranges,
patch hashes, and verification evidence in `integration-ledger.json`.

The shared primary module `PrescriptionSubjects.lean` belongs to worker 1.
Worker 2 owns the assessment of c.1268 and must coordinate any code change
there. The Book II coverage generator is shared between workers 1 and 2;
integrate disjoint provision-row edits and regenerate coverage centrally.

Use targeted worktree builds during primary review. All three private caches
were copied successfully. `lean -j 1` avoided the host's excessive default
parallelism during isolated tests. Regenerate all affected coverage, Stage 5,
Stage 7, and Stage 8 artifacts after integration, then use the repository's
complete verification commands.

The coordinator recorded source-first expectations for 30 bridge scenarios in
`bridge-scenario-expectations.json`. The baseline smoke run found three
confirmation-register duty discrepancies and a stale production Stage 7
mapping registry. The final execution must use the rebuilt artifacts, retaining
any semantic discrepancy and any unresolved production-schema inference.
Run `bridge_scenarios.py` after integration. The additional preliminary source
questions in `scenario-expectations.json` are preserved separately.

Only after primary review and verified integration, draw the independent
390-item sample using `sample_validation.py` (seed 2026122001), then prepare
the evidence with `prepare_validation.py`. The Stage 8 outer-formula
checks in `validate_stage8_sample.py` supplement individual semantic grading.
Review source/model comparisons, applicability evidence, dependency endpoints,
and opaque leaves before assigning every final grade.
