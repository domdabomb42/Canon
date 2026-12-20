# Three-category unresolved policy

Primary assessment JSONL files and their original severity grades are retained. Each worker keeps an append-only `unresolved_triage.jsonl` in its existing worker directory. The latest entry for a provision identifies each remaining issue separately. An absent or invalid entry for any non-PASS primary receipt is an unclassified completion failure.

Each triage entry contains `worker`, `stable_id`, `issues`, and `assessment_effect`. Each issue has a unique `issue_id`, `category`, `status`, `specific_reason`, `supporting_evidence`, and `attempted_resolutions`. A provision may have issues in more than one category.

- `CATEGORY_1` is genuine canonical interpretation uncertainty. An open proposal must document at least two competing readings, attempts using authoritative sources and conditional or cross-canon modeling, and the reason the remaining choice needs qualified interpretation. It is acceptable only after independent coordinator review.
- `CATEGORY_2` is a source, translation, or historical evidence defect. Repair, regenerate, and reverify it. If an authoritative witness genuinely cannot be obtained, use `status: "blocked_source"` and document retrieval attempts. This is an explicit `BLOCKED_SOURCE` completion failure.
- `CATEGORY_3` is a semantic or mathematical verification defect. Repair and reverify it, including positive, negative, and boundary regressions and proof dependencies. An external blocker must be explicit; difficulty or time alone is not a blocker. It remains a completion failure.

A resolved issue requires `resolution_evidence`, `reverified: true`, and independent central verification. A residual primary grade with no actual open issue can use `issues: []` and `assessment_effect: "no_open_issue"` with supporting evidence; it also requires independent review. This does not rewrite the original grade.

The coordinator records decisions in append-only `policy-reviews.jsonl`. Each decision gives `worker`, `stable_id`, `issue_id` (or `__no_open_issue__`), `reviewer: "coordinator"`, `decision: "accepted"` or `"rejected"`, `proposal_sha256`, and `review_evidence`. The SHA-256 is computed by `unresolved_policy.fingerprint` over the exact proposal, excluding a worker's `coordinator_review` note. A changed proposal invalidates its prior acceptance.

`consolidate.py` reports issue states without inferring categories. `final_pipeline.py` refuses to run while any residual is unclassified, any Category 2 or 3 issue remains open or blocked, or a Category 1 proposal or claimed repair lacks independent acceptance. Final completion additionally requires the frozen 3,770 identity inventory, all integrated batches, downstream rebuilds, all project tests, 30 source scenarios, and the independent 390-item validation audit.
