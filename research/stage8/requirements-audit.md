# Stage 8 requirement audit

Updated: 2026-12-19. This checklist evaluates the original Stage 8 request and
subsequent implementation requirements against current artifacts. **Stage 8
remains incomplete as a full Code-wide executable legal reasoning and
certification engine.**

## Original Stage 8 deliverables

| # | Deliverable | Status | Evidence / limitation |
|---:|---|---|---|
| 1 | Generalized seven-book analysis infrastructure | Implemented for available inputs | `analyze.py`, adapters, and mappings cover Books I-VII; analysis remains bounded by formalized provisions and source evidence. |
| 2 | Typed scenario generation and evaluation | Partial | Bool/Int/Nat/enum engine, eight curated cases, and 25,117 generated synthetic valuations covering every accepted mapping; a factual or legally reviewed scenario corpus is still absent. |
| 3 | Z3 integration | Implemented for supported mappings | 6,597 accepted mappings checked; statuses are solver outcomes only. |
| 4 | Sound translation of supported Lean structures | Implemented for documented fragment; broader domain translation partial | 6,597 generated Lean correspondence certificates compile. Unsupported quantification, dependent constructs, and unrenderable candidates abstain. Deontic, temporal, identity, authority and transition structures are not generally translated. |
| 5 | SAT and UNSAT testing | Implemented for supported IR; legal scope partial | Generated complete synthetic valuations: 17,937 SAT, 7,180 UNSAT; zero independent evaluator/Z3 discrepancies. These assignments are not evidence of legal realizability or whole-Code consistency. |
| 6 | Contradictory obligation/prohibition detection | Partial | Generic same-act pair API and tests exist; there is no comprehensive reviewed obligation/prohibition catalog or validated conflict result. |
| 7 | Redundancy and implication analysis | Partial | Generic conditional APIs and counterexample support exist; cross-provision results are not established for the full Code. |
| 8 | Circular prerequisite detection | Partial | Graph/SCC API and fixtures exist. Stage 7 registry edges are metadata until appropriately reviewed; no complete reviewed prerequisite graph. |
| 9 | Procedural reachability and dead-end analysis | Partial | Generic graph algorithms exist; no complete source-backed, reviewed procedural transition system. |
| 10 | Boundary and sensitivity analysis | Partial | Generic sweeps and two synthetic majority boundaries exist; no exhaustive provision-level sensitivity suite. |
| 11 | Automated counterexample generation | Partial | Implication API produces conditional solver witnesses; they depend on explicit assumptions and are not legal counterexamples without validated premises. |
| 12 | Reproducible Lean verification of supported findings | Implemented for accepted mappings | 6,597/6,597 accepted mappings compile. Proofs concern extracted declarations and explicit abstraction premises, not source transcription or legal interpretation. |
| 13 | Preserve unknown evidence, external premises, alternatives, exceptions and versions | Partial/conservative | Unknown and Stage 5/7 metadata remain explicit and are not solver facts. Legal interpretation of alternatives/exceptions and version applicability is not resolved. |
| 14 | Document supported fragment and abstentions | Implemented | `README.md`, `progress.md`, `mapping-coverage.json`, and logical-fragment audit document supported forms and abstentions. |
| 15 | Start with stable Book I snapshot | Implemented | Hash-pinned Book I inputs and coverage are in `snapshots/book1/`. |
| 16 | Stage 5/7 adapters | Implemented as metadata dependencies | Adapters preserve fields without promoting registry edges/applicability to legal truth. Stage 5 gate consumes records and fails closed. |
| 17 | Progress, checkpoints, coverage, blockers and reproducible results | Implemented | Persistent `progress.md`, result artifacts and per-book mapping counts are maintained. |

## Follow-up implementation requirements

| Requirement | Status | Evidence / limitation |
|---|---|---|
| Audit original requirements against actual artifacts | Implemented | This checklist is reconciled with current mapping coverage and test artifacts. |
| Expand mapper and classify abstentions | Partial; all current reasons enumerated | 295 declaration-level abstentions: 149 existential, 96 universal-data, 1 no correspondence certificate, 46 no elaborated Prop/theorem export, and 3 proof-dependent. 151 theorem schemas use the numeric bridge, including 127 with explicit source-term equality premises. Rows and exact declarations remain in mapping outputs. |
| Repair Book VII declaration integration | Implemented for all eligible Book VII records | 1,030 theorem types extracted and mapped; 775/775 eligible provisions mapped; 1,173 provision/declaration rows; 0 eligible provisions lack a resolved declaration link. No eligible Book VII provision remains unmapped. |
| Positive, negative, boundary, exception, dependency and contradiction scenarios | Partial | Eight cases cover alternatives, trigger boundary, contradictory evidence, exception scope, two majority boundaries, and a source-linked count=3 numeric theorem SAT/UNSAT boundary. Dependency graph fixtures are tested separately; no broad reviewed provision-specific dependency suite. |
| Investigate opaque propositions and Nat projections | Audit implemented; semantic assumptions remain explicit | 11,069 unique opaque atoms, all unasserted; 18,913 atom mentions; 179 typed abstract Nat source terms. Relationships are not inferred unless expression identity or explicit premises provide them. |
| Implement Stage 5 legislative certification workflow | Implemented fail-closed; no certification | 3,770 records evaluated; 0 evidence-gate passes/certifications and 0 legally validated conclusions because required source/version/applicability/review evidence is absent. Eleven original 1983 Book VI clauses have agent visual checks; the other 190 and all independent source review remain open. |
| Preserve source witnesses, scope, quantifiers, exceptions and dependencies | Partial | Provision links and witnesses are retained; supported logical scope is certified. Unsupported quantifiers abstain. Formalization/source alignment and legal exception/dependency interpretations remain incomplete. |
| Run tests, builds, proof and assumption audits, Z3 checks | Passed for supported artifacts | 6,597 mapping proofs compile. The transitive audit inspected all 6,816 correspondence/helper theorems with no unexpected axioms or proof placeholders. Scenario and axiom artifacts carry current input hashes. `lake build` passed 1,985 jobs, `tools/audit.py` found zero violations, Stage 8 tests passed 28/28, and the full repository suite passed 119/119 after the source-status update. |
| Maintain regular checkpoint updates | Implemented | `progress.md` and result files identify counts, blockers and reproducible commands. |

## Current mapping coverage

| Book | Eligible complete | Mapped provisions | Unmapped eligible | No link | Declaration links | Verified certificates |
|---|---:|---:|---:|---:|---:|---:|
| I | 374 | 363 | 11 | 0 | 1,065 | 1,024 |
| II | 1,091 | 1,091 | 0 | 0 | 2,262 | 1,977 |
| III | 156 | 156 | 0 | 0 | 332 | 264 |
| IV | 741 | 739 | 2 | 0 | 1,815 | 1,750 |
| V | 120 | 120 | 0 | 0 | 280 | 237 |
| VI | 166 | 166 | 0 | 0 | 395 | 317 |
| VII | 775 | 775 | 0 | 0 | 1,173 | 1,030 |

Overall: 3,423 eligible provisions, 3,410 with a mapping, 13 unmapped, and
6,597 distinct accepted mappings/correspondence certificates/Z3 checks. Per-book
certificate references can share declarations; do not sum them as unique.

## Remaining blockers to full completion

1. Stage 5 presently supplies no complete source/version/applicability and
   independent legal review evidence. Its 3,770 records yield zero
   certifications. Adding a fail-closed gate is not itself legislative
   certification.
2. Stage 4 lacks a supported translated rule for some completed provision
   links. The 295 abstentions are real unsupported/elaboration gaps and must
   not be converted to Boolean facts. The supported fragment omits general
   existential/data quantifiers, dependent constructions, and additional
   logical constructs.
3. Legal categories and structures such as exception scope, permissions,
   obligations, prohibitions, authority/identity relations, time semantics,
   and procedural transitions need explicit formal representations, reviewed
   semantics, and Lean-checked templates. Names/comments are insufficient.
4. Comprehensive conflict, redundancy, implication, prerequisite, reachability,
   boundary and counterexample analyses need reviewed cross-provision
   classifications, premises and dependency edges. Existing APIs and fixtures
   do not establish whole-Code findings.
5. Solver outcomes are abstractions over opaque atoms and some typed Nat
   projections; they cannot determine facts, resolve competing readings, or
   establish law in force.

No legal-validation completion is claimed while these blockers remain.
