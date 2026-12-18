# Book I automated research report

This run uses the local Latin witness inventory and substantive `CanonLaw/Stage4` declarations. Generated Boolean candidate rules are excluded from the model dependency graph. Neither source transcription nor current legislative applicability is certified.

## Coverage and analyses

- Clauses: 367 across 203 canons; 366 marked complete relative to local witnesses and 1 partial.
- Explicit Latin references: 39 within Book I, 9 outside Book I, 0 unresolved.
- Lean clause dependency edges: 348; these are mathematical constant uses, not legal prerequisites.
- Coverage declaration names unresolved after kernel/source lookup: 1.
- Stage 4 source heads not assigned by the coverage registry: 300; clauses with no registered theorem: 23. These are inventory questions, not legal gaps.
- Citation-linked interaction candidates: 27; parameterized or blocked interpretation entries: 5.
- Bounded count transitions: 16; they check arithmetic gates only.

Analyses actually performed or skipped are recorded in `summary.json` under `analyses`. General contradiction and prerequisite satisfiability search over arbitrary `Prop` models is skipped: closed-world Boolean assignment would be unsound here.

## Dependency graph

Explicit-reference strongly connected components: 0. Lean-use components: 25. Neither type of cycle is labeled a circular legal prerequisite. No legal-prerequisite edge was independently validated by this run.

The [linear clause graph](dependency-line.html) places all 367 clauses on one line; each explicit internal reference is an arc whose rise is proportional to distance. Unqualified canon citations use a marked canon anchor rather than claiming a specific paragraph.

`interaction-candidates.json` records name-based topic overlaps at cited edges. `outcome-coverage.json` separates model and proof gaps from legal gaps. `interpretations.json` records which choices were actually compared.

## Ranked findings

| ID | Status | Finding |
|---|---|---|
| B1-MODEL-001 | verified | C.119 default model can select an older finalist with no ballots cast |
| B1-REVERSAL-001 | verified | One added ballot changes the demonstrated c.119/c.176 winner |
| B1-READING-001 | conditional | C.104 common-home readings differ on mixed home kinds |
| B1-INTERACTION-001 | conditional | A shared same-round duplicate vote blocks the ordinary c.158 group route |
| B1-PREREQ-001 | conditional | No quorum and a c.176 default election result cannot coexist in one case |
| B1-COVERAGE-001 | verified | Coverage record identifies an incomplete Book I clause |
| B1-BOUNDARY-001 | verified | One ballot changes the c.119 absolute-majority count gate at a boundary |
| B1-REGISTRY-001 | candidate | Some declared coverage names do not resolve uniquely to current Lean heads |

## Limits

- A Lean proof validates only its formal statement under its premises. It does not authenticate the local source or settle legal interpretation.
- The bounded cases change count facts only; they do not establish full validity, permission, authority, or deadlines.
- Missing proof or outcome coverage is a model question. It is not an identified gap in canon law.
- Unknown evidence remains unknown; no negative fact is inferred from failure to prove a positive fact.
- General SAT/SMT search, automatic legal conflict proof, and exhaustive statute-specific alternative selection are not implemented.
