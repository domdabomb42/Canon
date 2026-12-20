# Papam Leanum Stage 8

Stage 8 provides a conservative research engine over the Stage 4 formalizations
for all seven books. It separates extracted Lean declarations, solver mappings,
Z3 outcomes, Lean correspondence proofs, Stage 5 applicability/version evidence,
and legal conclusions. It does not infer that an unproved or unknown statement
is false, and it does not turn an opaque proposition into asserted evidence.

## Reproduce

Run from repository root:

```powershell
python -X utf8 research/stage8/extract_definitions.py
python -X utf8 research/stage8/map_definitions.py
python -X utf8 research/stage8/analyze.py
python -X utf8 research/stage8/run_scenario_checks.py
python -X utf8 research/stage8/legislative_certification.py
python -X utf8 research/stage8/run_mapping_scenarios.py
python -X utf8 research/stage8/audit_proof_axioms.py
python -X utf8 research/stage8/audit_stage8.py
python -X utf8 -m unittest research.stage8.test_engine -v
lake env lean research/stage8/proofs/LeanMappingTemplates.lean
lake env lean research/stage8/generated/LeanCorrespondenceCertificates.lean
```

The extraction uses Lean's elaborated Stage 4 environment and the Book VII
source theorem declarations linked by the Stage 4 coverage records. The mapper
emits a provision-specific formula only when the source expression fits a
reusable template and a correspondence certificate can be generated. `map_definitions.py`
compiles all generated certificates and checks the accepted formulas in Z3.

`map_definitions.py --refresh-certificates` rerenders saved mappings with the
current proof templates and recompiles them while retaining checks of unchanged
solver IR. Nat equality binders are ordered explicitly so dictionary order or
JSON serialization does not change the generated proof text. Full source
changes still require extraction and the default mapping command above.

## Supported logical fragment

The verified structural templates support conjunction, disjunction, negation,
equivalence, and implication represented by proposition-domain universal
quantification that does not depend on proof values. For Nat values, they
support equality/order comparisons, successor, addition, and multiplication
when at least one factor is constant. Nat values are modeled as nonnegative
integers. Lean correspondence theorems are compiled for each accepted mapping.

Theorem-level numeric expressions may also use typed abstract Nat source
terms when the certificate includes each exact source-term equality. These
equalities are explicit correspondence premises, not factual evidence or a
proof that arbitrary solver assignments are realizable. Current coverage
includes 147 such theorem schemas with 262 equality premises. Numeric rule
coverage and per-book counts are recorded in `results/mapping-coverage.json`.

Source certificate parameters retain nondependent function types and fully
applied indexed types. Their occurrence as parameters does not interpret
functions or datatypes in SMT: unsupported propositions about them remain
opaque. The extractor retains proof terms, uses explicit constructors and
projection functions, alpha-renames hygienic lambda binders while retaining
their original names, and substitutes local let values without variable
capture. Every accepted mapping records this policy and has a kernel-checked
certificate against the original declaration. Unrenderable or proof-dependent
terms still abstain. Numeric boundary sweeps accept both Int and Nat; negative Nat
interventions are explicitly reported as outside the source domain.

Existentials, data quantifiers, dependent conditionals/matches, Nat subtraction,
nonlinear multiplication, theorem-level numeric bridges outside the checked
template, and candidates without renderable correspondence proofs abstain.
The mapper does not infer permission, obligation, prohibition, exception,
identity, authority, temporal or procedural semantics from declaration names or
text. These concepts remain unknown unless represented by supported Lean
structures; exception scope and alternative legal readings are not interpreted.

## Result classes

1. **Mapping coverage** counts provision-to-declaration rows and unique accepted
   Lean rule mappings.
2. **Solver outcomes** test the abstract formula. A SAT witness only shows the
   constraints can be jointly satisfied; it does not establish any atom.
3. **Lean verification** proves the generated formula corresponds to an
   extracted Lean declaration under explicit opaque-atom equivalences and any
   stated abstraction premises. It does not certify source transcription or
   legal interpretation.
4. **Legislative certification** is a separate fail-closed Stage 5 evidence
   workflow. Current certifications and legally validated conclusions are
   both zero.

## Current coverage and limits

`results/mapping-coverage.json` is authoritative. Current accepted mappings:
2,301 Stage 4 definitions, 3,987 Stage 4 theorem schemas across Books I-VI,
and 1,066 Book VII theorem schemas, for 7,354 total. All 7,354 have compiled
correspondence certificates and abstract Z3 checks; 313 unsupported declaration
candidates remain explicit abstentions. All 3,769 Stage 8-eligible
operative clause witnesses have at least one accepted rule mapping. The Stage 4
inventory has 3,770 stable identities: 3,769 operative witnesses and one
context-only c.1283 heading, which is not an independent rule. These checks do
not amount to legal contradiction analysis; source-linked synthetic scenario
results are in `results/scenario-checks.json`.

The additional corpus sweep in `results/mapping-scenario-checks.json` compares
the independent IR evaluator with Z3 for 28,143 explicit synthetic valuations
across all 7,354 accepted mappings: 20,074 SAT, 8,069 UNSAT, zero discrepancies.
It samples Boolean patterns and Nat boundaries rather than proving complete
branch coverage or legal realizability. The transitive axiom audit inspected
all 7,618 generated correspondence/helper theorems; only `Classical.choice`,
`propext`, and `Quot.sound` occurred. The consolidated audit records input hashes and flags
stale scenario or axiom results after a mapping regeneration.

The mapping audit records 12,523 unique opaque atoms (all unasserted) and 201
typed abstract Nat source terms. Stage 5 currently reports no fully integrated
provision, complete verified legislative history, or law-in-force certification;
the certification workflow therefore returns zero. Stage 7 has 128 exact
theorem endpoints: 127 kernel-verified correspondence certificates and one
explicit abstention. The 1,091-row dependency registry contains 48 integrated,
963 partial, 78 external, and 2 blocked rows; their mathematical handoffs do
not certify the proposed legal relationships.

See `progress.md`, `requirements-audit.md`, `results/stage8-logical-fragment-audit.json`,
and `results/legislative-certification-audit.json` for per-book coverage,
abstentions, assumptions, blockers, and proof/solver status. These artifacts
distinguish unknown evidence, external premises, alternative readings,
exceptions, legislative versions, solver outcomes, Lean proofs, and legal
validation.
