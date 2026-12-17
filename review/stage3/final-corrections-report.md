# Stage 3J final corrections

These are targeted corrections after independent review of Stage 3I. The architecture remains provisionally acceptable; this report does not grant independent approval or implement Stage 4.

## Changes and theorem statements

`ValidatedLine` now requires a globally acyclic supplied parent relation (`parent_acyclic`), no repeated nodes on each validated root-to-endpoint path, and disjoint collateral branches below the common ancestor. `parent_cycle_rejected` and `three_edge_cycle_rejected` exclude two- and three-edge cycles; the field covers paths of any length. `repeated_direct_node_rejected` and `overlapping_collateral_rejected` reject the reviewed counterexamples. `concreteSiblingLine` still satisfies the stronger validator. Raw `BookI.Kinship.measure` is unchanged; it counts syntax and does not prove actual kinship or uniqueness of degree.

`negative_finding_to_not_fact` complements `positive_finding_to_fact`. Each theorem takes a separate explicit soundness premise for accepted findings of its polarity. `contradictory_accepted_findings_not_both_sound` proves that two accepted findings with the same typed content and opposite polarity cannot both meet those premises in one factual model. Typed positive and negative reports remain allowed and do not establish either objective conclusion.

`roleAtPartial` returns `Option Prop`: cleric, religious and lay labels yield a time-indexed `some` proposition; unsupported labels yield `none`. `roleAt` is a compatibility alias with the corrected partial return type. `unsupported_role_unresolved` proves the bishop example is unresolved. A returned `some P` is an interpretation of the label, not a proof of `P`.

`MarriageCase` now carries `TypedEvidenceModel`. `marriage_typed_participation_with_conflicting_reports` and `concrete_marriage_typed_evidence` show that opposing typed reports can coexist while a participant fact holds because the coherent case explicitly supplies it. The reports do not prove that fact. The legacy evidence fields remain for compatibility and are not migrated wholesale.

`shared_minor_age_local_gates` is the cross-canon integration theorem. Given one `PenalCase` and `AgeCase` with the same person, instant and coherent model, and a classified completed age from sixteen through seventeen, it derives the c.97 minor, c.98 guardian-route and c.1324 minor-mitigation **local gates** from the shared age. It does not assume any of those gate results. It does not establish actual capacity, guardianship or a penal consequence.

Earlier `kinshipMeasure` and adapter round trips are arithmetic or definitional compatibility results. The misleading Stage 3G name `siblings_degree_blocks_local_dispensation` was replaced by `raw_collateral_measure_and_boolean_example`; its docstring says the operands are raw syntax and independent local Boolean constants. The other original Stage 3G Boolean examples are labeled local truth-table checks. The stronger validated-line, event/age coherence, typed-evidence and shared-age theorems are mathematical integration properties of supplied models. None certifies source transcription or a substantive legal interpretation.

## Countermodels and Stage 4 boundary

`results/Stage3JCountermodelRegression.lean` checks the new kinship rejections, contradictory-finding soundness, unresolved role interpretation, typed marriage evidence and the cross-canon age theorem. It also confirms raw path arithmetic remains expressible. `tests/test_stage3j_countermodels.py` runs that Lean probe. [The Stage 4 entry contract](stage4-entry-contract.md) states which validated inputs a future judgment layer may consume and forbids automatic promotion of raw carriers, untyped evidence, unsupported roles or legacy Boolean conclusions.

## Verification and limitations

`lake build` passed (1,792 jobs). The expanded proof audit inspected 7,780 named declarations and 3,345 theorems with zero violations and Lean exit 0. The full regression suite passed all 58 original tests plus the Stage 3I and Stage 3J countermodel checks (60 tests total). Logs are in `verification-logs/stage3j-*.log`. `review/semantic-index.json` remains JSON-equivalent to `HEAD`: 1,746 records and 4,135 candidate rules. No `CanonLaw/Book*` file changed.

Calendar reckoning, genealogy source validation, finding soundness review, legal standards, canon interpretations and legislative applicability remain separate Stage 4, Stage 5 or qualified-review obligations. No general legal judgment or source applicability engine was added. All 4,135 generated candidate rules remain unchanged.
