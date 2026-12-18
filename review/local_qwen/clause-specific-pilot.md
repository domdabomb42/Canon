# Clause-specific Qwen pilot

The older 30-clause benchmark tested extraction plus generic Lean interfaces.
Those files are retained as `legacy_generic` and do not count as legal
formalizations.

The revised path asks `qwen3.5:4b` for a source-aligned rule AST first, emits
Lean deterministically, and audits the declarations. It falls back to a
Qwen-authored Lean draft only when the AST cannot represent the clause.
It rejects generic premise/consequence interfaces, invented source quotes,
reversed ordinary Latin `si` conditions, `sorry`, and unapproved dependencies.

Live result: c.437 §3 produced a clause-specific predicate structure and a
transfer-to-new-pallium rule. Its Lean file compiled and both declarations
reported no axiom dependencies. The source-to-predicate mapping and the
interpretation of `indiget` still require qualified review.

The next bounded five-clause Book II sample produced zero accepted candidates:
three explicit unsupported classifications and two malformed candidate JSON
failures. Other single-clause trials also exposed an incorrect implication
direction and drafts containing invalid Lean or `sorry`. Thinking mode used
the available generation tokens without returning JSON, so it is disabled.

The current model has **not** demonstrated the reliability needed for an
unattended Books II–VII formalization. Do not treat the earlier technical
benchmark as a readiness certificate. The full-run command remains blocked.
