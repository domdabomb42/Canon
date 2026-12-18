# Local Qwen staging pipeline

This pipeline reads the pinned local reconciled clause inventory. The first
generation produced generic proposition interfaces; those checkpoints are
marked `legacy_generic` and do not count as formalizations. The current
candidate path first asks Qwen for a constrained source-aligned rule AST,
then emits clause-specific Lean deterministically. If the AST cannot represent
the clause, Qwen can draft a full named Lean module. Both paths check exact
Latin mappings, compile the file, and inspect axiom dependencies.
It rejects `sorry`, local axioms, tautological placeholders and generic
premise/consequence interfaces. Qwen may explicitly classify a clause as
unsupported. A separate small rule AST pilot uses Qwen for directional
extraction and deterministic Lean emission. Both paths stage outside `CanonLaw`.
Compilation and source substring matching do not check legal interpretation.
Every result requires semantic review. Legislative applicability is never
certified automatically. English text is unreviewed and may reflect earlier
wording. The Latin quote check establishes only an exact substring of the
selected local witness, not that the witness is current or accurately parsed.

From the repository root in VS Code PowerShell:

```powershell
.\scripts\start_local_qwen.ps1
python -m canon_local benchmark --limit 30
python -m canon_local run --book 2 --limit 10
python -m canon_local formalize --canon 437 --clause p3
python -m canon_local ast-pilot --canon 437 --clause p3
python -m canon_local agent --canon 437 --clause p3 --rounds 5
python -m canon_local agent-batch --book 2 --limit 5 --rounds 5
python -m canon_local status
python -m canon_local resume
```

The previous 30-clause benchmark is superseded: it tested the generic
generator. The AST path produced a compiling, axiom-free clause-specific
candidate for c.437 §3, but other tested clauses were unsupported or invalid.
Run a broader bounded pilot before a new benchmark. The full unbounded run
remains blocked; this one example does not establish reliable coverage.
The [agentic harness](agentic.md) lets Qwen submit Lean and receive compiler
diagnostics for bounded revision rounds. It does not grant arbitrary shell
access or certify the legal meaning of a compiling candidate.
`--context`, `--predict`,
`--temperature`, `--timeout`, `--retries`, `--model`, and `--url` configure
inference. The default 2048 token context is conservative for a 6 GB GPU.
Checkpoint folders contain the source record, raw API responses, validated
JSON, staged Lean, compiler output, and status. Completed checkpoints are
skipped on resume. Ctrl+C saves progress. The JSONL event log and summary
track attempts. Three consecutive Ollama or Lean infrastructure failures stop
the batch. Missing Latin source evidence stops immediately.

The benchmark reports measured inference time and projections by book.
It marks semantic alignment review required even when an exact Latin quote
matches. One bounded Qwen correction can address an invalid candidate, and
one bounded compiler repair can address failed Lean code. Failed drafts and
raw model responses remain staged. No code is promoted automatically.
For promotion, a qualified reviewer writes a JSON review with `reviewer`,
`semantic_review_approved: true`, and the exact `witness_sha256`, `ir_sha256`,
and `lean_sha256` values. Run
`python -m canon_local promote --key canon204-p1 --review-file review.json`.
The command refuses replacements, copies the reviewed code to a separate
Stage 4 subdirectory, adds its import to `CanonLaw.lean`, runs `lake build`
and the proof audit, and rolls back source changes on failure. The
reviewer must resolve interpretation and exceptions. Legislative applicability
still requires separate authoritative amendment and effective-date review.
