# Bounded Qwen–Lean harness

Run one clause from the repository root:

```powershell
python -m canon_local agent --canon 437 --clause p3 --rounds 5
```

Run a small unattended sample, skipping clauses already classified as a
candidate or unsupported by the current harness:

```powershell
python -m canon_local agent-batch --book 2 --limit 5 --rounds 5
python -m canon_local triage
python -m canon_local status
```

Qwen receives the local Latin witness, the provisional extraction, its last
draft, and the previous validation or Lean diagnostic. Each round is saved in
`review/local_qwen/checkpoints/<clause>/`. The harness accepts only a complete
module with clause-specific declaration names and exact Latin quote mappings.
Before invoking `lake env lean`, it rejects non-`Std` imports, evaluation or
elaboration commands, IO, `sorry`, local axioms, and generic placeholders.
After compilation it checks the declarations' axiom dependencies. The only
Lean execution available to Qwen is this allowlisted compile and audit path;
it cannot issue arbitrary shell commands through the harness.

`agent` and `agent-batch` refresh `codex-tasks.json`; `triage` regenerates
it without Ollama. Each open task contains the exact local Latin witness and
hash, Qwen blockers, extraction ambiguities, validation and Lean errors,
source issues, and a next action. It is a Codex work queue, not an approved
interpretation. The [canon 437 §3 review packet](qualified-review/canon437-p3.md)
records one Codex revision; qualified canonical approval and legislative
applicability remain open.

The live pilot accepted c.437 §3 in one round. C.205 was classified as
unsupported in three rounds; c.216 identified defects in its earlier draft
and was classified as unsupported in two. A five-clause Book II agent batch
completed in 59 seconds with zero accepted candidates and five explicit
unsupported classifications. These outcomes are source-scoped
candidate decisions, not legal interpretation approval. The large unbounded
Books II–VII run remains blocked.
