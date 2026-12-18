# Book I research engine

From the repository root:

```powershell
python -X utf8 research/book1/analyze.py
```

The command checks all 367 clauses of canons 1–203, runs `lake build`, inspects compiled Stage 4 Lean constants, compiles the research proofs, and writes deterministic results under `research/book1/results/`. It fails when the coverage inventory omits or duplicates a clause. It hashes production Lean files before and after the run and does not edit them.

The local source witness `data/processed/reconciled-candidate-inventory.json` is required. It is intentionally ignored by Git in this repository. The run records its SHA-256 hash and distinguishes the Latin witness text, source alignment status, coverage claims, compiled Lean dependencies, and research proofs. A fresh clone needs the local source corpus before the command can run; the engine does not fetch or invent missing text.

Run the research regressions with:

```powershell
python -X utf8 -m unittest research.book1.test_analyze -v
```

Use `--skip-lean` for an inventory and citation graph without compiling Lean. The summary then marks the Lean inspections and probes as skipped and does not report their findings.

Key outputs:

- `results/coverage.csv` and `results/clause-inventory.json`: all clauses, source spans, registered declarations, theorem and predicate counts, and dependencies.
- `results/dependencies.json`: explicit Latin references, exact Lean constant uses, SCCs, and external references. Neither kind of edge is treated as a legal prerequisite.
- `results/dependency-line.html` and `.svg`: all clauses on one line with curved citation arcs whose rise is proportional to node distance. Hover to inspect references.
- `results/findings.csv`, `results/summary.json`, and `results/report.md`: ranked, classified findings and an exact performed/skipped analysis ledger.
- `results/outcome-coverage.json`, `results/interaction-candidates.json`, and `results/interpretations.json`: model gaps, name-based interaction candidates, and explicit interpretation choices.
- `proofs/ResearchWitnesses.lean` and generated `proofs/GeneratedBoundaries.lean`: constructive model probes and finite arithmetic checks.

This is a limited research engine. It does not solve arbitrary `Prop` premises as independent facts, infer `¬P` from missing proof of `P`, certify current law, or treat a citation or mathematical cycle as a legal contradiction. The local source witnesses and legal interpretations remain unreviewed.
