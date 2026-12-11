# LeanCanon — Phase 1

This repository builds a structural Lean 4 representation of the **Latin Church's 1983 Code of Canon Law**, canons 1–1752. It is a research transcription of Vatican web editions. **It is not a verified consolidation of law in force on 2026-12-10.** See [PROGRESS.md](PROGRESS.md) for measured coverage and [METHODOLOGY.md](METHODOLOGY.md) for provenance and limits.

## Reproduce

Requirements: Python 3.10+, `requests`, `beautifulsoup4`, and `elan` with the pinned toolchain in `lean-toolchain`. On Windows, install Python packages with `python -m pip install -r requirements.txt`.

```powershell
python tools/verify.py             # acquire missing pinned inputs and run every gate
python tools/verify.py --offline   # rebuild using the existing pinned local cache
```

The 52 source URLs and byte hashes are pinned in `data/source_lock.json`. Changed bytes fail ingestion until reviewed and explicitly relocked. The generated corpus is `data/processed/corpus.json`. `results/proof_dependencies.json` records Lean's elaborated declaration axiom dependencies; `lake build` checks the generated structural theorems. See `SOL_CORRECTION_REPORT.md` for the audit issue dispositions.

`handoff/tasks.json` is the persistent task manifest. `results/task_state.json` identifies the earliest unfinished task with completed dependencies. `data/editions/registry.json` pins provision witnesses and effective-date evidence; `results/provision_versions.json` contains text-free recorded-history selections. `CanonLaw/Versions/Basic.lean` proves selection soundness and abstention properties. `results/findings_registry.json` gives stable finding identities and preserves review dispositions. These counts are separate from semantic canon coverage.

The verifier rebuilds Lean **before** inspecting elaborated dependencies and fails at the first failed gate. Its input hashes and step results are recorded in `results/verification.json`. `tools/compare_audit.py` is an optional historical comparison requiring the local audit reproduction; it is not repeated by the regular verifier.

The full-text artifacts are stored locally for research and reproducibility and excluded from Git tracking. See [COPYRIGHT.md](COPYRIGHT.md) and the [Holy See's Legal Notes](https://www.vatican.va/content/vatican/en/legal-notes.html) before publishing any text or generated Lean files.
