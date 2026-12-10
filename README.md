# LeanCanon — Phase 1

This repository builds a structural Lean 4 representation of the **Latin Church's 1983 Code of Canon Law**, canons 1–1752. It is a research transcription of Vatican web editions. **It is not a verified consolidation of law in force on 2026-12-10.** See [PROGRESS.md](PROGRESS.md) for measured coverage and [METHODOLOGY.md](METHODOLOGY.md) for provenance and limits.

## Reproduce

Requirements: Python 3.10+, `requests`, `beautifulsoup4`, and `elan` with the pinned toolchain in `lean-toolchain`. On Windows, install Python packages with `python -m pip install -r requirements.txt`.

```powershell
python tools/ingest.py             # download and cache the Vatican source pages
python tools/ingest.py --offline   # deterministic rebuild from cached pages
python tools/analyze.py
python tools/generate_lean.py
python tools/audit.py
python -m unittest discover -s tests -v
lake build
```

The generated corpus is `data/processed/corpus.json`; its downloaded source checksums and URLs are in `data/processed/sources.json`. `results/coverage.json`, `results/references.json`, `results/external_mentions.json`, `results/dependencies.dot`, `results/scc.json`, `results/cycles.json`, and `results/candidates.{json,csv}` are generated analysis artifacts. `results/proof_dependencies.json` is a syntax inventory; only `lake build` checks theorems with Lean's kernel.

The full-text artifacts are stored locally for research and reproducibility and excluded from Git tracking. See [COPYRIGHT.md](COPYRIGHT.md) and the [Holy See's Legal Notes](https://www.vatican.va/content/vatican/en/legal-notes.html) before publishing any text or generated Lean files.
