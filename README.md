# LeanCanon — Phase 1

This repository builds a structural Lean 4 representation of the **Latin Church's 1983 Code of Canon Law**, canons 1–1752. It is a research transcription of Vatican web editions. **It is not a verified consolidation of law in force on 2026-12-10.** See [PROGRESS.md](PROGRESS.md) for measured coverage and [METHODOLOGY.md](METHODOLOGY.md) for provenance and limits.

## Reproduce

Requirements: Python 3.10+, `requests`, `beautifulsoup4`, and `elan` with the pinned toolchain in `lean-toolchain`. On Windows, install Python packages with `python -m pip install -r requirements.txt`.

```powershell
python tools/ingest.py             # download and cache the Vatican source pages
python tools/ingest.py --offline   # deterministic rebuild from cached pages
python tools/build_ledger.py
python tools/analyze.py
python tools/generate_lean.py
python tools/audit.py
python -m unittest discover -s tests -v
lake build
python tools/compare_audit.py      # requires preserved local audit reproduction
```

The 52 source URLs and byte hashes are pinned in `data/source_lock.json`. Changed bytes fail ingestion until reviewed and explicitly relocked. The generated corpus is `data/processed/corpus.json`. `results/proof_dependencies.json` records Lean's elaborated declaration axiom dependencies; `lake build` checks the generated structural theorems. See `SOL_CORRECTION_REPORT.md` for the audit issue dispositions.

The full-text artifacts are stored locally for research and reproducibility and excluded from Git tracking. See [COPYRIGHT.md](COPYRIGHT.md) and the [Holy See's Legal Notes](https://www.vatican.va/content/vatican/en/legal-notes.html) before publishing any text or generated Lean files.
