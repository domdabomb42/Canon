# Audit evidence and reproduction

The reports, review tables, counts, source URLs and SHA-256 hashes are tracked here. The full Vatican pages, AAS PDF, extracted page image/text, full-text selected-canon extract and isolated reproduction directory remain local under `.gitignore`, consistent with `COPYRIGHT.md`.

To regenerate local source evidence after installing `requirements.txt`, run the repository's normal ingestion pipeline first, then `python audit/fetch_evidence.py`. The fetched bytes may change; compare them with `audit/source_manifest.json` before relying on the recorded 10 December 2026 observations. `audit/diagnose.py` regenerates independent corpus scans and the selected-canon extract. `audit/probe_detectors.py` regenerates detector probes and the isolated reproduction. `audit/validate_deliverables.py` checks the local audit outputs after those steps.

The report's primary-source links remain available without the local cache. The tracked `audit/reproduction_results.json` records the original byte comparison without redistributing the copied full-text files.
