# LeanCanon — expanded candidate formalization, Canons 1–1752

**All 1,752 canons retain candidate fragments. Books II and VI now have explicit candidate links for every provisional record (1,098 and 261); 112 Book II links still await individual bilingual source confirmation. This is not exhaustive semantic completion.** See `review/BOOKS_II_VI_REVIEW.md` and `review/books-ii-vi-provision-assessment.csv`. No new Lean proof has been kernel-verified. No current-law consolidation or global consistency is certified.

## Latest Books IV/VII backlog review

All 3,429 provisional records now have explicit candidate mappings; zero automatic-only links and zero unmapped records. The 84 previous unmapped records were addressed first (82 new provision-specific formalizations; two spurious records replaced by one corrected provision), followed by individual notes on all 404 automatic hints. The latest expansion contains 319 new generated rules. 25 legacy rules are excluded from their prior provision links; the code is retained for compatibility and labeled accordingly. No exhaustive legal semantic, current-version or kernel certification is asserted. See `review/IV_VII_BACKLOG_REVIEW.md`, `review/iv-vii-unmapped-closure-audit.csv`, `review/iv-vii-automatic-manual-review.csv`, and `review/iv-vii-legacy-candidate-exclusions.json`. Prior `BOOKS_IV_VII_REVIEW.md` remains a historical report.

## Files

- `review/BOOKS_II_VI_REVIEW.md`: latest expansion; `books-ii-vi-provision-assessment.csv` identifies the remaining source-confirmation and semantic obligations; `CanonLaw/Review/BooksIIVI.lean` supplies typed cross-canon models and proofs.

- `review/BOOKS_II_III_REVIEW.md`: latest source-linked expansion report; the Books II/III assessment CSV is the outstanding-work ledger. `CanonLaw/Review/BooksIIIII.lean` adds 18 interaction theorems.

- `CanonLaw/BookI/` through `CanonLaw/BookVII/`: per-canon Lean modules (108–109 share `Kinship.lean`).
- `CanonLaw/Review/Foundations.lean` and `OfficeAndCapacity.lean`: 43 new hand-written cross-rule theorems and supporting models.
- `review/BOOKS_II_VII_REVIEW.md`: current targeted review and complete triage statistics; `books-ii-vii-provision-triage.csv` and `books-ii-vii-rule-triage.csv` are outstanding-work queues.
- `review/EXPANDED_REVIEW.md`: historical prior-stage report; scope, legal decisions, uncertainties and actual verification results.
- `review/provision-ledger.csv` / `.json`: complete historical-record-derived, partially corrected review queue, not an authoritative subdivision inventory.
- `review/foundations-provision-map.tsv`: 367 explicit source-provision mappings covering Book I.
- `review/translation-mutation-report.json`, `generated-proposition-checks.json`, `translation-rule-checks.json`: actual independent tests; `tests/fixtures/mutation_witnesses.lean`: additional proof obligations.
- `review/rules.tsv`, `semantic-index.json`, `test-vectors.json`: candidate specifications and generated source index.
- `tools/`: reproducible generator, audit tools, installer and fail-closed Lean verifier.

## Reproduce standalone checks

```sh
python tools/complete_iv_vii_backlog.py
python tools/generate_canon_rules.py
python tools/build_review_inventory.py
python tools/audit_provisions.py
python tools/verify_rule_translation.py
python tools/check_generated_propositions.py
python tools/audit_books_ii_vii.py
python tools/verify_books_ii_vii.py
python tools/verify_books_ii_iii.py
python tools/verify_books_ii_vi.py
python tools/verify_books_iv_vii.py
python tools/verify_iv_vii_backlog.py
python tools/check_continuation.py
python -m unittest discover -s tests -p test_expanded_review.py -v
python -m unittest discover -s tests -p test_books_ii_vii_review.py -v
python tools/verify_candidate_batch.py
```

The final command needs the pinned Lean 4.35.0 toolchain and Lake; it rebuilds, runs Lean fixtures and inspects named declaration axiom dependencies. It failed in the original execution environment because Lake is not installed. Independent Python tests do not substitute for elaboration or legal interpretation. `--require-complete` on `audit_provisions.py` intentionally fails until source, semantic, proof and legal certification are complete.

## Install into existing domdabomb42/Canon clone

From this extracted package, first dry-run, then apply:

```sh
python tools/install_overlay.py /path/to/Canon --upgrade-prior
python tools/install_overlay.py /path/to/Canon --upgrade-prior --apply
```

The upgrade option permits replacement only when existing bytes match one of the exact prior package SHA-256 manifests. Conflicts otherwise cause refusal. The installer adds a root import and leaves the upstream source registry, handoff task completion and production coverage intact. No Git commit or push is performed.

Inside your actual clone with the pinned local corpus and Lean available:

```sh
python -X utf8 tools/verify.py --offline
python tools/audit_provisions.py --corpus data/processed/corpus.json
python tools/verify_rule_translation.py
python tools/check_generated_propositions.py
python tools/audit_books_ii_vii.py
python tools/verify_books_ii_vii.py
python tools/verify_books_ii_iii.py
python tools/verify_books_ii_vi.py
python tools/verify_books_iv_vii.py
python tools/verify_iv_vii_backlog.py
```

The local corpus pass generates `review/local-provision-ledger.*` with fingerprints and mapping discrepancies. It does not claim authoritative source version or legal completeness. Preserve source-lock integrity and review all changes before marking tasks complete. No full Vatican corpus text is redistributed.
