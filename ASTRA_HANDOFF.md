# Astra handoff

## Build and architecture

Read `README.md`, `METHODOLOGY.md`, and `PROGRESS.md` first. The pipeline is `tools/ingest.py` → `data/processed/corpus.json` → `tools/analyze.py` → `results/references.json` → `tools/generate_lean.py` → seven `CanonLaw/Book*/Generated.lean` modules and `CanonLaw/References/Generated.lean`. `CanonLaw/Core/Types.lean` is a deliberately small ontology. `CanonLaw/BookI/Preliminary.lean` has the sole semantic model. `CanonLaw/Proofs/Structural.lean` has finite generated number-coverage proofs. Rebuild with `python tools/ingest.py --offline`, `python tools/analyze.py`, `python tools/generate_lean.py`, `python tools/audit.py`, `python -m unittest discover -s tests -v`, and `lake build`.

## Provenance and limitations

The [Holy See Latin](https://www.vatican.va/archive/cod-iuris-canonici/cic_index_la.html) and [English](https://www.vatican.va/archive/cod-iuris-canonici/cic_index_en.html) indices supplied all 1,752 number slots. The web pages carry marked new text, old text, notes, and occasionally untranslated Latin within English pages. `data/processed/sources.json` records URLs and hashes; `data/amendments/index.json` is only a partial instrument index. **The 2026-12-10 snapshot is unverified.** `results/coverage.json` records 1,751 selected English texts; canon 112 has no selected English translation. Nine translation/version review candidates appear in `results/candidates.json`. No redistribution right has been established for the source text.

The parsed clause count is 3,133, but paragraph and item segmentation remains heuristic. The reference extractor recognizes explicit canon patterns; it does not resolve every implicit or external citation. `results/references.json` records 1,313 mentions and 680 distinct internal edges. `results/external_mentions.json` lists 82 exact phrase matches that still require legal classification. The seven cyclic components are ordinary citation cycles until semantic analysis proves otherwise. There are **no established contradictions**.

## Foundational decisions to review

Current roles are overlapping assignments; validity and liceity have distinct constructors. Normative modalities are tags, without inference semantics. Temporal applicability is an interval with unverified string dates. `ClauseStatus` is evidence bookkeeping, not a legal status. These choices are intentionally replaceable.

Possible next architectures: (1) a shallow embedding of norms as applicability predicates and effects, with explicit priority relations; (2) a deep syntax with separately proved semantics for exceptions and temporal scope; (3) a paraconsistent or four-valued layer for inconsistent source assertions, kept separate from classical proof obligations. Evaluate soundness and fit before migrating source representations. Do not infer a contradiction from simultaneous obligation/prohibition tags without showing common applicability and no overriding exception.

## Investigation order

1. Establish a reviewed amendment ledger and effective-date snapshot. Start with the [2023 canons 295–296 amendment](https://www.vatican.va/content/francesco/en/motu_proprio/documents/20230808-motu-proprio-prelature-personali.html), [2023 canon 700 amendment](https://www.vatican.va/content/francesco/en/motu_proprio/documents/20230402-motu-proprio-expedit-ut-iura.pdf), revised Book VI, and the [2026 rescript mentioned at canon 699 §2](https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html). Verify whether each changes code wording, application, or both.
2. Independently audit the parser's selected Latin and English variants, then clause boundaries and explicit references. Resolve `TRANS-*` and `NUM-*` candidates. An authentic translation may be unavailable; preserve null instead of supplying one.
3. Design normative and temporal semantics. Tackle canons 7–22, universal versus particular law, custom, dispensations, and precedence together because they constrain many later canons.
4. Audit the canon 97 model for implication direction, quantification, exceptions, and whether completed years is an adequate input. Extend straightforward Book I semantics only after source/version review.
5. Analyze complex sacramental validity, marriage nullity, penalties, jurisdiction, and procedural rights in separate domain bundles. Consider qualified canon-law review for contested readings.
6. Use `results/candidates.json` as a triage queue. The current graph cycles are not contradictions. Prove shared applicability and incompatible requirements before any inconsistency claim.

No difficult proof was attempted three times; there are no failed proof approaches to report. The initial large generated coverage theorem and Book II array exceeded Lean's default recursion depth. Both were split into 80-canon chunks; the final build passes. This was an engineering elaboration limit, not a failed legal proof.

See `handoff/tasks.json` for individually actionable tasks, dependencies, and acceptance criteria.
