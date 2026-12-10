# Sol correction report — 2026-12-10

## Scope and evidence

This report compares the corrected production pipeline with the **unchanged** independent audit in `AUDIT_REPORT.md`, `audit/issues.json`, and the local ignored `audit/reproduction/` corpus. It records mechanical corrections, not a verified law-in-force edition or a legal interpretation. `results/extraction_changes.json` is a text-free, canon-by-canon hash and length comparison of all selected witnesses. The raw historical Vatican pages remain in the ignored `data/raw/` cache; generated full text remains ignored under `COPYRIGHT.md`.

| Measure | Audit baseline | Corrected pipeline |
|---|---:|---:|
| Canon IDs | 1,752 | 1,752 |
| Selected Latin page witnesses | 1,752 | 1,752 |
| Selected English-page witnesses | 1,751 | 1,752, including historical/mixed text |
| Structural clause records | 3,133 | 3,454 |
| Citation mentions | 1,313 | 1,674 |
| Distinct citation edges | 680 | 759 |
| Candidate findings | 17 | 18 |
| Citation cycles | 7 | 8 |
| Tests | 8 | 10 |
| Project theorems inspected for axioms | 23 | 27 |
| Full semantic canons / substantive legal theorems | 0 / 0 | 0 / 0 |

The corrected selector changes 52 Latin and 69 English selected canon texts; 106 canon records have a changed clause-ID inventory. Of 121 changed text fields, 106 are prefix-preserving removals of a trailing source-page segment, 13 have a changed variant or boundary, one recovers previously absent English 112, and one extends a selected text. These are string comparisons, not a certificate that every word is diplomatically correct. Each changed record has a source URL and before/after hashes in `results/extraction_changes.json`. All 1,752 ID slots were reprocessed and checked for nonempty witnesses, duplicate and empty subdivisions, source spans and locked-page hashes.

## Audit issue dispositions

| Issue | Before → after and evidence | Remaining limit |
|---|---|---|
| **AUD-001** source loss | `tools/source_parser.py` handles `Ca. 112`, repeated headers, annotations and end headings. English 111 no longer absorbs 112; 230 has §§1–3; 695 has §2; 699 has §§1–2 without the appended rescript. Exact cases in `tests/test_pipeline.py`; source pages pinned in `data/source_lock.json`. | Variant selection is mechanical and needs independent full-text collation. |
| **AUD-002** version mixing | Before: links only. Now: `data/amendments/ledger.json` has twelve reviewed primary instruments, 144 distinct affected CIC IDs, source hashes, recorded dates and all 47 discovered index links mapped to instrument names. `tools/versions.py` marks date eligibility as a candidate, while `data/amendments/witness_assessments.json` labels observed version mismatches, including 700. | Ledger is **not comprehensive**; amendment effects, repeal, promulgation and law-in-force status remain unverified. |
| **AUD-003** subdivisions | Before: 80 documented item-marker canons lacked items and nine canons had fabricated empty §1. Now: all 80 have item records; all nine have `main` only; root items, `°`, `º`, `/` and `)` forms are parsed. The baseline 3,133 records become 3,454. `tests/fixtures/expected_source.json` lists the independent expected cases. | Other subdivision boundaries still require source review. |
| **AUD-004** alignment | Before: Latin-led IDs could drop English 604 §3 and attach unlike 111 paragraphs. Now: union of both languages' clause IDs retains 604 §3, individual clause language availability, source spans and `unreviewed` alignment. Generated Lean types carry the same labels. | Correspondence and translation equivalence are not certified. |
| **AUD-005** citations | Before: 1,313 rows, 680 edges, comma/list/range omissions. Now: 1,674 rows, 759 edges; recognized comma qualifiers, `§§`, lists, ranges, item numbers and source spans are retained. The original `97, §99`, `cann. 97 et 9999`, and fabricated 35 §1 probes are regression cases. | This is not exhaustive natural-language or external-law citation parsing. |
| **AUD-006** false positives | The 694 marker false positive is suppressed by documented same-amendment assessment. The 699 self-loop caused by editorial rescript text is removed; 18 remaining findings are labeled review candidates. | Eight remaining citation cycles are not legal contradictions; version candidates need review. |
| **AUD-007** legal ontology | The existing labels remain scaffolding; no deontic inference was invented. `ASTRA_HANDOFF.md` states the unresolved normative semantics. | Astra and qualified canonical review required. |
| **AUD-008** `ActStatus` | No unsupported semantic replacement was made. The design question is isolated in `ASTRA_HANDOFF.md`; generated source records do not claim legal validity or liceity. | Astra must define the independent judgment dimensions before use. |
| **AUD-009** disconnected proofs | Before: 22 equalities over separate emitted number lists. Now: 26 generated chunk theorems project `CanonLaw.Book*.chunk*.toList.map (·.number)` from the actual arrays. A mutation of a tested array would change the theorem's subject. | They prove ID structure only, conditional on generated data. |
| **AUD-010** weak tests | Before: eight tests and an incorrect expectation that English 112 was absent. Now: ten tests cover all audit item/empty-paragraph cases, 111/112/230/695/699, version and mixed-language cases, source hashes/spans, 838, 198, citation probes, proof-gate bypasses and derived coverage. | Tests are targeted; a full diplomatic collation is not complete. |
| **AUD-011** proof gate | Before: textual scanner missed exact `sorry` and private axiom probes. Now: `tools/audit.py` scans all Lean sources and invokes Lean `#print axioms` for 85 project declarations, including 27 theorems. Zero unapproved dependencies; `propext` is allowed. | Dependency inspection does not establish legal source fidelity. |
| **AUD-012** coverage | Before: hardcoded one-canon count. Now: `data/formalization_registry.json` links two fragments to canon 97 §§1–2 and named Lean declarations. Removing the canon from analyzed input changes the reported semantic count to zero. One partial canon, zero complete and zero substantive legal properties are reported. | True whole-Code semantic coverage remains near zero; unknown denominators stay unknown. |
| **AUD-013** provenance | Before: cache hashes but no reconstructible edition. Now: all 52 URL/byte hashes are pinned, dependencies have exact versions, source spans and hierarchy are recorded, changed bytes fail ingestion, and historical variants and the 721 original are retained locally. `results/extraction_changes.json` compares the audit baseline without publishing text. | Original download time is unknown; a complete legally applicable edition cannot yet be reconstructed. |
| **AUD-014** canon 721 | Before: web `§4` propagated. Now: `data/source_corrections.json` explicitly maps that single marker to promulgated `§3`, citing [AAS 75 (1983), p. 133](https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf). `raw_selected_text` retains the web reading. | The editorial decision is limited to that witnessed numbering discrepancy. |

## Verification and unresolved work

The final run executed `tools/build_ledger.py`, offline ingestion of 52 hash-locked source pages, analysis, Lean generation, declaration dependency inspection, all ten tests, `lake build` (15 jobs), and the audit-baseline comparison. The original mutation probes were repeated and extended to item references, exact `sorry`, private axiom, missing canon/paragraph and registry deletion. `git diff -- audit/` is empty. No source full text or generated full-text Lean module is tracked.

One recognized citation, in canon 672's English page to canon 255 §4, is a **missing-paragraph candidate** in the selected target witness. It requires source/version review; the pipeline does not repair that reading by invention. The complete 2026-12-10 amendment register, source/translation collation and law-in-force judgment remain outstanding. See `ASTRA_HANDOFF.md` for mathematical and interpretive decisions. The audit's 13 confirmed observations include ordinary citation cycles and are **not** 13 verified legal errors.
