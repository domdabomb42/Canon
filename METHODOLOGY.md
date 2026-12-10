# Methodology and limits

## Source witnesses

The [Holy See Latin index](https://www.vatican.va/archive/cod-iuris-canonici/cic_index_la.html) links seven book pages and the [English index](https://www.vatican.va/archive/cod-iuris-canonici/cic_index_en.html) links 43 range pages. The 52 pages, including indexes, are pinned by URL and SHA-256 in `data/source_lock.json`. Ingestion rejects changed bytes. Raw HTML and generated full text remain local under `COPYRIGHT.md` and `.gitignore`.

The parser preserves repeated canon headers as separate source variants, records normalized page spans and editorial notes, and selects a witness with an explicit status. It recovered historical English canon 112 under `Ca. 112`; paragraph 3 lacks an English translation in that selected witness. It recovered omitted text in 230, 695, and 699. It keeps Latin and English paragraphs even when only one side has a counterpart. Same numbered subdivisions have **unreviewed** correspondence until checked against versions. A source page's `n` marker is evidence of editorial presentation, not an effective-date certificate.

`data/amendments/ledger.json` records twelve reviewed primary instruments with pinned hashes, affected canon IDs and dates only where verified. All 47 discovered index links are mapped to reviewed instrument names, including language and redirect variants; the index itself is not exhaustive. `tools/versions.py` produces date eligibility candidates but never certifies a law-in-force edition. The requested 2026-12-10 snapshot remains unverified. Canon 721's web `§4` is corrected to `§3` in the selected working text on the authority of [AAS 75 (1983), printed page 133](https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf); its raw selected text is retained locally.

## Structure, proofs, and interpretation

`tools/subdivisions.py` identifies paragraph and item forms; `tools/citations.py` extracts recognized canon lists, ranges, paragraph and item qualifiers. Unsupported or ambiguous citations remain review candidates. `tools/analyze.py` checks targets and computes citation cycles; a cycle is not a contradiction. All parser and source-fidelity judgments remain outside Lean's kernel.

Generated Lean arrays carry witness spans, version hints, hierarchy labels, source hashes, alignment status and amendment candidates. Structural theorems project canon numbers from those **actual arrays**. `tools/audit.py` scans the Lean files and asks Lean for elaborated declaration axiom dependencies. The approved foundational dependency is `propext`. Neither the structural proofs nor the dependency inspection proves that a source page is complete, applicable law, or correctly interpreted.

`data/formalization_registry.json` links the sole semantic work to canon 97 §§1–2 and its precise limits. It gives one partial canon, two fragments, an elementary age theorem, and zero substantive legal verification theorems. Canon 202's calendar wording has no invented day counts. Normative semantics, precedence, exceptions, validity, and contested canonical readings await Astra and qualified review.

## Reproduction

Install the exact Python versions in `requirements.txt` and the Lean toolchain in `lean-toolchain`. Run the pipeline in `README.md`. `tools/compare_audit.py` compares the local preserved audit reproduction with current output and writes a text-free change manifest. `SOL_CORRECTION_REPORT.md` records the before-and-after issue assessment. The project still requires an independent full diplomatic collation of every source witness and a comprehensive amendment register before any claim of current law.
