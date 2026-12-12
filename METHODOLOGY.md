# Methodology and limits

## Source witnesses

The [Holy See Latin index](https://www.vatican.va/archive/cod-iuris-canonici/cic_index_la.html) links seven book pages and the [English index](https://www.vatican.va/archive/cod-iuris-canonici/cic_index_en.html) links 43 range pages. The 52 pages, including indexes, are pinned by URL and SHA-256 in `data/source_lock.json`. Ingestion rejects changed bytes. Raw HTML and generated full text remain local under `COPYRIGHT.md` and `.gitignore`.

The parser preserves repeated canon headers as separate source variants, records normalized page spans and editorial notes, and selects a witness with an explicit status. It recovered historical English canon 112 under `Ca. 112`; paragraph 3 lacks an English translation in that selected witness. It recovered omitted text in 230, 695, and 699. It keeps Latin and English paragraphs even when only one side has a counterpart. Same numbered subdivisions have **unreviewed** correspondence until checked against versions. A source page's `n` marker is evidence of editorial presentation, not an effective-date certificate.

`data/amendments/ledger.json` records thirteen reviewed primary instruments with pinned hashes, affected canon IDs and dates only where verified. All 47 discovered index links are mapped to reviewed instrument names, including language and redirect variants; the index itself is not exhaustive. `tools/versions.py` produces date eligibility candidates but never certifies a law-in-force edition. The requested 2026-12-10 snapshot remains unverified. Canon 721's web `§4` is corrected to `§3` in the selected working text on the authority of [AAS 75 (1983), printed page 133](https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf); its raw selected text is retained locally.

## Structure, proofs, and interpretation

`tools/subdivisions.py` identifies paragraph and item forms; `tools/citations.py` extracts recognized canon lists, ranges, paragraph and item qualifiers. Unsupported or ambiguous citations remain review candidates. `tools/analyze.py` checks targets and computes citation cycles; a cycle is not a contradiction. All parser and source-fidelity judgments remain outside Lean's kernel.

Generated Lean arrays carry witness spans, version hints, hierarchy labels, source hashes, alignment status and amendment candidates. Structural theorems project canon numbers from those **actual arrays**. `tools/audit.py` scans the Lean files and asks Lean for elaborated declaration axiom dependencies. The approved foundational dependency is `propext`. Neither the structural proofs nor the dependency inspection proves that a source page is complete, applicable law, or correctly interpreted.

`data/formalization_registry.json` links the sole semantic work to canon 97 §§1–2 and its precise limits. It gives one partial canon, two fragments, an elementary age theorem, and zero substantive legal verification theorems. Canon 202's calendar wording has no invented day counts. Normative semantics, precedence, exceptions, validity, and contested canonical readings await Astra and qualified review.

## Provision-version selection

`data/editions/registry.json` records reviewed paragraph indices and character spans within normalized HTML paragraphs, together with hashes of the original pages and extracted slices. The registry now has 14 provision versions and 26 Latin or English witnesses across 13 canons. Full reconstructed text is written only to ignored `data/processed/provision_versions.json`. An instrument's page language and the language of its quoted provision are distinct fields.

The selector uses explicit replacement links for the same code and exact provision key. A later date alone cannot defeat a competing version. Unknown effective dates or multiple unreplaced eligible versions produce abstention. Ordinal day numbers are supplied by Python's standard date library; no canonical calendar computation or interpretation of time limits is asserted. The generic Lean theorems prove membership, recorded-date eligibility, absence of a recorded replacement, uniqueness and abstention. Ten independently expected scenarios are checked over the generated history itself. These are mathematical properties of the evidence model and do not count as additional semantic canons.

Canon 700's 2022 and 2023 versions are separately reconstructed from their primary instruments. The Latin quotation in the 2023 instrument places its final period outside the quotation, while the Code webpage includes the period in the canon text; the comparison records this difference without editing either witness. The older English web selection now excludes its trailing editorial citation. For canon 695, the previous ledger's effective date has been withdrawn: the source establishes effectiveness on publication, but the signature date does not independently establish that publication date. See `data/findings/reviews.json`.

## Reproduction

Install the exact Python versions in `requirements.txt` and the Lean toolchain in `lean-toolchain`. Run the pipeline in `README.md`. `tools/compare_audit.py` compares the local preserved audit reproduction with current output and writes a text-free change manifest. `SOL_CORRECTION_REPORT.md` records the before-and-after issue assessment. The project still requires an independent full diplomatic collation of every source witness and a comprehensive amendment register before any claim of current law.

The second continuation milestone adds the previously uncatalogued Magnum Principium instrument and its Latin/English canon 838 restatement, with the expressly stated 1 October 2017 effective date. Its addition demonstrates the limits of index-based discovery. See milestones/ASTRA-001-MAGNUM-PRINCIPIUM.md.
