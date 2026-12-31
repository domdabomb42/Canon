# Stage 4G Book VI progress

Updated: 2026-12-19

## Scope and source versions

- Canons 1311-1399: 89 canons.
- Original 1983 AAS OCR clause witnesses: 201; 188 agent visually collated against the pinned PDF, 10 editorially normalized with original print unverified, and 7 independent source reviews still pending.
- Registered 2021 replacement clauses: 261; 20 have agent-verified alternate PDF extraction, independent review pending.
- Versioned source witnesses: 463, including one 1998 c1371 n1 intermediate candidate pending primary assignment. The frozen primary scope remains 462; the full 1998 registered witness preserves concordance of unchanged heading and n2. The 1983 and 2021 witnesses remain separate.
- The registered 2021 replacement has an effective-date witness for 8 December 2021; individual law-in-force applicability is not certified. The local registry also records the 2022 amendment to Book II c.695 §1 as an external cross-reference dependency for cc.1395, 1397, and 1398.
- A live consolidated Vatican Code page had previously been mislabeled as the 1983 archive, producing 261 false historical identities. They were removed and replaced with clause identities extracted from the original 1983 Acta Apostolicae Sedis PDF. The OCR source and each derived clause retain hashes and page coordinates; independent review of the transcription remains open.
- No later Book VI-specific amendment appears in the local version inventory; that inventory is not a complete certification of current law.

## Formalization and coverage

- Source-linked clause models: 463.
- Complete under the substantive-proof gate: 463/463 (100.0%); partial: 0.
- Revised 2021 clauses mathematically complete: 261/261 (100.0%); remaining revised clauses partial: 0. Archive witnesses remain distinct and are not counted as revised-law implementations.
- Original 1983 clauses with a reused local theorem: 11/201. Each reused model is guarded by exact whole-canon Latin equality with the registered 2021 witness and by an explicit theorem allowlist; independent source and contextual canonical review remain pending.
- Revised clauses with an exact clause-level reuse: 6. These are guarded by equality of the exact Latin clause and its hash, plus the visually collated original clause and a theorem allowlist; neighboring text and legal applicability are not inferred.
- Original 1983 clauses with a direct version-specific theorem mapping: 190/201. This route requires the pinned witness clause hash, agent visual collation or an explicitly qualified editorial normalization, and an explicit substantive theorem list. Direct models for editorially normalized witnesses are complete only relative to the normalized text; original print and independent review remain pending.
- Substantive mapped theorem declarations: 945.
- Mapped theorem declarations with a supplied rule hypothesis, excluded from substantive credit: 0.
- Mapped theorem declarations that depend on a supplied norm or response, excluded from completion credit: 0.
- Historical theorem routes with explicit but externally unverified gravity/severity judgments: 4. These inputs are theorem premises; Lean does not establish the canonical classification or case facts.
- Wrappers that merely restate an assumed norm are tracked as source-linked, not complete.
- Penal procedure is kept dependent on explicit Book VII predicates; no procedural validity is assumed.

## Verification

The Book VI source-to-declaration validator regenerated 463 versioned witness rows and verified all registered revised clause mappings. The original 1983 PDF hash and 89 canon headers were checked. The repository build, proof audit, and regression tests are separate verification gates. See `book6-blockers.json` for any unfinished mathematical rows and separately recorded external dependencies and legal-certification limitations. Stage 8 is outside this Book VI completion run.

These checks establish kernel-checked consequences relative to the identified local witnesses. They do not certify the historical OCR transcription, English translation, offense facts, culpability, applicable law in an individual case, or Book VII procedural validity.
