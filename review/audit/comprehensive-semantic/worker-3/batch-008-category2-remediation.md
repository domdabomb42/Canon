# Batch 008 source remediation

The supplement addresses the 15 Category 2 findings open at the end of Batch 008. The primary receipt journal, grades and 400/762 checkpoint retain their committed states. The supplement carries zero primary credit.

The [source proposal](batch-008-category2-remediation.json) contains ten candidate historical English registry entries and five revised translation qualifications. Its Git-blob SHA-256 is `1df2a3cf42e302fb7ed7b9f2e1fe8a6042805cc89f97bf491fa272af4a5446b0`.

## Historical English

The ten exact candidates cover historical c. 1378 §§1–3 and both §2 items, c. 1379, c. 1380, c. 1381 §§1–2 and c. 1382. The exact DLT historical-column clips reproduce their raw and normalized SHA-256 values. The five c. 1378 candidates also match the previously recorded independent review coordinates and hashes. The c. 1378 §2 item labels remain in each raw clip. The normalized item text removes only the exact printed label for that identity. The c. 1381 section markers are outside the narrower candidate English clips and remain documented in the earlier, wider comparison clips.

The historical c. 1379 candidate records the semantic scope of `praeter` alongside the exact English `In addition to`. The recorded scope also preserves the Latin reflexive expression that the actor pretends to administer the sacrament personally. The pinned retypeset original and corroborating printed edition remain separate witnesses.

All ten historical proposals remain open in the worker journal pending the central registry application. No source retrieval or extraction blocker remains for them.

## Revised source comparisons

The five revised records cover c. 1374, c. 1376 §2, c. 1377 §1 and c. 1378 §§1–2. Each contains exact registered Latin and English extracts, separate promulgated Latin AAS corroboration, exact official Dicastery Guide sections, and a scoped source qualification. The revised c. 1378 §2 AAS witness joins independently hashed slices from printed pp. 551–552. The official English source remains verbatim throughout. The c. 1376 §2 penalty classification remains separately conditional under the coordinator's Category 1 review.

The five revised qualifications are locally resolved and await coordinator review and production propagation. The source evidence determines the recorded wording difference and leaves case-specific legal decisions qualified.

## Reproduction

`python -X utf8 -m pytest tests/test_stage4_book6_batch008_category2.py tests/test_stage4_book6_inventory.py -q` passed 86 tests. The focused tests replay each exact primary span and Guide excerpt, detect shifted historical clips and revised spans, distinguish the registered original and revised identities, and reject an absent or wrong item marker. The English Guide is available in local review storage under `penal-sanctions-user-guide-english-2023.pdf`; use the same SHA-256 bytes at the proposal input path `data/raw/instruments/penal_guide_en.pdf`.

A disposable central-loader check passed the five existing registry entries plus all ten candidates when its existing normalization call was replaced by `normalize_historical_translation(raw_text, stable_id, entry.get("structural_prefix"))` from `tools/book6_translation_witness.py`. It retained existing translation-difference metadata. Propagate the exact marker and source comparison in the historical witness when registering the candidate entries. No Lean or Lake commands ran for this source-only supplement.
