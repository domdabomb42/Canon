# Book II and III provision-level candidate expansion

## Result and limits

This revision preserves the prior complete-canon inventory and expands Books II (204–746) and III (747–833) in that order. It adds 635 Book II and 100 Book III candidate definitions, 18 handwritten interaction theorem statements, and 93 independently chosen concrete proof obligations. It is NOT an exhaustive legal semantic certification. All 1,239 corrected provisional records have candidate links; 214 Book II records have automatic links only. Explicit links identify a relevant rule or fragment, not complete semantic coverage. Parent enumeration records sometimes link navigationally to the associated local rule. Many Boolean arguments are preclassified legal facts, not procedures for classifying facts. A false local gate must not be read as an opposite legal judgment.

| Book | Prior records | Corrected provisional records | Explicit links | Automatic hints | Unmapped | Fully certified |
|---|---:|---:|---:|---:|---:|---:|
| II | 1038 | 1086 | 872 | 214 | 0 | 0 |
| III | 137 | 153 | 153 | 0 | 0 | 0 |

The denominator changes are not a claim that the current Code contains exactly these numbers. The historical parser missed enumerated items, and sometimes mistook terminal cross-references for actual paragraphs. The corrected records retain both historical and reviewed identifiers. C.721 retains the Latin webpage's §4 identifier with the English §3 discrepancy recorded; reconcile against the promulgated witness rather than guessing. C.699 §2 links a 2026 rescript whose text could not be retrieved; the old webpage route is historical and cannot establish current law. C.604 §3 is supplied by the 2022 instrument even though absent from the Latin Code page. C.775 §2 also has a stale Latin webpage witness; the 2022 confirmation wording is used. C.295/296 use the 2023 amendment for new rules; the earlier 296 route is retained only as a historical comparison. C.588 §2 requires review of the 2022 special permission concerning lay superiors. C.694 absence duration is a threshold fragment, not a full determination of the untraceability-related condition or procedural confirmation; c.700 suspensive recourse is distinguished from intrinsic validity. These are important remaining version and scope gates.

## Sources

Primary witnesses used: [Latin Book II](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html), [Latin Book III](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html). The ledger records the corresponding Vatican English page for each provision. The underlying pinned corpus was not locally available; no source fingerprint or full legislative history has been certified. Consult the source pages and legislative instruments rather than relying on the abbreviated explanatory comments. No full Vatican text is distributed.

Key amendment instruments include *Spiritus Domini* (2021, c.230); *Competentias quasdam decernere* (2022, cc.604 and 775 among others); *Communis vita* (2019, c.694); *Expedit ut iura* (2023, c.700); the 8 August 2023 motu proprio amending cc.295–296. A linked [2026 rescript](https://www.vatican.va/roman_curia/secretariat_state/parolin/2026/documents/rc_seg-st_20260326_parolin-rescriptum_la.html) was inaccessible during review. Current legal consolidation remains unresolved.

## Files and verification

- `review/book-ii-provision-additions.tsv`, `book-ii-second-pass.tsv`, `book-ii-final-pass.tsv`, `book-ii-numbered-list-additions.tsv` and `book-iii-provision-additions.tsv` preserve the new source-associated specifications. `review/rules.tsv` is the combined generator input.
- `review/books-ii-iii-provision-assessment.csv` records every revised provision and its status; `review/books-ii-vii-provision-map.tsv` preserves explicit mappings. `review/reviewed-subdivision-corrections.json` records source boundary decisions.
- `CanonLaw/BookII/Canon204.lean`–`Canon746.lean` and `CanonLaw/BookIII/Canon747.lean`–`Canon833.lean` contain generated candidate definitions and proof terms.
- `CanonLaw/Review/BooksIIIII.lean` contains 18 new cross-rule theorems and a composed conference-decree gate; `tests/fixtures/books_ii_iii_cases.lean` has 93 independently chosen scenarios.
- The generator emits 3,091 rule definitions across the entire Code and 2,224 generated named lemmas. The independent restricted Lean-expression parser matched all rules on 83,705 test assignments. The statement evaluator checked 10,214 universal Boolean instances, 2,224 generated theorem statements and 15,642 fixture statements (including 248 new mutation witnesses). The test grid detected 19,243 of 19,243 mutants that changed behavior; four mutants had no observed difference but are not proved equivalent. All 93 added source-derived scenario expectations passed. See actual logs and JSON reports for scope.
- Lake and Lean were unavailable. The full verification script attempted `lake build` and failed with a missing executable; no new proof has been kernel-verified. Static checks are not Lean parsing or type checking. A dependency audit cannot run until the toolchain is available.

## Unresolved work

Review the 214 automatic links individually; verify every explicit link's exact authoritative Latin, amendments, each condition/exception/consequence, and cross-canon applicability. Review independently the adequacy of all preclassified facts and classify normative effects without equating omission with prohibition. Run the pinned Lean toolchain and inspect dependencies. Do not record any provision as complete on the basis of mapping, finite truth-table checks, or the generated lemmas alone. Books IV–VII remain at previous candidate review depth. `--require-complete` deliberately remains fail-closed.
