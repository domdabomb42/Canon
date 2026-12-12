# Books II and VI — provision expansion and verification audit

## Scope and result

This overlay continues the previous Books II–III expansion. It is a candidate formalization, not a certified legal consolidation. All earlier per-canon modules and candidate rules are retained. The revised provisional inventory explicitly maps every Book II and VI record to one or more local declarations. Mapping is not evidence of exhaustive semantics. In particular, 112 Book II records have only a newly explicit candidate assignment, not a completed individual bilingual comparison. The other 986 source-linked records include inherited mappings and are not independently certified by this pass. The 261 Book VI records are explicit source-linked candidates, not a guarantee that every legal consequence is encoded.

| | Book II | Book VI |
|---|---:|---:|
| Canons | 543 | 89 |
| Previous provisional records | 1,086 | 200 |
| Revised provisional records | 1,098 | 261 |
| Explicit candidate links | 1,098 | 261 |
| Of these, candidate-only links awaiting source confirmation | 112 | 0 |
| Unmapped records | 0 | 0 |
| New generated local rules | 59 | 155 |
| Total generated local rules | 1,285 | 282 |
| Certified complete provisions | 0 | 0 |

The original audit-derived subdivision list is not an authoritative denominator. Numbered lists missing from the historical parser have been added, including cc.525, 530, 611, 1331, 1333 and 1336. See `reviewed-subdivision-corrections.json`. The complete per-record status and source links are in `books-ii-vi-provision-assessment.csv`; the 214 new specifications are in `book-ii-vi-additions.tsv`. No inherited candidate was silently promoted to kernel-verified status.

## Legal interpretation and version decisions

- Book II: additional rules for seminary instruction, diocesan administration and vacancy, appointment/institution of pastors, religious life and dismissal. Canon 525's institution or confirmation route is separate from the free appointment route, whose one-year condition applies in the specified vacancy or impediment setting.
- Book VI: use the revised penal law promulgated by *Pascite gregem Dei*, effective 8 December 2021, not the original 1983 penal provisions. Canon 695 §1 must be read with *Recognitum Librum VI* (2022); the specified offences under cc.1395, 1397 and 1398 trigger the dismissal rule, and only c.1395 §§2–3 and c.1398 §1 fall within the special major-superior judgment exception. The typed model classifies each delict separately, avoiding the Boolean preclassification error in a mixed-offence case. A finding of commission, imputability, procedural rights and other applicable norms remains external. The separately issued c.699 material has not been fully reconciled.
- Distinguish the innocence presumption from the imputability presumption, necessary penal liability conditions from a proof of commission, automatic penalty incurrence from a judicial imposition, and c.1323 exemptions from c.1324 mitigation. Minor mitigation precludes automatic penalties in the modeled route but does not necessarily preclude an imposed penalty.
- Enumerate prohibitions, deprivation categories and relevant exceptions; do not equate a ban with loss of office or invalidity. Canon 1335 §2 suspends relevant prohibitions in specified conditions, not every effect of a censure; the faithful's request and lawfulness of the request are distinct. The distinction between c.1331 §1 and §2 does not decide the validity of an actual act under other canons.
- Separate repentance and reparation in cc.1347, 1358 and 1361. Distinguish reserved, ordinary, seven-year, twenty-year and particular-law prescription regimes; classify first, then apply the clock. Elapsed effective canonical time is an input and reserved special norms remain unresolved.
- Several penalty categories use preclassified legal facts and are not full offence schemas. Open-textured standards (grave reasons, proportionality, scandal, sufficient reform, good of souls) remain adjudicated inputs; the Boolean model must not substitute for evidence or authoritative legal interpretation. A false gate is not necessarily a finding of invalidity, guilt or prohibition.

## Source witnesses

- Latin Book II: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
- Latin Book VI: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
- English Book VI: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html and https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
- English Book II section URLs appear per record in the assessment CSV.
- *Pascite gregem Dei* and *Recognitum Librum VI* are authoritative legislative instruments for the revisions; older English witnesses cannot establish current wording. Source text is not redistributed. The repository's local hash-locked corpus was unavailable, so source hash certification is pending.

## Verification executed

- 3,305 generated definitions and 85,087 independent finite translation assignments checked.
- 2,391 generated theorem statements and 10,754 universal Boolean instances checked by a separate restricted-expression evaluator, not Lean.
- 16,637 concrete generated and augmentation statements independently evaluated.
- 53 newly specified legal scenarios, and existing scenario scripts, passed.
- 20,413 syntactic mutants; 20,409 behavior-changing mutants detected after augmentation; 4 no observable difference on tested inputs (not proven equivalent); 261 total added witnesses.
- 20 new handwritten interaction theorems in `CanonLaw/Review/BooksIIVI.lean`, including typed exceptions, liability gates, prescription classifications and office appointment distinctions. These are uncompiled.
- Python unittest discovery: 14 tests, 11 passed, 3 skipped (all require Lake). Static import and forbidden-token checks passed. `lake` is absent; the full fail-closed verifier cannot establish new kernel proofs. No new kernel verification, complete source certification, exhaustive semantic certification or global consistency is claimed.

## Remaining work

Individually compare the 112 candidate-only mappings with the Latin and corresponding English witnesses; inspect the rest of the source-linked rules for missing conjuncts, alternatives and consequences. Reconcile all amendments, especially version-dependent dismissal provisions. Resolve each offence's actor, conduct, intent, competence, territorial and temporal conditions and legal effect against general and special norms. Link statutory offence conditions to procedural proof and remedies. Check the local source-lock fingerprints and compile all Lean proofs and inspect axiom dependencies with Lean 4.35.0. This is an overlay; upstream registry and task completion records are deliberately unchanged.
