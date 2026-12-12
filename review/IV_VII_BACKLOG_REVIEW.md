# Books IV/VII outstanding provision review

## Scope and result

The exact baseline is `iv-vii-backlog-baseline.json`, copied from the preceding package before modification. The requested order was observed: first the 84 unmapped records, then the 404 automatic hints. This is a candidate-formalization overlay, **not a complete authoritative legal decision system**.

- Stage 1: 82 genuine previously unmapped provisions received 95 new local rules. Two historical records at c.1129 resulted from splitting a cross-reference; these were replaced by one main provision with an existing candidate link. See `iv-vii-unmapped-closure.tsv` and `iv-vii-unmapped-closure-audit.csv`.
- Stage 2: 202 Book IV and 202 Book VII hints were individually compared with the Vatican web-witness provisions and earlier rule expressions. Each original record has a substantive note in `iv-automatic-manual-notes.tsv` or `vii-automatic-manual-notes.tsv` and an audit row in `iv-vii-automatic-manual-review.csv`. 212 retained links, 172 needing expansion, 20 needing revision. These labels record the review of the *candidate link*, not a legal certification of the entire provision.
- 224 additional generated rule definitions in the second stage (including supplemental doctrine descriptions); 319 new generated rules in total. Twenty-five old rule links excluded in favor of better-scoped candidates. Legacy definitions remain for compatibility and are explicitly identified in the generated module comments, semantic index, and `iv-vii-legacy-candidate-exclusions.json`. They must not be used indiscriminately as current normative rules. Their old tests are implementation regression tests only.
- Fifteen previously collapsed numbered items added in cc.851, 1063, 1131, 1146, 1434, 1438. C.1129 correction reduces count by one. Net change from 3,415 to 3,429 provisional records: Book IV 723, Book VII 715; all other books unchanged. Every record now has an explicit candidate declaration link; no automatic-only links and no unmapped records.

## Examples of legal changes

| Provision | Problem identified | Candidate correction |
|---|---|---|
| 849 | Matter/form only | Washing, water, verbal form; symbolic effects of valid baptism, baptism in desire distinguished from actual baptism |
| 919 §1 | Exception gate omitted precise abstinence time | 60-minute threshold and water/medicine exemption, special exceptions classified separately |
| 924 §2 | Combined bread/wine rule | Wheat and recent preparation without risk of spoilage, distinct from wine requirements |
| 961 §§1–2 | Grave necessity and authority conflated | Imminent death route, distinct grave necessity route, large gathering alone insufficient; bishop's competence separately |
| 1091 §1 | Direct and collateral relationships combined with possible dispensation | Direct consanguinity invalidity independently of degree, no dispensation under 1078 §3 |
| 1145 §2 | Private interrogation validity and liceity collapsed | Separate gates |
| 1433 | Mere opportunity assumed to cure lack of citation | Actual participation or inspection of acts plus opportunity before sentence |
| 1453 | Only first-instance timing modeled | Six-month second-instance target, subject to justice |
| 1462 §1 | Late peremptory exception treated as possible expense liability | Admissible despite lateness; expenses owed unless lack of malicious delay proved |
| 1548–1550 | Exemptions and incapacity conflated or incompletely represented | Individual secrecy/harm grounds, restricted minor hearing, confessional information exclusion, separate truth duty |
| 1598 §1 | Restriction rule alone | Ordinary disclosure duty and tightly limited public-good exception preserving defense |
| 1608 §4 | Certainty gate without distinct uncertainty dispositions | Unestablished claim versus favor-of-law disposition |
| 1647 §1 | Stay assumed even after execution had begun | Automatic stay only if execution has not begun; anti-delay exception separately mapped |
| 1677 §1 | Inspection only | Attendance and access to unpublished acts, in light of 2015 revision |
| 1728 §2 | No compelled confession only | Oath administration prohibition independently expressed |

`CanonLaw/Review/BacklogIVVII.lean` adds typed descriptions and cross-rule tests/theorems. The definitions describing doctrinal effects are symbolic encodings of the canonical description, not an attempt to prove the truth of sacramental theology from axioms of arithmetic. The Booleans describe classified circumstances; a false gate is not necessarily proof of its legal opposite. In particular, no formula decides moral certainty, good faith, grave necessity, or all conditions for marriage or sacramental validity from raw evidence.

## Source evidence

Each manual audit row links the English and Latin Vatican witness. English witnesses were used for the individual comparisons, with targeted Latin/source-version checks. See the per-row notes for details. The locked bilingual corpus was not available locally; no full provision-level bilingual fingerprint comparison was performed. The amended marriage-process witness was preferred to historical versions for cc.1671–1691, with continuing reference-concordance issues (notably 1693 §2 and 1700 §1). See also the apostolic letter *Mitis Iudex Dominus Iesus* (2015). The historical subdivision inventory is not a legally certified list of every paragraph; numbered items may remain missing elsewhere, and one paragraph may express many rules.

## Verification performed

- `tools/verify_candidate_batch.py`: all standalone Python checks passed, then exit 1 because `lake` was not installed. Full log `iv-vii-backlog-full-verification.log`.
- 4,122 generated definitions independently parsed and compared on 94,566 input assignments; 2,993 generated universal statements checked on 14,038 instances; 20,719 actual fixture statements evaluated. These are finite expression checks, not Lean compilation.
- 25,459 syntactic mutations: 25,455 changed behavior on tested grid and all were detected after augmentation; 525 initially surviving mutations detected by 345 added witnesses. Four showed no observable difference on the chosen grid, not proved equivalent on unbounded inputs.
- 80 additional independently selected legal scenario tests passed. `tests/fixtures/iv_vii_backlog_cases.lean` records corresponding proof obligations; not compiled here.
- 18 Python unittest cases run: 13 passed, 5 skipped due to missing Lean/Lake. Static import and forbidden-placeholder scanner passed.
- No kernel-verified new theorems, no source/version certification, no complete-semantics certification. The strict certification gate must continue to fail. Previous historical reports are retained; use the latest summary and ledger for present counts.

## Remaining work (not an automatic mapping backlog)

1. Run pinned Lean 4.35.0, check every proof and dependency in the installed repository. Fix elaboration errors, if any. Do not count candidate statements as verified theorems until that passes.
2. Reconcile authoritative local Latin/English corpus hashes, all amendments, promulgation/effective dates, current concordances and subdivision boundaries. The 112 Book II bilingual confirmations remain outstanding.
3. Review every provision (including the 2,927 previously explicit mappings) for genuinely complete semantic fidelity, not just candidate relevance. Decompose any additional conditions, exceptions and legal effects. In particular, formalize authority, temporal and modal semantics across canons rather than treating classified Boolean inputs as a general-purpose legal engine.
4. Review legacy functions and other consumers before deploying a decision system. Preserve version-scoped semantics and legal interpretation review. No global consistency/completeness theorem or expert canonical approval is asserted.
