# Repository-wide remediation progress

Goal: repair systematic defects identified in the immutable baseline audit, preserve qualified uncertainty, rebuild Stage 8 only after upstream repairs, and then run a fresh 390-item audit plus the original 20 end-to-end scenarios.

## Checkpoint 2026-12-19

- Baseline audit commit: `53c56088295e2920cd000ef4103185d14175d7bb` (`research/spot-check/` is read-only for this goal).
- Working branch: `main`; the user explicitly authorized pushing this work to GitHub. Keep the immutable baseline audit and local `tmp/` artifacts out of commits.
- Read the pasted remediation specification and current `AGENTS.md`.
- Read the audit report, methodology, sample-level result files, findings CSV, quantitative summary, verification and command logs, Book VI update, post-freeze delta, and E2E records. Generated the initial per-sample remediation registry in `registry.json`.
- Confirmed current source still contains the Stage 5 `latin_text or text` fallback and treats any page-level `source_witness` object as an exact source span.
- Confirmed current c. 869 §2 definition and its test theorem encode a conditional action from the doubt predicate; source says conditional baptism is restricted to cases meeting the conditions.
- Source-first inspection of pinned 1983 AAS witnesses confirmed historical cc. 1386-1388 and 1392 were mapped to revised-numbering subject matter. Added separate 1983 models for ecclesiastical gifts/promises (c. 1386), confessional solicitation (c. 1387), sacramental-seal breaches and secrecy violations (c. 1388), and prohibited clerical/religious commerce (c. 1392). Revised 2021 mappings remain separate.
- Source-omission repairs now cover sampled cc. 847, 771 ?1, 895, 819, 827 ?4, 580, 605, 455 ?2, 515 ?2, 216, 528 ?2, and 951 ?1. c. 951 ?2 was rechecked separately: its exact condition is already modeled, and its missing direct source-module theorem link is now present; the baseline claim of additional ?2 exceptions is not supported by the clause. c. 951 ?1 review remains deferred for moral/administrative context.
- Corrected c. 869 §2's conditional-action direction and regenerated Stage 4 Book IV coverage.
- Hardened Stage 5 exact-Latin witness checks; rejected English fallback and page-only witnesses, added pinned-source hash/span recovery, and corrected the revised-process English witness for c. 1685. Refreshed Stage 5 without changing Latin clause hashes.
- Current focused verification: targeted Lean builds passed for Book IV substantive, Book III teaching authority, Book IV sacramental foundations, and Book VI penal law. Book III/IV/VI/VII inventory tests passed (36); Stage 5/source-parser/source-omission tests passed (11); the versioned Book VI case fixture compiled, and the shared fixture suite passed (2 tests).
- Updated the remediation registry from the immutable baseline: 22 sampled rows are `targeted_patch_verified_pending_full_reaudit`; one c. 951 ?2 row is separately marked `source_reassessment_no_semantic_patch_required_pending_full_reaudit`. ST4-028 is marked current declaration provenance verified, with full audit re-evaluation pending. One systematic version-mapping finding records three adjacent non-sampled 1983 clauses. Registry remains 390 sampled items plus the original 20 E2E scenarios (410 rows total).
- Stage 8 currently reports registry metadata only and zero Stage 7 solver rules. Do not rebuild Stage 8 until Stage 4, Stage 5, and Stage 7 repairs are complete.
- Seed `20261220` was drawn into `fresh-audit-sample-manifest.json` as a repair-screening sample. The first 20 random Stage 4 rows were reviewed source-first and exposed six additional tractable semantic omissions/strengthenings. Do not use these adaptively inspected rows for final population estimates. After upstream remediation is finalized, draw the final 390-item audit with seed `20261220`, excluding baseline and screening items where the stage population permits and recording unavoidable overlaps.

## Phase status

| Phase | Status |
|---|---|
| 1. Root-cause analysis and registry | In progress; registry generated, individual unresolved review pending |
| 2. Stage 4 repository-wide repairs | In progress; original targeted repairs plus six further c. 272, 298, 312, 383, 392, and 616 issues patched and focused-tested |
| 3. Stage 5 provenance/applicability repair | In progress; source witness gate repaired and focused tests passed |
| 4. Stage 7 executable integration | In progress; endpoint and sampled identity defects repaired, proof-backed Stage 8 handoff built |
| 5. Stage 8 rebuild and recertification | Rebuilt: 7,285 Stage 4 mappings and 125/126 Stage 7 correspondence certificates kernel-checked; one theorem abstained |
| 6. Comprehensive verification | Deferred until upstream repair batches close |
| 7. Fresh independent audit | Screening sample drawn (seed 20261220), not used for population estimates; final sample pending remaining repairs |
| 8. Before/after report | Not started |

## Batch log

| Batch | Scope | Outcome | Evidence |
|---|---|---|---|
| 00 | Preserve baseline and build item registry | In progress | `registry.json`, `build_registry.py` |
| 01 | Stage 4 c. 869 §2 conditional-baptism direction | Repaired; targeted Lean build and inventory tests passed | `CanonLaw/Stage4/BaptismAndConfirmation.lean`, `CanonLaw/Stage4/BookIVSubstantive.lean`, regenerated Book IV coverage |
| 02 | Stage 5 exact source witness validation and c. 1685 English witness selection | Repaired; refreshed 3,770 clause records; 3,770 Latin clause hashes/source-page hashes unchanged; 29 focused tests passed across Stage 4 Book VI, Stage 5, and source parser | `tools/stage5_applicability_review.py`, `tools/source_parser.py`, `tests/test_stage5_applicability_review.py`, `tests/test_source_parser.py`, `review/stage5/progress.json` |
| 03 | Original 1983 Book VI cc. 1386-1388 and 1392 version-numbering mismatch | Repaired source models and direct mappings; 2021 mappings kept separate; Book VI coverage regenerated; targeted Lean build passed | `CanonLaw/Stage4/PenalLaw.lean`, `tools/stage4_book6_coverage.py`, `review/stage4/book6-coverage.json`, `tests/test_stage4_book6_inventory.py` |
| 04 | Stage 4 c. 847, c. 771 §1, and c. 895 sampled source omissions | Repaired predicates, source mappings, and c. 847/c. 771 boundary cases; 36 Stage 4 Book III/IV/VI/VII inventory tests and one targeted Lean fixture passed | `CanonLaw/Stage4/SacramentalFoundations.lean`, `CanonLaw/Stage4/TeachingAuthority.lean`, `CanonLaw/Stage4/BaptismAndConfirmation.lean`, regenerated Book III/IV coverage, `tests/fixtures/stage4_source_omission_cases.lean` |

| 05 | Stage 4 c. 580, c. 605, c. 819, and c. 827 ?4 sampled source omissions | Predicates/mappings expanded; Book II and III inventory suites (16 tests) and the source-omission fixture passed; targeted Lean builds and coverage regeneration passed | `CanonLaw/Stage4/InstituteGeneralNorms.lean`, `CanonLaw/Stage4/EducationAndPublication.lean`, regenerated Book II/III coverage, `tests/test_stage4_book2_inventory.py`, `tests/test_stage4_book3_inventory.py`, `tests/fixtures/stage4_source_omission_cases.lean` |
| 06 | Stage 4 c. 455 ?2, c. 515 ?2, c. 216, and c. 1031 ?1 sampled source omissions | Separated vote validity from force of law; added parish-change consultation, scoped apostolic-action right, and age-23 diaconate condition. Book II/IV inventory suites (18 tests) and source-omission fixture passed; targeted builds and coverage regeneration passed. Legislative applicability remains uncertified. | `CanonLaw/Stage4/RegionalAndDiocesanCouncils.lean`, `CanonLaw/Stage4/ParochialMinistry.lean`, `CanonLaw/Stage4/FaithfulRights.lean`, `CanonLaw/Stage4/HolyOrders.lean`, regenerated Book II/IV coverage, `tests/fixtures/stage4_source_omission_cases.lean` |
| 07 | Stage 4 c. 528 ?2 and c. 951 ??1-2 | Added the missing c.528 ?2 pastoral-duty conditions and c.951 ?1 stipend application/destination/exception conditions; c.951 ?2 exact source review found its condition already represented and repaired the absent direct source theorem link without claiming a semantic patch. Book II/IV inventory suites (20 tests) and source-omission fixture passed; targeted builds and coverage regeneration passed. c.951 ?1 qualified review remains deferred. | `CanonLaw/Stage4/ParochialMinistry.lean`, `CanonLaw/Stage4/Eucharist.lean`, `CanonLaw/Stage4/BookIVSubstantive.lean`, regenerated Book II/IV coverage, `tests/test_stage4_book2_inventory.py`, `tests/test_stage4_book4_inventory.py`, `tests/fixtures/stage4_source_omission_cases.lean` |
| 08 | Stage 4 systematic ST4-028 declaration-link provenance; six open sampled link rows | Added per-declaration defining-module metadata to Book IV/V coverage. All 33 affected current rows have complete source-linked theorem coverage; regression verifies every mapped theorem at its recorded file. 16 declaration-provenance, Book IV, and Book V inventory checks passed; Book IV/V coverage regenerated. | `tools/stage4_book4_coverage.py`, `tools/stage4_book5_coverage.py`, regenerated Book IV/V coverage, `tests/test_stage4_declaration_provenance.py`, `tests/test_stage4_book4_inventory.py`, `tests/test_stage4_book5_inventory.py` |

## Batch 06 review and result

| Registry item | Source requirement missed | Definitions in scope | Regression plan |
|---|---|---|---|
| BASE-S4-091, c. 455 ?2 | Separate valid adoption by two-thirds vote from binding force, which also requires recognition and legitimate promulgation | `DecreeValidityByCanon455p2`, `ConferenceDecree` | Book II source-mapping regression and Lean positive/boundary cases; retain vote fraction as a source-level premise, without choosing a denominator |
| BASE-S4-098, c. 515 ?2 | Cover erecting, suppressing, or notably altering parishes; diocesan bishop competence and prior hearing of presbyteral council | `ParishErectionByCanon515p2`, new focused case | Book II source-mapping regression and Lean missing-consultation boundary case |
| BASE-S4-116, c. 216 | Include faithful's right to promote/support apostolic action according to state and condition, separately from Catholic-name consent | `CatholicNameGateByCanon216`, new focused case | Book II source-mapping regression and Lean scope/consent cases |
| BASE-S4-117, c. 1031 ?1 | Add completion of age 23 before admission to diaconate for candidates destined to presbyterate | `PresbyterAgeByCanon1031p1`, new numeric boundary model | Book IV source-mapping regression and 22/23-year cases |

Batch 06 outcome: all four sampled findings are marked `targeted_patch_verified_pending_full_reaudit`. Book II coverage reports 1,127/1,127 complete clause witnesses and Book IV reports 741/741; this does not certify translation, legal interpretation, or law-in-force status.

## Batch 07 review and result

| Registry item | Source requirement/reassessment | Definitions in scope | Regression plan |
|---|---|---|---|
| BASE-S4-011, c. 528 ?2 | Add the documented pastoral duties beyond Eucharist being the parish assembly's center: devout sacramental life, frequent Eucharist/penance, family prayer, active liturgical participation, episcopal authority, and vigilance against abuses | `WordAndEucharistByCanon528`, new focused ?2 predicate | Book II pinned-source regression and Lean positive/boundary cases |
| BASE-S4-111, c. 951 ?1 | Model permission to apply each Mass to its offered intention, the one-stipend rule/Christmas exception, transfer of remaining stipends to Ordinary-prescribed ends, and extrinsic-title remuneration; leave the source-review deferral visible | `MultipleStipendMassesByCanon951`, `EucharisticDiscipline` | Book IV source mapping and Lean requirement/exception boundaries; qualified moral/administrative review remains open |
| BASE-S4-013, c. 951 ?2 | Recheck finding against exact span: source states no stipend for a same-day second concelebrated Mass; current rule already expresses this, while the audit-recorded direct declaration was absent from the frozen source module | `MultipleStipendMassesByCanon951`, direct ?2 consequence theorem | Add direct source-module theorem link and regression confirming exact trigger/consequence; record as link repair with no additional semantic condition invented |

Batch 07 outcome: c. 528 ?2 and c. 951 ?1 are marked patched pending full re-audit. c. 951 ?2 is recorded as a separate source reassessment because the baseline semantic omission claim is unsupported by the exact clause; that row is not counted among semantic patches.

## Batch 08 review and result

| Scope | Baseline finding | Current check | Repair and test |
|---|---|---|---|
| ST4-028; 33 sampled rows and 37 absent declaration mentions | Frozen link audit found theorem names missing from the primary implementation modules | All 33 current coverage rows are complete; their compiled theorem declarations are present, with 43 theorem references located outside the primary model module | Add per-declaration module paths and supporting-module metadata to Book IV/V coverage; regression-check every affected mapping against files on disk |
| BASE-S4-002, -003, -008, -020, -052, -065 | Six open sampled rows carry ST4-028 as their primary finding | Current Book IV/V generated coverage has clause-specific theorem mappings, but the single `lean_module` field does not identify each theorem's actual file | Record each theorem's defining module; update these six sample dispositions only after generator tests pass |

Batch 08 outcome: the immutable Stage 4 link audit remains unchanged. Current coverage records the actual file for each theorem, including declarations in BookIVSubstantive and BookVSubstantive; 22 sampled rows now carry verified targeted dispositions, while other findings on the 33 rows remain open where applicable.

## Resumption rules

## Batch 09 review and result

| Registry item | Baseline issue | Remediation | Verification |
|---|---|---|---|
| ST7-001 | Integration rows could be labeled integrated without checking the exact theorem endpoint and its recorded module | Registry builder now requires the endpoint's exact declaration kind and namespace in its recorded file and verifies all named canon-rule declarations; failed checks become blocked | All 126 integrated rows passed the endpoint gate; 6 Stage 7 registry tests passed |
| BASE-S7-029 / ST7-002 | c.325/c.1301 identity fields were metadata only | Separate c.325/c.1301 Ordinary and disposition IDs; joint theorems require and return both equalities | Targeted Stage 7 build, full build, and registry tests passed |
| BASE-S7-020, -056, -060, -061 / ST7-003 | Shared case IDs were not independently reconciled in the sampled c.535, c.1363, c.1054, and c.1720 bridges | Separate side-specific person/event/parish/decree/judgment/offender/offense IDs and make the relevant equality premises explicit in each combined theorem | Touched Stage 7 modules, 6 registry tests, and full 1,986-job Lake build passed |

Batch 09 outcome: the Stage 7 endpoint/identity findings are marked `targeted_patch_verified_pending_full_reaudit`. These Lean theorems certify the stated conditional mathematics only; source transcription, factual premises, and legal interpretation remain separate.

- Before each repair batch, record the item IDs, root cause class, affected definitions/theorems/templates, and regression tests.
- Work in batches of 25–50 audit items; compile/test targeted modules after each batch.
- Do not edit `research/spot-check/` or draw the new seed-20261220 sample before upstream remediation is finalized.
- Record every unresolved legal/source item with the evidence needed and the qualified reviewer or authority required; do not convert unknown to false or true.
- The user's explicit push authorization covers this remediation work; keep generated audit baselines immutable and exclude temporary local artifacts.

## Batch 10 screening review and result

The seed-20261220 screening manifest selected a current Stage 4 population of
3,770 complete-labeled witnesses (150 random/high-risk/recent rows), Stage 5
3,770 records (80 sampled), Stage 7 1,091 records (80 sampled), and Stage 8
7,285 supported mappings (80 sampled). Only the first 20 Stage 4 random rows
have been independently reviewed so far. Six source/semantic defects were
patched in that batch; the full record is in
`research/remediation/fresh-audit-screening.md`.

This sample is no longer suitable for post-repair population estimates because
its review directed the fixes. Preserve it as targeted screening evidence and
draw a new independent 390-item sample with seed `20261220` after remaining
repairs and regeneration, excluding previously inspected IDs where feasible.
The original seed-42 audit remains immutable.

## Batch 11: independent post-remediation sample and final status

The remaining targeted repairs and regeneration were followed by a fresh frozen sample using seed `20261220`, implemented in `research/spot-check-v2/sample.py`. It contains 390 items: Stage 4 100 random, 30 high-risk, and 20 recently completed; Stage 5 60 random and 20 high-risk; Stage 7 60 random and 20 high-risk exact endpoints; Stage 8 60 random and 20 high-risk supported mappings. Previously inspected IDs were excluded where feasible. The manifest records the eligible populations, exclusions, and SHA-256 hashes for 17 frame inputs. The original `research/spot-check/` baseline was not changed.

`research/spot-check-v2/audit.py` rechecked all 390 rows for source identity/span evidence, links to current theorem declarations, Stage 5 Latin-source and fallback gates, Stage 7 endpoint/certificate status, and Stage 8 certificate/solver evidence. No structural failures were detected. Exact finite-population 95% intervals for the random strata are:

| Stage | Random n | Eligible uninspected N | Detected failures | Exact 95% interval |
|---:|---:|---:|---:|---:|
| 4 | 100 | 3,425 | 0 | 0.000%–3.562% |
| 5 | 60 | 3,601 | 0 | 0.000%–5.887% |
| 7 | 60 | 106 | 0 | 0.000%–3.774% |
| 8 | 60 | 7,148 | 0 | 0.000%–5.932% |

These intervals describe only detectable source/link/certificate structural failures; targeted high-risk and recent rows are not pooled into them. The automated lexical condition cues are review prompts, not semantic findings. This post-remediation screen does not certify legal interpretation or law in force, and it does not claim that every sampled formula has been independently adjudicated by a canon-law expert.

The end-to-end runner re-executed all 20 original scenarios and 20 new sampled-endpoint scenarios through the Stage 7-to-Stage 8 solver handoff. All 40 handoffs executed; assumptions were synthetic or absent and legal conclusions remained withheld. Exact source-rule-to-clause identity was not established in the selected cross-canon scenarios. Current Stage 7 evidence has 126 exact registered theorem endpoints, 125 kernel-verified correspondence certificates, and one abstention. Current Stage 8 has 7,300 kernel-verified correspondence certificates and 308 abstentions; 27,930 synthetic Python/Z3 comparisons passed.

The regenerated Book VI coverage now reports 462/462 complete clause witnesses and 567 substantive mapped theorems. Its own status flags still show the source inventory snapshot and complete historical OCR visual collation as incomplete; independent English review and law-in-force certification remain false. This updates the current Book VI coverage record without changing the immutable audit baseline or turning the completion count into a legal certification.

The current Stage 5 legislative gate evaluated 3,770 provisions and issued zero legal certifications or legally validated conclusions. It remains fail-closed. Source/version history, translation alignment, effective dates, and qualified review remain prioritized follow-up work. The detailed report, machine-readable summary, item assessments, sample manifest, and E2E records are in `research/spot-check-v2/`; registry dispositions were updated without altering the original audit files.
