# Independent audit of LeanCanon

Audit date: 10 December 2026. Scope: the existing repository and Sol handoff, not new implementation. **Verdict: foundational and source-pipeline corrections are required before large-scale semantic formalization.**

## What was accomplished

The repository is a working, reproducible prototype for collecting Vatican web witnesses, representing canon text in Lean and performing limited structural analysis. It contains all 1,752 expected canon identifiers, a small age-classification model for canon 97, 22 correct equalities about separate number lists, one correct elementary age theorem and three arithmetic examples. The existing build and all eight tests pass. Re-running ingestion, analysis and generation in an isolated audit directory reproduced all 20 compared artifacts byte for byte.

This is not a semantic formalization of the whole Code. No whole canon is completely modeled, no substantive legal verification theorem exists, and no legal contradiction has been verified. The documentation generally recognizes these limits: the snapshot is explicitly unverified and citation cycles are labeled as non-contradiction candidates. The audit does not attribute stronger claims to Sol than the repository makes.

## Scope, method and limitations

All production Lean modules, foundational definitions, scripts, tests, data schema, generated results, documentation, task manifests and handoff were inspected. An initial SHA-256 inventory is stored in `audit/baseline_files.json`; final comparison is in `audit/production_unchanged.json`. No production source, dataset, generated finding or architecture was repaired. Audit scripts, downloaded evidence, an isolated reproduction and these reports are the only requested additions; normal build caches may be refreshed.

The independent structural scan covers **1,752/1,752 canon records**. Every implemented semantic definition and every project theorem was reviewed. The review of source content and amendments is risk-based, not a full diplomatic collation of every sentence. Its exact canon list and reviewed aspects are in `audit/manual_review_scope.json` and the 1,752-row `audit/canon_review.csv`. Unreviewed text is never labeled correct merely because a structural check passed. All 17 findings were reviewed individually.

The audit used independent generated-data inspection and Kosaraju graph traversal rather than accepting production counts or its Tarjan result. Targeted synthetic probes exercised the actual detectors without changing production input. They demonstrate specific false-negative mechanisms, not population-wide detector sensitivity. Named theorems were checked with Lean's `#print axioms`; anonymous examples were inspected and compiled. See `audit/verification_runs.json`, `audit/build.log`, `audit/tests.log`, `audit/lean_inspection.log`, `audit/detector_probes.json` and `audit/reproduction_results.json`.

Twenty-three primary documents were fetched into `audit/sources/`, with URLs and hashes in `audit/source_manifest.json`. Fourteen correspond to existing corpus pages: thirteen are byte-identical to the cache; the remaining page differs in bytes but has the same extracted visible text. Additional sources include amendment instruments and the promulgated AAS volume. These checks authenticate selected witnesses, not an entire current-law consolidation. The audit does not claim expert canonical approval, a full translation review, or exhaustive amendment coverage through the requested snapshot date.

## Independently calculated coverage

| Measure | Count / denominator | Interpretation |
|---|---:|---|
| Nonempty Latin canon fields | 1,752 / 1,752 (100%) | Acquired fields, not verified complete/current provisions |
| Nonempty English canon fields | 1,751 / 1,752 (99.942922%) | Historical English 112 was misattributed, not absent from the source |
| Structural canon records | 1,752 / 1,752 (100%) | IDs and generated records exist; subdivisions are defective |
| Partial semantic canons | 1 / 1,752 (0.057078%) | Canon 97 only |
| Fully semantically modeled canons | 0 / 1,752 (0%) | Canon 97 §2 remains incomplete |
| Source subdivisions touched | 2 / unknown | 97 §1 and part of §2; no valid whole-Code subdivision denominator |
| Complete local age-classification provision | 1 / unknown | 97 §1 with completed years supplied |
| Canons with elementary proved property | 1 / 1,752 (0.057078%) | Definitional age equivalence |
| Canons with substantive legal verification | 0 / 1,752 (0%) | No substantive legal theorem |
| Automated independent canon review | 1,752 / 1,752 (100%) | Structural scope only |
| Targeted manual canon review | 54 / 1,752 (3.082192%) | Specific source, version, reference or semantic aspects; not full-canon clearance |
| Implemented semantic canons reviewed | 1 / 1 (100%) | Entire existing semantic scope |
| Named theorems reviewed | 23 / 23 (100%) | 22 literal-ID equalities and 1 elementary age theorem |
| Anonymous examples reviewed | 3 / 3 (100%) | Arithmetic boundaries |
| Findings reviewed | 17 / 17 (100%) | 13 observations confirmed, 3 rejected as stated, 1 reclassified |
| Verified legal conflicts | 0 / 17 (0%) | No legal or model contradiction established |

There are 3,133 stored clause records, 1,313 citation rows, 680 distinct directed edges, 1,746 strongly connected components, seven cyclic components and 82 external phrase mentions. The graph counts match an independent traversal of the extracted input. These are implementation counts; neither 3,133 nor 1,313 is a certified count of all actual subdivisions or citations. Two touched records divided by 3,133 is 0.063837%, but that implementation ratio must not be presented as true legal clause coverage.

The number of canons with unresolved interpretations is **unknown**, not zero and not automatically 1,751. An unimplemented canon is not necessarily an interpretive dispute. `audit/coverage.json` keeps that count and unsupported denominators null. No canon is certified current solely by this audit. Detailed scope percentages are machine-readable there.

## Source accuracy, completeness and version control

The expected canon numbering 1–1752 is present once each. Independent Lean inspection confirms that the compiled arrays have those IDs and the reported clause/citation record counts. Generated Latin strings agree with their JSON inputs. This establishes faithful transport of parser output, not faithful parsing of canon law.

There are several distinct failure classes:

* **Lost or wrongly assigned text:** English 112 occurs under the page header `Ca. 112` and is absorbed into 111. English 230 is truncated by an inline editorial note. Selected English 695 and 699 omit entire available paragraphs.
* **Incorrect subdivision boundaries:** eighty canon records contain ordinal item markers without item records, including seventeen using `º`; canon 694 additionally uses unsupported `1)`. Nine canons acquire empty paragraph 1 records from terminal citations: 35, 314, 315, 547, 704, 766, 878, 1129 and 1607. These are parser artifacts, not newly discovered canonical subdivisions.
* **Unsafe bilingual alignment:** matching paragraph numbers across legislative versions joins unrelated provisions in 111. English 604 §3 exists but is excluded because the Latin-driven inventory lacks it. The English field for 868 itself contains Latin and is incomplete. Version status disappears in generated Lean.
* **Unreconciled amendments:** the target date is a requested snapshot, not an established edition. The Latin witnesses for 237, 242, 265, 604, 686, 688, 699, 775, 1308 and 1310 do not incorporate the corresponding 2022 changes in the inspected instrument. Both witnesses for 1308 and 1310 retain prior structures. These are concrete counterexamples, not a complete amendment inventory. See [Competentias quasdam decernere, official Latin instrument](https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html).
* **An undetected later version mismatch:** canon 700 has thirty days in Latin and ten in selected English. The later change is independently evidenced by [Expedit ut iura](https://www.vatican.va/content/francesco/en/motu_proprio/documents/20230402-motu-proprio-expedit-ut-iura.html). Both webpage blocks carrying an update marker does not establish that they belong to the same version.
* **A source error rather than a legislative gap:** canon 721's last paragraph is labeled §4 on the Latin web page, but §3 in the promulgated [AAS volume, printed page 133](https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf). The audit rendered and visually checked PDF page index 163; `audit/aas_1983_page_133.png` preserves that evidence. The English page agrees with §3. Raw evidence must be retained alongside any future editorial correction.

No complete repeal/abrogation inventory exists. Replaced wording and historical translations are not governed by effective-date intervals, and a nonempty field or an `n` marker cannot determine applicability. The 2026 editorial rescript material appended to canon 699 also requires a separate assessment of its restricted scope; its presence does not by itself establish restoration of earlier general wording. A complete hierarchy of parts, sections, titles, chapters and articles is not represented. For example, the next article heading is included in canon 1673's text.

## Foundational mathematical architecture

| Requirement | Current implementation | Audit assessment |
|---|---|---|
| Natural / juridic persons | Separate structures with string keys | Distinction exists; capacities and membership semantics do not |
| Overlapping roles | Separate RoleAssignment records | Multiple assignments are possible; role hierarchy, constraints and time scope are absent |
| Authority / jurisdiction | Identifier structures | No grant, delegation, subject, territorial or competence judgment |
| Obligation / prohibition / permission | Modality constructors | Labels only; no norm with conditions and scope or satisfaction relation |
| Rights / competencies | Separate modality labels | Distinct names but no operational semantics |
| Validity / liceity | One ActStatus sum | One value cannot express both dimensions; currently unused |
| Conditions / exceptions | Description strings | No predicates or applicability semantics |
| Dispensations | Key and issuer string | No authority, object, scope or effect model |
| Temporal applicability | Optional string endpoints | No time order, effective interval or law-in-force judgment |
| Legislative precedence | No rule relation | Not implemented |
| Consequences / actual events | No connecting model | Normative consequences and actual events are not modeled |
| Provenance / evidence | Some enums and source URLs | EvidenceKind is not integrated into legal declarations or proof obligations |

The current types are useful scaffolding but do not yet demonstrate an expressive model of the entire Code. Some dimensions can be added; others, especially ActStatus and edition-free CanonRef, need a reviewed redesign or replacement before broad use. A bare Nat reference also lacks a code/instrument/version identity for distinguishing external legislation. None of these observations invalidates the current age arithmetic, which does not depend on the absent machinery.

## Semantic formalizations and proof soundness

Every existing semantic definition is in `CanonLaw/BookI/Preliminary.lean`. `isMajor` is the threshold of eighteen completed years; `isMinor` is below eighteen. The biconditional `major_iff_not_minor` follows from the total order on natural numbers and is faithful within the explicitly stated completed-years abstraction. There is no reversed implication, quantifier defect, contradictory premise or concealed exceptional legal claim in this fragment.

`isInfant` retains the minor qualification and the under-seven threshold. This covers only the age designation in canon 97 §2. It does not model the remainder concerning self-responsibility and the presumption of use of reason, nor the assimilation in canon 99. The model consumes completed years; it does not compute age from dates or implement canonical time reckoning. No current standalone 30-day month or 365-day year semantic definitions remain. The audit neither restores those constants nor declares all of canon 202 formalized; the source's qualifications must be preserved in any future work.

All 23 named theorems are mathematically correct. The 22 ID-list equalities have no axioms. The age theorem depends on Lean's foundational `propext`; that is propositional extensionality, not an invented canonical axiom. No `sorryAx`, local legal axiom or incomplete proof was found in the inspected named theorem dependencies. The three anonymous examples establish the explicit age-17, age-18 and age-7 boundary propositions by computation. Premises are absent or the inhabited Nat parameter; the proofs are not vacuous consequences of inconsistent legal assumptions.

Their legal significance is narrow. The 22 equalities concern separately emitted lists, not the actual canon arrays or text. The age theorem is elementary and definitional. It is meaningful as a sanity check but does not prove a substantive legal outcome. Generated text records, enum labels and string descriptions are not semantic formalization. `audit/proof_review.csv` gives one row for each of the 23 named theorems and three examples. The textual proof gate has demonstrated bypasses despite the current proofs themselves being sound.

## Review of all reported findings

| Disposition | Findings | Meaning |
|---|---|---|
| Confirmed version observations | TRANS-111, 295, 296, 579, 695, 1116 | Different selected legislative wording; not legal contradictions |
| Confirmed source-web numbering error | NUM-721 | §4 on the page should be distinguished from promulgated §3 |
| Confirmed ordinary citation cycles | CYCLE-001, 003, 004, 005, 006, 007 | Mutual references exist; no circular definition or contradiction established |
| Rejected as stated | TRANS-112, TRANS-694, CYCLE-002 | Parser-caused absence, marker false positive, editorial self-loop respectively |
| Reclassified | TRANS-868 | Mixed-language and incomplete witness |

Thus 13 of 17 observations are confirmed **at the level actually asserted**, three are rejected as stated, and one is reclassified. This must not be shortened to “13 confirmed logical errors.” Six confirmed observations are ordinary graph cycles. No verified conflict within a formal model and no genuine legal inconsistency has been established. The original detector already disclaims equating citation cycles with contradictions.

The cycle review considered the actual reference context. Canons 1342/1720 coordinate penalty procedure; 967/974 coordinate faculty and revocation; 1323/1324 refer to qualified exemption and mitigation; 1358 explicitly preserves the condition in 1361; 1619/1622 coordinate sanation and nullity; 1736/1737 address suspension through stages of recourse. These observations explain why the graph alone supplies no incompatible propositions. They are not proofs of global legal consistency or substitutes for expert interpretation. `audit/findings_review.csv` contains all 17 dispositions, evidence and remaining limits.

## Detection methodology

| Error category | Actual capability | Limitation |
|---|---|---|
| Missing canon / paragraph | Deterministic checks on recognized references | Demonstrated qualifier/list omissions and fabricated target paragraphs |
| Circular references | SCC computation, independently reproduced | Source contamination; a citation graph is not a definition dependency model |
| Circular definitions | None | No interpreted definitions graph |
| Contradictory obligations | None | No deontic semantics or simultaneous-applicability test |
| Conflicting definitions | None | No semantic equivalence/compatibility relation |
| Impossible conditions | None | Conditions are strings, not satisfiable predicates |
| Numerical problems | Some paragraph-number gaps | Does not verify quantities, missing items or legal deadlines |
| Temporal / jurisdictional conflicts | None | No effective-time or jurisdiction semantics |
| Amendment-induced errors | Marker heuristic and static target list | No operational amendment ledger; confirmed false positives and negatives |

These detectors are ordinary Python computations, not kernel-certified legal reasoning. Lean stores their outputs but does not prove them correct. No LLM semantic detector is implemented; this audit's source comparisons and classifications are reasoned review backed by primary evidence, not formal proofs.

Mutation controls confirm the narrow working cases and failures. A simple `can. 9999` and an immediately adjacent `can. 97 §99` are recognized. Adding the ordinary comma in `can. 97, §99` hides the missing paragraph. A second target in `cann. 97 et 9999` is ignored. A reference to nonexistent canon 35 §1 is accepted because the subdivision parser invented that target. Consequently the absence of reported broken references provides no general reference-integrity certificate.

## Issues and correction ownership

Fourteen issues are recorded below and in `audit/issues.json`: five HIGH and nine MEDIUM. No CRITICAL issue is assigned because the present verified semantic fragment remains sound and the repository already disclaims a verified consolidation; the major risks concern corrupted source structure and unsafe expansion. Severity reflects the user's definitions, not an estimate of implementation effort.

### AUD-001 — HIGH: Source selection drops and misattributes canonical text

Locations: `tools/ingest.py:83`; `tools/ingest.py:92`; `tools/ingest.py:96`. Canons: 111, 112, 230, 695, 699.

Existing implementation: Global Can. delimiters, truncation at editorial notes, and whole-block candidate scoring select one text per canon.

Problem: The Ca. 112 header is missed: historical English 112 is attached to 111 and 112 is declared unavailable. English 230 is cut at an inline [Cf. note, losing the rest of §1 and §§2–3. English 695 loses §2; English 699 selects §2 alone although §1 exists on the page.

Evidence: `audit/source_block_diagnostics.json`; `audit/selected_canons.json`; `audit/sources/2723afd9b790e6f7.html`; `audit/sources/61e2579983c889b1.html`; `audit/sources/0cc0464e6845f09c.html`.

Correction: Parse source blocks and editorial annotations separately; preserve all variants with exact source spans. Associate repeated headers with edition and subdivision before selecting text. Add independently transcribed regression fixtures for all five canons. Do not invent missing translations.

Scope: Five confirmed canon records; the same selection algorithm processes all 1752. No existing age proof is invalidated.

Responsibility: Sol: parser and fixtures; Astra: approve version-selection policy where source witnesses disagree.

### AUD-002 — HIGH: The corpus mixes legislative versions and cannot identify law in force

Locations: `tools/ingest.py:163`; `tools/ingest.py:201`; `tools/analyze.py:60`; `CanonLaw/Core/Types.lean:82`. Canons: 237, 242, 265, 604, 686, 688, 699, 700, 775, 1308, 1310.

Existing implementation: Amendments are a list of links marked listed_only_not_applied; translation flags depend on page n markers and a static amended-canon set.

Problem: Independent comparison with Competentias quasdam decernere (2022) finds unreconciled Latin at 237, 242, 265, 604, 686, 688, 699, 775, 1308 and 1310. English 700 retains ten days while Latin has thirty after Expedit ut iura (2023); both selected blocks are marked new, so the translation heuristic misses the mismatch. Repeal, replacement and effective dates have no operational representation.

Evidence: `audit/sources/competentias_2022_la.html`; `audit/sources/competentias_2022_en.html`; `audit/sources/expedit_2023.html`; `data/amendments/index.json`; `data/processed/corpus.json`.

Correction: Choose and label a target edition/date; build a sourced amendment ledger with affected subdivisions, promulgation/effect dates and replacement history. Retain historical witnesses separately and mark unresolved status explicitly. Reconcile before claiming a current consolidation.

Scope: All current-law claims are blocked; eleven concrete version counterexamples are listed, not an exhaustive amendment audit. Production already correctly sets snapshot_verified=false.

Responsibility: Sol: ledger and provenance plumbing; Astra and qualified canonical review: applicability, repeal and precedence decisions.

### AUD-003 — HIGH: Subdivision parsing omits items and creates nonexistent paragraphs

Locations: `tools/ingest.py:25`; `tools/ingest.py:26`; `tools/ingest.py:125`; `tools/ingest.py:128`. Canons: 91 canon IDs listed in audit/issues.json.

Existing implementation: Paragraphs are found by a sequential §n. regex; root enumerations return as main; item parsing recognizes only ° and /.

Problem: 80 canon texts contain °/º item markers but have no item records; 17 of these use unsupported º. Canon 694 uses unsupported 1) numbering. Nine otherwise unparagraphized canons acquire an empty p1 from a terminal cross-reference. English 775 uses a colon after a paragraph number, which is not recognized. The 3133 record count is not an accurate count of canonical subdivisions.

Evidence: `audit/corpus_scan.json`; `audit/independent_counts.json`; `audit/detector_probes.json`.

Correction: Identify structural boundaries from source context, not citation regex matches. Support observed enumeration forms and root items; keep explicit parent/child hierarchy. Validate nonempty leaves and compare every parsed subdivision against independently annotated source boundaries.

Scope: At least 80 item-structure omissions, canon 694 additionally, and nine fabricated empty paragraphs; full subdivision completeness remains unmeasured.

Responsibility: Sol: parser and fixtures; Astra: resolve genuine source-numbering ambiguities without silently renumbering.

### AUD-004 — HIGH: Clause alignment joins different provisions and drops provenance

Locations: `tools/ingest.py:196`; `tools/ingest.py:199`; `tools/generate_lean.py:26`; `CanonLaw/Core/Types.lean:99`. Canons: 111, 604, 721, 868.

Existing implementation: English is joined to Latin solely by a generated clause ID; Latin determines the clause inventory. Generated Lean drops translation-status and variant metadata.

Problem: Latin 111 §2 and historical English 111 §2 address different provisions; a matching p2 does not establish translation equivalence. English 604 §3 is excluded from clause records because the older Latin lacks it. English 868 is mixed-language text with a Latin item and no new §3. Canon 721 p4/p3 mismatch leaves an unaligned provision. A downstream reader cannot recover these distinctions from the Lean Clause type.

Evidence: `audit/selected_canons.json`; `data/processed/corpus.json`; `audit/sources/concordia_2016.html`; `audit/sources/competentias_2022_en.html`.

Correction: Align by instrument, version and provision correspondence; allow explicitly unaligned witnesses. Carry source spans, language, edition and review status into generated data. Never treat same paragraph number as evidence of semantic equivalence.

Scope: The join policy affects all 3133 clause records; four concrete failures are documented. 34 records have null English, which alone does not establish 34 missing translations.

Responsibility: Sol: representation and explicit alignment records; Astra or qualified translator: equivalence decisions.

### AUD-005 — HIGH: Reference checking silently ignores target qualifiers and list members

Locations: `tools/ingest.py:27`; `tools/ingest.py:150`; `tools/analyze.py:79`; `tools/analyze.py:86`. Canons: 35, 97, 288, 967, 1323, 1324, 1361, 1619, 1720.

Existing implementation: One regex extracts a starting canon, a short range and an immediately following singular paragraph; checks use the parsed clause inventory.

Problem: Commas before §, plural paragraphs, items, coordinated canon lists and nonbreaking hyphens are lost. Ranges longer than 30 increments silently become their first target. Mutation probes miss can. 97, §99 and cann. 97 et 9999. A reference to the invented canon 35 §1 is accepted. Therefore no reported missing references means only no missing targets among recognized fragments.

Evidence: `audit/detector_probes.json`; `audit/independent_graph.json`; `results/references.json`.

Correction: Parse a source-aware citation grammar preserving canon/paragraph/item lists and unresolved syntax. Validate against corrected subdivisions and versioned targets. Add negative controls covering natural citation forms and cross-code references.

Scope: All 1313 extracted rows and 680 graph edges need reevaluation after parser repair; this is not a count of all actual citations.

Responsibility: Sol: grammar and deterministic validation; Astra: ambiguous referents, reference force and temporal meaning.

### AUD-006 — MEDIUM: Translation and cycle candidates contain heuristic false positives

Locations: `tools/ingest.py:201`; `tools/analyze.py:123`; `tools/analyze.py:134`. Canons: 112, 694, 699, 700, 868.

Existing implementation: Page markers drive translation candidates; every selected-text citation contributes a graph edge including editorial notes.

Problem: TRANS-694 labels the already updated English provision earlier solely because its page lacks the n marker. TRANS-112 mistakes a parser loss for source absence. CYCLE-002 is a self-reference in editorial rescript material appended to 699. TRANS-868 requires mixed-language classification, not merely earlier English. 700 is a version false negative.

Evidence: `audit/findings_review.csv`; `audit/sources/communis_2019.html`; `audit/source_block_diagnostics.json`.

Correction: Keep candidate-generation evidence distinct from disposition. Exclude editorial material from canonical citation graphs; compare actual version witnesses and record confirmed, rejected and reclassified results with reasons.

Scope: Three of 17 reported observations are rejected as stated; one is reclassified. No finding was originally presented as a kernel-proved legal contradiction.

Responsibility: Sol: metadata and candidate logic; Astra: review dispositions and any subsequent semantic conflict claim.

### AUD-007 — MEDIUM: Foundational types are labels rather than an operational legal model

Locations: `CanonLaw/Core/Types.lean:4`; `CanonLaw/Core/Types.lean:21`; `CanonLaw/Core/Types.lean:37`; `CanonLaw/Core/Types.lean:45`; `CanonLaw/Core/Types.lean:62`. Canons: foundational / repository-wide.

Existing implementation: Separate person types, role-assignment records, modality tags and string-valued authority, condition, exception and time placeholders exist.

Problem: There is no norm tying subject, action, authority, scope, condition, exception and consequence together; no interpretation of rights/competencies or rule priority; no temporal order or applicability judgment; no distinction between prescribed effects and actual events. Separate types and overlapping assignments are useful scaffolding, but do not supply these semantics.

Evidence: `CanonLaw/Core/Types.lean`; `METHODOLOGY.md`; `ASTRA_HANDOFF.md`.

Correction: Before bulk semantic work, specify and review the legal judgments and their scopes, provenance, exception treatment and temporal behavior. Retain uninterpreted concepts explicitly when not resolved; do not implement arbitrary numerical meanings for discretion.

Scope: All future cross-canon semantics; current canon 97 arithmetic uses none of these placeholders. Substantial extension and some redesign are necessary.

Responsibility: Astra: architecture and reasoning; qualified canonical review: interpretation; Sol: implementation after specification.

### AUD-008 — MEDIUM: A single ActStatus value conflates independent legal dimensions

Locations: `CanonLaw/Core/Types.lean:41`. Canons: foundational / repository-wide.

Existing implementation: ActStatus is a single sum with valid, invalid, licit, illicit and undetermined constructors.

Problem: One value cannot express both validity and liceity, for example valid and illicit together. The type is currently unused, so this is a latent modeling limitation, not a demonstrated false theorem or an existing contradictory act record.

Evidence: `CanonLaw/Core/Types.lean:41`; `audit/declared_proofs.json`.

Correction: Specify separate validity and liceity judgments, including how unknown or inapplicable status is represented and how evidence supports each. Do not infer either dimension from the other.

Scope: Future juridic-act and sacramental models; no present proof depends on ActStatus.

Responsibility: Astra: semantic contract; Sol: implement approved representation.

### AUD-009 — MEDIUM: Structural theorems are disconnected from the generated canon arrays

Locations: `tools/generate_lean.py:42`; `CanonLaw/Proofs/Structural.lean:4`. Canons: 1752 canon IDs listed in audit/issues.json.

Existing implementation: 22 theorems prove equalities for separately emitted lists of natural numbers.

Problem: They correctly verify their literal lists but do not state a property of CanonLaw.Book*.canons, clause records, source fidelity or citations. Mutating a canon record alone would not alter these theorem statements. Independent runtime inspection finds the current arrays have the expected IDs, but that diagnostic is not an existing theorem about them.

Evidence: `audit/proof_review.csv`; `audit/lean_inspection.log`; `audit/Inspect.lean`.

Correction: If structural proof coverage is claimed, state properties over projections of the actual generated arrays and reference data. Keep source fidelity and legal interpretation outside the claim unless separately evidenced.

Scope: 22 of 23 named theorems; all 22 are mathematically correct and axiom-free.

Responsibility: Sol: connect mechanical statements to actual data; Astra: review any stronger legal significance claimed.

### AUD-010 — MEDIUM: Passing tests do not establish source completeness and preserve a known parser loss

Locations: `tests/test_pipeline.py:19`; `tests/test_pipeline.py:26`; `tests/test_pipeline.py:33`; `tests/test_pipeline.py:47`. Canons: 112, 230, 695, 699.

Existing implementation: Tests check ID range, nonempty Latin, at least 1750 English fields, unique clause IDs and selected-text occurrence using the production normalizer.

Problem: A substring can be truncated or attributed to the wrong canon and still pass. Empty clause text is allowed. The explicit assertion that English 112 is None entrenches the delimiter failure. Two simple mutation forms give insufficient evidence for broader reference detection.

Evidence: `audit/tests.log`; `audit/detector_probes.json`; `audit/source_block_diagnostics.json`.

Correction: Add independent source-boundary fixtures, completeness expectations, nonempty leaf checks and adversarial citation tests. Correct the 112 expectation only together with the source-based parser fix.

Scope: All eight tests pass but provide narrower assurance than their broad names suggest.

Responsibility: Sol: tests and documentation; Astra: approve legally material fixture selection.

### AUD-011 — MEDIUM: The textual proof gate can miss incomplete proofs and axioms

Locations: `tools/audit.py:16`. Canons: foundational / repository-wide.

Existing implementation: A regex searches selected line beginnings and by/:= patterns for sorry, admit and axiom.

Problem: Diagnostic strings containing exact sorry on the next line and private axiom are not flagged. Actual inspected production theorems have no sorryAx or local axioms; this issue concerns the gate’s future assurance, not a hidden defect found in existing proofs.

Evidence: `audit/detector_probes.json`; `audit/lean_inspection.log`.

Correction: Use elaborated declaration dependency inspection with an explicit permitted foundational-axiom policy; make incomplete-proof warnings fatal in the verified build. Cover auxiliary declarations as well as named theorems.

Scope: Repository-wide verification gate; all 23 current named theorems were independently inspected.

Responsibility: Sol: gate and regression tests; Astra: approve dependency policy.

### AUD-012 — MEDIUM: Coverage lacks a traceable semantic-fragment registry

Locations: `tools/analyze.py:151`; `tools/ingest.py:200`; `tools/generate_lean.py:29`. Canons: 97.

Existing implementation: preliminary_semantic_canons is hard-coded to 1, mechanically_verified_semantic_canons to 0, while all generated clauses are structuralOnly.

Problem: Removing canon 97 from a diagnostic input still reports one semantic canon. The age model touches §1 and only part of §2, but this scope is not machine-linked to source provisions. Counting 3133 generated records as authoritative clauses would also use a defective denominator.

Evidence: `audit/detector_probes.json`; `audit/coverage.json`; `CanonLaw/BookI/Preliminary.lean`.

Correction: Maintain a source-linked declaration registry distinguishing partial fragments, complete provisions, elementary arithmetic properties and substantive legal verification; derive statistics and state every denominator.

Scope: Current count happens to match one manually identified partial canon; future coverage can silently drift.

Responsibility: Sol: registry and derived metrics; Astra: approve completeness and substantive-proof criteria.

### AUD-013 — MEDIUM: Provenance preserves cached bytes but not a reconstructible legal edition

Locations: `tools/ingest.py:30`; `tools/ingest.py:67`; `tools/ingest.py:194`; `CanonLaw/Core/Types.lean:106`. Canons: 1673.

Existing implementation: Source URLs and hashes are retained; caches are reused indefinitely; canon records retain book and a page heading but not full legal hierarchy or source spans.

Problem: Cached reproduction is exact, yet retrieval times, edition lineage, hierarchy and effective dates cannot be reconstructed from production metadata. Headings can leak into text, e.g. the next article heading after canon 1673. Loose Python dependency ranges and ignored caches do not by themselves reproduce the same source snapshot on a clean acquisition.

Evidence: `audit/reproduction_results.json`; `audit/source_manifest.json`; `requirements.txt`; `.gitignore`; `data/processed/sources.json`.

Correction: Record retrieval metadata and source spans; preserve book/part/section/title/chapter/article paths separately from text; pin or lock build dependencies and archive the exact reproducible inputs. Treat source updates as explicit new versions.

Scope: All 50 manifest pages and 1752 canon records. This is not a failure of the demonstrated cached reproduction.

Responsibility: Sol: provenance and reproducibility; Astra: authoritative edition selection.

### AUD-014 — MEDIUM: A source-web numbering error is propagated into canon 721

Locations: `tools/ingest.py:196`; `CanonLaw/BookII/Generated.lean:542`. Canons: 721.

Existing implementation: The Latin website’s §1, §2, §4 labels become the structural canon inventory, generating NUM-721.

Problem: The promulgated AAS text at printed page 133 (PDF page index 163) has §3, not §4. The English Vatican page also has §3. This confirms a source-web transcription error, not an omitted legal paragraph or a contradiction in the Code.

Evidence: `audit/aas_1983_page_133.png`; `audit/aas_1983_page_133.txt`; `audit/sources/aas_1983.pdf`; `audit/sources/866548292b71c90c.html`; `audit/sources/3f73bcdbf7f179c9.html`.

Correction: Preserve the raw witness and attach a sourced editorial correction/variant; regenerate only after the corrected edition is explicitly selected. Do not silently renumber the raw source.

Scope: Canon 721 paragraph identification and dependent reference/alignment checks.

Responsibility: Sol: explicit correction record and fixtures; Astra: approve source-evidence disposition.

## Readiness decision

**Not ready for large-scale semantic formalization.** First repair and independently validate source boundaries, subdivisions, edition selection, bilingual alignment and citation extraction. Establish a reviewed foundation for applicability, authority, independent validity/liceity and exceptions before expanding semantic models. Replace hard-coded progress with source-linked fragment accounting and connect mechanical proof claims to the actual data they describe.

The existing prototype remains useful: its build works, the cached pipeline is reproducible, its named proofs are sound, and its one partial semantic model is appropriately narrow. Those achievements should be retained. They do not remove the documented blockers. `SOL_CORRECTIONS.md` separates implementable repairs from the interpretive and mathematical work reserved in `ASTRA_REMAINING.md`. No production repair or new canon formalization was performed by this audit.
