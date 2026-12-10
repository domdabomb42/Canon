"""Render audit conclusions from inspected evidence. Writes audit deliverables only."""
import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'audit'
def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))
def dump(name, value):
    (OUT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
def csvout(name, rows):
    with (OUT / name).open('w', encoding='utf-8-sig', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

corpus = read('data/processed/corpus.json')['canons']
byid = {int(c['id']): c for c in corpus}
locations = read('audit/canon_locations.json')
scan = {s['canon']: s for s in read('audit/corpus_scan.json')}
counts = read('audit/independent_counts.json')
findings = read('results/candidates.json')
proofs = read('audit/declared_proofs.json')
sources = read('audit/source_manifest.json')

issues = []
def issue(id, severity, title, refs, canons, existing, problem, evidence, correction, scope, owner):
    issues.append(dict(id=id, severity=severity, title=title,
        locations=[dict(file=f, line=l) for f,l in refs], canons=canons,
        existing_implementation=existing, problem=problem, evidence=evidence,
        recommended_correction=correction, affected_scope=scope, responsibility=owner))

issue('AUD-001','HIGH','Source selection drops and misattributes canonical text',
 [('tools/ingest.py',83),('tools/ingest.py',92),('tools/ingest.py',96)], [111,112,230,695,699],
 'Global Can. delimiters, truncation at editorial notes, and whole-block candidate scoring select one text per canon.',
 'The Ca. 112 header is missed: historical English 112 is attached to 111 and 112 is declared unavailable. English 230 is cut at an inline [Cf. note, losing the rest of §1 and §§2–3. English 695 loses §2; English 699 selects §2 alone although §1 exists on the page.',
 ['audit/source_block_diagnostics.json','audit/selected_canons.json','audit/sources/2723afd9b790e6f7.html','audit/sources/61e2579983c889b1.html','audit/sources/0cc0464e6845f09c.html'],
 'Parse source blocks and editorial annotations separately; preserve all variants with exact source spans. Associate repeated headers with edition and subdivision before selecting text. Add independently transcribed regression fixtures for all five canons. Do not invent missing translations.',
 'Five confirmed canon records; the same selection algorithm processes all 1752. No existing age proof is invalidated.',
 'Sol: parser and fixtures; Astra: approve version-selection policy where source witnesses disagree.')
issue('AUD-002','HIGH','The corpus mixes legislative versions and cannot identify law in force',
 [('tools/ingest.py',163),('tools/ingest.py',201),('tools/analyze.py',60),('CanonLaw/Core/Types.lean',82)],
 [237,242,265,604,686,688,699,700,775,1308,1310],
 'Amendments are a list of links marked listed_only_not_applied; translation flags depend on page n markers and a static amended-canon set.',
 'Independent comparison with Competentias quasdam decernere (2022) finds unreconciled Latin at 237, 242, 265, 604, 686, 688, 699, 775, 1308 and 1310. English 700 retains ten days while Latin has thirty after Expedit ut iura (2023); both selected blocks are marked new, so the translation heuristic misses the mismatch. Repeal, replacement and effective dates have no operational representation.',
 ['audit/sources/competentias_2022_la.html','audit/sources/competentias_2022_en.html','audit/sources/expedit_2023.html','data/amendments/index.json','data/processed/corpus.json'],
 'Choose and label a target edition/date; build a sourced amendment ledger with affected subdivisions, promulgation/effect dates and replacement history. Retain historical witnesses separately and mark unresolved status explicitly. Reconcile before claiming a current consolidation.',
 'All current-law claims are blocked; eleven concrete version counterexamples are listed, not an exhaustive amendment audit. Production already correctly sets snapshot_verified=false.',
 'Sol: ledger and provenance plumbing; Astra and qualified canonical review: applicability, repeal and precedence decisions.')
issue('AUD-003','HIGH','Subdivision parsing omits items and creates nonexistent paragraphs',
 [('tools/ingest.py',25),('tools/ingest.py',26),('tools/ingest.py',125),('tools/ingest.py',128)],
 sorted(set(counts['canons_ordinal_text_no_item_clauses']+counts['canons_preamble_suspects']+[694,775])),
 'Paragraphs are found by a sequential §n. regex; root enumerations return as main; item parsing recognizes only ° and /.',
 '80 canon texts contain °/º item markers but have no item records; 17 of these use unsupported º. Canon 694 uses unsupported 1) numbering. Nine otherwise unparagraphized canons acquire an empty p1 from a terminal cross-reference. English 775 uses a colon after a paragraph number, which is not recognized. The 3133 record count is not an accurate count of canonical subdivisions.',
 ['audit/corpus_scan.json','audit/independent_counts.json','audit/detector_probes.json'],
 'Identify structural boundaries from source context, not citation regex matches. Support observed enumeration forms and root items; keep explicit parent/child hierarchy. Validate nonempty leaves and compare every parsed subdivision against independently annotated source boundaries.',
 'At least 80 item-structure omissions, canon 694 additionally, and nine fabricated empty paragraphs; full subdivision completeness remains unmeasured.',
 'Sol: parser and fixtures; Astra: resolve genuine source-numbering ambiguities without silently renumbering.')
issue('AUD-004','HIGH','Clause alignment joins different provisions and drops provenance',
 [('tools/ingest.py',196),('tools/ingest.py',199),('tools/generate_lean.py',26),('CanonLaw/Core/Types.lean',99)],
 [111,604,721,868],
 'English is joined to Latin solely by a generated clause ID; Latin determines the clause inventory. Generated Lean drops translation-status and variant metadata.',
 'Latin 111 §2 and historical English 111 §2 address different provisions; a matching p2 does not establish translation equivalence. English 604 §3 is excluded from clause records because the older Latin lacks it. English 868 is mixed-language text with a Latin item and no new §3. Canon 721 p4/p3 mismatch leaves an unaligned provision. A downstream reader cannot recover these distinctions from the Lean Clause type.',
 ['audit/selected_canons.json','data/processed/corpus.json','audit/sources/concordia_2016.html','audit/sources/competentias_2022_en.html'],
 'Align by instrument, version and provision correspondence; allow explicitly unaligned witnesses. Carry source spans, language, edition and review status into generated data. Never treat same paragraph number as evidence of semantic equivalence.',
 'The join policy affects all 3133 clause records; four concrete failures are documented. 34 records have null English, which alone does not establish 34 missing translations.',
 'Sol: representation and explicit alignment records; Astra or qualified translator: equivalence decisions.')
issue('AUD-005','HIGH','Reference checking silently ignores target qualifiers and list members',
 [('tools/ingest.py',27),('tools/ingest.py',150),('tools/analyze.py',79),('tools/analyze.py',86)],
 [35,97,288,967,1323,1324,1361,1619,1720],
 'One regex extracts a starting canon, a short range and an immediately following singular paragraph; checks use the parsed clause inventory.',
 'Commas before §, plural paragraphs, items, coordinated canon lists and nonbreaking hyphens are lost. Ranges longer than 30 increments silently become their first target. Mutation probes miss can. 97, §99 and cann. 97 et 9999. A reference to the invented canon 35 §1 is accepted. Therefore no reported missing references means only no missing targets among recognized fragments.',
 ['audit/detector_probes.json','audit/independent_graph.json','results/references.json'],
 'Parse a source-aware citation grammar preserving canon/paragraph/item lists and unresolved syntax. Validate against corrected subdivisions and versioned targets. Add negative controls covering natural citation forms and cross-code references.',
 'All 1313 extracted rows and 680 graph edges need reevaluation after parser repair; this is not a count of all actual citations.',
 'Sol: grammar and deterministic validation; Astra: ambiguous referents, reference force and temporal meaning.')
issue('AUD-006','MEDIUM','Translation and cycle candidates contain heuristic false positives',
 [('tools/ingest.py',201),('tools/analyze.py',123),('tools/analyze.py',134)],
 [112,694,699,700,868],
 'Page markers drive translation candidates; every selected-text citation contributes a graph edge including editorial notes.',
 'TRANS-694 labels the already updated English provision earlier solely because its page lacks the n marker. TRANS-112 mistakes a parser loss for source absence. CYCLE-002 is a self-reference in editorial rescript material appended to 699. TRANS-868 requires mixed-language classification, not merely earlier English. 700 is a version false negative.',
 ['audit/findings_review.csv','audit/sources/communis_2019.html','audit/source_block_diagnostics.json'],
 'Keep candidate-generation evidence distinct from disposition. Exclude editorial material from canonical citation graphs; compare actual version witnesses and record confirmed, rejected and reclassified results with reasons.',
 'Three of 17 reported observations are rejected as stated; one is reclassified. No finding was originally presented as a kernel-proved legal contradiction.',
 'Sol: metadata and candidate logic; Astra: review dispositions and any subsequent semantic conflict claim.')
issue('AUD-007','MEDIUM','Foundational types are labels rather than an operational legal model',
 [('CanonLaw/Core/Types.lean',4),('CanonLaw/Core/Types.lean',21),('CanonLaw/Core/Types.lean',37),('CanonLaw/Core/Types.lean',45),('CanonLaw/Core/Types.lean',62)], [],
 'Separate person types, role-assignment records, modality tags and string-valued authority, condition, exception and time placeholders exist.',
 'There is no norm tying subject, action, authority, scope, condition, exception and consequence together; no interpretation of rights/competencies or rule priority; no temporal order or applicability judgment; no distinction between prescribed effects and actual events. Separate types and overlapping assignments are useful scaffolding, but do not supply these semantics.',
 ['CanonLaw/Core/Types.lean','METHODOLOGY.md','ASTRA_HANDOFF.md'],
 'Before bulk semantic work, specify and review the legal judgments and their scopes, provenance, exception treatment and temporal behavior. Retain uninterpreted concepts explicitly when not resolved; do not implement arbitrary numerical meanings for discretion.',
 'All future cross-canon semantics; current canon 97 arithmetic uses none of these placeholders. Substantial extension and some redesign are necessary.',
 'Astra: architecture and reasoning; qualified canonical review: interpretation; Sol: implementation after specification.')
issue('AUD-008','MEDIUM','A single ActStatus value conflates independent legal dimensions',
 [('CanonLaw/Core/Types.lean',41)], [],
 'ActStatus is a single sum with valid, invalid, licit, illicit and undetermined constructors.',
 'One value cannot express both validity and liceity, for example valid and illicit together. The type is currently unused, so this is a latent modeling limitation, not a demonstrated false theorem or an existing contradictory act record.',
 ['CanonLaw/Core/Types.lean:41','audit/declared_proofs.json'],
 'Specify separate validity and liceity judgments, including how unknown or inapplicable status is represented and how evidence supports each. Do not infer either dimension from the other.',
 'Future juridic-act and sacramental models; no present proof depends on ActStatus.',
 'Astra: semantic contract; Sol: implement approved representation.')
issue('AUD-009','MEDIUM','Structural theorems are disconnected from the generated canon arrays',
 [('tools/generate_lean.py',42),('CanonLaw/Proofs/Structural.lean',4)], list(range(1,1753)),
 '22 theorems prove equalities for separately emitted lists of natural numbers.',
 'They correctly verify their literal lists but do not state a property of CanonLaw.Book*.canons, clause records, source fidelity or citations. Mutating a canon record alone would not alter these theorem statements. Independent runtime inspection finds the current arrays have the expected IDs, but that diagnostic is not an existing theorem about them.',
 ['audit/proof_review.csv','audit/lean_inspection.log','audit/Inspect.lean'],
 'If structural proof coverage is claimed, state properties over projections of the actual generated arrays and reference data. Keep source fidelity and legal interpretation outside the claim unless separately evidenced.',
 '22 of 23 named theorems; all 22 are mathematically correct and axiom-free.',
 'Sol: connect mechanical statements to actual data; Astra: review any stronger legal significance claimed.')
issue('AUD-010','MEDIUM','Passing tests do not establish source completeness and preserve a known parser loss',
 [('tests/test_pipeline.py',19),('tests/test_pipeline.py',26),('tests/test_pipeline.py',33),('tests/test_pipeline.py',47)], [112,230,695,699],
 'Tests check ID range, nonempty Latin, at least 1750 English fields, unique clause IDs and selected-text occurrence using the production normalizer.',
 'A substring can be truncated or attributed to the wrong canon and still pass. Empty clause text is allowed. The explicit assertion that English 112 is None entrenches the delimiter failure. Two simple mutation forms give insufficient evidence for broader reference detection.',
 ['audit/tests.log','audit/detector_probes.json','audit/source_block_diagnostics.json'],
 'Add independent source-boundary fixtures, completeness expectations, nonempty leaf checks and adversarial citation tests. Correct the 112 expectation only together with the source-based parser fix.',
 'All eight tests pass but provide narrower assurance than their broad names suggest.',
 'Sol: tests and documentation; Astra: approve legally material fixture selection.')
issue('AUD-011','MEDIUM','The textual proof gate can miss incomplete proofs and axioms',
 [('tools/audit.py',16)], [],
 'A regex searches selected line beginnings and by/:= patterns for sorry, admit and axiom.',
 'Diagnostic strings containing exact sorry on the next line and private axiom are not flagged. Actual inspected production theorems have no sorryAx or local axioms; this issue concerns the gate’s future assurance, not a hidden defect found in existing proofs.',
 ['audit/detector_probes.json','audit/lean_inspection.log'],
 'Use elaborated declaration dependency inspection with an explicit permitted foundational-axiom policy; make incomplete-proof warnings fatal in the verified build. Cover auxiliary declarations as well as named theorems.',
 'Repository-wide verification gate; all 23 current named theorems were independently inspected.',
 'Sol: gate and regression tests; Astra: approve dependency policy.')
issue('AUD-012','MEDIUM','Coverage lacks a traceable semantic-fragment registry',
 [('tools/analyze.py',151),('tools/ingest.py',200),('tools/generate_lean.py',29)], [97],
 'preliminary_semantic_canons is hard-coded to 1, mechanically_verified_semantic_canons to 0, while all generated clauses are structuralOnly.',
 'Removing canon 97 from a diagnostic input still reports one semantic canon. The age model touches §1 and only part of §2, but this scope is not machine-linked to source provisions. Counting 3133 generated records as authoritative clauses would also use a defective denominator.',
 ['audit/detector_probes.json','audit/coverage.json','CanonLaw/BookI/Preliminary.lean'],
 'Maintain a source-linked declaration registry distinguishing partial fragments, complete provisions, elementary arithmetic properties and substantive legal verification; derive statistics and state every denominator.',
 'Current count happens to match one manually identified partial canon; future coverage can silently drift.',
 'Sol: registry and derived metrics; Astra: approve completeness and substantive-proof criteria.')
issue('AUD-013','MEDIUM','Provenance preserves cached bytes but not a reconstructible legal edition',
 [('tools/ingest.py',30),('tools/ingest.py',67),('tools/ingest.py',194),('CanonLaw/Core/Types.lean',106)], [1673],
 'Source URLs and hashes are retained; caches are reused indefinitely; canon records retain book and a page heading but not full legal hierarchy or source spans.',
 'Cached reproduction is exact, yet retrieval times, edition lineage, hierarchy and effective dates cannot be reconstructed from production metadata. Headings can leak into text, e.g. the next article heading after canon 1673. Loose Python dependency ranges and ignored caches do not by themselves reproduce the same source snapshot on a clean acquisition.',
 ['audit/reproduction_results.json','audit/source_manifest.json','requirements.txt','.gitignore','data/processed/sources.json'],
 'Record retrieval metadata and source spans; preserve book/part/section/title/chapter/article paths separately from text; pin or lock build dependencies and archive the exact reproducible inputs. Treat source updates as explicit new versions.',
 'All 50 manifest pages and 1752 canon records. This is not a failure of the demonstrated cached reproduction.',
 'Sol: provenance and reproducibility; Astra: authoritative edition selection.')
issue('AUD-014','MEDIUM','A source-web numbering error is propagated into canon 721',
 [('tools/ingest.py',196),(locations['721']['lean_file'],locations['721']['lean_line'])], [721],
 'The Latin website’s §1, §2, §4 labels become the structural canon inventory, generating NUM-721.',
 'The promulgated AAS text at printed page 133 (PDF page index 163) has §3, not §4. The English Vatican page also has §3. This confirms a source-web transcription error, not an omitted legal paragraph or a contradiction in the Code.',
 ['audit/aas_1983_page_133.png','audit/aas_1983_page_133.txt','audit/sources/aas_1983.pdf','audit/sources/866548292b71c90c.html','audit/sources/3f73bcdbf7f179c9.html'],
 'Preserve the raw witness and attach a sourced editorial correction/variant; regenerate only after the corrected edition is explicitly selected. Do not silently renumber the raw source.',
 'Canon 721 paragraph identification and dependent reference/alignment checks.',
 'Sol: explicit correction record and fixtures; Astra: approve source-evidence disposition.')

# Add exact generated-data locations without duplicating every canon in global issues.
for i in issues:
    i['canon_data_locations'] = {str(n): locations[str(n)] for n in i['canons'] if len(i['canons']) <= 100}
dump('issues.json', {'audit_date':'2026-12-10','production_modified':False,'issues':issues})

dispositions = {
 'TRANS-111':('confirmed','source_version_mismatch','Latin contains the 2016 paragraph insertion; selected English reflects the earlier ordering and also absorbs historical 112. Same-number paragraph alignment is unsafe.','concordia_2016.html','AUD-001;AUD-004'),
 'TRANS-112':('rejected_as_stated','parser_introduced_source_absence','Historical English is present under Ca. 112 on the source page but was absorbed into 111. This does not certify an English translation of the revised provision.','2723afd9b790e6f7.html','AUD-001'),
 'TRANS-295':('confirmed','source_version_mismatch','The Latin reflects the 2023 revision concerning personal prelatures; selected English retains prior wording.','prelatures_2023.html','AUD-002'),
 'TRANS-296':('confirmed','source_version_mismatch','Latin includes the 2023 qualification referring to canon 107; selected English lacks it.','prelatures_2023.html','AUD-002'),
 'TRANS-579':('confirmed','source_version_mismatch','Selected English retains consultation wording; amended Latin requires prior written permission for valid erection.','authenticum_2020.html','AUD-002'),
 'TRANS-694':('rejected_as_stated','heuristic_false_positive','English includes the third dismissal case and paragraph 3 of the 2019 amendment. Absence of an n marker does not make it earlier wording.','communis_2019.html','AUD-006'),
 'TRANS-695':('confirmed','source_version_mismatch_and_parser_loss','Selected English retains the earlier paragraph 1 exception references and omits paragraph 2; compare the 2022 replacement of paragraph 1.','recognitum_2022.html','AUD-001;AUD-002'),
 'NUM-721':('confirmed','source_web_numbering_error','Latin HTML says paragraph 4 where the promulgated AAS text and English page say paragraph 3; the text is present, mislabeled.','aas_1983.pdf','AUD-014'),
 'TRANS-868':('reclassified','mixed_language_and_incomplete_source_witness','The selected English field contains a Latin item within paragraph 1 and lacks the inserted paragraph 3; merely calling the entire field earlier English is inadequate.','concordia_2016.html','AUD-004'),
 'TRANS-1116':('confirmed','source_version_mismatch','Selected English lacks paragraph 3 inserted by the 2016 instrument; Latin includes it.','concordia_2016.html','AUD-002'),
 'CYCLE-001':('confirmed','ordinary_citation_cycle','1342 invokes the extrajudicial procedure in 1720; 1720 invokes the penalty provisions in 1342–1350. Mutual procedural cross-reference supplies no contradictory propositions.','','AUD-005'),
 'CYCLE-002':('rejected_as_stated','editorial_annotation_graph_artifact','The self-reference to 699 is in appended rescript commentary, not in the operative canon text. The graph cycle is real only in the contaminated extracted text.','','AUD-006;AUD-013'),
 'CYCLE-003':('confirmed','ordinary_citation_cycle','967 grants and scopes a faculty subject to 974; 974 describes revocation of that faculty. No circular definition or contradiction is established.','',''),
 'CYCLE-004':('confirmed','ordinary_citation_cycle','1323 expressly qualifies exemption by other provisions; 1324 addresses diminished responsibility, including culpable error. These references do not establish simultaneously incompatible penalties.','',''),
 'CYCLE-005':('confirmed','ordinary_citation_cycle','1358 expressly preserves the condition in 1361 §4; 1361 applies the reparation condition to remission under 1358. An express qualification is not an unconditional contrary command.','',''),
 'CYCLE-006':('confirmed','ordinary_citation_cycle','1619 preserves the nullity provisions in 1622; 1622 refers to acts not sanated under 1619. Citation recursion alone is not a semantic cycle proof.','',''),
 'CYCLE-007':('confirmed','ordinary_citation_cycle','1736 and 1737 coordinate suspension at different stages of recourse. No pair of incompatible unconditional conclusions is asserted or formally verified.','','')
}
finding_rows=[]
for f in findings:
    d,kind,reason,src,ids=dispositions[f['id']]
    finding_rows.append(dict(finding_id=f['id'],canons=';'.join(f['canons']),original_category=f['category'],
        disposition=d,audit_classification=kind,reason=reason,verified_legal_conflict=False,
        simultaneous_applicability='No formal conflict claim or witness; procedural/exception context reviewed' if f['id'].startswith('CYCLE') else 'Not a pair of conflicting operative norms',
        evidence=('audit/sources/'+src if src else 'audit/independent_graph.json; audit/selected_canons.json'),
        source_urls=';'.join(f['source_urls']),issue_ids=ids,
        remaining_uncertainty='No comprehensive law-in-force certification; no expert interpretation claimed'))
csvout('findings_review.csv',finding_rows)

proof_rows=[]
for p in proofs['theorems']:
    arithmetic=p['name'].endswith('major_iff_not_minor')
    proof_rows.append(dict(name=p['name'],file=p['file'],line=p['line'],declaration_kind='named_theorem',
        canons='97' if arithmetic else 'none in theorem statement; generated number interval only',
        mathematical_verdict='correct_kernel_checked',
        classification='elementary_definitional_age_equivalence' if arithmetic else 'literal_number_list_equality',
        dependencies='propext (Lean foundational propositional extensionality)' if arithmetic else 'no axioms',
        assumptions='completedYears : Nat; completed years are supplied as input' if arithmetic else 'none',
        satisfiability_and_vacuity='Nat domain inhabited; 17 and 18 demonstrate both classifications; no inconsistent premises' if arithmetic else 'closed true equality; no premises and no vacuity from inconsistent assumptions',
        legal_significance='Faithful elementary consequence of canon 97 §1 age threshold, not substantive legal verification' if arithmetic else 'Checks separate literal IDs, not source text, actual canon arrays or legal semantics',
        limitation='Does not compute calendar age or cover the rest of canon 97 §2' if arithmetic else 'Disconnected from Book*.canons; AUD-009',
        evidence='audit/lean_inspection.log'))
for j,p in enumerate(proofs['examples'],1):
    proof_rows.append(dict(name=f'anonymous_example_{j}',file=p['file'],line=p['line'],declaration_kind='anonymous_example',
        canons='97',mathematical_verdict='correct_kernel_checked',classification='closed_arithmetic_scenario',
        dependencies='By decide over reducible Nat comparisons; anonymous declaration body inspected',assumptions='none',
        satisfiability_and_vacuity='Closed proposition on an explicit natural number; no premises',
        legal_significance='Boundary example for the explicit age fragment',limitation='Not a case-level legal decision or source-fidelity proof',
        evidence='CanonLaw/Proofs/Scenarios.lean; audit/build.log'))
csvout('proof_review.csv',proof_rows)

# Exact scoped manual review notes. These are not certificates for the entire canon.
notes={
35:'Terminal citation creates an empty p1; no paragraph 1 in this canon.',
97:'Entire implemented semantic fragment compared: §1 age threshold faithful; §2 infant-age fragment only. No reversed implication or unjustified threshold found.',
99:'Integration boundary reviewed: assimilation to infants is not part of the current canon 97 age model; no semantic implementation of 99.',
111:'Historical English paragraph numbering differs from amended Latin and includes misattributed historical 112.',
112:'Historical English exists at Ca. 112 in source; parser declares it absent.',
119:'Root ordinal enumeration has no item-level representation.',
199:'Root ordinal enumeration has no item-level representation.',
202:'Source rule is qualified; no current semantic time-conversion constants remain. No formalization approved by this audit.',
230:'Inline editorial note truncates English §1 and removes §§2–3.',
237:'Latin §2 retains prior approval formulation; compare 2022 amendment and English confirmation wording.',
242:'Latin §1 retains prior approval formulation; compare 2022 amendment and English confirmation wording.',
265:'Latin lacks the public clerical association category present in the 2022 amendment and English witness.',
288:'Coordinated citation list inspected as an actual example of reference-parser under-extraction.',
295:'2023 amended Latin and earlier English are not equivalent version witnesses.',
296:'2023 Latin qualification referring to 107 absent from selected English.',
314:'Terminal citation produces a fabricated empty p1.',
315:'Terminal citation produces a fabricated empty p1.',
547:'Terminal citation produces a fabricated empty p1.',
579:'Earlier English consultation wording differs from amended Latin written permission requirement.',
604:'Latin lacks the 2022 §3; English has it but Latin-driven clause construction drops it.',
686:'Latin three-year wording differs from 2022 five-year provision represented in English.',
688:'Latin retains earlier authority distinctions; 2022 amendment and English differ.',
694:'English includes the 2019 amendment; earlier-version flag rejected. Latin item notation 1) is unsupported.',
695:'Earlier selected English §1 and missing §2; Latin includes the 2022 revised exception references.',
699:'Selected English only §2; appended commentary creates self-loop. General 2022 revision not reconciled with webpage and later special rescript.',
700:'Latin thirty-day and selected English ten-day recourse periods differ; marker heuristic misses this.',
704:'Terminal citation produces a fabricated empty p1.',
721:'AAS printed p133 visually checked: §3; Latin HTML §4 is a source transcription error.',
766:'Terminal citation produces a fabricated empty p1.',
775:'Latin retains earlier approval wording; English updated confirmation wording uses §2 colon not recognized by paragraph parser.',
833:'Root ordinal enumeration retained only as undivided text.',
868:'Selected English contains Latin in §1 and omits new §3; mixed-language source witness.',
878:'Terminal citation produces a fabricated empty p1.',
967:'Citation-cycle context reviewed: scope of confessional faculty refers to revocation rules in 974.',
974:'Citation-cycle context reviewed: revocation consequences refer to faculty in 967.',
1116:'English lacks §3 introduced in 2016; Latin includes it.',
1129:'Terminal citation produces a fabricated empty p1.',
1308:'Both selected witnesses retain earlier five-paragraph structure; 2022 instrument replaces it with four.',
1310:'Both selected witnesses retain earlier three-paragraph structure; 2022 instrument replaces it with two.',
1312:'Masculine ordinal item glyph º is not parsed.',
1323:'Cycle with 1324 concerns express qualifications to exemption; º items unparsed.',
1324:'Cycle with 1323 concerns mitigation and culpable error; º items unparsed.',
1331:'Masculine ordinal item glyph º is not parsed; no substantive penalty model exists.',
1336:'Masculine ordinal item glyph º is not parsed; no substantive penalty model exists.',
1342:'Procedural cross-reference cycle with 1720; not evidence of conflicting norms.',
1358:'Explicit qualification by 1361 §4 prevents treating remission rule as unconditional.',
1361:'Reparation condition refers back to remission under 1358; no verified conflict.',
1607:'Terminal citation produces a fabricated empty p1.',
1619:'Cycle with 1622 preserves nullity rules; citation graph is not a circular-definition proof.',
1622:'Cycle with 1619 concerns acts not sanated; root item structure not represented.',
1673:'Next article heading is appended to Latin text; hierarchy not separately represented.',
1720:'Reference to 1342–1350 supplies procedure/penalty context; root items unparsed.',
1736:'Suspension at petition and recourse stages reviewed with 1737; no verified conflict.',
1737:'Suspension authority cross-reference to 1736 reviewed; no verified conflict.'
}
dump('manual_review_scope.json',{'selection':'Risk-based, not random: every reported finding, every existing semantic fragment, detected source boundary failures, and selected amendment/hierarchy/citation counterexamples. Notes describe reviewed aspects only.','canons':notes})
canon_rows=[]
for c in corpus:
    n=int(c['id']); s=scan[n]; loc=locations[str(n)]
    relevant=[i['id'] for i in issues if n in i['canons'] and i['id']!='AUD-009']
    flags=[]
    if s['ordinal_text_without_any_item_clause']: flags.append('ordinal_text_without_item_records')
    if s['paragraph_citation_in_unparagraphized_canon']: flags.append('fabricated_empty_p1')
    if s['source_note_tokens']: flags.append('source_note_or_heading_tokens_require_review_not_confirmed_error')
    canon_rows.append(dict(canon=n,book=c['book'],latin_present=bool(c['latin']['text']),english_present=bool(c['english']['text']),
        stored_clause_count=len(c['clauses']),structural_record_audit='IDs and generated Latin checked; not a subdivision completeness certificate',
        generated_latin_equals_corpus=s['lean_latin_equals_json'],manual_review_scope='targeted aspects in review_note' if n in notes else 'automated structural checks only',
        semantic_implementation='partial: §1 and infant-age fragment of §2' if n==97 else 'none',
        semantic_audit='all implemented definitions reviewed; elementary model faithful within stated scope' if n==97 else 'not applicable: no semantic implementation',
        verified_substantive_legal_property=False,current_law_status='unverified',
        unresolved_interpretation_status='not exhaustively assessed; do not infer resolved from no flag',
        english_status_in_production=c['english_translation_status'],audit_flags=';'.join(flags),
        issue_ids=';'.join(relevant),review_note=notes.get(n,'No individual textual or interpretive clearance; global issues also apply.'),
        latin_source=c['latin']['url'],english_source=c['english']['url'],
        corpus_file='data/processed/corpus.json',corpus_line=loc['corpus_line'],lean_file=loc['lean_file'],lean_line=loc['lean_line']))
csvout('canon_review.csv',canon_rows)

def metric(n,d,meaning):
    return {'count':n,'denominator':d,'percent':round(100*n/d,6) if n is not None and d else None,'meaning':meaning}
coverage={
 'audit_date':'2026-12-10','expected_canon_range':[1,1752],
 'canons_acquired_with_nonempty_latin':metric(1752,1752,'Nonempty selected Latin field, not certified complete or current text.'),
 'canons_with_nonempty_english':metric(1751,1752,'Selected fields; English 112 is present historically in source but misattributed by parser.'),
 'canons_structurally_represented_as_records':metric(1752,1752,'ID-bearing records, not complete accurate subdivision coverage.'),
 'canons_with_partial_semantic_model':metric(1,1752,'Canon 97 only; supplied completed-year age classifications.'),
 'canons_fully_semantically_formalized':metric(0,1752,'No whole canon fully modeled.'),
 'source_subdivisions_touched_by_semantics':metric(2,None,'97 §1 and part of §2. True total canonical subdivision denominator not established.'),
 'source_subdivisions_with_complete_local_age_rule':metric(1,None,'97 §1 age classification, assuming completed years are supplied. Not a calendar-age computation.'),
 'generated_clause_records_touched_by_semantics':metric(2,3133,'Diagnostic implementation denominator only; 3133 is not a validated canonical subdivision count.'),
 'canons_with_elementary_verified_property':metric(1,1752,'97 §1: major iff not minor; elementary definitional arithmetic, not substantive legal verification.'),
 'canons_with_substantive_verified_legal_property':metric(0,1752,'No legally substantive verification theorem identified.'),
 'canons_independently_audited_automatically':metric(1752,1752,'All IDs, generated Latin, stored subdivisions and graph data scanned.'),
 'canons_with_targeted_manual_review':metric(len(notes),1752,'Exact scope and IDs in manual_review_scope.json; not full-source certification.'),
 'canons_with_all_existing_semantics_audited':metric(1,1,'All implemented semantic canons, not all Code canons.'),
 'canons_with_unresolved_interpretations':metric(None,1752,'Unknown: no exhaustive interpretive catalog exists. Absence of semantics is not itself an interpretive dispute.'),
 'named_lean_theorems':metric(23,None,'All project theorem/lemma declarations; excludes generated compiler declarations and anonymous examples.'),
 'named_theorems_audited':metric(23,23,'Source review, kernel compilation and #print axioms.'),
 'literal_id_list_theorems':metric(22,23,'Separate natural-number lists.'),
 'elementary_age_theorems':metric(1,23,'Canon 97 definitional equivalence.'),
 'substantive_verification_theorems':metric(0,23,'None.'),
 'anonymous_examples':metric(3,None,'Closed arithmetic boundary examples, reviewed separately.'),
 'reported_candidates':metric(17,None,'9 translation + 1 numbering + 7 citation-cycle candidates.'),
 'reported_candidates_reviewed':metric(17,17,'All independently disposed.'),
 'confirmed_reported_observations':metric(13,17,'6 version mismatches + 1 web-numbering error + 6 ordinary citation cycles; NOT 13 legal errors.'),
 'rejected_as_stated':metric(3,17,'TRANS-112 source absence; TRANS-694 earlier version; CYCLE-002 operative-canon self-loop.'),
 'reclassified':metric(1,17,'TRANS-868 mixed-language/incomplete witness.'),
 'verified_legal_conflicts':metric(0,17,'No model-level or canon-law contradiction verified; no such theorem exists.'),
 'stored_clause_records':3133,'reference_rows':1313,'unique_graph_edges':680,'scc_count':1746,'cyclic_scc_count_in_extracted_graph':7,
 'external_phrase_mentions':82,'all_generated_clause_statuses':'structuralOnly',
 'source_manifest_pages':50,'raw_html_files_including_indexes':52,
 'fresh_source_checks':{'total_documents':23,'existing_page_urls':14,'byte_identical_to_cache':13,'one_byte_different_page_visible_text_equal':True,'additional_primary_documents':9},
 'cached_reproduction':{'artifacts_compared':20,'byte_identical':20},
 'issue_severity_counts':dict(Counter(i['severity'] for i in issues)),
 'limitations':['No comprehensive current-law certification.','No independent denominator for actual canonical subdivisions.','Manual source review is targeted, not exhaustive.','Source-note token scan is triage and is not counted as confirmed corruption.']
}
dump('coverage.json',coverage)

issue_sections=[]
for i in issues:
    refs='; '.join(f"`{r['file']}:{r['line']}`" for r in i['locations'])
    affected=', '.join(map(str,i['canons'])) if len(i['canons'])<=20 else f"{len(i['canons'])} canon IDs listed in audit/issues.json"
    issue_sections.append(f"### {i['id']} — {i['severity']}: {i['title']}\n\nLocations: {refs}. Canons: {affected or 'foundational / repository-wide'}.\n\nExisting implementation: {i['existing_implementation']}\n\nProblem: {i['problem']}\n\nEvidence: " + '; '.join(f'`{e}`' for e in i['evidence']) + f".\n\nCorrection: {i['recommended_correction']}\n\nScope: {i['affected_scope']}\n\nResponsibility: {i['responsibility']}\n")

report='''# Independent audit of LeanCanon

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

'''
report += '\n'.join(issue_sections)
report += '''
## Readiness decision

**Not ready for large-scale semantic formalization.** First repair and independently validate source boundaries, subdivisions, edition selection, bilingual alignment and citation extraction. Establish a reviewed foundation for applicability, authority, independent validity/liceity and exceptions before expanding semantic models. Replace hard-coded progress with source-linked fragment accounting and connect mechanical proof claims to the actual data they describe.

The existing prototype remains useful: its build works, the cached pipeline is reproducible, its named proofs are sound, and its one partial semantic model is appropriately narrow. Those achievements should be retained. They do not remove the documented blockers. `SOL_CORRECTIONS.md` separates implementable repairs from the interpretive and mathematical work reserved in `ASTRA_REMAINING.md`. No production repair or new canon formalization was performed by this audit.
'''
(ROOT/'AUDIT_REPORT.md').write_text(report,encoding='utf-8')

sol='''# Corrections for Sol after the independent audit

This is a task specification, not authorization to change production during the audit. Preserve the audit evidence and current raw witnesses. Do not fill translation gaps or decide unresolved law-in-force questions by invention.

## Ordered implementation work

1. **Repair text attribution and loss (AUD-001, AUD-010).** Use block-aware source parsing with separate editorial notes and repeated-header handling. Fixtures must show historical English 112 under its own ID, all available text of 230, and correct assembly of 695 and 699. Preserve edition distinctions rather than concatenating incompatible variants. Replace the test expecting absent English 112 only with the associated source-based fix.
2. **Repair subdivisions (AUD-003, AUD-014).** Support root items and observed °, º, / and ) forms, with source-backed disambiguation. Terminal citations must never create empty paragraphs. Test all nine identified empty-p1 cases, the 80 ordinal-marker cases, 694 and English 775. Record the canon 721 AAS/web discrepancy explicitly; do not overwrite raw evidence or silently renumber it.
3. **Represent editions and alignment (AUD-002, AUD-004, AUD-013).** Implement an amendment ledger and explicit source/version/subdivision correspondence after Astra defines the policy. Preserve historical and mixed-language witnesses as such. Carry provenance and review status into Lean; do not join translations merely by paragraph ID. Ensure 604 §3 cannot disappear from a bilingual witness inventory. Resolve 111 and 868 through documented alignment decisions, not automatic translation.
4. **Repair citation extraction and checks (AUD-005, AUD-006).** Preserve lists, ranges, comma-separated and plural paragraph qualifiers, item references and unresolved syntax. Separate editorial citations and code identities. Re-run against corrected targets. The audit probes must detect 97 §99 with a comma and the second invalid target 9999, and reject fabricated 35 §1. Long/unsupported ranges must be expanded correctly or explicitly unresolved, never silently shortened.
5. **Connect proof statements to generated data (AUD-009).** State structural coverage over actual canon arrays and relevant projections. Mutating the tested array should invalidate the applicable check. Do not label source-fidelity or legal conclusions proved by numeric ID equalities.
6. **Strengthen proof assurance (AUD-011).** Inspect elaborated declaration dependencies, enforce the approved foundational-axiom policy and fail on incomplete proofs. Test the demonstrated exact-sorry and private-axiom bypasses in an isolated test project. Include auxiliary declarations; keep incomplete work out of the verified build.
7. **Derive coverage from a registry (AUD-012).** Link each semantic declaration to a source version and precise provision/fragment, scope limits and proof classification. Separate partial/full canons, local arithmetic lemmas and substantive legal properties. Deleting a registered fragment must change coverage. Keep unknown subdivision and interpretation counts unknown.
8. **Improve provenance and reproducibility (AUD-013).** Store retrieval metadata, full hierarchy and source spans; isolate headings from text. Archive exact inputs and lock dependencies. Reproduce from a documented snapshot in a clean environment, then record changes caused by intentional source refreshes separately.
9. **Update documentation and findings only after repairs (AUD-001, AUD-006, AUD-010, AUD-012).** Correct the unsupported English-112-absence claim in PROGRESS, METHODOLOGY and handoff. Preserve finding history with confirmed/rejected/reclassified dispositions. Record the audit's 13 confirmed observations accurately: they are not 13 legal errors.

## Acceptance gates

Every repair must have independently expected source fixtures, not tests that restate parser output. Regenerate only after source changes under the normal repository rules, then run the build, relevant tests and axiom inspection. Compare a before/after manifest of canon and clause changes; require reasons and primary evidence for each material correction. No current-law claim until the amendment/effective-date ledger has been reviewed. Do not implement the unresolved architecture merely to make tests pass.

Sol may implement the mechanical tasks above. The semantic contract for ActStatus, legal judgments, authority, exceptions, dates, repeal and precedence remains Astra's responsibility. Qualified canonical review remains necessary where interpretation exceeds directly stated text. See `audit/issues.json` for exact production file/line locations and affected scopes.
'''
(ROOT/'SOL_CORRECTIONS.md').write_text(sol,encoding='utf-8')

astra='''# Remaining mathematical and interpretive work for Astra

The audit established a sound but very small age fragment and substantial source-pipeline defects. It did not establish a current consolidation, a general legal model or a logical inconsistency in the Code. The following are unresolved tasks, not conclusions about canon law.

1. **Edition and applicability policy (AUD-002, AUD-004, AUD-013).** Define authoritative witness selection, amendment replacement, promulgation/effect dates, authentic interpretations and historical references. Distinguish text comparison from law in force. Resolve how the later special rescript appended to 699 relates to the general 2022 revision; do not infer its scope from editorial placement. Establish a complete instrument inventory before certifying the requested date.
2. **Legal judgments and their evidence (AUD-007).** Specify subjects, acts, competent authorities, jurisdiction, rights, powers, duties, permissions, conditions, exceptions and effects. Explain how a source assertion becomes a modeling assumption and how a theorem remains conditional on interpretation. Define normative consequences independently of actual events. Supply inhabited model examples and meaningful counterexamples before bulk translation.
3. **Validity and liceity (AUD-008).** Review separate judgments and their evidentiary status; avoid a single mutually exclusive sum. Determine how unknown/inapplicable judgments are represented without conflating absence of proof with invalidity. No present act theorem needs repair; this is a future-foundation issue.
4. **Interpretation and precedence, particularly canons 7–22.** Determine how scope, repeal, exceptions, special/general rules and unresolved interpretation enter the formal model. Do not assume a universal priority rule or turn discretionary terms into invented thresholds. Reserve difficult canonical judgments for qualified review.
5. **Semantic fragment boundaries (AUD-012).** Decide completeness criteria and proof significance. Canon 97's age threshold is faithful with completed years as input, but §2's remaining consequences and presumptions are not modeled; canon 99's assimilation must be handled before generalizing infant predicates across legal contexts. Calendar and canonical time computation require their own source-grounded design, not unconditional constants.
6. **Bilingual and subdivision adjudication (AUD-001, AUD-003, AUD-004, AUD-014).** Approve explicit correspondence between versions and any editorial correction. The canon 721 source-label discrepancy has direct AAS evidence; preserve that evidence. Translation language and version cannot be decided by webpage update markers. Do not supply unverified translations of missing current wording.
7. **Meaningful legal verification (AUD-009).** Choose propositions whose conclusions bear on actual legal models rather than generated ID lists. Check premise satisfiability, exceptions, authority and temporal/jurisdictional co-applicability. State soundness and intended limits for each proof family. The current 23 theorem count must not become a proxy for substantive verification.
8. **Semantic detection methodology.** Define what constitutes a model-level conflict and a legal inconsistency, with simultaneous-applicability witnesses and explicit assumptions. Citation SCCs alone cannot establish either. No current finding warrants a claim of a verified legal contradiction. Any future detector needs calibrated examples, false-positive controls and a clear separation between executable checks, kernel proofs and human/LLM judgment.

## Decisions already supported versus work still open

The audit supports the present canon 97 arithmetic within its documented scope, the kernel correctness of all named proofs, the exact cached reproduction and the specific source/parser defects in the issue inventory. It supports reclassifying all 17 candidates as recorded in `audit/findings_review.csv`. It does not certify all 1,752 source texts or translations, an exhaustive amendment history, the current legal status of every provision, or global consistency.

No numeric total of unresolved interpretations can be responsibly given from this repository. Build a provision-level review register instead of inferring one from the number of unimplemented canons. Complete the source and foundational gates before authorizing large-scale semantic formalization.
'''
(ROOT/'ASTRA_REMAINING.md').write_text(astra,encoding='utf-8')
print(json.dumps({'issues':len(issues),'severity':dict(Counter(i['severity'] for i in issues)),'canon_rows':len(canon_rows),'targeted_manual_canons':len(notes),'proof_rows':len(proof_rows),'finding_rows':len(finding_rows)},indent=2))
