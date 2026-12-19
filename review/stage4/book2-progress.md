# Stage 4E Book II progress

Updated: 2026-12-19

## Source and dependency inspection

- Scope: 543 canons, 204-746; 1103 archive clause witnesses.
- The pinned Latin and English page bytes match `data/processed/sources.json` and `data/source_lock.json`; clause spans are recomputed against normalized source-page bytes.
- The reconciled inventory records `snapshot_verified: false`; cached-byte integrity does not identify the original retrieval time.
- Existing `CanonLaw/BookII/Canon*.lean` files are generated Boolean candidate rules and are not counted as Stage 4 proofs.
- The legacy rule inventory still contains all 4,135 original candidate rules; Book II's 1,290 generated rules remain outside Stage 4 proof counts.
- Reused foundations include `BaptismalPersonhood`, `GovernanceSubjects`, `Governance`, `JuridicPersons`, and the shared ontology. Book I/III/V Stage 4 code remains imported and unchanged.
- c.230 §1 `Spiritus Domini` and c.579 `Authenticum charismatis` replacements are retained as separate, hash-checked witnesses; neither is merged with the archive page record.

## Completed batches

- Canons 204-231: Christian-faithful membership and communion, catechumens, clerical/lay/consecrated states, rights and duties, lay apostolate, family, offices, learning, ministries, formation, and remuneration.
- Canons 232-264: vocation promotion, minor/major seminary governance and formation, curriculum and teachers, pastoral preparation, jurisdiction, and funding.
- Canons 265-272: clerical attachment, diaconal incardination, valid transfer, automatic status change, excardination, migration, recall, and administrator limits.
- Canons 298-329: association nature, private/public status, competence, membership, oversight, governance, juridic personality, goods, suppression, and lay apostolate.
- Canons 330-367: papal office, vacancy rules, episcopal-college acts, council and synod powers, cardinal status, and delegated legate authority.
- Canons 368-380: particular-church boundaries and erection, diocesan pastoral structure, episcopal functions, appointment conditions, and profession before possession.
- Canons 381-430: diocesan power, canonical possession, residence and resignation, coadjutor succession, see vacancy, and limits on interim administrators.
- Canons 431-481: provinces and conferences, valid conference decrees, diocesan synods, curial juridic acts, and vicar competence and cessation.
- Canons 515-572: parish status and personality, pastoral office, shared pastoral care, parochial vicars, and chaplaincy.
- Canons 492-514: diocesan finance, presbyteral, consultors, and pastoral councils; advisory roles and administration are separate.
- Canons 573-635: consecrated status, institute governance, religious profession and house erection, with only source-supported aspects linked to theorems.
- Canons 641-661: novitiate admission and invalid impediments, novitiate validity and duration, temporary profession, and continuing formation.
- Canons 662-685 and 708-709: religious common life, goods, external office, apostolate mandate and agreements, transfer, and superior conferences.
- Canons 686-693: exclaustration and departure indults, with clerical incardination treated as a separate prerequisite.
- Canons 694-703: source-specific dismissal grounds, proof and defense stages, warnings, decision routes, recourse periods, and separation effects; archive and registered amendment wording remain distinct.
- Canons 710-746: secular-institute canonical condition and incorporation; societies' distinct authority, formation, and membership routes. Canon 746 enumerates all eleven dismissal cross-references with retained or adapted observance, while concrete adaptations remain an interpretive input.
- Canons 482-491: diocesan acts, documentary custody, access and copying rights, and secret and historical archives.
- Canons 273-297: clerical duties and office conditions, distinct ordination-validity and clerical-state-loss routes, and personal prelature governance.
- Canons 580-606: institute autonomy and constitutions, admission, separate evangelical counsels, hermit and consecrated-virgin forms, and reserved authority over new forms.
- Canon 604 §3: recognition and erection competence is formalized against the separately hash-verified 2022 inserted witness. The English-only consolidation row is the same insertion and is excluded as a duplicate legislative identity.
- New modules include `DiocesanArchives.lean`, `ClericalLifeAndPrelatures.lean`, and `InstituteGeneralNorms.lean` along with the preceding Stage 4 Book II modules.

## Coverage

- Versioned witnesses: 1127, including 15 newly inventoried registered amendments. Four reuse an existing theorem because canon, clause, Latin text, and the registered source slice match exactly. Three 2022 witnesses (cc.237 §2, 242 §1, and 265) have separate models from their older archive wording.
- Complete: 1127/1127 (100.0%).
- Partial: 0.
- Stage 4 theorem declarations in new modules: 1060.
- Distinct mapped theorem names: 1039.

Only rows with a source span, a typed clause model, and an elaborated theorem are counted complete. Detailed remaining blockers are in `book2-blockers.json`.

## Verification

- Current full build and proof-audit results are recorded in `review/stage4/final-completion-progress.md`.
- Full regression results are recorded in `review/stage4/final-completion-progress.md`.
- `python tools/stage4_book2_coverage.py` regenerated and validated all 1127 source-to-declaration records.
- `tools/audit_legislative_mappings.py` reported zero suspected outdated mappings; its preliminary source triage is not legal certification.
- `tools/audit_books_ii_vii.py` passed inventory consistency checks (Book II: 543 canons, 1,104 provision records, 1,290 candidate rules).
- The duplicate `candidate-overlay/tests` copy was also attempted separately; five Lean-fixture tests cannot resolve `CanonLaw` from that isolated overlay project's `.lake` path. The root suite above passes from the Canon repository.

## Certification boundary

Hashes and extraction spans establish correspondence to cached bytes, not authoritative transcription history or current law. The English translation and all legal interpretations need independent review. See `book2-blockers.json`.
