> Historical candidate-package snapshot. For the expanded package, see `EXPANDED_REVIEW.md` and the new verification reports.

# Scope and legal review

This is a research candidate, not a legal decision system or authoritative interpretation. The source baseline is domdabomb42/Canon main tree ae59aec0bcad0ca9502bf23b44bbda9d45c0e21e. The prior audit's conclusions and uncompleted tasks are not superseded. A source pointer is not proof that the provision is current, accurately parsed or formally modeled.

## Work completed in this package

- Existing repository local fragments for 1–3 and 108–109 are retained. Canon 4 is the earlier separate detailed model, including two readings and a narrow c.526 exception. Canon 5–107 local rule drafts were extended to 110–329; every canon through 329 has at least one local semantic fragment or baseline module. This does not mean each clause is modeled.
- `rules.tsv` gives the input variables, executable condition and paraphrased scope for each new local rule. `semantic-index.json` links every generated definition and named lemma to its module and the Vatican page. It is a candidate review ledger, not the production coverage registry.
- Generated local predicates are over adjudicated classifications for one common object, actor, jurisdiction and time. A true result asserts the explicitly named local condition/ground; a false result does not establish the opposite legal judgment unless the predicate names a specific negative gate. In particular, an eligibility gate is not a grant, an obligation is not performance, a presumption is not proof, and lack of protection is not revocation.
- `LocalJudgments.lean` separates validity and liceity and provides a three-valued evidence utility. The Boolean rule modules still assume classified inputs and are not automatically lifted to this evidence model.
- `LocalInteractions.lean` adds nine scenario/conditional lemmas about scope and exceptions, not global consistency. A theorem with a concrete Boolean assignment demonstrates logical compatibility or a boundary, not that any actual historical legal case has those facts.

## Source and amendment limitations

The original 1983 Latin is distinct from amended Vatican webpage witnesses. The existing repository pins 52 pages; the local raw cache and processed corpus are absent here. Links in the inventory are from its source-lock page layout. The rule drafts for 110–329 are based on the Vatican English pages (with Latin in the amended c.111–112 passage) examined during this work; no complete parallel Latin collation or comparison with pinned bytes was performed. Earlier drafts 5–107 were retained and have not received a fresh individual source audit in this batch. Canon 4's separate source fingerprint is not checked against the locked corpus. Canon 230 reflects the 2021 stable-ministry change; 237, 242 and 265 include only local fragments; 295–296 are explicitly historical witness fragments and must not be used as current-law rules. Amendment dates, applicable version, canonical terminology and special laws remain independent inputs. No text of the Code is embedded in this package beyond terminology and short identifying paraphrases; full-text material is handled by upstream's local research cache.

## Unresolved matters

1. **All implemented canons:** check each provision against the authoritative Latin; resolve translation mismatches and amendment history; record exact provision identifiers and hashes; distinguish sufficient and necessary conditions, applicability, exceptions and modal judgments; expand omitted clauses. One-input rule definitions are classification/obligation indicators, not substantive proofs. Boolean enumeration proves properties of the encoded condition, not fidelity to canon law.
2. **General norms (1–203):** scope over ecclesial membership, custom and revocation, laws in doubt, authentic interpretation, competing law priorities, acts and rescripts, succession and continuity, legal time computation, electoral procedure and impediments. Numbers in rules are completed canonical time inputs, not a Gregorian calendar algorithm. The typed ontology is only a beginning.
3. **People of God (204–746):** roles, rights, governance and offices, the distinct legal position of private/public persons and associations, institutes, religious profession, and special law. Local candidate rules now extend through 746; not all rights, duties or exceptions are encoded.
4. **Teaching (747–833):** separate authority, doctrine, theological assent, education and communications. Candidate local fragments supplied; complete provision-level interpretation and review pending.
5. **Sanctifying function (834–1253):** distinguish validity, liceity, faculties, intentions, impediments, exemptions and powers; model marriage validity and procedural evidence separately. Candidate local fragments supplied; complete provision-level interpretation and review pending.
6. **Temporal goods (1254–1310):** distinguish public juridic persons, administration, alienation, thresholds, consents, donors' intentions and acquired rights. Candidate local fragments supplied; complete provision-level interpretation and review pending.
7. **Penal law (1311–1399):** reconcile original and revised Book VI, conditions of imputability and penalties, exceptions and effects; do not infer guilt from conduct alone. Candidate local fragments supplied; complete provision-level interpretation and review pending.
8. **Processes (1400–1752):** model jurisdiction, standing, timelines, evidence, burden of proof, judicial decisions and recourse, including amended marriage processes. Candidate local fragments supplied; complete provision-level interpretation and review pending.

The inventory `all-canons.csv` has exactly one row per canon, including candidate semantic entries for 330–1752. The source data generator can create a finer-grained review queue from the repository's local parsed corpus; it deliberately does not emit proof stubs or mark work complete. Parser output still needs review. No global legal inconsistency is proved, and no canon in this batch is certified fully formalized.

## Examples of interactions

- c.4 versus c.6: legislation and individual titles are different objects. A law can be abrogated while a qualifying acquired right is preserved.
- c.115 versus c.120: minimum size at constitution is different from rules governing the surviving member of a previously constituted juridic person.
- c.124 versus c.126: a procedural presumption and evidence rebutting it are compatible, not a contradiction.
- c.127: required individual consent differs from mandatory consultation; declining to follow advice does not by itself establish failure to hear the advisor.
- c.142: expiry of delegation and the special internal-forum inadvertent act exception can coexist.
- c.181: an exact rational vote threshold is encoded by integer multiplication without rounding; 20/30 reaches two-thirds, 19/30 does not.
- c.285/286 versus c.288: the listed general clerical restrictions are inapplicable to permanent deacons unless particular law provides otherwise.
- c.306 versus c.308: benefits follow valid admission absent legitimate dismissal; dismissal contrary to the stated requirements must not automatically count as legitimate.
- c.322: a decree alone is insufficient for acquisition of personality when statute approval is absent.

These are model-level consequences under explicit classifications, not certified real-world legal judgments. The remaining cross-canon proof obligation is a common typed domain with independent normative outcomes, competing rules and authoritative priority evidence.

## Continuation: Canons 330–1752

The extension drafts at least one local rule for every remaining canon. English Vatican page witnesses were examined for the continuation; Latin pages are linked as locators, not represented as fully collated against the English. The locked repository cache was unavailable. Relevant amended source sections include the 2015 marriage-nullity reform, the revised Book VI, and selected amended provisions of religious-institute governance and temporal goods. The 2015 reform is separately linked in the per-canon index. No claim is made that every amendment through the present date was inventoried. For 1252 the upper fasting age classification remains an explicit input pending adjudication; the lower threshold is represented. The 1639 reference to former canon 1683 needs review against new canon 1680 §4. Canon 1127's priest requirement uses the 2016 amended rule. Historical or version-sensitive fragments must not be treated as present-day rules without review.

The new cross-canon proof file checks baptism and confirmation capacity; danger-of-death faculty and the accomplice exception; extraordinary matrimonial form versus a prior bond; administration versus alienation permissions; age-related penal exemptions and mitigation; defense rights and restricted record access; executory marriage judgments versus status-case finality; the briefer marriage process versus moral certainty; defense opportunity in extrajudicial penal procedure; administrative deadlines; and the application of canon 1747 in transfer cases. These are local compatibility and counterexample results under explicit input classifications, not legal determinations about real cases.

Primary locators: https://www.vatican.va/archive/cod-iuris-canonici/cic_index_la.html and https://www.vatican.va/archive/cod-iuris-canonici/cic_index_en.html. Revised marriage process: https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html. Individual page locators are in the index.

All 1,752 canons have a local semantic fragment; this is a coverage count, not a count of complete translations. A number of rules encode only an obligation trigger or a necessary condition, and the generated proofs test the encoded propositions rather than demonstrating their authoritative legal interpretation. A future provision-level audit must enumerate every omitted clause and validate each formal representation.
