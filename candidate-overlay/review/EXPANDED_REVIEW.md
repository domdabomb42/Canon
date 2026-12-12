# Expanded semantic and verification audit — 2026-12-11

## Scope and result

The earlier ZIP provides candidate semantic fragments for canons 1–1752. This revision adds 176 generated local rule definitions (1,926 -> 2,102), 43 hand-written cross-rule theorems in two new modules, and an explicit provision-level review map for Book I (1–203). The old semantic fragments remain in place unless a comment was clarified. This is NOT full formalization of all paragraphs and legal consequences of the Code. All new Lean proofs remain uncompiled and no complete legal or current-law certification is claimed.

The historical subdivision inventory is from the repository's commit ae59aec0bcad0ca9502bf23b44bbda9d45c0e21e, `audit/corpus_scan.json`. Its 3,133 records include known segmentation errors. A text-free compressed copy preserves the historical IDs. Direct Vatican page review supports five local corrections: c.35's false paragraph division is removed, and numbered items in cc.119, 122, 175 and 199 are represented separately. The resulting provisional ledger has 3,147 records, including 367 explicitly linked records in Book I, 1,582 automatic rule-link hints that still require review, and 1,198 without candidate rule links. Historical parser flags identify 89 canons; that is not a complete list of defects. These counts are not a certified denominator for legal subdivisions.

Source review: Vatican Latin Book I, Vatican English Book I pages 1–6, 7–22, 23–28, 29–34, 35–93, 94–95, 96–123, 124–128, 129–144, 145–196, 197–199, 200–203. Source URLs are stored per provision. The English page for cc.111–112 contains the revised Latin and earlier English; do not identify these as corresponding current translations. No full source text is redistributed. No fresh locked byte hashes could be checked because the local corpus is absent and network DNS is unavailable in the execution container.

## Modeling corrections and limitations

- c.5: separate absolute suppression/revival prohibition, ordinary suppression, tolerance eligibility and discretionary tolerance; the ordinary suppression treatment for old but removable customs is an explicit working reading.
- cc.8/31: compose promulgation and vacatio with authorization rather than treating authorization as effectiveness.
- cc.14–16: distinguish legal doubt, ignorance, evidentiary presumptions and retroactivity of declaratory/innovative interpretations.
- cc.20–21, 53, 67: distinct repeal/derogation grounds and temporal priority for legal instruments; preserve doubt and exception abstention.
- cc.23–26: cumulative custom-formation gates; divine law and express rejection not defeated by duration. Exact interaction of special approval with prohibitions remains interpretive.
- cc.35–93: add otherwise omitted procedural duties, special grants, form exceptions, separate damage repair, and constitutive-rule exclusion from dispensability.
- cc.97–99: age is independent of legal assimilation and actual cognitive capacity.
- cc.111–112: add amended parent/spouse/child enrollment routes, alternative-rescript transfer form, and baptism register annotation. All classifications are scoped and not a universal Church-enrollment algorithm.
- cc.119, 166, 171: distinguish quorum, absolute majority, ballot validity, rescission and election nullity.
- cc.127, 135, 137, 144: consultation validity versus duty, delegated powers and the restricted supplied-faculty rule. No universal jurisdiction synthesis.
- cc.153, 178–179, 182, 194: distinction between provision, actual office possession, right to office, ineffective postulation, office loss and enforceability.
- cc.199, 201–203: seven separate prescription exclusions and time definitions; actual calendar and useful-time computation still external.

All models use supplied adjudicated facts, and a negative local guarantee is not automatically the opposite legal judgment. Some new local definitions record a duty or classification as a direct predicate; those are not substantive theorems. The two new review modules add composed rules and explicit countermodels. Model claims are conditional on the legal reading. Whole-Code conflict detection must require simultaneous applicability, coherent subject/object/time identity, exception and precedence resolution, and genuinely incompatible conclusions. No global consistency result is claimed.

## Verification actually performed

- Source-level inventory and import checks, forbidden proof placeholder scan, and existing 38 independently selected logical scenarios.
- Independent restricted-expression parser and evaluator compared all 2,102 generated Lean definitions to Python specification on 74,617 input assignments (exhaustive for Boolean-only expressions, boundary-grid for Nat).
- 13,371 syntactic mutants were tried. Existing vectors killed 13,072. 295 behavior-changing mutants survived initial vectors; 191 additional witnesses kill all 295. Four mutants show no difference on the finite grid and are NOT certified equivalent for all inputs. This mutation analysis is not a test of canon-law fidelity.
- Independently evaluated 1,499 generated universally quantified Boolean theorem statements (6,984 assignments) and 10,802 concrete Lean fixture statements. This checks the statements in the restricted fragment, not proof elaboration or kernel correctness.
- Lean build attempt fails: `lake` not installed. Attempted retrieval of toolchain was blocked by DNS. The 43 new hand-written theorems are included but not counted as independently checked generated statements. No new kernel verification.
- Completion gate intentionally fails. Absence of pinned local text, legal approval and Lean verification blocks certification.

## How to continue accurately

Run `python tools/audit_provisions.py --corpus data/processed/corpus.json` in the actual repo after obtaining the locked corpus through upstream's existing verifier. Compare source hashes, alignment and discrepancies. The ledger's explicit mappings are reviewed source pointers, not verified legal closure. Automatic hints are NOT mappings approved by a human or by the kernel. Each provision must be reconciled to the correct source edition, split into semantic consequences, typed, linked to exceptions and independent tests, and formally compiled before closure. The `--require-complete` gate is intentionally fail-closed; it is not an automated method for certifying legal fidelity.
