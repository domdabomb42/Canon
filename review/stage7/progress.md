# Stage 7 progress

Updated: 2026-12-19

Stage 7 has inventoried and classified the identified dependency candidates
and has added conditional Lean bridges across all seven books. The registry
contains unverified semantic candidates; a status of `partial` means the
relationship is preserved but not yet established by a matching theorem.
No source or legal interpretation is certified by the candidate inventory.

The Stage 2 candidate inventory includes 254 cross-book rows (187 unique
source/target canon pairs); all are represented in the registry. The separate
cross-canon declaration inventory records 40 declarations before Stage 4/7
bridges. Candidate inventory evidence remains unreviewed for source and legal
meaning.

## Current registry snapshot

- 1,091 dependency rows: all 1,087 Stage 2 candidates, one existing Stage 4
  bridge, one Stage 2 cross-book interaction theorem, two added Stage 7 rows,
  and 34 Stage 2 candidates bridged by Stage 7.
- Classification: 48 integrated, 963 partial, 2 blocked, and 78 external
  dependency rows; 130 integration records comprise 126 theorem-backed and 4
  definition-only declarations.
- Cross-book subset: 258 rows across 191 directed canon pairs; 38 integrated,
  150 partial, 2 blocked, and 68 external. 26 directed book-pair groups are
  represented.
- All 1,091 source rules are declared in Lean; 1,025 dependency rows have at
  least one declared candidate target rule. 977 formalized target
  relationships still lack an exact bridge theorem or remain identifier-only.
- All 3,770 Stage 4 coverage rows are hashed into the registry, and Stage 5
  records 3 case-gated routes, the c.1675 replacement boundary, and an
  explicit external version dependency for c.826/c.838.
- These statuses concern formal mappings only. Source fidelity, legal
  interpretation, and law-in-force remain uncertified.

## Book VI completion refresh

- Regenerated the registry after the 33 revised 2021 Book VI clauses were mathematically completed and Stage 5 synchronized their theorem metadata. The registry now hashes all 462 complete Book VI witnesses and all 3,770 seven-book identities.
- The 71 dependency candidates touching those canons remain explicit: 62 partial and 9 external. None was silently promoted from a numeric reference or a shared name to a proved cross-canon relation. The existing 48 integrated bridges remain theorem backed.

## Seven-book completion refresh

- Stage 4 now reconciles all 3,770 clause identities to source-linked Lean theorems, including canon 746's conditional adaptation model. Canon 746's concrete adaptations and the pinned page's Italian editorial marker remain separately recorded for review.
- Stage 5 and this dependency registry were regenerated from that complete mathematical inventory. The 48 integrated bridges and the unresolved candidate classifications are unchanged; this refresh does not certify legal interpretation or law in force.
- `python tools/stage7_integration.py` passed with 1,091 dependency rows; focused Stage 5/7 tests passed 12/12. This refresh adds no case-specific legal certification.

## Batch 31 — Book II/V clergy support

- Added `CanonLaw.Stage7.ClergySupportIntegration` for c.1274's diocesan
  support-institute duty and c.281's individual remuneration and social-support
  conditions on one diocese, cleric, and support period.
- Proved coexistence, an alternative-provision counterexample, and separation
  of remuneration from the separately conditioned social-support right.
- Integrated the exact c.1274/c.281 candidate. The registry now records 45
  integrated and 966 partial dependencies overall; 35 integrated and 153
  partial cross-book rows; 126 theorem-backed and 4 definition-only
  integration declarations.
- Added the module to the root Lean imports and the Stage 8 registry interface.

### Verification

- `lake build CanonLaw.Stage7.ClergySupportIntegration`: passed (9 jobs).
- `python tools/stage7_integration.py`: regenerated 1,091 dependency rows.
- `python -m pytest tests/test_stage7_integration.py -q`: 6 passed.

## Batch 33 — Book IV/II ordination registers

- Extended `ConfirmationRegisterIntegration` for c.1054 notice after
  ordination and c.535's baptism-register entry for that same person and event.
- Proved positive composition and a counterexample retaining register
  availability as a separate condition. This is a recordkeeping result only.
- Added the exact c.1054/c.535 mapping and the ordination case interfaces to
  the Stage 8 registry contract. Current dependency totals are 47 integrated,
  964 partial, 2 blocked, and 78 external; the cross-book totals are 37, 151,
  2, and 68 respectively.

### Verification

- `lake build CanonLaw.Stage7.ConfirmationRegisterIntegration`: passed (10 jobs).
- Registry regeneration succeeded with 1,091 dependency rows.
- `python -m pytest tests/test_stage7_integration.py tests/test_stage5_applicability_review.py tests/book7_parallel/test_agent2_supplement.py -q`: 15 passed.

## Batch 34 — Book II/IV anointing duty and liceity

- Added `CanonLaw.Stage7.PastoralAnointingIntegration` for c.530's entrusted
  pastor function and c.1003's pastoral duty/right on one faithful person and
  anointing event.
- Proved the positive pastoral route and a counterexample where another
  priest's modeled local liceity does not transfer the pastor's function or
  duty. The module makes no sacramental-validity conclusion.
- Integrated the exact c.530/c.1003 candidate and documented the new public
  case and predicates for Stage 8. Current totals are 48 integrated, 963
  partial, 2 blocked, and 78 external overall.

### Verification

- `lake build CanonLaw.Stage7.PastoralAnointingIntegration`: passed (9 jobs).
- `lake env lean CanonLaw.lean`: passed.
- Combined build of all 25 Stage 7 modules and their dependencies: passed (189 jobs).
- Stage 7 registry, Stage 5, and Book VII regressions: 15 passed.
- `git diff --check`: passed; audit found no `sorry`, `admit`, or `axiom` in Stage 7 modules.
- The full repository `lake build` remains deferred because Stage 8 is running concurrently; the root import and all Stage 7 modules were built directly.

## Batch 32 — Book IV/II confirmation registers

- Added `CanonLaw.Stage7.ConfirmationRegisterIntegration` for c.895 notice
  concerning a confirmed person and baptism parish, composed with c.535's
  separate status-entry duty for the same event.
- Proved the positive composition when a baptism register is available and a
  counterexample where the notice is due but register availability is absent.
  This models recordkeeping only, not sacramental validity.
- Integrated the exact c.895/c.535 candidate and updated the Stage 8 public
  interface list. The registry now has 46 integrated and 965 partial
  dependencies, including 36 integrated and 152 partial cross-book rows.

### Verification

- `lake build CanonLaw.Stage7.ConfirmationRegisterIntegration`: passed (9 jobs).
- Registry regeneration succeeded; focused registry and Stage 5/Book VII
  regressions are rerunning for this batch.

## Batch 7 — Book I/IV specified confession faculty

- Added `CanonLaw.Stage7.SpecifiedFacultyIntegration` for c.144 specified
  faculty and c.966's confession minister gate, tied to one identified event.
  The relationship between the listed-faculty category and confession faculty
  remains an explicit same-case premise in the route.
- Proved that a supplied confession faculty plus priest status satisfies only
  c.966's minister gate; doubt without listed-faculty identity does not supply
  the faculty; and supplied faculty without a priest fails the separate
  minister condition. No complete sacramental-validity conclusion follows.
- Mapped the bridge to the existing c.144/c.966 Stage 2 candidate. Registry
  counts now report 18 integrated, 992 partial, 2 blocked, and 79 external
  dependency rows; cross-book counts are 8/179/2/69.
- Public interfaces are imported by `CanonLaw.lean` and included in the Stage 8
  registry.

### Verification

- `lake build CanonLaw.Stage7.SpecifiedFacultyIntegration`: passed (9 jobs).
- Consolidated `lake build` of all six Stage 7 modules: passed (127 jobs), with
  existing warnings in Stage 4 penal-law and Book VII procedural modules.
- `lake env lean CanonLaw.lean`: passed with the public Stage 7 imports.
- Registry regeneration succeeded with 1,091 rows and the updated exact
  theorem mapping; focused tests cover the bridge and four status classes.
- Stage 7 registry tests: 6 passed; Stage 5 and Book VII regressions: 9 passed;
  `git diff --check` passed.

## Batch 8 ? Book I/II competence and local jurisdiction

- Added `CanonLaw.Stage7.OrdinaryCompetenceIntegration`, tying c.134 named
  competence and c.381 local ordinary power to one bishop, jurisdiction,
  matter, and event.
- Proved a positive joint route when diocesan-bishop, entrusted-diocese,
  pastoral-matter, and non-reservation conditions hold. A reservation
  counterexample shows named competence alone does not establish local power.
- Upgraded the exact c.134/c.381 Stage 2 candidate. The registry now reports
  28 integrated, 983 partial, 2 blocked, and 78 external dependency rows, with
  9/178/2/69 cross-book status counts.
- Added the public case and gate interfaces to the root import and Stage 8
  registry contract.

### Verification

- `lake build CanonLaw.Stage7.OrdinaryCompetenceIntegration`: passed (9 jobs).
- Consolidated build of all seven Stage 7 modules: passed (130 jobs), with
  existing warnings in Stage 4 penal-law and Book VII procedural modules.
- `lake env lean CanonLaw.lean`: passed with all Stage 7 public imports.
- Registry regeneration succeeded; targeted Stage 7 tests include the new
  c.134/c.381 pair and reservation counterexample.
- Stage 7 registry tests: 6 passed; Stage 5 and Book VII regressions: 9 passed;
  `git diff --check` passed.

## Batch 9 ? Book II/IV pastoral confirmation faculty

- Added `CanonLaw.Stage7.PastoralConfirmationIntegration` for c.530's
  danger-of-death confirmation function and c.883's priest faculty, on one
  identified minister and event.
- Proved the positive joint route under explicit pastor, parish, priest, and
  danger facts. A counterexample shows the c.883 faculty can hold for a
  non-pastor while c.530's entrusted-parish function fails.
- Upgraded the exact c.530/c.883 Stage 2 candidate. Current registry counts are
  28 integrated, 983 partial, 2 blocked, and 78 external overall; the
  cross-book subset is 10/177/2/69.
- Added the public case and route interfaces to the root import and Stage 8
  registry.

### Verification

- `lake build CanonLaw.Stage7.PastoralConfirmationIntegration`: passed (9 jobs).
- Registry regenerated with the exact c.530/c.883 mapping; focused tests were
  updated to assert its positive and counterexample theorems.

## Batch 20 ? Book I/IV specified-faculty routes

- Extended c.144's listed-faculty integration to c.882 confirmation and
  c.883's initiating-presbyter route. The bishop route and recipient-specific
  conditions remain separate.
- Proved positive and negative routes, including failure for a different
  recipient. The c.144/c.882 and c.144/c.883 candidate links are mapped.

### Verification

- `lake build CanonLaw.Stage7.SpecifiedFacultyIntegration`: passed (11 jobs).
- Registry regenerated with exact cross-book mappings.


## Batch 21 ? Book I/II consent procedure

- Added `CanonLaw.Stage7.ConsentProcedureIntegration` to derive c.627's
  `consentObtainedAccordingTo127` input from the formalized c.127 group-consent
  gate for one identified act.
- Proved the positive route and that absent required majority blocks the
  dependent condition. This models only group consent; it does not decide all
  validity requirements.

### Verification

- `lake build CanonLaw.Stage7.ConsentProcedureIntegration`: passed (9 jobs).
- Registry regenerated and regression assertions updated for the c.627/c.127
  dependency.


## Batch 22 ? Book II/V parish donation and worker duties

- Extended `ParishGoodsIntegration` to c.1285 charitable donations and c.1286
  just-wage/civil-labor duties for the same parish administrator.
- Proved the donation route only under movable-goods, non-stable-patrimony,
  and purpose conditions; a stable-patrimony counterexample blocks it despite
  the general administration duty. Worker employment composes with both labor
  duties.
- Integrated the c.532/c.1285 and c.532/c.1286 candidate links.

### Verification

- `lake build CanonLaw.Stage7.ParishGoodsIntegration`: passed (16 jobs).
- Registry regenerated with the new charitable-gift and labor theorem mappings.

## Batch 23 ? Book I/II c.291 emergency exception

- Added `CanonLaw.Stage7.UrgentDispensationIntegration` linking c.87's urgent
  ordinary route to its explicit c.291 exception condition.
- Proved that the modeled state-loss/non-implication condition blocks the
  urgent route even when its other emergency inputs hold. The theorem makes no
  actual dispensation or full reserved-competence judgment.
- Upgraded the c.87/c.291 Stage 2 candidate.

### Verification

- `lake build CanonLaw.Stage7.UrgentDispensationIntegration`: passed (9 jobs).
- Registry regenerated with the c.87/c.291 exception mapping.

## Batch 24 ? Book II/IV institute church permissions

- Added `CanonLaw.Stage7.InstituteChurchPermissionIntegration` for one
  institute/church project, composing the c.611 institute right with c.1215
  written construction and prior-house permission.
- Proved a positive route and a counterexample where the institute right holds
  while the distinct c.1215 permissions fail.

### Verification

- `lake build CanonLaw.Stage7.InstituteChurchPermissionIntegration`: passed
  (9 jobs); registry regenerated with the exact c.611/c.1215 mapping.


## Batch 25 ? Book IV/V mass-offering registers

- Added `CanonLaw.Stage7.OfferingRecordsIntegration` linking c.1307's separate
  foundation-obligation record to c.958's mass-offering register and annual
  inspection for the same pastor/rector and record year.
- Proved the joint route when mass offerings are included and regularly
  received, plus a counterexample showing a foundation record alone does not
  require the special mass register.

### Verification

- `lake build CanonLaw.Stage7.OfferingRecordsIntegration`: passed (9 jobs).
- Registry regenerated with the c.1307/c.958 mapping and exception checks.


## Batch 26 ? Book VI/VII execution prescription

- Added `CanonLaw.Stage7.ExecutionPrescriptionIntegration` for one decree and
  judgment, composing c.1651's necessary executory-decree gate with c.1363's
  execution-prescription bar.
- Proved an issued decree can still be barred by the modeled prescription
  conditions, and that a current period leaves this local bar false. This is
  not a complete execution judgment.

### Verification

- `lake build CanonLaw.Stage7.ExecutionPrescriptionIntegration`: passed
  (9 jobs); registry regenerated with the exact c.1363/c.1651 bridge.


## Batch 27 ? Book VI/VII c.1342 procedure derivation

- Extended `CanonLaw.Stage7.PenalIntegration` to derive c.1342's
  `procedure1720Observed` input from the same matter's c.1720 decree gate.
- Proved a positive conditional route and a counterexample where c.1720 is
  ready but c.1342's independent just-reasons condition fails. The bridge
  decides no guilt, penalty, or legal sufficiency outside the modeled gates.
- Upgraded the c.1342/c.1720 dependency and documented the public gate API.

### Verification

- `lake build CanonLaw.Stage7.PenalIntegration`: passed (12 jobs).
- Registry regenerated with exact c.1342/c.1720 mappings.

## Batch 28 ? Book II/V finance officer authority

- Added `CanonLaw.Stage7.FinanceOfficerIntegration` for one finance officer,
  joining c.494 appointment/accounting predicates with c.1278 specified
  function delegation.
- Proved the positive appointment, delegation, and year-end accounting route.
  A counterexample keeps delegated functions distinct from expense authority,
  which still requires budget and legitimate authorization.

### Verification

- `lake build CanonLaw.Stage7.FinanceOfficerIntegration`: passed (9 jobs).
- Registry regenerated with the c.1278/c.494 candidate mapping.

## Batch 29 ? Book I/V autonomous foundation purpose

- Added `CanonLaw.Stage7.FoundationPurposeIntegration` for one proposed
  autonomous foundation, deriving c.1303's c.114-purpose input from the
  formalized c.114 ecclesial-purpose gate.
- Proved a conditional positive classification and a counterexample where
  competent erection alone cannot replace the ecclesial-purpose condition.
  Competent erection remains an explicit premise.

### Verification

- `lake build CanonLaw.Stage7.FoundationPurposeIntegration`: passed (9 jobs).
- Registry regenerated with the c.1303/c.114 candidate mapping.

## Batch 30 ? Book II/V layered alienation permissions

- Added `CanonLaw.Stage7.AlienationPermissionIntegration` for one goods
  transaction, composing c.1292's diocesan consent gate with c.638's institute
  alienation gate.
- Proved the joint permission route under explicit shared and additional
  conditions. A counterexample shows diocesan consent does not replace c.638's
  Holy See permission for special or above-limit goods.
- Upgraded the c.1292/c.638 candidate, preserving consent layers and avoiding
  any claim about transaction validity beyond the modeled gates.

### Verification

- `lake build CanonLaw.Stage7.AlienationPermissionIntegration`: passed (9 jobs).
- Registry regenerated with the exact c.1292/c.638 theorem mappings.

## Batch 19 ? Book II/V collection authorities

- Added `CanonLaw.Stage7.CollectionCompetenceIntegration` for seminary-tax
  competence under c.264 and church-collection competence/remittance under
  c.1266, with one ordinary and separate predicates.
- Proved positive combined authority and counterexamples showing neither
  competence implies the other's distinct conditions.

### Verification

- `lake build CanonLaw.Stage7.CollectionCompetenceIntegration`: passed (9 jobs).
- Registry regenerated with the c.264/c.1266 mappings and counterexamples.


## Batch 18 ? Book II/V pious-goods oversight

- Added `CanonLaw.Stage7.PiousGoodsIntegration` linking c.325 oversight to
  c.1301 execution and oversight for one pious donation or legacy.
- Proved the positive route and preserved ordinary executor competence when a
  contrary testamentary clause is present.

### Verification

- `lake build CanonLaw.Stage7.PiousGoodsIntegration`: passed (9 jobs).
- Registry regenerated with exact c.325/c.1301 theorem mappings.


## Batch 17 ? Book II/IV marriage-register exception

- Added `CanonLaw.Stage7.MarriageRegisterIntegration` linking c.535's status
  register entry with c.1133's special secret register for one marriage event.
- Proved secret-marriage and ordinary-marriage routes separately, preserving
  the confidentiality exception and register duties.

### Verification

- `lake build CanonLaw.Stage7.MarriageRegisterIntegration`: passed (9 jobs).
- Registry regenerated with positive and exception-route assertions.


## Batch 16 ? Book I/IV specified-faculty bridges

- Extended c.144 integration to its explicitly listed c.882 and c.883
  faculties. The c.882 bridge preserves its independent bishop route and the
  c.883 bridge preserves presbyter, action, and same-recipient conditions.
- Added positive and negative theorem cases, including a same-recipient
  counterexample. Both exact Stage 2 candidates now map to verified theorems.

### Verification

- `lake build CanonLaw.Stage7.SpecifiedFacultyIntegration`: passed (11 jobs).
- Registry regenerated with the c.144/c.882 and c.144/c.883 mappings.


## Batch 15 ? Book II/V pious-goods oversight and execution

- Added `CanonLaw.Stage7.PiousGoodsIntegration` for one pious donation or legacy,
  connecting c.325 oversight with c.1301 ordinary execution and oversight.
- Proved the positive execution route and that a contrary testamentary clause
  does not remove the modeled ordinary executor competence or oversight.
- Upgraded the c.325/c.1301 Stage 2 candidate.

### Verification

- `lake build CanonLaw.Stage7.PiousGoodsIntegration`: passed (9 jobs).
- Registry regenerated with the c.325/c.1301 mapping and counterexample checks.


## Batch 14 ? Book II/IV secret-marriage register exception

- Added `CanonLaw.Stage7.MarriageRegisterIntegration` for c.535's status-register
  duty and c.1133's special secret-register route for one marriage event.
- Proved the secret-marriage exception route and the ordinary-marriage route,
  preserving the distinction between ordinary status recording and the special
  secret archive.
- Upgraded the c.535/c.1133 Stage 2 candidate.

### Verification

- `lake build CanonLaw.Stage7.MarriageRegisterIntegration`: passed (9 jobs).
- Registry regenerated with positive and exception route regression assertions.


## Batch 13 ? Book I/IV specified confirmation and presbyter faculties

- Extended `SpecifiedFacultyIntegration` to c.882 and c.883, since c.144 names
  those faculties explicitly. The c.882 route retains priest/bishop gates; the
  c.883 route retains presbyter, action eligibility, and same-recipient facts.
- Added positive, negative, and recipient-mismatch theorems. Both c.144/c.882
  and c.144/c.883 Stage 2 candidates now have exact theorem mappings.

### Verification

- `lake build CanonLaw.Stage7.SpecifiedFacultyIntegration`: passed (11 jobs).
- Registry regenerated with both exact cross-book mappings.


## Batch 12 ? Book I/II ordinary classification and analogy

- Added `CanonLaw.Stage7.OrdinaryClassificationIntegration` for one identified
  Church jurisdiction, linking c.134's equivalent-head ordinary classification
  to c.368's particular-Church analogy.
- Proved the positive joint case and a counterexample where contrary
  indication blocks c.368's default analogy without erasing c.134's ordinary
  classification.
- Upgraded the c.134/c.368 candidate. Current registry totals are 28 integrated,
  983 partial, 2 blocked, and 78 external; cross-book totals are 18/170/2/68.

### Verification

- `lake build CanonLaw.Stage7.OrdinaryClassificationIntegration`: passed (9 jobs).
- Registry regenerated with the c.134/c.368 bridge and regression assertions.

## Batch 11 ? Book II/IV seminary confession exception

- Added `CanonLaw.Stage7.SeminaryConfessionIntegration`, linking c.262's
  rector-pastor route and c.985's resident-confession exception for one
  resident and confession event.
- Proved the c.985 exception blocks the rector route under the same explicit
  facts, and the positive rector route when those exception conditions fail.
  The exception remains distinct from the general seminary exemption.
- Upgraded the c.262/c.985 candidate with three theorem mappings. Current
  registry totals are 28 integrated, 983 partial, 2 blocked, and 78 external;
  cross-book totals are 17/171/2/68.

### Verification

- `lake build CanonLaw.Stage7.SeminaryConfessionIntegration`: passed (9 jobs).
- Registry regenerated with c.262/c.985 mappings; focused tests cover the
  exception and positive route.

## Batch 10 ? Book II/V parish goods administration

- Added `CanonLaw.Stage7.ParishGoodsIntegration` to link one parish pastor's
  Book II administration duty with Book V duties for the same administrator
  and parish goods, with office title, timing, and exemption facts explicit.
- Proved the positive administration and accountability route across cc.1282,
  1283, 1284, and 1287. Counterexamples show administration duty does not
  validate an extraordinary act lacking prior written faculty and does not
  supply written permission for public juridic-person litigation.
- Upgraded six c.532 cross-book dependency rows to cc.1281, 1282, 1283, 1284,
  1287, and 1288. Current overall registry counts are 26 integrated, 984
  partial, 2 blocked, and 79 external; cross-book counts are 16/171/2/69.

### Verification

- `lake build CanonLaw.Stage7.ParishGoodsIntegration`: passed (14 jobs).
- Registry regenerated with six new exact c.532 mappings; regression assertions
  cover the permission/validity distinctions and the counterexamples.

## Batch 1 — penal process and responsibility bridge; registry v1

- Added `CanonLaw.Stage7.PenalIntegration`, which binds the Book VI
  responsibility predicates and Book VII c.1720 procedure to one typed
  offender and offense event. The certainty-to-external-violation fact bridge
  remains explicit. The module distinguishes a necessary responsibility
  threshold, exemption, mitigation, automatic-penalty screening, and
  procedural readiness.
- Added a proved counterexample in which the same offense has a certain
  external violation and a procedurally ready extrajudicial route, but the
  Book VI grave-imputability condition fails. Added a distinct mitigation
  theorem showing that a mitigation finding blocks the automatic route.
- Added `tools/stage7_integration.py`, generated
  `integration-registry.json`, and documented the Stage 8 schema in
  `registry-schema.md`. Initial Batch 1 output held all 1,087 Stage 2
  candidates plus the Book VI/VII penal bridge (1,088 rows); it classified 11
  integrated, 998 blocked, and 79 external. Later bridge rows are recorded in
  Batch 2 and the current registry snapshot above.
- Public interface added: `CanonLaw.Stage7.PenalIntegration.PenalMatter`,
  `Canon1321NecessaryThreshold`, `Canon1323Exempt`, `Canon1324Mitigated`,
  `AutomaticPenaltyScreen`, and `Canon1720DecreeProcedureReady`; imported from
  the root `CanonLaw.lean`.

### Verification

- `python tools/stage7_integration.py`: passed; emitted 1,087 Stage 2 rows plus
  the Stage 7 native bridge (1,088 registry rows at the Batch 1 checkpoint).
- `lake env lean CanonLaw/Stage7/PenalIntegration.lean`: passed after correcting
  the conjunction projection found on the first targeted compile.
- `lake env lean CanonLaw.lean`: passed; the new public import resolves.
- `python -m unittest discover -s tests -p test_stage7_integration.py -v`:
  passed all 4 focused regression tests.
- Read the Stage 8 adapter contract; documented that its current reader still
  targets `results/unified_formalization_registry.json` and will need a path
  update to consume the new Stage 7 registry. This work left `research/`
  untouched; see `stage8-handoff.md`.
- Full build deferred pending coordination with the concurrent Stage 8 work.

## Batch 2 — Book IV and VII baptismal status / procedural standing

- Added `CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase`, which ties
  one `PhysicalPersonId` to an explicit baptism fact and the Book VII
  procedural status using a visible correspondence premise.
- Proved that for the same unbaptized person, the c.1476 judicial-action
  predicate remains true while the c.842 validity gate for another sacrament
  is false. A second theorem rejects contradictory status evidence. This
  preserves procedural capacity and sacramental validity as separate effects.
- Added the exact c.842/c.1476 bridge and the existing c.97/c.1323-1324 age
  boundary theorem to the machine-readable registry, and
  recorded the existing c.1728/c.1342 Stage 4 theorem that the Stage 2 scan
  missed. The dependency registry now covers 258 cross-book rows (191 unique
  canon pairs), with 4 integrated, 183 partial, 2 blocked, and 69 external
  cross-book rows.
- Public additions imported through `CanonLaw.lean`: `PersonBaptismCase`,
  `MayBringCanonicalAction`, and `OtherSacramentValidityGate`.

### Verification

- `lake env lean CanonLaw/Stage7/SacramentalProcedure.lean`: passed.
- `lake build CanonLaw.Stage7.SacramentalProcedure CanonLaw.Stage7.PenalIntegration`:
  passed (116 jobs); existing Stage 4 warnings only.
- `lake env lean CanonLaw.lean`: passed after both Stage 7 modules were built.
- `python tools/stage7_integration.py`: passed; emitted 1,091 dependency rows
  with 14 integrated, 996 partial, 2 blocked, and 79 external entries.
- Stage 7 registry regressions: all 5 passed after the final cross-book matrix
  and Stage 4 coverage summaries were added.
- `python -m pytest tests/book7_parallel/test_agent2_supplement.py -q`:
  passed all 4 existing Book VII / Book VI bridge checks.
- `python -m pytest tests/test_stage5_applicability_review.py -q`: passed all 5
  Stage 5 regressions; Stage 5 sources were not modified.

## Batch 3 — formalization-availability and unresolved-bridge audit

- Added exact module/declaration checks for every source rule and candidate
  target rule. The registry now distinguishes a formalized source/target pair
  with no linking theorem (`partial`) from a textual candidate with a missing
  endpoint (`blocked`) and an identifier-only guess (`external`).
- Identified 1,011 formalized-but-unbridged target relationships. This audit
  does not infer that any proposed relationship is legally correct; candidate
  links remain partial or external until a bridge theorem is justified.
- Added current source/target availability counts and the unbridged list to
  the Stage 8 registry contract.
- Recorded the Stage 2 Lean dependency audit (7,520 declarations and 3,520
  direct declaration edges). Its reported cross-canon edge count is zero, so
  Stage 7 treats it as a scanner limitation and retains the separate source
  reference/interactions inventories.
- `python tools/stage7_integration.py`: passed; regenerated all 1,091 rows,
  including 14 integrated, 996 partial, 2 blocked, and 79 external records.
- Stage 7 registry regressions: all 6 passed; the audit verifies target
  availability, the 1,011 unbridged-target list, and the Stage 2 scanner limit.

## Batch 4 â€” Book II/III administrator power and profession duty

- Added `CanonLaw.Stage7.AdministratorOfficeIntegration`, using the shared
  person, event, and instant carriers for a single diocesan-administrator
  case. The c.427 election/acceptance power gate remains distinct from the
  c.833 profession duty and its explicit before-assumption timeline evidence.
- Proved a positive timeline case, a missed-profession counterexample where
  the local c.427 power gate still passes, and a negative case where the
  profession duty alone does not supply legitimate election. The model makes
  no conclusion that a missed profession affects office validity or liceity.
- Added the exact c.427/c.833 Stage 2 candidate bridge and public interface
  names to the registry/root import; this upgrades that existing candidate
  to integrated rather than duplicating its row.

### Verification

- `lake build CanonLaw.Stage7.AdministratorOfficeIntegration CanonLaw.Stage7.PenalIntegration CanonLaw.Stage7.SacramentalProcedure`:
  passed (119 jobs); existing Stage 4 warnings only.
- `lake env lean CanonLaw.lean`: passed with all three Stage 7 modules imported.
- `python tools/stage7_integration.py`: passed; 1,091 rows, with 15 integrated,
  995 partial, 2 blocked, and 79 external.
- Stage 7 registry regressions: all 6 passed, including the c.427/c.833 pair.

## Batch 5 â€” Book V/VII contract norms and witness evidence

- Added `CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase`
  with one juridic party and dispute event. It composes c.1290's civil-contract
  norm-reception gate with c.1547's judge-directed witness-evidence route.
- Proved a positive route and a counterexample where a c.1290 canon-law
  exception blocks civil-norm reception while the independent c.1547 evidence
  route remains open; a converse counterexample shows norm reception does not
  supply judicial direction. No contract-validity or proof-sufficiency
  conclusion is inferred.
- Upgraded the existing c.1290/c.1547 Stage 2 candidate with two theorem
  mappings rather than duplicating the dependency row.

### Verification

- `lake build CanonLaw.Stage7.ContractEvidenceIntegration`: passed (9 jobs).
- `lake env lean CanonLaw.lean`: passed with the contract/evidence module.
- `python tools/stage7_integration.py`: passed; registry has 16 integrated,
  994 partial, 2 blocked, and 79 external dependency rows.
- Stage 7 registry regressions: all 6 passed, including the c.1290/c.1547
  bridge and status counts.

## Batch 6 â€” Book III/IV liturgical edition routes

- Added `CanonLaw.Stage7.LiturgicalEditionIntegration` for one identified
  liturgical edition. It composes the Book III c.826 reprint/scope gates with
  the Book IV c.838 translation-confirmation or adaptation-recognition route.
- Proved the positive translation route, that the local translation route
  requires Roman confirmation, an adaptation counterexample where recognition
  does not imply translation confirmation, and a negative adaptation route
  without Apostolic recognition.
- Upgraded the existing c.826/c.838 candidate to integrated. The bridge is
  source-witness-relative; Stage 5 has no c.838 version selector, so the
  registry retains that applicability dependency as external and makes no
  current-law claim.

### Verification

- `lake build CanonLaw.Stage7.LiturgicalEditionIntegration`: passed (9 jobs).
- `lake env lean CanonLaw.lean`: passed with the new public import.
- `python tools/stage7_integration.py`: passed; 1,091 rows, with 17 integrated,
  993 partial, 2 blocked, and 79 external.
- Stage 7 registry regressions: all 6 passed, including c.826/c.838 and the
  explicit Stage 5 version-scope check.

## Closure status

The seven-book Stage 7 pass is complete: all identified Stage 2 candidates,
Stage 4 coverage rows, existing cross-canon declarations, external legal
mentions, Stage 5 case-gated routes, and version-scoped gaps are represented
and classified in the registry. The implemented bridges include positive,
negative, exception, and counterexample cases across Books I, II, III, IV, V,
VI, and VII. Unproved candidate relationships remain `partial`, `blocked`, or
`external` by design; identifier and parser evidence alone never upgrades a
candidate. This is mathematical integration of current formalized predicates,
not certification of transcription, legal interpretation, or law in force.

Stage 8 follow-up is recorded in `stage8-handoff.md`: its adapter currently
reads the legacy results registry, so that workstream must adopt this registry
path/schema. The full repository `lake build` remains coordinated with the
concurrent Stage 8 work to avoid competing for shared build artifacts; targeted
builds, root import compilation, registry generation, and regressions are
recorded in the verification sections above.
