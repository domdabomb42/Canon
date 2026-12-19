# Post-remediation screening sample (not the final estimate)

Created from current inventories with seed `20261220` using
`fresh_sample.py`. The manifest records the repository head, worktree status,
input hashes, selected IDs, population definitions, and strata. It was drawn
before this screening uncovered additional Stage 4 defects. To avoid using an
adaptively remediated sample as an unbiased final estimate, this manifest is a
repair-screening record only. After upstream repair and regeneration finish,
draw a new independent 390-item sample with seed `20261221` and report its
results separately. The seed-42 baseline under `research/spot-check/` remains
unchanged.

The first 20 Stage 4 random records were reviewed source-first from their
pinned Latin spans before reading the linked Lean declarations. For c.1312 §1,
the inventory excerpt held only the introductory words before a colon; the
pinned original 1983 AAS PDF page was then extracted directly and showed the
two enumerated penalty classes. No English translation is supplied for that
1983 witness.

## Screening findings and targeted repairs

| Stable sample ID | Score before repair | Source requirement and observed defect | Repair and verification |
|---|---|---|---|
| `CIC:392:p2@archive-be259afe3e25` | MAJOR | c.392 §2 requires the bishop to be vigilant so abuses do not enter discipline. The model required `abusesPrevented`, which makes successful prevention a condition of compliance. | Model vigilance as the duty; keep prevention outcome separate. Targeted Lean build passed. |
| `CIC:298:p2@archive-be259afe3e25` | MAJOR | c.298 §2 especially recommends associations erected, praised, or commended by competent ecclesiastical authority. The model carried only a generic recommendation proposition and did not require this status for the specially favored class. | Added separate authority/status predicates and a conjunctive preferred-association model. Targeted Lean build passed. |
| `CIC:312:p2@archive-be259afe3e25` | MAJOR | c.312 §2 says prior written consent for an institute house also suffices for its own association in that same house or attached church. The model required separate association consent in every case. | Added the three narrow exception premises and a source-linked disjunction. Positive exception and missing-consent cases compile. |
| `CIC:383:p1@archive-be259afe3e25` | MAJOR | c.383 §1 includes both those whose life conditions limit ordinary pastoral care and those who have left religious practice. The second category was absent. | Added an independent condition and consequence for the second category; coverage now maps its theorem. Targeted Lean build passed. |
| `CIC:272:main@archive-be259afe3e25` | MAJOR | c.272 covers grants of excardination, incardination, and permission to migrate. The model omitted excardination. | Split the three actions and gate all on the one-year vacancy plus consultors' consent; fixture covers each action. Targeted Lean build passed. |
| `CIC:616:p2@archive-be259afe3e25` | MAJOR | c.616 §2 reserves both suppression of an institute's only house and disposition of its goods to the Apostolic See. The model represented suppression only. | Added the goods disposition consequence and direct theorem mapping. Targeted Lean build passed. |

The targeted Book II coverage builder regenerated after these changes:
1,127/1,127 clause rows remain marked complete under its current coverage
criteria. The count is a linkage/coverage measure; it is not a new semantic
correctness estimate. The targeted fixture and Book II inventory suite passed
(13 tests total, including the fixture compiler test).

## Other observations to resolve before the final sample

- c.1445 §1(i)(1) currently links to a theorem that enumerates the full §1
  competence set. Verify whether clause-level coverage is broader than the
  sampled subclause and repair its declaration link if confirmed.
- c.1174 §2's linked theorem returns its norm premise unchanged. Treat this as
  an assumed source predicate, not independent proof of its content; review the
  coverage builder's proof-quality claim before reporting it as complete.
- c.1312 §1's inventory row text contains only the lead-in even though the
  pinned page contains the enumeration. Verify and repair the clause excerpt
  provenance if the current witness record does not include the complete
  source span.
- The sample also highlighted possible source-scope questions at cc.298 and
  392; no law-in-force or qualified interpretive claim is made here.

These observations are not scored into the final random-sample rates. All
proposed repairs must be tested and regenerated before the final sample is
selected.
