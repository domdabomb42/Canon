# Stage 4 final seven-book assessment

Updated: 2026-12-18

The local reports contain 3798 versioned clause witnesses. Their tracked statuses classify 2705 as complete and 1093 as partial or unstarted. The rubrics differ by book, so this total is not a single legally certified coverage percentage.

| Book | Versioned witnesses | Tracked complete | Complete with theorem mapping | Partial | Unstarted | Blocked overlay | Exact local source hashes/spans | Mapped theorems present in Lean | Explicit substantive theorem names | Complete rows missing mappings |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| I | 367 | 366 | 343 | 1 | 0 | 367 | 367 | 805 | 0 | 23 |
| II | 1107 | 1082 | 1082 | 1 | 24 | 25 | 1106 | 978 | 0 | 0 |
| III | 155 | 155 | 155 | 0 | 0 | 0 | 153 | 135 | 0 | 0 |
| IV | 741 | 576 | 576 | 9 | 156 | 165 | 732 | 1041 | 575 | 0 |
| V | 120 | 120 | 120 | 0 | 0 | 8 | 120 | 160 | 123 | 0 |
| VI | 522 | 239 | 239 | 13 | 270 | 283 | 522 | 290 | 245 | 0 |
| VII | 786 | 167 | 167 | 0 | 619 | 619 | 777 | 194 | 194 | 0 |

## Reconciled status

- Book I-II completion numbers use their local relative-to-witness rubric. Book III reports all archive and registered witnesses complete, but its report does not assert source or law-in-force certification. These figures must not be presented as a uniform depth of substantive formalization.
- Book IV and Book VI explicitly report substantive theorem mappings. Book V reports 120 complete witnesses under its local rubric. Book VII has 786 versioned witnesses: 727 archive clauses and 59 registered 2015 replacement clauses. It has 159 complete archive clauses and 8 complete replacement clauses, with 0 partial and 619 unstarted witnesses.
- Book VII has 9 archive labels without a unique exact span. Registered marriage-process witnesses are separately hash-checked and dated 8 December 2015; only 8 currently have version-specific substantive theorem mappings.
- Partial means a mapped theorem exists but the local book rubric does not mark the witness complete. Unstarted means no mapped theorem declaration was found. The blocked overlay counts witnesses with a blocker or missing source witness and can overlap partial/unstarted counts.
- After checking mapped identifiers against theorem/lemma declarations in the current source tree, 2682 tracked-complete rows have an existing theorem mapping; the Book I report has 23 tracked-complete rows whose mapped names did not resolve as theorems. The mapping audit does not independently upgrade theorem quality or legal interpretation.

## Cross-book integration and verification

- Existing shared models available for reuse include core persons, offices, governance/jurisdiction, juridic acts, time, typed evidence, matrimonial law, and penal law. The new Book VII framework separates procedural validity, evidentiary sufficiency, substantive correctness, and actual recorded decisions.
- The Book VII transition framework proves competence and petition prerequisites for admission, timeliness and appeal availability for appeal, evidence before closing instruction, and finality before execution. It models one ordinary path; special matrimonial, penal, administrative-recourse, and pastor-removal paths still need their own clause-specific links.
- Full `lake build` and `tools/audit.py` passed. Book VII inventory regression tests passed. The full regression suite result is recorded in the Book VII progress report.

## Prioritized unfinished work

1. Resolve the 9 archive clause spans against pinned source structure without synthetic offsets.
2. Build a version-specific matrimonial nullity process for each registered 2015 witness, including jurisdiction, briefer process, appeal, and finality, while preserving the historical archive track.
3. Formalize contentious-trial prerequisites, citation/notification, evidence and proof standards, judgments, nullity, and appeal deadlines at clause granularity.
4. Integrate penal proceedings with Book VI liability and penalty models, preserving the distinction between process and culpability.
5. Formalize administrative recourse and pastor removal/transfer with versioned deadlines and competence gates.
6. Review source transcription, translation alignment, amendment history, and legal interpretations with qualified canonical review.
