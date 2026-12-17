# Stage 3F foundation integration

`CanonLaw/Core/FoundationAdapters.lean` imports the Stage 3E ontology and existing foundations. It is imported by `CanonLaw.lean` after `Core.Standards`, leaving ontology modules independent of particular canons and review exercises. No production type or generated candidate rule was changed.

## Adapters and proofs

Physical-person conversion and both round trips remain in `Core.Identity`. New juridic-person conversion has both round trips and injectivity. Canon 4's physical and juridic `Holder` is isomorphic to `SubjectId`; this converts holder identity only, not title contents or protection. Office, jurisdiction, and juridic-act keys have lossless wrappers; office injectivity is proved. `roleAt` and `holdsLegacyOffice` read specified relations from a caller-supplied `FactualModel` at a specified instant. The cleric and office compatibility theorems unfold these readings; neither proves competence or legal status from a bare role assignment.

`major`, `minor`, and `infant` directly reuse `BookI.Preliminary` on an `Age` whose completed years are supplied. Majority complements minority. `Review.Foundations.statusOf` agrees on its adult and actual-infant fields. Assimilation to infancy and responsibility remain separate. `kinshipMeasure` directly reuses `BookI.Kinship.measure` on a supplied line. `blood_degree_conditional` explicitly requires correspondence between a line-kind-aware genealogy and `FactualModel.relatedByBlood`, which stores only degree. `affinity_conditional` exposes the existing affinity definition with marriage evaluated at a supplied instant; it makes no assertion that a marriage is valid.

`LocalJudgments.Evidence` is bijective with `Option Bool`: true and false are established classifications, while unknown is `none`. Round trips, unknown preservation, and unknown under local negation are proved. This is a local classification adapter only. It does not create an objective proposition, provenance, a finding, or a legal judgment from evidence. The Stage 3E conflicting-evidence example remains unchanged.

`canon4Protected` reuses the existing `Canon4.isProtected` predicate on a supplied `Reading` and fully adjudicated `Facts`; its compatibility theorem is definitional. Canon 4 rights and privileges are legally distinct routes and are not equated. `CanonRef` converts to `ProvisionId` only with a supplied `CodeId`; projection, round trip, and fixed-code injectivity are proved. `Versions.Version.key` projects into `VersionId` with a supplied provision, but effective dates and supersession remain recorded metadata and the key projection is not claimed to be injective.

The machine-readable classification and reasons for each component are in `foundation-integration-registry.json`.

## Architectural limits

Legacy `TimeInterval` stores optional strings, so an interval conversion awaits a reviewed calendar and parsing convention. `FactualModel.relatedByBlood` lacks line kind; degree equality alone cannot establish the existing kinship relation. Existing `Role` labels such as bishop, ordinary, and pastor need office or legal status premises. Jurisdiction identity does not confer authority. `LocalJudgments.ActJudgment` keeps validity and liceity separate and has no Stage 4 inference bridge. Canon 4's Boolean facts require adjudication and a selected reading. `Review.OfficeAndCapacity` models legal effects, so it is deferred rather than treated as raw fact. `Versions.Version`, `WitnessMeta`, and `Amendment` do not yet provide verified correspondences for legislative instrument or textual witness identities. No law-in-force inference is made.

## Verification

`lake build` passed (1,788 jobs). `python -X utf8 tools/audit.py` passed with 7,583 declarations, 3,288 theorems, zero violations, and a successful Lean inspection. `python -X utf8 -m unittest discover -s tests -v` passed all 58 tests. The generated `review/semantic-index.json` still contains 4,135 candidate rules across 1,746 records, and Git reports no changes under `CanonLaw/BookI` through `CanonLaw/BookVII`. Logs are in `verification-logs/stage3f-*.log`. Kernel proofs verify the adapter mathematics, not source transcription, historical applicability, or a legal interpretation.
