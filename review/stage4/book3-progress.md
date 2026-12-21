# Stage 4D Book III progress

Updated: 2026-12-19

## Completed dependency-aware batches

- Canons 747–780: teaching authority, assent, preaching permissions, homily, catechesis, and pastoral responsibilities.
- Canons 781–792: missionary direction, sending, catechist formation, catechumenate, diocesan duties, and conference pastoral reception works.
- Canons 793–821: parental rights, Catholic schools, religious instruction, university governance, and ecclesiastical higher education.
- Canons 822–833: communications oversight, publication and re-edition gates, censor review, and profession of faith with office-specific venues.

Each batch received a targeted Lean build. The c.826 §1 cross-reference is an explicit input contract for applicable c.838 prescriptions; the model does not infer their content.

## Clause coverage

- Canons in scope: 87 (747–833).
- Pinned archive clause witnesses: 153.
- Separately retained 1998 canon 750 amendment witnesses: 2.
- Separately retained 2022 canon 775 amendment witness: 1, with a distinct confirmation model and hash-verified registered Latin slice. The archive approval model remains separate.
- Total versioned clause witnesses: 156.
- Mathematical coverage relative to the identified witness text: 156/156 (100.0%).
- Partial mathematical witnesses: 0.
- Stage 4 module theorem declarations: 271.
- Distinct mapped theorem declarations: 254.

The coverage figure counts only witnesses mapped to a typed model and at least one elaborated theorem declaration. It does not count legal or source certification.

## Verification state

Each archive clause span is located uniquely in pinned local source bytes; source and clause text hashes are recorded. Registered c.750 amendment slices and reconstructed Latin/English texts are hash checked. `snapshot_verified` remains false because the source lock records cached bytes with original download times unknown.

- Full `lake build`: passed.
- Proof-dependency audit: passed (21330 declarations, 9850 theorems, 0 violations).
- Full regression results are recorded in `review/stage4/final-completion-progress.md`.

## Open certification work

See `book3-blockers.json`. The c.750 effective date and law-in-force status remain uncertified; archive consolidation history and English translation alignment remain unreviewed. The c.826 model leaves c.838 prescriptions as an explicit input rather than inferring their content.
