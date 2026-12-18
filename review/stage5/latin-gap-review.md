# Latin clause-span follow-up for whole-corpus analysis

Retain the following 19 historical provision-span findings when reconciling the
full corpus. Nine Book IV labels now have exact spans in the current Stage 4
coverage (1047, 1071, 1202, and both paragraphs in each of 1176, 1177, 1183).
Ten labels remain open in the current Step 5 tracker: canon 604 paragraph 3
in the archive and nine Book VII labels. These findings concern exact
label-to-Latin spans; they are not proof that no Latin text exists.
Focused merged Book VII tests recover unique hash-checked spans for 1572 no. 4,
1622 no. 6, and 1641 no. 4; those three still need to be reconciled into the
central Stage 4 coverage output. The six legacy subdivision labels remain
source-blocked there.
The individual machine-readable findings and primary-source URLs are in
`review/stage5/progress.json` under `latin_gap_review`.

| Cause | Provision labels | Required follow-up |
|---|---|---|
| 2022 addition absent from the archived Code page | 604 §3 | Use the separately registered Latin *Competentias quasdam decernere* witness. Keep its version and effective-date provenance; do not assign an archive span. |
| Number printed without the usual `°` marker; parser joined it to the previous item | 1047 §2 no. 3; 1071 §1 no. 7; 1202 no. 4; 1572 no. 4; 1622 no. 6; 1641 no. 4 | Review the punctuation and boundaries against the pinned Latin page before splitting a clause. Retain the original bytes, source hash, and old parser result. |
| Latin and English web pages divide the funeral text differently | 1176 §§2–3; 1177 §§2–3; 1183 §§2–3 | Keep the language-specific structures separate. Do not assert paragraph correspondence until the authoritative Latin subdivision is independently established. |
| Legacy candidate subdivisions absent from the 2015 replacement | 1675 §§1–2; 1677 §§3–4; 1684 §§1–2 | Check the historical version to which each label belonged. The Latin *Mitis Iudex* replacement has a different structure; do not map these labels to its wording or treat them as current. |

Primary witnesses: [Book II Latin](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html), [Book IV Latin](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html), [Book VII Latin](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html), [*Competentias quasdam decernere* Latin](https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html), and [*Mitis Iudex Dominus Iesus* Latin](https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html).

For each future correction, record the source URL and hash, exact text span,
version identity, paragraph or item boundary evidence, translation status, and
effective-date basis. Regenerate derived inventories from `tools/` after any
source or parser change, rerun the build and audits, and retain unresolved
cases rather than filling a gap by inference. Finding a matching passage does
not by itself certify legislative applicability or legal interpretation.
