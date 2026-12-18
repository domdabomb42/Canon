# Qualified review packet — canon 437 §3

**Status:** Codex source and formalization review completed with revision;
qualified canonical interpretation and legislative applicability **not
approved**. Reviewed 2026-12-17.

## Identified witnesses

- Local clause: `data/processed/reconciled-candidate-inventory.json`, canon
  437, `p3`. Latin text SHA-256:
  `eb0aa16fa9dffc27460b975d847833e23ca55150fa6e34fe936205c47d258576`.
- Locked Latin Book II page SHA-256:
  `be259afe3e25a6ec512eb88816a1adae496dccb7f03b176bde7f50c77951bdc0`.
  The local span `102016–102653` covers canon 437, not just §3.
- [Vatican Latin Book II](https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html),
  canon 437 §3: “Metropolita, si ad aliam sedem metropolitanam transferatur,
  novo indiget pallio.” The currently accessible Vatican page agrees with the
  local clause. The [1983 Acta Apostolicae Sedis text](https://press.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf#page=110)
  also has this wording.
- [Vatican English page](https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html)
  aligns with the same conditional sense. The repository still marks English
  language status `language_unverified` and alignment `unreviewed_same_id`;
  this packet does not change those source registry fields.
- The local corpus has `version_assessment: unreviewed` and no registered
  candidate amendment for canon 437. That is **not** a complete amendment or
  effective-date check. Do not infer law-in-force certification from it.

## Candidate under review

- [Qwen AST](../checkpoints/canon437-p3/ast.json)
- [Qwen-submitted Lean candidate](../checkpoints/canon437-p3/canon437-p3-agent.lean),
  SHA-256 `a37db17b0f00188320bc7416e957c894d601bc404701be504c20fa8f611e6d82`
- [Agent run record](../checkpoints/canon437-p3/agent-status.json)
- Lean compiled the candidate. `#print axioms` reported no dependencies for
  its `Facts` structure or rule definition. There is no theorem establishing
  the canon's legal truth; the file defines a source-scoped proposition.

The candidate's asserted *direction* is:

`metropolitan(p) ∧ transferredToAnotherMetropolitanSee(p) → needsNewPallium(p)`

The Latin `si` supports this direction. The file does not assert its converse,
that a pallium is unnecessary in every other circumstance, or that possessing
the previous pallium makes an act invalid.

## Preliminary semantic findings

1. **Direction provisionally aligned.** The same subject appears in the
   metropolitan, transfer and need predicates. This is a local rule shape,
   not a proof of its applicability to a real person.
2. **Actor and object identity remain abstract.** `Person : Type` does not
   connect a metropolitan to an office, an old or new metropolitan see, an
   ecclesiastical province, or a particular pallium. The name of the transfer
   predicate carries “another see,” but Lean cannot verify that relation.
3. **Time is absent.** The file cannot distinguish status before and after a
   particular transfer event or determine when the need arises.
4. **`indiget` needs a canonical reading.** The code records a need predicate;
   it does not decide whether this is a duty to request, a condition of use,
   an effect on governance, or some combination. Those conclusions are not
   present in §3 alone.
5. **Related canons need separate review.** Canon 435 ties the metropolitan
   office to a see. Canon 437 §§1–2 address requesting and using the pallium.
   Existing `CanonLaw/BookII/Canon437.lean` has a Boolean `newPalliumDuty`
   candidate with a different abstraction. No equivalence or cross-canon
   consistency claim has been established.
6. **Legislative applicability is open.** Matching the Vatican page and the
   1983 AAS wording does not establish a complete amendment history or
   effective-date status for the intended time and jurisdiction.

**Preliminary disposition:** Hold for revision and qualified canonical review.
Do not promote this candidate to accepted Stage 4 code yet. A revised model
should identify the metropolitan, transfer event, old/new metropolitan sees,
and pallium, with a supplied time/context, while preserving the one-way
conditional. It should avoid conclusions about invalidity or general pallium
use without separately sourced rules.

## Codex revision and disposition

The staged [reviewed Lean model](Canon437p3Reviewed.lean) now uses the
repository's `PhysicalPersonId`, `EventId`, and `Instant` types. A transfer
case records one person, event, origin see, destination see, occurrence time,
and evidence that the sees differ. The rule requires separately supplied
metropolitan and transfer facts, and concludes only a need for a new pallium
at the destination see and event time. The application theorem merely
instantiates a supplied rule; it does not prove the canon from the source.

**Codex decision:** Revise the Qwen candidate. This file is a more explicit
local proposition and is still staged outside the verified build. Neither
compilation nor axiom auditing certifies the source transcription, the
canonical reading of `indiget`, case facts, or current applicability. The
time of the need beyond the recorded event and the identity of a particular
pallium remain open. Promotion remains deferred pending qualified canonical
review and source-version assessment.

## Qualified reviewer decisions

Reviewer name and credentials: **pending**  
Review date and jurisdiction/time considered: **pending**  
Latin witness and amendment history confirmed: **pending**  
Meaning and direction of `si … indiget`: **pending**  
Required scope of see, transfer, pallium and time identities: **pending**  
Relation to canons 435 and 437 §§1–2: **pending**  
Decision (approve / revise / reject) and reasons: **pending**  
Legislative applicability certification, if separately undertaken: **pending**
