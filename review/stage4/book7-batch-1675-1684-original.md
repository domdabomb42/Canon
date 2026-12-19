# Book VII original 1983 AAS batch: cc.1675, 1677, 1684

Checkpoint: 2026-12-19.

## Scope and source recovery

Recovered and formalized six previously unstarted archived clause witnesses: c.1675 §§1–2, c.1677 §§3–4, and c.1684 §§1–2. The registered 2015 *Mitis Iudex* text remains separate; the current consolidated Vatican page was not used as the 1983 source for these historical clauses.

The source is the official AAS 75 (1983), pars II PDF, pinned at SHA-256 `85cd71a9fcf1086ec348e345201f2541cb47289ce5e7ff4a63b9da0b8a2543e3`. The six clause spans are page-anchored and hash-checked by `tools/book7_1983_aas_witnesses.py`. Pages 318–320 in the PDF (printed pp. 287–289) were visually compared; the c.1677 §3 line break across pages 318–319 was resolved from the image. All six rows keep English text unavailable and mark independent transcription review pending.

## Mathematical scope

- c.1675 §1: the original post-mortem challenge bar is conditioned on the prior non-challenge, challenge after death, and absence of a prejudicial-controversy exception.
- c.1675 §2: the pending-case death route points to c.1518 without importing or claiming the content of that referenced procedure.
- c.1677 §3: the original doubt formula records both the nullity question and the challenged ground(s).
- c.1677 §4: the original instruction-order gate preserves the ten-day wait and no-party-request condition.
- c.1684 §1: remarriage conditions include appellate confirmation, notification, and absence of either listed prohibition.
- c.1684 §2: c.1644 remains an explicit referenced procedure for decree and sentence confirmation routes.

These are conditional formal models, not findings about cases, legal advice, or claims about law currently in force.

## Checkpoint and targeted verification

- Book VII witnesses: 786/786 complete under the local substantive mapping gate; partial: 0; unstarted: 0.
- Substantive mapped theorem declarations: 1,057.
- `python tools/stage4_book7_coverage.py`: passed; the six archive spans resolve from the pinned AAS file and all declaration mappings are present.
- `lake build CanonLaw.BookVII.Canon1675 CanonLaw.BookVII.Canon1677 CanonLaw.BookVII.Canon1684`: passed.
- `python -m pytest -q tests/test_stage4_book7_inventory.py`: passed (5 tests).

No full repository build, proof dependency audit, full regression suite, or Stage 8 run was performed. Those remain deferred until substantive formalization across all books is complete.
