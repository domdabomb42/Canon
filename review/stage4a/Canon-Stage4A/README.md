# LeanCanon Stage 4A starter package

No production Lean files or GitHub files changed. No Codex used. The GitHub snapshot contained the Stage 1 and 2 inventory, but the accepted Stage 3 files were not pushed. The Python package is tested with synthetic fixtures only, not your private local corpus or the accepted Lean toolchain. The full Stage 4A design is in `IMPLEMENTATION.md`.

## Install locally

Unzip to your local repository as `review/stage4a/` (or place anywhere outside the production tree). From the repository root in PowerShell:

```powershell
python -m pip install -r review/stage4a/requirements.txt
python -m unittest discover -s review/stage4a -p 'test_*.py' -v
python review/stage4a/stage4a.py --repo . inventory --out review/stage4a/work/inventory
```

`triage.json` contains an initial **non-authoritative** route and flags for all 4,135 candidates, not complete legal classifications. `summary.json` reports actual local counts. The source inventory is cross-checked against `review/rules.tsv`. Do not edit either input if a mismatch is reported; check that the checkout is the accepted snapshot.

Your local Stage 3 contract and ignored, reconstructed source corpus must already exist. Use the existing source pipeline to reconstruct pinned data as needed. Do not conduct a new Stage 3 audit. Batch generation verifies raw page/instrument hashes against the existing locks and matches local candidate source hashes; the source pipeline remains responsible for exact raw-to-processed collation. Never publish private research packets; consult the repository COPYRIGHT.md for source-text conditions.

```powershell
python review/stage4a/stage4a.py --repo . batch --start 97 --end 99 --size 3 --out review/stage4a/work/packets
```

Upload the resulting private batch packet (subject to source usage permissions), the actual Stage 3 entry contract, taxonomy, schema, and current symbols registry to regular ChatGPT. Use `CHATGPT-PROMPT.md`. Each witness includes a precomputed `anchor`; ChatGPT can copy it exactly. The `missing_candidate_witness_hashes` list is a review queue, not permission to substitute text. Save draft IR and sidecars privately. The sidecar formats are described in the prompt; automated sidecar checking and completeness review are not included in this starter.

Copy `symbols.example.json` to `work/symbols.json`, fill it from the accepted local contract, and explicitly review exact typed bindings. The included names are unbound examples, not verified Stage 3 identifiers. Put the SHA-256 of the local contract in `contract_sha256` and fill `imports`, `lean_sorts`, and individual approved symbol records only after inspection. PowerShell:

```powershell
(Get-FileHash review/stage3/stage4-entry-contract.md -Algorithm SHA256).Hash.ToLower()
python review/stage4a/stage4a.py --repo . validate --ir review/stage4a/work/ir.json --symbols review/stage4a/work/symbols.json --out review/stage4a/work/receipt.json
```

Draft records validate structurally but do not qualify for rendering. The validator checks source spans, types, review flags, contract hash and dependency targets; it does not verify the law, semantic exhaustiveness, binding signature in Lean, or authenticity of human attestations. Keep `work/` local. A missing or failed check must be resolved, not bypassed. `template_candidates_for_lean_review` is merely a shortlist. Only after actual review, use the optional staging renderer:

```powershell
python review/stage4a/render.py --repo . --ir review/stage4a/work/ir.json --symbols review/stage4a/work/symbols.json --receipt review/stage4a/work/receipt.json --out review/stage4a/work/Stage4Pilot.lean
```

It refuses the production `CanonLaw/` directory and existing outputs, and only emits reviewed direct formulas (not axioms or theorems). It has not been tested in Lean. The receipt must be generated locally, not hand-edited. Do not import the staging file into production without Lean review. For the remaining actual implementation, paste `CODEX-PROMPT.md` into Codex after reviewing the 97–99 pilot IR; no need to use Codex for inventory, batching, or ordinary semantic classification.

## Package files

- `IMPLEMENTATION.md`: repository-grounded design, legal/math taxonomy, IR contract, Book I order, verification plan.
- `taxonomy.json`: 32 legal classes, route defaults and ordered Book I ranges.
- `rule.schema.json`: generated recursive JSON Schema (Draft 2020-12).
- `build_schema.py`: regenerate schema from taxonomy.
- `stage4a.py`: read-only inventory, source batch construction, typed validation/coverage receipt.
- `symbols.example.json`: deliberately unbound symbol registry examples.
- `render.py`: restricted staging proposition emitter.
- `test_stage4a.py`: synthetic tests (5 passing).
- `CHATGPT-PROMPT.md`, `CODEX-PROMPT.md`: reusable prompts.

Decisions: five-canon default batches, 97–99 first pilot, proposition-only initial emitter and deliberate deferral of full legal applicability. These are proposed choices, not decisions mandated by the Stage 3 contract. No legal certification, accepted local contract verification, actual full corpus processing or Lean compilation has been performed here.
