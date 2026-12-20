"""Prepare source and actual Lean evidence for the independent final sample."""
from __future__ import annotations

import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VALIDATION = HERE / "validation"


def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def main():
    manifest = load(VALIDATION / "sample-manifest.json")
    for relative, expected in manifest["input_sha256"].items():
        if hashlib.sha256((ROOT / relative).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Final audited input changed after sampling: {relative}")
    proofs = load(ROOT / "results/proof_dependencies.json")["declarations"]
    declarations = {row["name"]: row for row in proofs}
    short = defaultdict(list)
    for row in proofs:
        short[row["name"].rsplit(".", 1)[-1]].append(row)
    corpus = load(ROOT / "data/processed/reconciled-candidate-inventory.json")["canons"]
    archive = {(int(canon["id"]), clause["id"]): clause for canon in corpus for clause in canon["clauses"]}
    coverage = []
    for book in range(1, 8):
        relative = "review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json"
        for raw in load(ROOT / relative)["provisions"]:
            row = dict(raw, book=book)
            row["stable_id"] = raw.get("stable_id") or f"CIC:{raw['canon']}:{raw['clause']}@reconciled"
            if row["stable_id"].endswith("@reconciled"):
                archive_source = archive[(int(row["canon"]), row["clause"])]
                for field in ("latin_text", "english_text", "latin_source_span", "english_source_span",
                              "source_witness", "translation_witness", "raw_latin_text", "raw_source_witness",
                              "controlling_latin_text", "controlling_source_witness"):
                    if field not in row:
                        row[field] = archive_source.get(field)
            coverage.append(row)
    by_stable = {row["stable_id"]: row for row in coverage}
    by_canon = defaultdict(list)
    for row in coverage:
        by_canon[row["canon"]].append(row)
    nontextual_effects = {effect["id"]: effect for effect in load(ROOT / "data/amendments/nontextual_effects.json")["effects"]}

    def source(row):
        result = {field: row.get(field) for field in (
            "stable_id", "canon", "clause", "latin_text", "english_text", "version_track",
            "source_witness", "source_provenance", "translation_witness", "source_transcription_status",
            "english_language_status", "alignment_status", "translation_semantic_discrepancy",
            "latin_source_span", "english_source_span",
            "source_correction_id", "source_anomaly", "raw_latin_text", "raw_source_witness", "official_erratum_witness",
            "controlling_latin_text", "controlling_source_witness",
        )}
        effect_id = row.get("supplementary_authority_effect_id")
        if effect_id:
            result["supplementary_authority_source"] = nontextual_effects[effect_id]
            result["supplementary_authority_mapping_anchor"] = row.get("supplementary_authority_mapping_anchor") is True
        return result

    def exact_source(stable_id, canon, clause):
        if stable_id in by_stable:
            return source(by_stable[stable_id])
        matches = [row for row in by_canon[int(canon)] if row["clause"] == clause]
        if str(stable_id).endswith("@archive-unspanned"):
            matches = [row for row in matches if row.get("version_track") == "pinned_archive_page_witness"]
            if len(matches) == 1:
                return {**source(matches[0]), "source_alias": stable_id}
        return {"unresolved_source_identity": stable_id, "candidate_versions": [source(row) for row in matches]}

    def snippets(names, module=None):
        result = []
        for name in dict.fromkeys(names):
            candidates = [declarations[name]] if name in declarations else short[name.rsplit(".", 1)[-1]]
            if module:
                path = module if module.endswith(".lean") else module.replace(".", "/") + ".lean"
                matched = [row for row in candidates if row["file"] == path]
                candidates = matched or candidates
            if len(candidates) != 1:
                result.append({"unresolved_declaration": name, "candidates": [row["name"] for row in candidates]})
                continue
            row = candidates[0]
            lines = (ROOT / row["file"]).read_text(encoding="utf-8-sig").splitlines()
            begin = row["line"] - 1
            end = begin + 1
            while end < len(lines) and not re.match(
                r"^(?:@\[.*?\]\s*)?(?:noncomputable )?(?:def|theorem|lemma|structure|inductive|namespace|end)\b",
                lines[end],
            ):
                end += 1
            result.append({"name": row["name"], "file": row["file"], "line": row["line"],
                           "text": "\n".join(lines[begin:end]), "axiom_dependencies": row.get("axiom_dependencies")})
        return result

    stage5_records = {provision["stable_id"]: provision
                      for record in load(ROOT / "review/stage5/progress.json")["records"]
                      for provision in record["provisions"]}
    output = []
    for stage in (4, 5, 7, 8):
        block = manifest[f"stage{stage}"]
        rows = block["random"] + block["high_risk"] + block.get("recently_completed", {}).get("selected", [])
        for index, row in enumerate(rows, 1):
            packet = {"stage": stage, "index": index, "audit_id": row["audit_id"],
                      "stratum": row["selection_category"], "sample": row, "grade": None}
            if stage == 4:
                stable_id = row.get("stable_id") or str(row["audit_id"]).replace("@stage4-book1-coverage", "@reconciled")
                packet["source"] = exact_source(stable_id, row["canon"], row["clause"])
                packet["canon_context"] = [source(r) for r in by_canon[row["canon"]]]
                names = sum((row.get(field) or [] for field in (
                    "lean_declarations", "proved_theorem_declarations", "substantive_theorem_declarations")), [])
                packet["implementation"] = snippets(names, row.get("lean_module"))
                if row.get("supplementary_authority_mapping_anchor"):
                    packet["supplementary_implementation"] = snippets(row["supplementary_authority_declarations"], row.get("lean_module"))
            elif stage == 5:
                packet["source"] = exact_source(row["stable_id"], row["canon"], row["provision"])
                packet["canon_context"] = [source(r) for r in by_canon[row["canon"]]]
                packet["stage5_record"] = stage5_records[row["stable_id"]]
                packet["implementation"] = snippets(packet["stage5_record"].get("stage4_theorems") or [])
                supplemental = packet["stage5_record"].get("supplementary_authority") or {}
                if supplemental.get("mapping_anchor"):
                    packet["supplementary_implementation"] = snippets(supplemental["model_declarations"])
            elif stage == 7:
                packet["source"] = [source(r) for r in by_canon[row["source_canon"]]]
                packet["target"] = [source(r) for r in by_canon[row["target_canon"]]]
                packet["implementation"] = snippets(
                    [row["source_rule"]] + (row.get("declared_candidate_target_rules") or []) + (row.get("integrating_theorems") or []))
            else:
                packet["implementation"] = snippets([row["declaration"]])
            output.append(packet)
    assert len(output) == 390
    (VALIDATION / "assessment-packets.json").write_text(json.dumps(output, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("Prepared complete 390-item evidence packet; no automatic semantic grades.")


if __name__ == "__main__":
    main()
