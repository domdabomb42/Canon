"""Independently compare sampled Stage 8 solver formulas with Lean text."""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VALIDATION = HERE / "validation"
PARSER = HERE.parent / "semantic-post-remediation/mapping_semantics.py"


def main():
    sample_path = VALIDATION / "sample-manifest.json"
    sample = json.loads(sample_path.read_text(encoding="utf-8"))
    rows = sample["stage8"]["random"] + sample["stage8"]["high_risk"]
    assert len(rows) == 80
    mapping_path = ROOT / "research/stage8/results/definition-mappings.json"
    expected_hash = sample["input_sha256"][mapping_path.relative_to(ROOT).as_posix()]
    if hashlib.sha256(mapping_path.read_bytes()).hexdigest() != expected_hash:
        raise ValueError("The Stage 8 mapping frame has changed since sample selection")
    current = {row["mapping_id"]: row for row in json.loads(mapping_path.read_text(encoding="utf-8"))["definition_mappings"]}
    spec = importlib.util.spec_from_file_location("independent_lean_text_parser", PARSER)
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    results = []
    for sample_row in rows:
        mapping = current[sample_row["mapping_id"]]
        try:
            comparison = parser.check(mapping)
        except (ValueError, KeyError, AssertionError, IndexError, TypeError) as error:
            comparison = {"status": "unsupported", "reason": str(error)}
        # A parser-equivalence result certifies only the interpreted outer
        # formula. Source/provenance/opaque-leaf adequacy needs individual review.
        results.append({
            "audit_id": sample_row["audit_id"], "selection_category": sample_row["selection_category"],
            "declaration": mapping["declaration"], "source": mapping["source"],
            "provision_refs": mapping.get("provision_refs", []),
            "proof_correspondence": mapping.get("proof_correspondence"),
            "semantic_comparison": comparison, "grade": None,
        })
    (VALIDATION / "stage8-independent-formula-checks.json").write_text(
        json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {len(results)} formulas. Individual provenance and final severity decisions remain pending.")


if __name__ == "__main__":
    main()
