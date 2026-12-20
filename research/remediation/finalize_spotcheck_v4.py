"""Bind the final v4 audit to the remediation register without changing baseline scores."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
REGISTRY = ROOT / "research/remediation/registry.json"
V4 = ROOT / "research/spot-check-v4"


def read(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    registry = read(REGISTRY)
    manifest = read(V4 / "sample-manifest.json")
    summary = read(V4 / "summary.json")
    e2e = read(V4 / "end-to-end-results.json")

    if summary.get("sample_size") != 390 or summary.get("total_structural_failures") != 0:
        raise SystemExit("v4 audit is incomplete or contains structural failures")
    for stage, expected_n in (("4", 100), ("5", 60), ("7", 60), ("8", 60)):
        row = summary["stage_results"][stage]
        if row["random_n"] != expected_n or row["random_structural_failures"] != 0:
            raise SystemExit(f"v4 Stage {stage} random audit did not meet the expected design")
    new = e2e["new_scenarios"]
    if not (new["run"] == new["handoff_executed"] ==
            new["source_condition_links_complete"] ==
            new["conditional_reasoning_checks_matched"] == 20):
        raise SystemExit("v4 end-to-end scenarios are incomplete or contain a failed check")
    if e2e.get("legal_conclusions") != 0:
        raise SystemExit("unexpected legal conclusions in synthetic E2E output")
    stage7 = summary["stage7_full_registry_consistency"]
    if stage7["registry_rows"] != 1091 or stage7["structural_mismatches"] != 0:
        raise SystemExit("full Stage 7 registry consistency audit failed")

    baseline_paths = (
        "research/spot-check/sample-manifest.json",
        "research/spot-check/summary.json",
        "research/spot-check/report.md",
        "research/spot-check/findings.csv",
        "research/spot-check/stage4-results.json",
        "research/spot-check/stage5-results.json",
        "research/spot-check/stage7-results.json",
        "research/spot-check/stage8-results.json",
        "research/spot-check/end-to-end-results.json",
    )
    hashes = manifest["input_sha256"]
    for rel in baseline_paths:
        if hashes.get(rel) != sha(ROOT / rel):
            raise SystemExit(f"immutable baseline artifact changed or is not bound: {rel}")

    evidence = {
        "ST4-028": "The v4 random/targeted sample has zero detectable source-span or theorem-link structural failures. Declaration provenance is regenerated and compiled; semantic adequacy and qualified canonical interpretation are not certified.",
        "ST4-030": "The c.877 §2 source now uses the pinned 1983 AAS witness and its archive splice is recorded. The v4 sample detected no source/link structural failures; independent transcription and canonical interpretation remain pending.",
        "ST5-001": "The Latin-first fallback and fail-closed regression suite passes; the fresh v4 Stage 5 sample detected zero source/applicability-gate structural failures. The 3,770-provision legal applicability/effective-date gate still issues zero certifications.",
        "ST5-002": "The c.1685 pairing is bound to the revised English witness and hash. The fresh v4 sample has no structural witness failures; translation alignment, legislative history, and law-in-force remain uncertified.",
        "ST7": "All 1,091 Stage 7 dependency rows were checked against Stage 8 endpoints/certificates with zero status/certificate mismatches. The 390-item sample had zero detectable Stage 7 structural failures. One existential endpoint remains an explicit Stage 8 abstention.",
        "ST8": "The fresh v4 Stage 8 sample had zero detectable certificate/solver structural failures. Current mapping has 7,354 kernel-verified correspondence certificates and 313 explicit abstentions; abstract correspondence does not certify source meaning.",
        "E2E-001": "Twenty new synthetic Stage 7-to-Stage 8 scenarios executed; all 20 handoffs, exact source-condition link checks, and declared abstract reasoning checks passed. Legal conclusions emitted: zero.",
    }
    statuses = {
        "ST4-028": "postremediation_structural_sample_clear_semantic_review_open",
        "ST4-030": "source_witness_corrected_independent_transcription_review_open",
        "ST5-001": "fail_closed_patch_and_sample_verified_legal_applicability_open",
        "ST5-002": "translation_pairing_corrected_alignment_and_history_review_open",
        "ST7-001": "full_registry_certificate_consistency_verified_legal_relationships_open",
        "ST7-002": "identity_and_endpoint_gates_verified_source_meaning_open",
        "ST7-003": "conditional_identity_proofs_verified_cross_canon_review_open",
        "ST8-001": "mapping_certificates_and_solver_sweep_verified_semantics_limited",
        "ST8-002": "opaque_atoms_preserved_and_verified_external_facts_unasserted",
        "ST8-003": "exact_correspondence_proofs_verified_unsupported_fragment_abstains",
        "ST8-004": "scenario_sweep_passed_abstract_reasoning_only",
        "E2E-001": "twenty_new_handoffs_and_reasoning_checks_passed_legal_conclusions_withheld",
    }
    for finding in registry.get("systematic_findings", []):
        fid = finding.get("finding_id")
        if fid in statuses:
            finding["disposition_status"] = statuses[fid]
            finding["remediation_evidence"] = evidence["ST7" if fid.startswith("ST7-") else
                "ST8" if fid.startswith("ST8-") else fid]

    baseline_score_items = [
        {key: item.get(key) for key in ("registry_id", "stage", "category", "sample_id", "baseline_score")}
        for item in registry["items"]
    ]
    registry["completed_postremediation_audit"] = {
        "audit_id": manifest["audit_id"],
        "manifest": "research/spot-check-v4/sample-manifest.json",
        "report": "research/spot-check-v4/report.md",
        "summary": "research/spot-check-v4/summary.json",
        "item_assessments": "research/spot-check-v4/item-assessments.json",
        "e2e_results": "research/spot-check-v4/end-to-end-results.json",
        "seed": manifest["seed"],
        "sample_size": summary["sample_size"],
        "sample_allocation": summary["category_counts"],
        "eligible_uninspected_populations": {
            str(stage): row["eligible_uninspected_population_N"]
            for stage, row in summary["stage_results"].items()
        },
        "structural_failures": {
            str(stage): row["random_structural_failures"]
            for stage, row in summary["stage_results"].items()
        },
        "confidence_intervals": {
            str(stage): row["confidence_interval_95_exact_hypergeometric"]
            for stage, row in summary["stage_results"].items()
        },
        "confidence_interval_scope": summary["audit_scope_limit"],
        "stage7_full_registry_consistency": stage7,
        "stage8_pipeline": summary["pipeline_status"],
        "fresh_e2e_scenarios": {
            key: value for key, value in new.items()
            if key not in ("records",)
        },
        "legal_certifications": summary["pipeline_status"]["stage5_legal_certifications"],
        "legal_conclusions": e2e["legal_conclusions"],
        "baseline_immutable": True,
        "baseline_sha256": {rel: hashes[rel] for rel in baseline_paths},
        "baseline_scores_preserved": True,
        "baseline_score_item_count": len(baseline_score_items),
        "source_first_metadata_counts": summary["source_first_metadata_counts"],
    }
    registry["postremediation_recommendations"] = [
        "Complete independent transcription review for OCR-derived and anomalous source spans, including the 1983 AAS Book VI witnesses; the corrected source hashes do not certify transcription.",
        "Keep Stage 5 fail-closed until per-provision legislative history, effective dates, translation alignment, and applicability evidence are checked; current legal certifications remain zero.",
        "Extend exact source-clause support for Stage 7 partial and external dependency rows; preserve the one explicit Stage 8 existential abstention.",
        "Complete source/version and English-language status review for sampled records still marked unverified or unavailable; do not infer a missing translation from absent metadata.",
        "Keep Book VI inventory-snapshot and complete historical OCR-collation flags explicit while its 462 clause witnesses and 573 substantive mapped theorems remain mechanically complete.",
    ]
    counts = {}
    for item in registry["items"]:
        status = item.get("disposition_status", "unset")
        counts[status] = counts.get(status, 0) + 1
    registry["counts"]["by_disposition_status_after_postremediation_review"] = counts
    REGISTRY.write_text(json.dumps(registry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"audit_id": manifest["audit_id"], "sample_size": summary["sample_size"],
                      "structural_failures": summary["total_structural_failures"],
                      "baseline_score_items_preserved": len(baseline_score_items),
                      "baseline_files_verified": len(baseline_paths),
                      "e2e_scenarios": new["run"], "registry": REGISTRY.relative_to(ROOT).as_posix()},
                     indent=2))


if __name__ == "__main__":
    main()
