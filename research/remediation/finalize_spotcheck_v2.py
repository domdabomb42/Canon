"""Record the completed v2 audit and verified remediation state in the registry."""

from __future__ import annotations

import csv
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
REGISTRY = ROOT / "research/remediation/registry.json"
CSV_PATH = ROOT / "research/remediation/registry.csv"


def main() -> None:
    registry = json.loads(REGISTRY.read_text(encoding="utf-8"))
    evidence = {
        "stage4_source_identity": (
            "The c.877 §2 witness now points to the pinned 1983 AAS PDF (SHA-256 "
            "85cd71a9fcf1086ec348e345201f2541cb47289ce5e7ff4a63b9da0b8a2543e3), "
            "with exact clause span/hash recorded in regenerated Book IV and Stage 5 data. "
            "Independent transcription and canonical review remain pending."
        ),
        "stage5_fallback": (
            "The Latin-only gate and fail-closed fallback regressions pass (9 Stage 5 tests). "
            "The prior sampled rows were excluded from the fresh probability sample, so this "
            "is targeted regression evidence, not a fresh independent semantic pass."
        ),
        "stage5_translation": (
            "The c.1685 English pairing was corrected to its revised Briefer Process text. "
            "The Stage 5 record retains unresolved translation alignment, earlier legislative "
            "history, and law-in-force status; independent translation review remains pending."
        ),
        "stage7": (
            "The v2 60-item random and 20-item high-risk sample found no detectable structural "
            "failure. The generated registry contains 126 exact endpoints; the Stage 8 bridge "
            "kernel-verified 125 correspondence certificates and abstained on one. This does "
            "not certify source meaning or legal conclusions."
        ),
        "stage8": (
            "The v2 60-item random and 20-item high-risk sample found no detectable structural "
            "failure. Current artifacts compile and qualify solver outputs; opaque atoms remain "
            "unasserted and unsupported mappings remain abstentions."
        ),
        "e2e": (
            "All 20 original and 20 new sampled-endpoint Stage 7-to-Stage 8 handoffs executed. "
            "Inputs were synthetic or absent, no legal conclusions were emitted, and the 40 "
            "scenarios did not establish exact source-rule-to-clause identity."
        ),
    }

    for finding in registry["systematic_findings"]:
        fid = finding["finding_id"]
        if fid == "ST4-030":
            finding["disposition_status"] = "source_witness_correction_verified_independent_review_pending"
            finding["remediation_evidence"] = evidence["stage4_source_identity"]
        elif fid == "ST5-001":
            finding["disposition_status"] = "fail_closed_patch_regression_verified_independent_review_pending"
            finding["remediation_evidence"] = evidence["stage5_fallback"]
        elif fid == "ST5-002":
            finding["disposition_status"] = "translation_pairing_corrected_alignment_review_pending"
            finding["remediation_evidence"] = evidence["stage5_translation"]
        elif fid in {"ST7-001", "ST7-002", "ST7-003"}:
            finding["disposition_status"] = "post_remediation_structural_sample_clear_expert_review_pending"
            finding["remediation_evidence"] = evidence["stage7"]
        elif fid in {"ST8-001", "ST8-002", "ST8-003", "ST8-004"}:
            finding["disposition_status"] = "post_remediation_structural_sample_clear_source_review_pending"
            finding["remediation_evidence"] = evidence["stage8"]
        elif fid == "E2E-001":
            finding["disposition_status"] = "handoff_regression_verified_source_clause_link_open"
            finding["remediation_evidence"] = evidence["e2e"]

    for item in registry["items"]:
        rid = item["registry_id"]
        sample_id = item.get("sample_id", "")
        if rid == "BASE-S4-074":
            item["disposition_status"] = "source_witness_correction_verified_independent_review_pending"
            item["remediation_disposition"] = "migrate_to_corrected_pinned_1983_AAS_witness_and_recheck_clause"
            item["remediation_evidence"] = evidence["stage4_source_identity"]
        elif rid in {"BASE-S5-054", "BASE-S5-068"}:
            item["disposition_status"] = "fail_closed_patch_regression_verified_fresh_independent_review_pending"
            item["remediation_disposition"] = "enforce_latin_exact_span_gate_and_preserve_translation_gap"
            item["remediation_evidence"] = evidence["stage5_fallback"]
        elif rid == "BASE-S5-034":
            item["disposition_status"] = "translation_pairing_corrected_alignment_review_pending"
            item["remediation_disposition"] = "pair_registered_english_to_c1685_or_mark_unavailable"
            item["remediation_evidence"] = evidence["stage5_translation"]
        elif rid.startswith("BASE-S7-") and item.get("finding_ids") and any(
            f in {"ST7-001", "ST7-002", "ST7-003"} for f in item["finding_ids"]
        ):
            item["disposition_status"] = "post_remediation_sample_clear_expert_review_pending"
            item["remediation_evidence"] = evidence["stage7"]
        elif rid.startswith("BASE-E2E-") or sample_id.startswith("E2E-"):
            item["disposition_status"] = "handoff_rerun_passed_source_clause_link_open"
            item["remediation_disposition"] = "rerun_stage7_stage8_handoff_keep_legal_conclusion_withheld"
            item["remediation_evidence"] = evidence["e2e"]

    registry["completed_postremediation_audit"] = {
        "report": "research/spot-check-v2/report.md",
        "summary": "research/spot-check-v2/summary.json",
        "items": "research/spot-check-v2/item-assessments.json",
        "seed": 20261220,
        "sample_size": 390,
        "structural_failures": 0,
        "legal_certifications": 0,
        "end_to_end_handoffs_executed": 40,
        "full_legal_conclusions": 0,
        "baseline_immutable": True,
        "confidence_intervals_cover": "detectable source/link/certificate structural failures only",
    }

    counts = {}
    for item in registry["items"]:
        status = item.get("disposition_status", "unset")
        counts[status] = counts.get(status, 0) + 1
    registry["counts"]["by_disposition_status_after_postremediation_review"] = counts
    registry["source_and_version_updates"] = [
        {
            "stable_id": "CIC:1336:p3i6@CIC:1336:whole:pascite_gregem_dei_2021",
            "change": "Corrected the PyPDF split artifact using the pinned official PDF and a visually checked page slice; updated source hashes and clause provenance.",
            "status": "local_witness_correction_verified_independent_transcription_review_pending",
            "legal_status": "effective date is recorded, but earlier history and law-in-force certification remain incomplete",
        },
        {
            "stable_ids": [
                "CIC:1679:main@archive-7eb4bdf06c28",
                "CIC:1681:main@archive-7eb4bdf06c28",
                "CIC:1682:p1@archive-7eb4bdf06c28",
                "CIC:1682:p2@archive-7eb4bdf06c28",
                "CIC:1686:main@archive-7eb4bdf06c28",
            ],
            "change": "Marked paired archive English as earlier wording where it does not match current Mitis Iudex Latin; no replacement English wording was invented.",
            "status": "translation_alignment_review_pending",
            "legal_status": "earlier legislative history and applicability remain unverified",
        },
    ]
    REGISTRY.write_text(json.dumps(registry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    columns = [
        "registry_id", "stage", "category", "sample_id", "book", "canon", "provision",
        "baseline_score", "finding_ids", "root_cause_class", "root_cause_summary",
        "baseline_evidence", "remediation_disposition", "remediation_evidence",
        "baseline_source_status", "module_or_declaration", "batch", "disposition_status",
    ]
    with CSV_PATH.open("w", encoding="utf-8-sig", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=columns, extrasaction="ignore")
        writer.writeheader()
        for item in registry["items"]:
            row = dict(item)
            row["finding_ids"] = ";".join(row.get("finding_ids", []))
            writer.writerow(row)


if __name__ == "__main__":
    main()
