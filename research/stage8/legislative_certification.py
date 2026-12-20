"""Fail-closed research adapter for Stage 5 version/applicability evidence.

This module never adjudicates law. It only permits a record to pass when the
upstream Stage 5 artifact explicitly supplies every configured evidence gate.
The current Stage 5 inventory is expected to fail those gates for most or all
provisions.
"""
from __future__ import annotations

import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def _flatten(stage5: dict) -> list[dict]:
    return [p for record in stage5.get("records", []) for p in record.get("provisions", [])]


def _source_witness_complete(p: dict) -> bool:
    src = p.get("source") or {}
    return bool(src.get("latin_url") and src.get("latin_sha256") and
                src.get("source_text_sha256") and p.get("latin_excerpt_sha256") and
                p.get("source_span_present") is True and p.get("alignment_status") == "reviewed")


def _field_evidence(p: dict, key: str) -> dict:
    return {"present": key in p, "value": p.get(key)}


def _applicability_blockers(p: dict) -> list[str]:
    unresolved = p.get("unresolved_applicability")
    if not isinstance(unresolved, list):
        return ["applicability_resolution_evidence_missing_or_invalid"]
    return ["unresolved_applicability_items"] if unresolved else []


def certify() -> dict:
    stage5 = json.loads((ROOT / "review/stage5/progress.json").read_text(encoding="utf-8-sig"))
    mappings = json.loads((RESULTS / "definition-mappings.json").read_text(encoding="utf-8"))
    linked: dict[str, list[dict]] = defaultdict(list)
    for mapping in mappings.get("provision_mappings", []):
        if mapping.get("status") != "compiled_and_sat_checked" or mapping.get("supplementary_authority_effect_id"):
            continue
        stable_id = mapping.get("stable_id") or (
            f"CIC:{mapping['canon']}:{mapping['clause']}@reconciled"
            if mapping.get("version_track") is None else None
        )
        if stable_id:
            linked[stable_id].append(mapping)

    rows, blockers = [], Counter()
    books: dict[str, Counter] = defaultdict(Counter)
    for p in _flatten(stage5):
        version = p.get("legislative_version") or {}
        candidates = linked.get(p.get("stable_id"), [])
        reasons = []
        if not _source_witness_complete(p): reasons.append("source_witness_or_alignment_incomplete")
        if not version.get("instrument_id"): reasons.append("legislative_version_not_selected")
        if not (version.get("effective_day") is not None or version.get("effective_date")):
            reasons.append("version_effective_date_missing")
        if version.get("earlier_history_complete") is not True: reasons.append("legislative_history_incomplete")
        if version.get("law_in_force_certified") is not True: reasons.append("law_in_force_not_certified_by_stage5")
        if p.get("individual_applicability_screen_complete") is not True:
            reasons.append("individual_applicability_screen_incomplete")
        if p.get("fully_integrated") is not True: reasons.append("stage5_integration_incomplete")
        if p.get("independent_legal_review") is not True: reasons.append("independent_legal_review_missing")
        reasons.extend(_applicability_blockers(p))
        source_scope_context_only = p.get("stage4_formalization_status") == "context_only"
        if source_scope_context_only:
            reasons.append("stage4_source_scope_context_only")
        elif not candidates:
            reasons.append("source_linked_stage8_rule_missing")
        if candidates and not any(m.get("proof_correspondence") == "lean_kernel_verified" for m in candidates):
            reasons.append("lean_correspondence_not_verified")
        passed = not reasons
        for reason in reasons: blockers[reason] += 1
        b = str(p.get("book", "unknown")); books[b]["provisions"] += 1
        books[b]["certified"] += int(passed)
        books[b]["blocked"] += int(not passed)
        rows.append({"stable_id": p.get("stable_id"), "book": p.get("book"),
            "canon": p.get("canon"), "provision": p.get("provision"),
            "selected_version": p.get("legislative_version"),
            "evidence_fields": {key: _field_evidence(p, key) for key in [
                "legislative_version", "unresolved_applicability", "independent_legal_review",
                "individual_applicability_screen_complete", "fully_integrated", "source_span_present",
                "alignment_status", "stage4_formalization_status"]},
            "source_scope_status": ("context_only_not_an_operative_rule"
                if source_scope_context_only else "operative_or_unclassified"),
            "stage5_applicability_status": p.get("stage5_status"),
            "stage8_lean_verified_rule_candidates": [m["declaration"] for m in candidates
                if m.get("proof_correspondence") == "lean_kernel_verified"],
            "status": "passed_evidence_gates_pending_legal_authority" if passed else "not_certified",
            "blockers": reasons,
            "certification_semantics": "automated evidence gate only; not a Stage 8 legal conclusion"})
    out = {"method": "fail-closed Stage 5 legislative-version and applicability evidence gate",
        "stage5_source": "review/stage5/progress.json",
        "stage5_source_inventory_sha256": stage5.get("source_inventory_sha256"),
        "provisions_evaluated": len(rows), "legislative_certifications": sum(r["status"] == "passed_evidence_gates_pending_legal_authority" for r in rows),
        "legally_validated_conclusions": 0,
        "per_book": {k: dict(v) for k, v in sorted(books.items())},
        "blocker_counts_nonexclusive": dict(sorted(blockers.items())),
        "gates": ["complete source witness and reviewed alignment", "selected instrument and effective date",
            "earlier legislative history complete", "Stage 5 law-in-force flag explicitly certified",
            "individual applicability screen complete", "Stage 5 fully integrated", "independent legal review",
            "no unresolved applicability", "source-linked Stage 8 rule for operative provisions",
            "Lean correspondence kernel-verified"],
        "limitations": ["passing all gates is an evidence workflow state, not a legal conclusion",
            "no provision is certified from absence of a blocker", "Stage 5 metadata is consumed as recorded and not inferred"],
        "records": rows}
    (RESULTS / "legislative-certification-audit.json").write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return out


if __name__ == "__main__":
    result = certify()
    print(json.dumps({k: result[k] for k in ("provisions_evaluated", "legislative_certifications",
        "legally_validated_conclusions", "blocker_counts_nonexclusive")}, ensure_ascii=False, indent=2))
