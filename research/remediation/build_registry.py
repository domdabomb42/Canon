#!/usr/bin/env python3
"""Rebuild the remediation register from the immutable 2026-12-19 audit."""
from __future__ import annotations

import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "research" / "spot-check"
OUT = Path(__file__).resolve().parent

REMEDIATION_OVERRIDES = {
    "BASE-S4-038": "Stage 4 c. 895 register predicate now includes the notice to the parish of baptism; generated coverage and boundary theorem updated.",
    "BASE-S4-056": "Stage 4 c. 847 predicate now requires recent oil when old oil is not used and limits old-oil use to necessity; positive and negative Lean cases pass.",
    "BASE-S4-028": "Stage 4 c. 605 now models diocesan-bishop discernment of entrusted gifts and assistance to promoters, including proposal expression, suitable statutes, and use of general norms; targeted module build and Book II inventory regression passed. Applicability and English alignment remain unverified.",
    "BASE-S4-070": "Stage 4 c. 819 now conditions the sending duty on institutional good, the listed candidates' outstanding qualities, and destination to a university or ecclesiastical faculty; targeted build and source omission fixture passed.",
    "BASE-S4-078": "Stage 4 c. 580 now requires both competent aggregating-institute authority and preservation of the aggregated institute's canonical autonomy; a negative boundary theorem, targeted build, and Book II inventory regression passed.",
    "BASE-S4-092": "Stage 4 c. 827 §4 now gates church/oratory display, sale, or distribution of works treating religion or morals on competent ecclesiastical approval; positive and boundary fixture cases and targeted build passed.",
    "BASE-S4-091": "Stage 4 c. 455 §2 now separates valid adoption by plenary two-thirds vote from force of law, which also requires recognition and legitimate promulgation; recognition/promulgation boundary theorems and Book II inventory regression passed. Vote denominator and legislative applicability remain uncertified.",
    "BASE-S4-098": "Stage 4 c. 515 §2 now covers parish erection, suppression, and notable alteration by the diocesan bishop after hearing the presbyteral council; missing-hearing boundary, targeted build, fixture, and Book II inventory regression passed.",
    "BASE-S4-116": "Stage 4 c. 216 now models the faithful's scoped right to promote or sustain apostolic action separately from the competent-consent condition for using the Catholic name; targeted fixture and Book II source-mapping regression passed.",
    "BASE-S4-002": "The c. 1207 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the c. 1207 boundary theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-003": "The c. 1049 source model remains in HolyOrders; generated coverage now identifies the c. 1049 theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass; penal-law interpretation remains outside this disposition.",
    "BASE-S4-008": "The c. 1279 source model remains in EcclesiasticalAdministration; generated Book V coverage now identifies the clause theorem in BookVSubstantive. The per-declaration module mapping and Book V regression pass.",
    "BASE-S4-020": "The c. 1170 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the recipient-boundary theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-052": "The c. 1169 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the minister/reservation theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-065": "The c. 1241 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the ownership-boundary theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-011": "Stage 4 c. 528 §2 now maps the full documented pastoral list: devout sacramental life, frequent Eucharist and penance, family prayer, active liturgical participation, moderation under the diocesan bishop, and vigilance against abuses. Targeted Book II build, source-mapping regression, and boundary fixture passed; applicability remains uncertified.",
    "BASE-S4-111": "Stage 4 c. 951 §1 now represents application to offered intentions, the one-stipend rule with Nativity exception, Ordinary-prescribed destinations for remaining stipends, and extrinsic-title remuneration. Targeted Book IV build, source regression, and boundary fixture passed; the source-first moral/administrative review remains deferred.",
    "BASE-S4-117": "Stage 4 c. 1031 §1 now includes the completed-23-years threshold before diaconate admission for candidates destined to presbyterate, with numeric 22/23 boundary theorems and targeted Book IV build, fixture, and inventory regression passed. Applicability remains uncertified.",
    "BASE-S4-060": "Stage 4 c. 771 §1 trigger now uses life condition plus insufficient or absent ordinary pastoral care; wrong poor-or-marginalized proxy removed, and p1 no longer links the p2 model.",
    "BASE-S4-112": "Stage 4 c. 869 §2 conditional-action direction corrected; targeted Lean build and inventory regression passed.",
    "BASE-S4-135": "Original 1983 c. 1392 mapped to prohibited clerical/religious commerce; revised 2021 abandonment model remains on its revised witness. Targeted build, source mapping test, and case fixture passed.",
    "BASE-S4-150": "Original 1983 c. 1388 seal provisions mapped to version-specific direct/indirect seal and secrecy models; revised 2021 ordination model remains separate. Targeted build, source mapping test, and case fixture passed.",
    "BASE-S7-020": "Stage 7 c.535/c.1133 marriage-register bridge now separates the baptismal-status subject and recorded event from the secret-marriage party and event; the combined route requires explicit person and marriage-event equalities.",
    "BASE-S7-029": "Stage 7 c.325/c.1301 pious-goods bridge now separates each canon's Ordinary and disposition identifiers; combined oversight/execution theorems require explicit Ordinary and disposition equalities.",
    "BASE-S7-056": "Stage 7 c.1363/c.1651 execution bridge now separates each canon's execution-decree and judgment identifiers; composition requires explicit decree and judgment equalities.",
    "BASE-S7-060": "Stage 7 c.1054/c.535 ordination-record bridge now separates each canon's subject, event, and baptismal-parish identifiers; composition requires all three equalities.",
    "BASE-S7-061": "Stage 7 c.1720/c.1321 penal bridge now separates each canon's offender and offense identifiers; the cross-canon results require explicit identity equalities and preserve factual/legal limits.",
}

PATCH_STATUS = "targeted_patch_verified_pending_full_reaudit"

REASSESSMENT_OVERRIDES = {
    "BASE-S4-013": {
        "root_cause_class": "baseline_semantic_finding_not_confirmed_source_link_gap_repaired",
        "root_cause_summary": "The exact c. 951 §2 source says a priest concelebrating a second Mass on the same day cannot receive a stipend for it under any title; the existing source predicate already expresses that condition. The baseline's claim that additional exceptions were omitted is not substantiated by this clause. Its referenced direct theorem was absent from the frozen Eucharist module.",
        "remediation_disposition": "repair_direct_source_theorem_link_and_reaudit_semantic_claim",
        "disposition_status": "source_reassessment_no_semantic_patch_required_pending_full_reaudit",
        "remediation_evidence": "Pinned Latin clause hash/span rechecked; predicate trigger and no-stipend consequence match the clause; added direct source-module theorem and exact-source regression. Unusual liturgical scheduling and law-in-force status remain unresolved.",
    }
}

SYSTEMATIC_REASSESSMENT_OVERRIDES = {
    "ST4-028": {
        "disposition_status": "current_declaration_provenance_verified_pending_full_reaudit",
        "remediation_evidence": "The immutable baseline found 37 absent declaration mentions across 33 sample rows in their primary modules. Current Book IV/V coverage maps all 33 rows to clause-specific compiled theorems and now records each declaration's defining module; the regression verified every mapped theorem exists at its recorded path. Forty-three theorem references are in supporting substantive modules rather than the primary model module. Full audit re-evaluation remains pending.",
    },
    "ST7-001": {
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "Stage 7 registry generation now checks each integration declaration in its recorded Lean file and namespace, validates declaration kind and named rule endpoints, and withholds integrated status on failure. All 126 integrated registry rows passed the exact endpoint gate; 6 focused registry tests and the full 1,986-job Lake build passed. Full independent re-audit remains pending.",
    },
    "ST7-002": {
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The c.325/c.1301 bridge now carries separate Ordinary and disposition IDs and requires explicit equality premises in both joint theorems; the positive case uses matching IDs. The touched module built, the Stage 7 registry tests passed, and full re-audit remains pending.",
    },
    "ST7-003": {
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "Sampled c.535/c.1133, c.1054/c.535, c.1363/c.1651, and c.1720/c.1321 bridges now use separate side-specific person/event/parish/decree/judgment/offender/offense IDs and require explicit equality premises for the relevant composition. The related c.1728/c.1342 bridge now also requires equality of separate penal-proceeding event IDs. The sampled modules built, six Stage 7 registry tests and the full 1,986-job Lake build passed; full re-audit remains pending.",
    }
}

ADDITIONAL_SYSTEMATIC_FINDINGS = [{
    "stage": 4,
    "finding_id": "REMED-ST4-1983-NUMBERING-1386-1387",
    "severity": "MAJOR",
    "title": "Historical 1983 Book VI numbering maps to revised-code subject matter",
    "affected_sample_rows": 2,
    "additional_non_sampled_rows": 3,
    "baseline_finding_ids": ["ST4-002", "ST4-003"],
    "scope": ["CIC:1386:main@1983-aas-85cd71a9fcf1",
              "CIC:1387:main@1983-aas-85cd71a9fcf1",
              "CIC:1388:p1@1983-aas-85cd71a9fcf1",
              "CIC:1388:p2@1983-aas-85cd71a9fcf1",
              "CIC:1392:main@1983-aas-85cd71a9fcf1"],
    "evidence": "Pinned 1983 AAS clause hashes, source-specific models and theorem mappings, Book VI coverage regeneration, and Lean boundary fixture; transcription and qualified penal-law review remain pending.",
    "disposition_status": PATCH_STATUS,
}]


def read(name: str):
    return json.loads((BASE / name).read_text(encoding="utf-8-sig"))


def unresolved_root(stage: int, status: str | None, record: dict) -> tuple[str, str]:
    if stage == 4:
        mapping = {
            "source_reviewed_fragment_requires_context": (
                "source_fragment_context_missing",
                "Pinned clause is a heading/list fragment or lacks the neighboring source text needed to assess its logical scope.",
            ),
            "source_reviewed_deferred_qualified_review": (
                "qualified_canonical_interpretation_deferred",
                "Source-first record explicitly defers a difficult interpretation under repository policy; do not infer a legal reading from the Lean proof.",
            ),
            "source_reviewed_historical_version_only": (
                "historical_version_applicability_unresolved",
                "The sampled witness is historical and current-version applicability is not established by this row.",
            ),
            "source_reviewed_source_anomaly_pending_source_check": (
                "source_capture_anomaly",
                "Pinned source capture contains an extraction/source anomaly that requires comparison with the authoritative witness.",
            ),
            "source_reviewed_translation_unavailable_deferred_qualified_review": (
                "translation_unavailable_and_interpretation_deferred",
                "No usable English witness is recorded and the independent review also defers qualified interpretation.",
            ),
            "source_reviewed_translation_unavailable_fragment": (
                "translation_unavailable_and_fragmentary_context",
                "The sampled clause is fragmentary and its English translation is unavailable; assess the Latin in sufficient context.",
            ),
            "source_reviewed_source_pair_mismatch": (
                "source_translation_pair_mismatch",
                "Paired source texts do not identify the same provision/version; Latin-side assessment must remain separate from translation claims.",
            ),
            "source_reviewed_translation_incomplete": (
                "translation_incomplete",
                "Translation evidence is incomplete; this is not a source-semantic pass.",
            ),
            "source_reviewed_translation_mismatch": (
                "translation_mismatch",
                "Paired translation differs from the Latin witness; the translation relation needs resolution.",
            ),
        }
        if status in mapping:
            return mapping[status]
        if not record.get("source_witness"):
            return "exact_source_witness_unavailable", "The sample record lacks a source witness sufficient to establish the exact clause/version."
    if stage == 5:
        if not record.get("latin_source_span"):
            return "exact_latin_span_missing", "No exact Latin clause span is present in the sampled record; source/version semantics remain unresolved."
        return "applicability_evidence_incomplete", "One or more legislative-history or applicability gates remain explicitly unresolved."
    return "audit_evidence_incomplete", "The baseline audit lacks evidence to certify the sampled claim; retain the unresolved status."


def root_for_issue(stage: int, finding_ids: list[str], record: dict) -> tuple[str, str, str]:
    fid = finding_ids[0] if finding_ids else ""
    if fid == "ST4-001":
        return "deontic_direction_or_implication_reversal", "The source states a restriction/necessary condition, while the formal rule turns the condition into an action implication.", "repair_rule_and_directional_regression"
    if fid in {"ST4-002", "ST4-003"}:
        return "historical_version_misbinding", "A 1983 AAS provision is mapped to a rule for a different offense used by revised Book VI.", "separate_versioned_definitions_and_mappings"
    if fid.startswith("ST4-") and fid[5:].isdigit() and 4 <= int(fid[5:]) <= 24:
        return "source_requirement_omission_or_narrowing", record.get("assessment", "A source condition, qualification, exception, or actor is omitted or narrowed."), "repair_formula_and_add_boundary_regressions"
    if fid == "ST4-025" or fid == "ST4-026" or fid == "ST4-027":
        return "source_translation_pair_mismatch", record.get("assessment", "Implementation follows Latin while the paired English witness is not the same provision/version."), "repair_or_mark_translation_unavailable"
    if fid == "ST4-028":
        return "stale_source_to_declaration_link", "The frozen coverage witness names one or more declarations absent from the frozen module export.", "regenerate_source_links_and_validate_declarations"
    if fid == "ST4-029":
        return "translation_metadata_incomplete_or_mismatched", record.get("assessment", "The translation record is incomplete or mismatched."), "repair_language_alignment_metadata"
    if fid == "ST5-001":
        return "language_and_exact_span_provenance_gate", "English fallback populates the Latin screening input and page-level witness presence is treated as an exact Latin span.", "fail_closed_latin_span_gate_and_regenerate"
    if fid == "ST5-002":
        return "amendment_translation_identity_mismatch", "Registered Latin c.1685 is paired with English c.1687 wording.", "repair_pairing_or_mark_translation_unavailable"
    if fid == "ST5-003":
        return "overstated_review_or_integration_status", "Saved Stage 5 metadata appears to exceed its stated evidence/role boundary.", "correct_status_and_guard_with_test"
    if fid == "ST7-001":
        return "unresolved_integration_endpoint", "A row labeled integrated lacks an exact declared theorem or endpoint.", "keep_nonintegrated_or_repair_exact_theorem_link"
    if fid in {"ST7-002", "ST7-003"}:
        return "case_identity_not_consumed_by_predicate", "Descriptive identity fields are present but the bridge predicates consume Boolean scenario fields rather than checking identity equality.", "make_identity_equality_a_premise_or_label_scenario_scope"
    if fid.startswith("ST8-") or fid == "E2E-001":
        return "stage7_to_stage8_execution_handoff_missing", "Stage 7 registry metadata is not compiled as executable, proof-backed solver constraints.", "implement_typed_proof_backed_handoff_with_abstention"
    status = record.get("source_first_review_status")
    code, summary = unresolved_root(stage, status, record)
    return code, summary, "investigate_individually_and_preserve_unresolved_until_evidence_suffices"


def main():
    files = {
        4: "stage4-results.json",
        5: "stage5-results.json",
        7: "stage7-results.json",
        8: "stage8-results.json",
    }
    rows = []
    batches = Counter()
    for stage, name in files.items():
        result = read(name)
        for position, record in enumerate(result["records"], start=1):
            finding_ids = record.get("finding_ids", [])
            category, summary, remediation = root_for_issue(stage, finding_ids, record)
            if record.get("score") == "UNRESOLVED":
                category, summary = unresolved_root(stage, record.get("source_first_review_status"), record)
                remediation = "investigate_individually_and_preserve_unresolved_until_evidence_suffices"
            elif record.get("score") == "PASS":
                category = "no_issue_recorded_in_baseline_sample"
                summary = "Baseline sample recorded no defect within its narrow evidence scope; this is not general correctness certification."
                remediation = "retain_as_regression_case_and_reaudit_after_repairs"
                if stage == 8:
                    remediation = "recertify_against_current_lean_exports_after_upstream_repairs"
            batch = f"S{stage}-B{(position - 1) // 25 + 1:02d}"
            batches[batch] += 1
            rows.append({
                "registry_id": f"BASE-S{stage}-{position:03d}",
                "stage": stage,
                "category": record.get("category"),
                "sample_id": record.get("audit_id"),
                "book": record.get("book"),
                "canon": record.get("canon", record.get("source_canon")),
                "provision": record.get("provision", record.get("source_rule")),
                "baseline_score": record.get("score"),
                "finding_ids": finding_ids,
                "root_cause_class": category,
                "root_cause_summary": summary,
                "remediation_disposition": remediation,
                "baseline_source_status": record.get("source_first_review_status", record.get("alignment_status", record.get("status"))),
                "baseline_evidence": record.get("assessment"),
                "source_witness": record.get("source_witness"),
                "source_version": record.get("version_track"),
                "module_or_declaration": record.get("frozen_lean_module", record.get("declaration")),
                "linked_declarations": record.get("declaration_checks", record.get("integrating_theorems", [])),
                "batch": batch,
                "disposition_status": "baseline_pass_needs_regression" if record.get("score") == "PASS" else "open",
            })

    catalog = []
    seen = set()
    for stage, name in files.items():
        result = read(name)
        for item in result.get("systematic_findings", []):
            fid = item["finding_id"]
            if fid not in seen:
                seen.add(fid)
                catalog.append({"stage": stage, **item, "disposition_status": "open"})
    end = read("end-to-end-results.json")
    catalog.append({"stage": "E2E", **end["finding"], "disposition_status": "open"})
    for e2e_index, rec in enumerate(end.get("records", []), start=1):
        rows.append({
            "registry_id": f"BASE-E2E-{rec['scenario_id']}",
            "stage": "E2E",
            "category": "original_end_to_end",
            "sample_id": rec["scenario_id"],
            "book": None,
            "canon": rec.get("canons"),
            "provision": None,
            "baseline_score": "BLOCKED_AT_STAGE7_TO_STAGE8_HANDOFF",
            "finding_ids": ["E2E-001"],
            "root_cause_class": "stage7_to_stage8_execution_handoff_missing",
            "root_cause_summary": "The scenario cannot execute a composed cross-canon solver rule because the Stage 7 registry adapter imports zero rules.",
            "remediation_disposition": "rerun_original_scenario_after_proof_backed_handoff",
            "baseline_source_status": rec.get("integration_status"),
            "baseline_evidence": rec.get("failure_origin"),
            "source_witness": None,
            "source_version": None,
            "module_or_declaration": rec.get("theorems"),
            "linked_declarations": rec.get("theorems"),
            "batch": f"E2E-B{(e2e_index - 1) // 25 + 1:02d}",
            "disposition_status": "open",
        })
    for row in rows:
        evidence = REMEDIATION_OVERRIDES.get(row["registry_id"])
        if evidence:
            row["disposition_status"] = PATCH_STATUS
            row["remediation_evidence"] = evidence
        reassessment = REASSESSMENT_OVERRIDES.get(row["registry_id"])
        if reassessment:
            row.update(reassessment)
    catalog.extend(item for item in ADDITIONAL_SYSTEMATIC_FINDINGS
                   if item["finding_id"] not in {entry["finding_id"] for entry in catalog})
    for finding in catalog:
        reassessment = SYSTEMATIC_REASSESSMENT_OVERRIDES.get(finding.get("finding_id"))
        if reassessment:
            finding.update(reassessment)
    bundle = {
        "schema_version": 1,
        "baseline_audit_commit": "53c56088295e2920cd000ef4103185d14175d7bb",
        "baseline_path": "research/spot-check/",
        "immutable_baseline": True,
        "items": rows,
        "systematic_findings": catalog,
        "counts": {
            "sample_items": sum(len(read(n)["records"]) for n in files.values()),
            "all_items_including_original_e2e": len(rows),
            "by_stage_score": {
                str(stage): dict(Counter(r["baseline_score"] for r in rows if r["stage"] == stage))
                for stage in [4, 5, 7, 8]
            },
            "stage4_random_unresolved": sum(r["stage"] == 4 and r["category"] == "random" and r["baseline_score"] == "UNRESOLVED" for r in rows),
            "original_e2e_scenarios": len(end.get("records", [])),
        },
        "batch_sizes": dict(batches),
    }
    (OUT / "registry.json").write_text(json.dumps(bundle, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    with (OUT / "registry.csv").open("w", newline="", encoding="utf-8-sig") as f:
        fields = ["registry_id", "stage", "category", "sample_id", "book", "canon", "provision", "baseline_score", "finding_ids", "root_cause_class", "root_cause_summary", "baseline_evidence", "remediation_disposition", "remediation_evidence", "baseline_source_status", "module_or_declaration", "batch", "disposition_status"]
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for row in rows:
            row = {**row, "finding_ids": ";".join(row.get("finding_ids", [])), "module_or_declaration": json.dumps(row.get("module_or_declaration"), ensure_ascii=False)}
            writer.writerow({key: row.get(key) for key in fields})
    print(json.dumps({"counts": bundle["counts"], "systematic_finding_count": len(catalog), "registry_items": len(rows)}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
