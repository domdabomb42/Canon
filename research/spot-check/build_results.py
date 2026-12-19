#!/usr/bin/env python3
"""Build the frozen 390-item spot-check results and audit deliverables."""
from __future__ import annotations

import csv
import hashlib
import json
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SAMPLE = json.loads((HERE / "sample-manifest.json").read_text(encoding="utf-8"))


def read(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8-sig"))


def stable_category_rows(stage: str, category: str):
    rows = SAMPLE[stage][category]
    if stage == "stage4" and category == "recently_completed":
        return rows["selected"]
    return rows


def exact_id_rows(stage: str, categories: list[str]):
    return [r for cat in categories for r in stable_category_rows(stage, cat)]


def make_stage4() -> dict:
    source = read("research/spot-check/source-first-stage4.json")
    links = read("research/spot-check/stage4-link-audit.json")
    source_by_id = {r["audit_id"]: r for r in source["items"]}
    link_by_id = {r["audit_id"]: r for r in links["items"]}

    critical = {
        (869, "p2"): ("ST4-001", "CRITICAL", "Direction reversal: source says conditional baptism is not to be administered unless serious doubt remains after investigation; the formal rule treats the condition as a trigger for administering it."),
        (1388, "p1"): ("ST4-002", "CRITICAL", "The 1983 Latin witness is the sacramental-seal offense, but the formalization models an ordination-jurisdiction offense from a different canon."),
        (1392, "main"): ("ST4-003", "CRITICAL", "The 1983 Latin witness concerns clerics/religious trading contrary to canon law; the formalization models abandonment of ministry, a different rule."),
    }
    major = {
        (1031, "p1"): ("ST4-004", "The priestly age formula omits the source's minimum age for admission to the diaconate."),
        (455, "p2"): ("ST4-005", "The formula conflates validity of the two-thirds vote with binding force, and omits promulgation."),
        (515, "p2"): ("ST4-006", "The formula omits suppression/notable alteration and prior consultation of the presbyteral council."),
        (528, "p2"): ("ST4-007", "The formula captures only a subset of the pastor's source duties and omits material pastoral conditions."),
        (771, "p1"): ("ST4-008", "The implication uses a poor-or-marginalized condition not equivalent to the source's pastoral-care insufficiency condition."),
        (847, "p1"): ("ST4-009", "The oil rule gates old oil but does not require that recent oil be used when the oil is not marked old."),
        (1125, "p1i3"): ("ST4-010", "The mixed-marriage assurance predicate omits purposes and the non-exclusion condition."),
        (643, "p1i3"): ("ST4-011", "The admission bar omits the source's express qualification/exception."),
        (481, "p1"): ("ST4-012", "The office-cessation predicate omits source qualifications concerning communication and the see's status."),
        (605, "main"): ("ST4-013", "The definition omits the diocesan bishop's discernment, assistance, and statute responsibilities."),
        (573, "main"): ("ST4-014", "The formalization narrows a broader source definition to a reduced canonical-state predicate."),
        (895, "main"): ("ST4-015", "The register formula omits the required notice to the baptism-place parish for the c.535 annotation."),
        (563, "main"): ("ST4-016", "The removal formula omits the competent authority and other source qualifications."),
        (580, "main"): ("ST4-017", "The aggregation formula omits preservation of the institute's autonomy."),
        (819, "main"): ("ST4-018", "The formula omits the source's institutional-good condition and destination condition."),
        (951, "p1"): ("ST4-019", "The stipend formula omits material rules on application to intentions and related destinations."),
        (951, "p2"): ("ST4-020", "The second-concelebrated-Mass formula omits other source qualifications and exceptions."),
        (450, "main"): ("ST4-021", "The voting formula omits invited other-rite ordinaries' consultative participation and possible statute rules."),
        (827, "p4"): ("ST4-022", "The source material scope includes morals; the formula uses a narrower or different category."),
        (216, "main"): ("ST4-023", "The formalization does not capture the source's full apostolic-action right/duty language."),
        (729, "p1"): ("ST4-024", "The route leaves additional-cause safeguards as an opaque assumption rather than representing the source's conditions."),
    }
    known_minor = {
        (579, "main"): ("ST4-025", "The implementation follows the Latin source, while the paired English wording is weaker; source-pair status needs explicit handling."),
        (1681, "main"): ("ST4-026", "The implementation follows the Latin source; the paired English passage is a different provision."),
        (1686, "main"): ("ST4-027", "The implementation follows the Latin source; the paired English passage is a different provision."),
    }
    records = []
    for category in ("random", "high_risk", "recently_completed"):
        for row in stable_category_rows("stage4", category):
            sid = row["audit_id"]
            src = source_by_id[sid]
            link = link_by_id[sid]
            key = (int(row["canon"]), row.get("clause", row.get("provision", "main")))
            assessment = src["source_first_assessment"]
            review_status = assessment["review_status"]
            issue = critical.get(key) or major.get(key) or known_minor.get(key)
            if issue:
                if key in critical:
                    finding_id, severity, note = issue
                elif key in major:
                    finding_id, note = issue
                    severity = "MAJOR"
                else:
                    finding_id, note = issue
                    severity = "MINOR"
                score = severity
                finding_ids = [finding_id]
            elif review_status in {
                "source_reviewed_deferred_qualified_review",
                "source_reviewed_fragment_requires_context",
                "source_reviewed_historical_version_only",
                "source_reviewed_source_pair_mismatch",
                "source_reviewed_source_anomaly_pending_source_check",
                "source_reviewed_translation_unavailable_fragment",
                "source_reviewed_translation_unavailable_deferred_qualified_review",
            }:
                score = "UNRESOLVED"
                note = "The source-first review records a qualified-review, source-pair, fragment, historical-version, or source-anomaly limit; no pass is assigned without resolving it."
                finding_ids = []
            elif not link["module_exists"]:
                score = "UNRESOLVED"
                note = "The frozen module was unavailable for independent comparison."
                finding_ids = []
            elif link["missing_declaration_count"]:
                score = "MINOR"
                note = "At least one declaration named by the coverage witness is absent from the frozen Lean module; the source-to-proof reference cannot be reproduced as recorded."
                finding_ids = ["ST4-028"]
            elif review_status in {"source_reviewed_translation_incomplete", "source_reviewed_translation_mismatch"}:
                score = "MINOR"
                note = "The Latin-side formalization is reviewable, but paired translation metadata is incomplete or mismatched."
                finding_ids = ["ST4-029"]
            elif review_status == "source_reviewed":
                score = "PASS"
                note = "Source-first requirements were reviewed before the frozen module; no material discrepancy was recorded."
                finding_ids = []
            else:
                score = "UNRESOLVED"
                note = "The durable review record does not support a full independent semantic pass."
                finding_ids = []

            records.append({
                "audit_id": sid,
                "category": category,
                "book": src["book"],
                "canon": src["canon"],
                "provision": src["clause"],
                "version_track": src["version_track"],
                "score": score,
                "finding_ids": finding_ids,
                "source_first_review_status": review_status,
                "source_transcription_status": src["source_transcription_status"],
                "source_witness": src["source_witness"],
                "independent_source_assessment": assessment,
                "frozen_lean_module": link["module"],
                "declaration_checks": link["declarations"],
                "missing_declaration_count": link["missing_declaration_count"],
                "assessment": note,
                "scope_note": "Mathematical/source-witness assessment only; no legal opinion or law-in-force certification.",
            })
    return {
        "stage": 4,
        "population": 3741,
        "population_definition": SAMPLE["stage4"]["population_definition"],
        "records": records,
        "systematic_findings": [
            {"finding_id": "ST4-028", "severity": "MINOR", "title": "Coverage theorem references are stale or absent", "affected_sample_rows": sum(bool(r["missing_declaration_count"]) for r in records), "absent_declaration_total": links["missing_declaration_total"], "evidence": "stage4-link-audit.json; frozen module hashes in implementations-manifest.json"},
            {"finding_id": "ST4-030", "severity": "UNRESOLVED", "title": "c.877 §2 pinned witness contains unrelated embedded text", "affected_sample_rows": sum(r["canon"] == 877 and r["provision"] == "p2" for r in records), "evidence": "Raw Book IV Latin page hash and local raw capture; source anomaly deferred pending source-owner review."},
        ],
    }


def make_stage5() -> dict:
    src = read("research/spot-check/source-first-stage5.json")
    progress = read("research/spot-check/snapshots/current-baseline/review/stage5/progress.json")
    progress_by_id = {p["stable_id"]: p for r in progress["records"] for p in r.get("provisions", [])}
    records = []
    bad_latin_ids = {"CIC:1177:p3@archive-853b93dd0ad7", "CIC:1183:p3@archive-853b93dd0ad7"}
    for row in src["items"]:
        sid = row["audit_id"]
        saved = progress_by_id.get(sid)
        score = "PASS"
        finding_ids = []
        note = "The Stage 5 screen preserves the pinned record, labels its assessment pending, and leaves legal applicability unconfirmed."
        if sid in bad_latin_ids:
            score = "CRITICAL"
            finding_ids = ["ST5-001"]
            note = "English-only text is stored as the Latin fallback while a Latin page-level witness object makes mechanically_assessed true; no exact Latin clause span exists."
        elif row["canon"] == 1685:
            score = "MAJOR"
            finding_ids = ["ST5-002"]
            note = "The registered Latin c.1685 text is paired with an English text from the c.1687 notification/register rule; translation pairing is materially wrong, though applicability remains unconfirmed."
        elif not row.get("latin_text") or not row.get("latin_source_span"):
            score = "UNRESOLVED"
            finding_ids = []
            note = "No exact Latin clause span is present in the frozen sample record; the legal text/version cannot be independently confirmed from this record."
        elif saved is None:
            score = "UNRESOLVED"
            note = "Sample identity does not resolve to the frozen Stage 5 progress record."
        elif saved.get("fully_integrated") or saved.get("independent_legal_review"):
            score = "CRITICAL"
            finding_ids = ["ST5-003"]
            note = "The saved Stage 5 record appears to claim legal review or full integration; this contradicts the stage's stated limits."
        records.append({
            "audit_id": sid,
            "category": row["category"],
            "book": row["book"],
            "canon": row["canon"],
            "provision": row["provision"],
            "version_track": row["version_track"],
            "score": score,
            "finding_ids": finding_ids,
            "latin_source_span": row.get("latin_source_span"),
            "source": row["source"],
            "alignment_status": row["alignment_status"],
            "english_language_status": row["english_language_status"],
            "legislative_version": row.get("legislative_version"),
            "source_text_sha256": row.get("latin_excerpt_sha256"),
            "stage5_status": saved.get("stage5_status") if saved else None,
            "mechanically_assessed": saved.get("mechanically_assessed") if saved else None,
            "saved_latin_gap_review": saved.get("latin_gap_review") if saved else None,
            "unresolved_applicability": saved.get("unresolved_applicability") if saved else row.get("unresolved_applicability"),
            "assessment": note,
            "law_in_force_certified": False,
        })
    return {
        "stage": 5,
        "population": 3770,
        "population_definition": SAMPLE["stage5"]["population_definition"],
        "records": records,
        "systematic_findings": [
            {"finding_id": "ST5-001", "severity": "CRITICAL", "title": "English-only fallback is credited as exact Latin support", "affected_sample_rows": sum(r["score"] == "CRITICAL" and "ST5-001" in r["finding_ids"] for r in records), "estimated_candidate_scope": 13, "scope_basis": "The frozen reconciled inventory has 15 raw clauses with latin_text=null, nonempty English text, and alignment_status=english_only. Matching by canon and provision to the frozen final Stage 5 progress confirms 13 rows still marked english_only with mechanically_assessed=true, source_span_present=true, and no latin_gap_review. Two candidates were excluded from the confirmed scope because the final progress row reflects a recovered split or registered bilingual amendment. The assessor source path uses latin_text or text and treats any source_witness object as Latin witness support.", "evidence": "tools/stage5_applicability_review.py: assess_clause; frozen current-baseline reconciled inventory and Stage 5 progress."},
            {"finding_id": "ST5-002", "severity": "MAJOR", "title": "Mitis Iudex c.1685 paired English text is from another provision", "affected_sample_rows": sum("ST5-002" in r["finding_ids"] for r in records), "evidence": "Stage 5 sample text hash and official Latin Motu Proprio c.1685 versus the paired Book VII English archive text."},
        ],
        "authority_checks": [
            {"instrument": "Pascite gregem Dei", "verified_fact": "Promulgated 23 May 2021; revised Book VI takes effect 8 December 2021 and abrogates the 1983 Book VI.", "url": "https://www.vatican.va/content/francesco/la/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html"},
            {"instrument": "Mitis Iudex Dominus Iesus", "verified_fact": "The 2015 amendments state an effective date of 8 December 2015.", "url": "https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html"},
            {"instrument": "Competentias quasdam decernere", "verified_fact": "Promulgated 11 February 2022; takes effect 15 February 2022; c.1308 §3 text is present.", "url": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html"},
            {"instrument": "De concordia inter Codices", "verified_fact": "Official text replaces c.112 and records promulgation by publication; the sample registry has no effective date, so no boundary conclusion is made.", "url": "https://press.vatican.va/content/salastampa/it/bollettino/pubblico/2016/09/15/0646/01457.html"},
        ],
    }


def make_stage7() -> dict:
    s = read("research/spot-check/snapshots/current-baseline/review/stage7/integration-registry.json")
    by_id = {r["dependency_id"]: r for r in s["dependencies"]}
    records = []
    for category in ("random", "high_risk"):
        for selected in SAMPLE["stage7"][category]:
            row = by_id[selected["dependency_id"]]
            status = row["status"]
            score = "PASS"
            finding_ids = []
            note = "The registry keeps this candidate partial/external and does not assert a cross-canon relationship without an exact theorem bridge."
            if status == "integrated":
                if not row.get("integrating_theorems") or not row.get("source_rule_availability", {}).get("declared"):
                    score = "MAJOR"
                    finding_ids = ["ST7-001"]
                    note = "The registry labels the row integrated but its exact theorem or source endpoint is not available."
                elif not all(t for t in row["integrating_theorems"]):
                    score = "UNRESOLVED"
                    note = "The integration theorem mapping is incomplete or could not be checked."
                else:
                    note = "Exact named theorem links and endpoint declarations exist. The theorem is conditional on its displayed case facts; it does not validate source interpretation or law in force."
                    if row["dependency_id"] == "stage2-2e9afe07070fe372":
                        score = "MINOR"
                        finding_ids = ["ST7-002"]
                        note += " The shared EventId/person fields in PiousGoodsCase are not read by the bridge predicates; same-case scope is supplied by one record, but identifier equality is not independently checked."
                    if row["dependency_id"] in {"stage2-d684c53d14fe0ea9", "stage2-b29d733bbae1140d", "stage2-2480a3bdb76acd26", "stage7-bridge-bookvi-bookvii-penal"}:
                        score = "MINOR"
                        finding_ids = ["ST7-003"]
                        note += " Typed identity fields are present in the shared case, but the mapped predicates consume Boolean scenario fields; this is a same-record abstraction, not a check that external identity records match."
            if status == "blocked":
                score = "PASS" if not row.get("integrating_theorems") else "UNRESOLVED"
                note = "The candidate stays blocked because an endpoint is unavailable; the registry does not infer a bridge."
            records.append({
                "audit_id": row["dependency_id"],
                "category": category,
                "source_canon": row["source_canon"],
                "target_canon": row["target_canon"],
                "source_book": row["source_book"],
                "target_book": row["target_book"],
                "status": status,
                "score": score,
                "finding_ids": finding_ids,
                "source_rule": row["source_rule"],
                "selected_target_rule": row.get("selected_target_rule"),
                "integrating_theorems": row.get("integrating_theorems", []),
                "source_rule_availability": row.get("source_rule_availability"),
                "target_rule_availability": row.get("target_rule_availability"),
                "evidence": row.get("evidence"),
                "assessment": note,
                "semantic_correctness_certified": False,
            })
    blocked = [r for r in s["dependencies"] if r["status"] == "blocked"]
    return {
        "stage": 7,
        "population": 1091,
        "population_definition": SAMPLE["stage7"]["population_definition"],
        "records": records,
        "supplemental_blocked_review": [
            {"dependency_id": r["dependency_id"], "source_canon": r["source_canon"], "target_canon": r["target_canon"], "status": r["status"], "disposition": r.get("disposition"), "score": "PASS"}
            for r in blocked
        ],
        "systematic_findings": [
            {"finding_id": "ST7-001", "severity": "MAJOR", "title": "Integrated registry row lacks exact theorem/endpoint", "evidence": "Sampled exact declaration and endpoint checks."},
            {"finding_id": "ST7-002", "severity": "MINOR", "title": "Pious-goods bridge identity fields are not consumed by predicates", "evidence": "CanonLaw/Stage7/PiousGoodsIntegration.lean: shared IDs exist in case record but predicates take Boolean fields only."},
            {"finding_id": "ST7-003", "severity": "MINOR", "title": "Shared-case IDs are not independently reconciled in some bridges", "evidence": "Sampled bridge structures use one case object; external identifiers remain context metadata rather than theorem premises."},
        ],
        "population_status_counts": s["dependency_counts"],
    }


def make_stage8() -> dict:
    artifact = read("research/spot-check/snapshots/current-baseline/research/stage8/results/definition-mappings.json")
    all_maps = artifact["definition_mappings"]
    by_id = {m["mapping_id"]: m for m in all_maps}
    records = []
    for category in ("random", "high_risk"):
        for sel in SAMPLE["stage8"][category]:
            m = by_id[sel["mapping_id"]]
            atoms = m.get("atoms", [])
            score = "PASS"
            finding_ids = []
            note = "The frozen mapping carries a kernel-verified correspondence label; the audit checked that metadata and retested the abstract formula, but had no contemporaneous Lean export to recertify source correspondence. Opaque predicates and source-term equalities remain unasserted; SAT is only an abstraction witness."
            if m.get("proof_correspondence") != "lean_kernel_verified" or not m.get("lean_certificate"):
                score = "MAJOR"
                finding_ids = ["ST8-001"]
                note = "The mapping lacks a renderable, kernel-verified Lean correspondence certificate."
            elif any(a.get("fact_asserted") is not False for a in atoms):
                score = "CRITICAL"
                finding_ids = ["ST8-002"]
                note = "An opaque proposition is asserted as a fact instead of remaining unknown."
            elif m.get("solver_check", {}).get("epistemic_status") != "abstract formula satisfiability only; free atoms are not evidence":
                score = "MINOR"
                finding_ids = ["ST8-003"]
                note = "Solver-result qualification is missing or unclear."
            records.append({
                "audit_id": m["mapping_id"],
                "mapping_id": m["mapping_id"],
                "category": category,
                "declaration": m["declaration"],
                "role": m["role"],
                "books": sorted({r["book"] for r in m.get("provision_refs", [])}),
                "provision_refs": m.get("provision_refs", []),
                "formula": m["formula"],
                "logical_features": m.get("logical_features", []),
                "solver_variables": m.get("solver_variables", {}),
                "opaque_atom_count": len(atoms),
                "all_opaque_atoms_unasserted": all(a.get("fact_asserted") is False for a in atoms),
                "proof_correspondence": m.get("proof_correspondence"),
                "solver_check": m.get("solver_check"),
                "score": score,
                "finding_ids": finding_ids,
                "assessment": note,
            })
    return {
        "stage": 8,
        "population": 7093,
        "population_definition": SAMPLE["stage8"]["population_definition"],
        "records": records,
        "coverage_context": artifact["coverage"],
        "systematic_findings": [
            {"finding_id": "ST8-001", "severity": "MAJOR", "title": "Missing Lean correspondence certificate", "evidence": "Selected mapping certificate field and generated correspondence inventory."},
            {"finding_id": "ST8-002", "severity": "CRITICAL", "title": "Opaque proposition asserted as evidence", "evidence": "Selected mapping atom fact_asserted field."},
            {"finding_id": "ST8-003", "severity": "MINOR", "title": "Solver result qualification is unclear", "evidence": "Selected mapping solver_check epistemic_status."},
            {"finding_id": "ST8-004", "severity": "MAJOR", "title": "Stage 7 registry is not an executable solver input", "evidence": "research/stage8/results/adapters.json reports solver_rules_from_registry=0; integration registry is metadata only."},
        ],
        "sample_semantics": "Sampled Stage 8 maps passed the audited abstract formula checks and carry stored kernel-verified correspondence labels; the audit does not recertify current Lean-source correspondence because contemporaneous Lean exports are absent from the frozen snapshot. The maps do not establish source truth, legislation, facts, or a cross-canon conclusion. The Stage 7 registry is not composed into the solver input.",
        "current_source_correspondence_recertified": False,
    }


def category_summary(records: list[dict], categories: list[str]) -> dict:
    result = {}
    for category in categories:
        subset = [r for r in records if r["category"] == category]
        result[category] = {"n": len(subset), "scores": dict(Counter(r["score"] for r in subset))}
    return result


def finite_population_interval(N: int, n: int, x: int, alpha: float = 0.05) -> dict:
    """Equal-tailed exact hypergeometric interval for the population count K."""
    from scipy.stats import hypergeom
    left, right = 0, N + 1
    while left < right:
        mid = (left + right) // 2
        if mid <= N and hypergeom.sf(x - 1, N, mid, n) >= alpha / 2:
            right = mid
        else:
            left = mid + 1
    lower = min(left, N)
    left, right = 0, N + 1
    while left < right:
        mid = (left + right) // 2
        if mid <= N and hypergeom.cdf(x, N, mid, n) >= alpha / 2:
            left = mid + 1
        else:
            right = mid
    upper = min(N, left - 1)
    return {"lower": lower / N, "upper": upper / N, "population_count_interval": [lower, upper], "method": "equal-tailed exact hypergeometric inversion"}


def one_sided_upper_finite_population(N: int, n: int, x: int, alpha: float = 0.05) -> dict:
    from scipy.stats import hypergeom
    left, right = 0, N + 1
    while left < right:
        mid = (left + right) // 2
        if mid <= N and hypergeom.cdf(x, N, mid, n) >= alpha:
            left = mid + 1
        else:
            right = mid
    upper = min(N, left - 1)
    return {"upper": upper / N, "population_count_upper": upper, "confidence": 1 - alpha, "method": "one-sided exact hypergeometric inversion"}


def random_statistical_summary(records: list[dict], population: int) -> dict:
    rows = [r for r in records if r["category"] == "random"]
    n = len(rows)
    counts = Counter(r["score"] for r in rows)
    rates = {}
    for score in ("PASS", "MINOR", "MAJOR", "CRITICAL", "UNRESOLVED"):
        x = counts[score]
        rates[score.lower()] = {
            "count": x,
            "estimate": x / n,
            "two_sided_95_ci": finite_population_interval(population, n, x),
        }
    major_critical = counts["MAJOR"] + counts["CRITICAL"]
    overall = {"count": major_critical, "estimate": major_critical / n}
    overall["one_sided_95_upper_if_zero"] = (
        one_sided_upper_finite_population(population, n, 0)
        if major_critical == 0 else None
    )
    overall["two_sided_95_ci"] = finite_population_interval(population, n, major_critical)
    return {"population_size": population, "sample_n": n, "score_counts": dict(counts), "rates": rates, "major_or_critical": overall}


def main():
    stages = [make_stage4(), make_stage5(), make_stage7(), make_stage8()]
    for stage in stages:
        name = f"stage{stage['stage']}-results.json"
        (HERE / name).write_text(json.dumps(stage, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    # E2E attempts use sampled Stage 7 interactions and attach exact sample
    # identities available from each stage. Same-canon rows are context only;
    # they do not establish identical provision or legislative-version scope.
    s7 = stages[2]
    candidates = [r for r in s7["records"] if r["category"] in {"random", "high_risk"}]
    integrated = [r for r in candidates if r["status"] == "integrated"]
    s4_rows, s5_rows, s8_rows = stages[0]["records"], stages[1]["records"], stages[3]["records"]
    def route_canons(route):
        return {int(route["source_canon"]), int(route["target_canon"])}
    def sample_refs(rows, canons):
        return [
            {"audit_id": r["audit_id"], "canon": r["canon"], "provision": r["provision"], "category": r["category"], "score": r["score"]}
            for r in rows if int(r["canon"]) in canons
        ]
    def overlap_count(route):
        canons = route_canons(route)
        return len(sample_refs(s4_rows, canons)) + len(sample_refs(s5_rows, canons))
    chosen = sorted(integrated, key=overlap_count, reverse=True)[:5]
    variants = [
        ("positive-premises", "Component conditions supplied as established/assumed inputs; theorem conclusion is conditional."),
        ("negative-near-miss", "One necessary condition is false; no conclusion may be derived from the remaining conditions."),
        ("unknown-applicability", "Source/version applicability is unresolved; no normative conclusion may be emitted."),
        ("identity-or-event-mismatch", "A distinct identity/event is supplied; the bridge must not transfer the other case's predicate."),
    ]
    e2e = []
    for route in chosen:
        canons = route_canons(route)
        s4_refs = sample_refs(s4_rows, canons)
        s5_refs = sample_refs(s5_rows, canons)
        endpoint_declarations = {route["source_rule"]}
        endpoint_declarations.update(x["constant"] for x in (route.get("target_rule_availability") or []))
        s8_refs = [
            {"mapping_id": r["mapping_id"], "declaration": r["declaration"], "score": r["score"]}
            for r in s8_rows if r["declaration"] in endpoint_declarations
        ]
        for idx, (variant, condition) in enumerate(variants, 1):
            e2e.append({
                "scenario_id": f"E2E-{route['audit_id']}-{idx}",
                "sampled_stage7_dependency_id": route["audit_id"],
                "canons": [route["source_canon"], route["target_canon"]],
                "books": [route["source_book"], route["target_book"]],
                "integration_status": route["status"],
                "theorems": route["integrating_theorems"],
                "stage4_same_canon_sample_rows": s4_refs,
                "stage5_same_canon_sample_rows": s5_refs,
                "stage8_exact_endpoint_mapping_sample_rows": s8_refs,
                "same_canon_scope_note": "Stage 4/5 references are same-canon sampled rows only; provision and legislative-version identity are not inferred from canon number. Empty Stage 8 list means no exact source/target endpoint declaration was among the selected Stage 8 mapping rows.",
                "scenario": variant,
                "independent_expected_behavior": condition,
                "stage4": "Exact Stage 4 endpoint formalizations are the theorem's explicit declarations; source/legal interpretation remains upstream and unverified.",
                "stage5": "Applicability evidence remains an explicit gate; unresolved sample evidence must not be treated as confirmed.",
                "stage7": "The named Lean bridge is present and conditionally proved; scenario properties are reviewed as explicit premises.",
                "stage8": "Stage 8 adapter imports registry metadata only and reports zero solver rules from Stage 7; no composed solver result is available.",
                "status": "BLOCKED_AT_STAGE7_TO_STAGE8_HANDOFF",
                "production_conclusion": None,
                "failure_origin": "Stage 8 adapter/handoff",
            })
    while len(e2e) < 20 and integrated:
        route = integrated[len(e2e) % len(integrated)]
        n = len(e2e) + 1
        e2e.append({
            "scenario_id": f"E2E-EXT-{n:02d}",
            "sampled_stage7_dependency_id": route["audit_id"],
            "canons": [route["source_canon"], route["target_canon"]],
            "books": [route["source_book"], route["target_book"]],
            "integration_status": route["status"],
            "theorems": route["integrating_theorems"],
            "scenario": "conflicting-or-incomplete-evidence",
            "independent_expected_behavior": "Preserve unknown/conflicting evidence; emit no composed legal conclusion.",
            "stage4": "Source-linked component rules are inputs only.",
            "stage5": "Applicability remains unresolved unless every gate is independently confirmed.",
            "stage7": "The bridge theorem remains conditional on its Lean premises.",
            "stage8": "No executable Stage 7 registry rule is imported.",
            "status": "BLOCKED_AT_STAGE7_TO_STAGE8_HANDOFF",
            "production_conclusion": None,
            "failure_origin": "Stage 8 adapter/handoff",
        })
    end_to_end = {
        "planned_scenarios": 20,
        "evaluated_scenarios": len(e2e),
        "completed_full_chain": 0,
        "blocked_at_handoff": sum(r["status"] == "BLOCKED_AT_STAGE7_TO_STAGE8_HANDOFF" for r in e2e),
        "records": e2e,
        "finding": {"finding_id": "E2E-001", "severity": "MAJOR", "title": "Stage 7 integrated theorems are not executable through Stage 8", "evidence": "Stage 8 adapter reports solver_rules_from_registry=0. Individual Stage 8 component mappings cannot stand in for the missing bridge mapping."},
        "limitation": "These are substantive end-to-end handoff attempts, not successful legal conclusions. They test that the pipeline withholds conclusions at the known missing adapter boundary.",
    }
    (HERE / "end-to-end-results.json").write_text(json.dumps(end_to_end, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    categories = {
        4: ["random", "high_risk", "recently_completed"],
        5: ["random", "high_risk"],
        7: ["random", "high_risk"],
        8: ["random", "high_risk"],
    }
    summaries = {f"stage{s['stage']}": category_summary(s["records"], categories[s["stage"]]) for s in stages}
    random_stats = {f"stage{s['stage']}": random_statistical_summary(s["records"], s["population"]) for s in stages}
    baseline_book6 = read("research/spot-check/snapshots/current-baseline/review/stage4/book6-coverage.json")
    current_book6 = read("review/stage4/book6-coverage.json")
    current_stage8_coverage = read("research/stage8/results/coverage.json")
    baseline_book6_math = baseline_book6["mathematical_coverage"]
    current_book6_math = current_book6["mathematical_coverage"]
    baseline_implementations = read("research/spot-check/implementations-manifest.json")["files"]
    baseline_penal_sha = next(x["sha256"] for x in baseline_implementations if x["path"] == "CanonLaw/Stage4/PenalLaw.lean")
    current_penal_sha = hashlib.sha256((ROOT / "CanonLaw/Stage4/PenalLaw.lean").read_bytes()).hexdigest()
    book6_update = {
        "user_reported_status": "Book VI complete",
        "audit_baseline_captured_at_local": read("research/spot-check/snapshots/frozen-input-manifest.json")["captured_at_local"],
        "audit_baseline_book6_complete": baseline_book6_math["complete_clause_witnesses"],
        "audit_baseline_book6_partial": baseline_book6_math["partial_clause_witnesses"],
        "current_stage4_coverage_artifact_complete": current_book6_math["complete_clause_witnesses"],
        "current_stage4_coverage_artifact_partial": current_book6_math["partial_clause_witnesses"],
        "current_stage4_coverage_rate": current_book6_math["coverage_rate"],
        "current_stage4_mapped_assumed_rule_count": current_book6_math["assumed_rule_mapped_theorems"],
        "current_stage4_mapped_assumed_consequence_count": current_book6_math["assumed_consequence_mapped_theorems"],
        "current_1983_source_witnesses_agent_visually_collated": current_book6_math["historical_agent_visually_collated_witnesses"],
        "current_1983_source_witnesses_total": baseline_book6["structural_reconciliation"]["archive_clause_witness_count"],
        "independent_transcription_review_complete": False,
        "current_stage8_book6_eligible_provisions": current_stage8_coverage["6"]["source_mapping_coverage"]["eligible_completed_provisions"],
        "current_stage8_book6_mapped_provisions": current_stage8_coverage["6"]["provisions"],
        "current_stage8_stage7_registry_solver_rules": read("research/stage8/results/analysis.json")["adapters"]["stage7"]["solver_rules_from_registry"],
        "stage4_penal_law_baseline_sha256": baseline_penal_sha,
        "stage4_penal_law_current_sha256": current_penal_sha,
        "stage4_penal_law_changed_since_audit_baseline": baseline_penal_sha != current_penal_sha,
        "statistical_interpretation": "All 390-item estimates and confidence intervals remain tied to the frozen near-final baseline and are not estimates for the post-finalization Book VI population.",
        "legal_scope_limit": "Mathematical coverage does not certify historical transcription, canonical interpretation, amendment completeness, law in force, or case facts.",
    }
    (HERE / "book6-finalization-update.json").write_text(json.dumps(book6_update, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    summary = {
        "audit_id": "lean-canon-independent-spot-check-2026-12-19",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "planned_items": 390,
        "audited_items": sum(len(s["records"]) for s in stages),
        "sampling_seed": 42,
        "sampling_manifest": "sample-manifest.json",
        "sampling_categories_are_reported_separately": True,
        "population_sizes": {f"stage{s['stage']}": s["population"] for s in stages},
        "scores_by_category": summaries,
        "random_sample_statistics": random_stats,
        "confidence_interval_method": "Finite-population, equal-tailed exact hypergeometric intervals; one-sided exact 95% upper bound for zero observed major/critical errors. Targeted strata are not used for population estimates.",
        "end_to_end": {k: end_to_end[k] for k in ("planned_scenarios", "evaluated_scenarios", "completed_full_chain", "blocked_at_handoff")},
        "correctness_claim": "No independent certification of canonical legal interpretation or law in force. Scores apply to sampled artifact behavior and evidence only.",
        "book6_snapshot": "The sampled audit baseline was captured while Book VI was near-final. The user has since reported Book VI complete; the current local coverage artifact records 462 complete and 0 partial clause witnesses. The original sample and confidence intervals remain specific to the near-final baseline.",
        "book6_finalization_update": book6_update,
        "known_snapshot_drift": "At the frozen audit baseline, Book VI coverage was 434 complete/28 partial. The current Stage 4 coverage artifact records 462/0; current Stage 8 coverage also lists 462 eligible Book VI provisions. Stage 4 Book IV source and coverage files also changed after the baseline. Stage 8 audit mappings are preserved from the baseline, and current Lean-source correspondence was not recertified by this spot check.",
        "post_freeze_delta_artifact": "post-freeze-delta.json",
    }
    (HERE / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    with (HERE / "findings.csv").open("w", newline="", encoding="utf-8-sig") as f:
        w = csv.DictWriter(f, fieldnames=["finding_id", "severity", "stage", "sample_category", "stable_id", "canon", "provision", "title", "expected_behavior", "observed_behavior", "evidence", "likely_root_cause", "estimated_scope"])
        w.writeheader()
        rows = [
            ("ST4-001", "CRITICAL", 4, "high_risk", "CIC:869:p2@archive-853b93dd0ad7", 869, "p2", "Conditional baptism direction reversed", "Do not administer unless a serious doubt remains after source investigation.", "The encoded implication makes the condition trigger conditional baptism.", "CanonLaw/Stage4/BaptismAndConfirmation.lean; source-first-stage4.json", "Requirement/action direction inversion.", "One clear sampled rule; similar implication templates require review."),
            ("ST4-002", "CRITICAL", 4, "recently_completed", "CIC:1388:p1@1983-aas-85cd71a9fcf1", 1388, "p1", "Wrong 1983 penal offense encoded", "Model the Latin sacramental-seal offense.", "The implementation models an ordination-jurisdiction offense.", "CanonLaw/Stage4/PenalLaw.lean; pinned 1983 AAS Latin text", "Source/version misbinding to a different canon's English wording.", "At least one provision; inspect neighboring Book VI source/version mappings."),
            ("ST4-003", "CRITICAL", 4, "recently_completed", "CIC:1392:main@1983-aas-85cd71a9fcf1", 1392, "main", "Wrong 1983 penal offense encoded", "Model clerical/religious trading contrary to canons.", "The implementation models abandonment of ministry.", "CanonLaw/Stage4/PenalLaw.lean; pinned 1983 AAS Latin text", "English/Latin source pairing or canon-identity drift.", "At least one provision; inspect all 1983 Book VI rule/source pairings."),
            ("ST4-030", "UNRESOLVED", 4, "random", "CIC:877:p2@archive-853b93dd0ad7", 877, "p2", "Pinned Book IV source witness has embedded unrelated phrase", "Source witness should contain only the assigned paragraph or clearly flag contamination.", "The pinned raw HTML paragraph contains unrelated c.2 wording within c.877 §2.", "data/raw/32944061c9a7ac8d.html; source SHA-256 853b93dd0ad7…", "Source-page extraction/capture anomaly.", "One sampled source paragraph; adjacent Book IV spans should be checked."),
            ("ST5-001", "CRITICAL", 5, "random/high_risk", "CIC:1177:p3@archive-853b93dd0ad7; CIC:1183:p3@archive-853b93dd0ad7", 1177, "p3", "English fallback credited as Latin source", "English-only alignment must stay without a Latin witness and remain unresolved.", "Fallback text is stored in the Latin field and a nonempty page witness marks it mechanically assessed.", "tools/stage5_applicability_review.py: assess_clause; source-first-stage5.json", "`latin_text or text` fallback and `source_witness` object-presence test do not verify language or exact span.", "13 confirmed final progress rows; 15 raw inventory candidates, 2 excluded after final identity reconciliation."),
            ("ST5-002", "MAJOR", 5, "random", "CIC:1685:main@CIC:1685:whole:mitis_iudex_2015", 1685, "main", "Mitis Iudex English witness mapped to another provision", "Pair the exact c.1685 Latin with its corresponding translation or mark translation unavailable.", "The paired English text is c.1687 notification/register wording.", "Mitis Iudex official Latin and sample paired English archive text", "Translation witness identity/alignment not validated.", "At least this registered provision; review other amendment translation pairings."),
            ("ST7-002", "MINOR", 7, "random", "stage2-2e9afe07070fe372", 325, "main", "Pious-goods bridge has decorative identity fields", "Shared disposition/ordinary identity should be explicit in predicates or marked as scenario context.", "Bridge predicates consume Boolean fields; EventId/ordinary fields are unused.", "CanonLaw/Stage7/PiousGoodsIntegration.lean", "Identity fields are descriptive, not a proof premise.", "One sampled bridge; check similar Stage 7 case structures."),
            ("ST8-004", "MAJOR", 8, "systematic", "Stage 7 registry", "", "", "No Stage 7 bridge is executable through Stage 8", "A completed cross-canon theorem should be represented in the executable mapping or explicitly unavailable.", "Stage 8 adapter exposes 48 links as metadata but reports zero solver rules from the registry.", "research/stage8/results/adapters.json; review/stage7/integration-registry.json", "Stage 7 handoff adapter not implemented.", "All Stage 7 registry integrations."),
            ("E2E-001", "MAJOR", "E2E", "n=20", "multiple", "", "", "End-to-end route stops at Stage 7 to Stage 8 handoff", "A chain should preserve source/applicability conditions through execution.", "All 20 attempted chains stop before an executable composed result; no conclusion is emitted.", "end-to-end-results.json; Stage 8 adapters.json", "No executable rule import for Stage 7 theorem registry.", "All cross-stage scenarios depending on Stage 7."),
        ]
        for x in rows:
            w.writerow(dict(zip(w.fieldnames, x)))

    (HERE / "progress.md").write_text(
        "# Spot-check audit progress\n\n"
        f"Checkpoint generated {summary['created_utc']}. All 390 sampled items now have item-level scores.\n\n"
        "## Frozen stages\n\n"
        "- Stage 4: 100 random, 30 high-risk, 20 recently completed. Source-first review and frozen module links recorded.\n"
        "- Stage 5: 60 random, 20 high-risk. Source, version, and unresolved-applicability fields recorded.\n"
        "- Stage 7: 60 random and 20 high-risk; both blocked candidates were separately inspected.\n"
        "- Stage 8: 60 random and 20 high-risk; sampled formulas have correspondence metadata and solver check fields.\n"
        "- End-to-end: 20 scenario attempts are recorded; all stop at the Stage 7 to Stage 8 adapter.\n\n"
        "## Book VI finalization update\n\n"
        "The user has now reported Book VI complete. The frozen baseline recorded 434 complete and 28 partial clause witnesses; the current Stage 4 coverage artifact records 462 complete and 0 partial. The current Stage 8 coverage also lists 462 eligible Book VI provisions. The original 390-item sample and its intervals remain tied to the frozen near-final baseline. Current coverage does not certify transcription, interpretation, amendment completeness, or law in force. See `book6-finalization-update.json`.\n\n"
        "## Verification boundary\n\n"
        "The 16 frozen input hashes, 390-item sample, Stage 5 provenance checks, Stage 7 theorem links, and 321 synthetic Stage 8/Z3 comparisons passed. Stage 5 (6 tests), Stage 7 (6 tests), Stage 8 engine (28 tests), the Stage 5 Lean test, five targeted Stage 7 builds, and full `lake build` (1,986 jobs) passed. The full build reported linter warnings. The frozen Stage 8 mapping artifact has no contemporaneous Lean exports in the snapshot, so current Lean-source correspondence was not recertified. Command outcomes are recorded in `verification-results.json`.\n",
        encoding="utf-8")


if __name__ == "__main__":
    main()
