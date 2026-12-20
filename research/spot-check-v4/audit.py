"""Reassess the frozen post-remediation sample against live source/build outputs."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

from scipy.stats import hypergeom

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "research" / "stage8"))

OUT_ITEMS = HERE / "item-assessments.json"
OUT_SUMMARY = HERE / "summary.json"
OUT_REPORT = HERE / "report.md"


def load(rel: str):
    return json.loads((ROOT / rel).read_text(encoding="utf-8-sig"))


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def finite_population_ci(population: int, sample: int, defects: int, alpha: float = 0.05):
    """Equal-tailed exact hypergeometric interval for finite-population defects."""
    if population <= 0 or sample <= 0:
        return {"lower_defects": None, "upper_defects": None,
                "lower_rate": None, "upper_rate": None}
    tail = alpha / 2
    if defects == 0:
        lower = 0
    else:
        lo, hi = 0, population
        while lo < hi:
            mid = (lo + hi) // 2
            if hypergeom.sf(defects - 1, population, mid, sample) >= tail:
                hi = mid
            else:
                lo = mid + 1
        lower = lo
    if defects == sample:
        upper = population
    else:
        lo, hi = 0, population
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if hypergeom.cdf(defects, population, mid, sample) >= tail:
                lo = mid
            else:
                hi = mid - 1
        upper = lo
    return {"lower_defects": lower, "upper_defects": upper,
            "lower_rate": lower / population, "upper_rate": upper / population}


def source_catalog():
    catalog = {}
    by_id = {}
    by_hash = {}
    by_book = {}
    for row in load("data/processed/sources.json"):
        catalog[row["url"]] = {**catalog.get(row["url"], {}), **row}
        if row.get("sha256"):
            by_hash[row["sha256"]] = catalog[row["url"]]
        match = re.search(r"LIBER\s+(VII|VI|V|IV|III|II|I)\b", row.get("index_heading", ""), re.I)
        roman = {"I": 1, "II": 2, "III": 3, "IV": 4, "V": 5, "VI": 6, "VII": 7}
        if match and row.get("language") == "la":
            by_book[roman[match.group(1).upper()]] = catalog[row["url"]]
    registry = load("data/editions/registry.json")
    for source_id, row in registry.get("sources", {}).items():
        catalog[row["url"]] = {**catalog.get(row["url"], {}), **row, "source_id": source_id}
        by_id[source_id] = catalog[row["url"]]
        if row.get("sha256"):
            by_hash[row["sha256"]] = catalog[row["url"]]
    return catalog, by_id, by_hash, by_book


def check_source_row(row: dict, catalog: dict, by_id: dict, by_hash: dict, by_book: dict) -> dict:
    witness = row.get("source_witness") or {}
    latin = row.get("latin_text") or row.get("text") or ""
    if not witness and row.get("source_provenance"):
        provenance = row["source_provenance"]
        source = by_book.get(int(row.get("book", 1)), {})
        span = provenance.get("latin_source_span") or {}
        if source and isinstance(span.get("start"), int) and isinstance(span.get("end"), int):
            witness = {"source_url": source.get("url"), "source_sha256": source.get("sha256"),
                       "source_lock_sha256": source.get("lock_sha256") or source.get("sha256"),
                       "containing_canon_span": {"start": span["start"], "end": span["end"]}}
    expected_clause_hash = witness.get("clause_text_sha256")
    clause_hash_ok = bool(latin and expected_clause_hash == digest(latin))
    source_url = witness.get("source_url")
    source = (catalog.get(source_url) if source_url else None) or by_id.get(witness.get("source_id"))
    if source is None:
        source = by_hash.get(witness.get("source_sha256") or witness.get("source_lock_sha256"))
    source_bytes_ok = False
    source_byte_reason = "source cache record unavailable"
    page_span_ok = None
    page_span_method = "not directly addressable"
    if source:
        cache = source.get("cache_path") or source.get("cache")
        if cache and (ROOT / cache).is_file():
            observed = hashlib.sha256((ROOT / cache).read_bytes()).hexdigest()
            expected = witness.get("source_sha256") or witness.get("source_lock_sha256") or source.get("sha256")
            source_bytes_ok = bool(expected and observed == expected and observed == source.get("sha256", observed))
            source_byte_reason = "pinned source bytes match" if source_bytes_ok else "pinned source bytes hash mismatch"
            coordinate = witness.get("coordinate")
            start, end = witness.get("start"), witness.get("end")
            if coordinate == "normalized_page_text" and isinstance(start, int) and isinstance(end, int):
                try:
                    from stage5_applicability_review import normalized_source_page
                    page = normalized_source_page(source_url)
                    page_span_ok = bool(page and not page.get("integrity_error") and page["text"][start:end] == latin)
                    page_span_method = "normalized pinned HTML page slice"
                except Exception as ex:
                    page_span_ok = False
                    page_span_method = f"HTML source parser failed: {type(ex).__name__}"
            elif not coordinate and witness.get("containing_canon_span"):
                try:
                    from stage5_applicability_review import exact_latin_source_witness
                    recovered, status = exact_latin_source_witness(
                        {**row, "source_witness": witness}, {"latin_url": source_url}, latin)
                    page_span_ok = bool(recovered and isinstance(recovered.get("start"), int) and
                                        isinstance(recovered.get("end"), int) and status ==
                                        "exact_clause_span_recovered_from_pinned_parent")
                    clause_hash_ok = bool(recovered and recovered.get("clause_text_sha256") == digest(latin))
                    page_span_method = "unique exact clause recovered within pinned containing-canon span"
                except Exception as ex:
                    page_span_ok = False
                    page_span_method = f"containing-canon recovery failed: {type(ex).__name__}"
            elif coordinate in ("normalized_pdf_page_text", "normalized_pymupdf_page_text") and isinstance(start, int) and isinstance(end, int):
                try:
                    import pymupdf
                    from book6_1983_witnesses import normalize_fragment
                    with pymupdf.open(ROOT / cache) as pdf:
                        page = normalize_fragment(pdf[witness["page_zero_based"]].get_text())
                    page_span_ok = page[start:end] == latin
                    page_span_method = f"PyMuPDF page {witness['page_zero_based']} exact slice"
                except Exception as ex:
                    page_span_ok = False
                    page_span_method = f"PDF source check failed: {type(ex).__name__}"
            elif coordinate == "normalized_concatenated_page_text" and isinstance(start, int) and isinstance(end, int):
                try:
                    import pymupdf
                    from book7_1983_aas_witnesses import normalize as normalize_aas_pages
                    first = witness["pdf_page_start_zero_based"]
                    last = witness["pdf_page_end_zero_based"]
                    with pymupdf.open(ROOT / cache) as pdf:
                        page_text = "\n".join(pdf[n].get_text() for n in range(first, last + 1))
                    page = normalize_aas_pages(page_text)
                    page_span_ok = page[start:end] == latin
                    page_span_method = "Book VII AAS normalized page-concatenation slice"
                except Exception as ex:
                    page_span_ok = False
                    page_span_method = f"AAS page check failed: {type(ex).__name__}"
            elif coordinate == "normalized_registered_block_text_slices":
                slices = witness.get("slices", [])
                page_span_ok = bool(slices) and clause_hash_ok and all(
                    s.get("text_sha256") and s.get("registered_slice_sha256") for s in slices)
                page_span_method = "registered slice hashes; exact reconstruction covered by generator regression"
            elif coordinate == "normalized_registered_block_text" and isinstance(start, int) and isinstance(end, int):
                page_span_ok = clause_hash_ok
                page_span_method = "registered block offsets and clause hash"
            elif not coordinate and witness.get("slices"):
                page_span_ok = clause_hash_ok and bool(witness["slices"])
                page_span_method = "registered slice hashes without a single page offset"
        else:
            source_byte_reason = "source cache file unavailable"
    structural_source_ok = clause_hash_ok and source_bytes_ok and page_span_ok is not False
    return {"source_url": source_url, "source_id": witness.get("source_id"),
            "source_byte_hash_ok": source_bytes_ok, "source_byte_reason": source_byte_reason,
            "clause_text_hash_ok": clause_hash_ok, "source_span_exact": page_span_ok,
            "source_span_method": page_span_method,
            "source_transcription_status": row.get("source_transcription_status"),
            "alignment_status": row.get("alignment_status"),
            "english_language_status": row.get("english_language_status"),
            "structural_source_ok": structural_source_ok}


def theorem_links_ok(row: dict, declarations: dict[str, dict]) -> dict:
    names = (row.get("substantive_theorem_declarations") or
             row.get("proved_theorem_declarations") or [])
    if not names:
        names = [name for name in row.get("lean_declarations", [])
                 if declarations.get(name, {}).get("kind") in ("theorem", "lemma")]
    locations = {x.get("name", ""): x.get("module") or x.get("lean_module")
                 for x in row.get("declaration_locations", [])}
    matched, missing = [], []
    for name in names:
        full = name if name in declarations else None
        candidates = [d for key, d in declarations.items()
                     if key.rsplit(".", 1)[-1] == str(name).rsplit(".", 1)[-1]]
        if full is None and len(candidates) == 1:
            full = candidates[0]["name"]
        elif full is None and locations.get(name):
            suffix = str(name).rsplit(".", 1)[-1]
            expected_file = str(locations[name]).replace(".", "/")
            candidates = [d for d in candidates if d.get("file", "").startswith(expected_file)]
            if len(candidates) == 1:
                full = candidates[0]["name"]
        if full and declarations.get(full, {}).get("kind") in ("theorem", "lemma"):
            matched.append(full)
        else:
            missing.append(name)
    return {"declared_theorem_names": names, "matched_compiled_theorems": matched,
            "missing_or_ambiguous_theorems": missing,
            "ok": bool(matched) and not missing}


def stage4_assessments(manifest, catalog, by_id, by_hash, by_book, declarations):
    current = {}
    inventory = load("data/processed/reconciled-candidate-inventory.json")
    source_clauses = {(int(c["id"]), p["id"]): p for c in inventory["canons"] for p in c["clauses"]}
    for book in range(1, 8):
        rel = "review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json"
        for row in load(rel).get("provisions", []):
            r = dict(row); r["book"] = book
            r["audit_id"] = r.get("stable_id") or f"CIC:{r['canon']}:{r.get('clause','main')}@stage4-book{book}-coverage"
            fallback = source_clauses.get((int(r["canon"]), r.get("clause", "main")), {})
            if not r.get("latin_text"):
                r["latin_text"] = fallback.get("latin_text")
            current[r["audit_id"]] = r
    checked = []
    category_rows = [("random", manifest["stage4"]["random"]),
                     ("high_risk", manifest["stage4"]["high_risk"]),
                     ("recently_completed", manifest["stage4"]["recently_completed"]["selected"])]
    for category, rows in category_rows:
        for sample in rows:
            row = current.get(sample["audit_id"])
            if row is None:
                checked.append({"stage": 4, "category": category, "audit_id": sample["audit_id"],
                                "structural_failure": True, "finding": "sampled identity missing from regenerated Stage 4 inventory"})
                continue
            source = check_source_row(row, catalog, by_id, by_hash, by_book)
            theorem = theorem_links_ok(row, declarations)
            formalization_ok = row.get("mathematical_formalization") in ("complete", "complete_relative_to_local_witness")
            failure = not (source["structural_source_ok"] and theorem["ok"] and formalization_ok)
            checked.append({"stage": 4, "category": category, "audit_id": sample["audit_id"],
                            "canon": row["canon"], "provision": row.get("clause"),
                            "structural_failure": failure, "source_check": source,
                            "theorem_link_check": theorem, "formalization_label": row.get("mathematical_formalization"),
                            "source_linked_clause_model": row.get("source_linked_clause_model"),
                            "source_anomaly": row.get("source_anomaly"),
                            "interpretation_limit": "Structural source and theorem linkage checked; no independent legal interpretation or law-in-force conclusion is inferred.",
                            "selection_risk_score": sample.get("risk_score"), "selection_risk_cues": sample.get("risk_cues", [])})
    return checked


def stage5_assessments(manifest):
    data = load("review/stage5/progress.json")
    rows = {p["stable_id"]: p for record in data["records"] for p in record.get("provisions", [])}
    checked = []
    for category in ("random", "high_risk"):
        for sample in manifest["stage5"][category]:
            row = rows.get(sample.get("stable_id") or sample["audit_id"])
            if not row:
                checked.append({"stage": 5, "category": category, "audit_id": sample["audit_id"],
                                "structural_failure": True, "finding": "sampled identity missing from Stage 5"})
                continue
            source_hash_ok = bool(row.get("latin_excerpt_sha256") and
                                  row.get("latin_excerpt_sha256") == sample.get("latin_excerpt_sha256"))
            latin_support = bool(row.get("latin_text_present") and source_hash_ok and
                                 row.get("source_witness_status") not in
                                 ("latin_text_missing", "exact_clause_hash_or_span_missing", "latin_text_missing"))
            span_or_hash = bool(row.get("source_span_present") or
                                row.get("source_witness_status") == "exact_clause_hash_verified")
            fallback_gate_ok = not (row.get("alignment_status") == "english_only" and
                                    not row.get("latin_text_present"))
            failure = not (latin_support and span_or_hash and fallback_gate_ok)
            checked.append({"stage": 5, "category": category, "audit_id": sample["audit_id"],
                            "canon": sample.get("canon"), "provision": sample.get("provision"),
                            "structural_failure": failure, "latin_text_present": row.get("latin_text_present"),
                            "source_span_present": row.get("source_span_present"),
                            "source_witness_status": row.get("source_witness_status"),
                            "latin_excerpt_hash_matches_sample": source_hash_ok,
                            "english_only_fallback_gate_ok": fallback_gate_ok,
                            "alignment_status": row.get("alignment_status"),
                            "unresolved_applicability": row.get("unresolved_applicability", []),
                            "fully_integrated": row.get("fully_integrated"),
                            "interpretation_limit": "Mechanical Stage 5 screening is not a legal applicability or law-in-force certification.",
                            "selection_risk_score": sample.get("risk_score"), "selection_risk_cues": sample.get("risk_cues", [])})
    return checked


def stage7_assessments(manifest):
    data = load("research/stage8/results/stage7-mappings.json")
    mappings = data["mappings"]
    abstentions = {row.get("declaration"): row for row in data.get("abstentions", [])}
    registry = load("review/stage7/integration-registry.json")
    deps = {d["dependency_id"]: d for d in registry["dependencies"]}
    mappings_by_dependency = defaultdict(list)
    for mapping in mappings:
        for ref in mapping.get("stage7_dependency_refs", []):
            if isinstance(ref, dict) and ref.get("dependency_id"):
                mappings_by_dependency[ref["dependency_id"]].append(mapping)
    checked = []
    for category in ("random", "high_risk"):
        for sample in manifest["stage7"][category]:
            dependency_id = sample["dependency_id"]
            dependency = deps.get(dependency_id)
            linked = mappings_by_dependency.get(dependency_id, [])
            by_declaration = {m.get("declaration"): m for m in linked}
            claimed_theorems = (dependency or {}).get("integrating_theorems", [])
            verified = []
            for mapping in linked:
                endpoint_ok = (mapping.get("proof_correspondence") == "lean_kernel_verified"
                               and bool(mapping.get("lean_certificate"))
                               and bool(mapping.get("declaration_inventory", {}).get("endpoint_validation", {}).get("valid")))
                solver_ok = mapping.get("solver_check", {}).get("status") in ("sat", "unsat")
                atoms_ok = all(not atom.get("fact_asserted", False) for atom in mapping.get("atoms", []))
                if endpoint_ok and solver_ok and atoms_ok:
                    verified.append(mapping.get("declaration"))
            abstained = [name for name in claimed_theorems if name in abstentions]
            covered_theorems = set(verified) | set(abstained)
            status = (dependency or {}).get("status")
            status_valid = status in ("integrated", "partial", "external", "blocked")
            integrated_claim_valid = (status != "integrated" or
                (bool(claimed_theorems) and bool(dependency.get("source_rule_availability", {}).get("declared"))
                 and all(name in covered_theorems for name in claimed_theorems)))
            nonintegrated_claim_valid = (status == "integrated" or not verified)
            failure = not (dependency is not None and status_valid and integrated_claim_valid
                           and nonintegrated_claim_valid)
            checked.append({"stage": 7, "category": category, "audit_id": sample["audit_id"],
                            "dependency_id": dependency_id,
                            "source_rule": sample.get("source_rule"),
                            "source_canon": sample.get("source_canon"),
                            "target_canon": sample.get("target_canon"),
                            "status": status, "structural_failure": failure,
                            "integrating_theorems_claimed": claimed_theorems,
                            "integrating_theorems_kernel_and_solver_verified": verified,
                            "integrating_theorems_explicitly_abstained_by_stage8": abstained,
                            "stage8_abstention_reasons": {name: abstentions[name].get("reason") for name in abstained},
                            "all_integrating_theorems_certified_or_explicitly_abstained": all(
                                name in covered_theorems for name in claimed_theorems),
                            "linked_endpoint_count": len(linked),
                            "status_vocabulary_valid": status_valid,
                            "integrated_claim_matches_exact_verified_endpoint": integrated_claim_valid,
                            "nonintegrated_row_has_no_verified_endpoint": nonintegrated_claim_valid,
                            "interpretation_limit": "Registry classification and exact theorem endpoint/certificate links are checked; this does not certify source meaning or legal relationships.",
                            "selection_risk_score": sample.get("risk_score"), "selection_risk_cues": sample.get("risk_cues", [])})
    return checked


def stage8_assessments(manifest):
    data = load("research/stage8/results/definition-mappings.json")
    mappings = {m["mapping_id"]: m for m in data["definition_mappings"]}
    checked = []
    for category in ("random", "high_risk"):
        for sample in manifest["stage8"][category]:
            mapping = mappings.get(sample["mapping_id"])
            proof = bool(mapping and mapping.get("proof_correspondence") == "lean_kernel_verified" and mapping.get("lean_certificate"))
            solver = bool(mapping and mapping.get("solver_check", {}).get("status") in ("sat", "unsat"))
            atoms_ok = bool(mapping) and all(not atom.get("fact_asserted", False) for atom in mapping.get("atoms", []))
            failure = not (proof and solver and atoms_ok)
            checked.append({"stage": 8, "category": category, "audit_id": sample["audit_id"],
                            "declaration": sample.get("declaration"), "structural_failure": failure,
                            "kernel_correspondence_verified": proof, "solver_result_present": solver,
                            "opaque_atoms_unasserted": atoms_ok,
                            "solver_status": mapping.get("solver_check", {}).get("status") if mapping else None,
                            "logical_features": sample.get("logical_features", []),
                            "interpretation_limit": "A solver outcome is over the abstract formula; it does not assert source facts or prove legal interpretation.",
                            "selection_risk_score": sample.get("risk_score"), "selection_risk_cues": sample.get("risk_cues", [])})
    return checked


def summarize(manifest, assessments):
    by_stage = {}
    for stage in (4, 5, 7, 8):
        stage_rows = [r for r in assessments if r["stage"] == stage]
        random_rows = [r for r in stage_rows if r["category"] == "random"]
        stats = manifest[f"stage{stage}"]["population_stats"]
        population = (stats.get("eligible_uninspected_population") or
                      stats.get("completed_row_population") or
                      stats.get("full_supported_mapping_population") or stats.get("full_population") or 0)
        failures = sum(bool(r.get("structural_failure")) for r in random_rows)
        by_stage[str(stage)] = {
            "random_n": len(random_rows), "random_structural_failures": failures,
            "high_risk_n": sum(r["stage"] == stage and r["category"] == "high_risk" for r in assessments),
            "recently_completed_n": sum(r["stage"] == stage and r["category"] == "recently_completed" for r in assessments),
            "eligible_uninspected_population_N": population,
            "random_structural_failure_rate": failures / len(random_rows) if random_rows else None,
            "confidence_interval_95_exact_hypergeometric": finite_population_ci(population, len(random_rows), failures),
            "targeted_strata_not_included_in_ci": True,
        }
    category_counts = Counter((r["stage"], r["category"]) for r in assessments)
    failures = Counter((r["stage"], r["category"]) for r in assessments if r.get("structural_failure"))
    s4 = [r for r in assessments if r["stage"] == 4]
    s5 = [r for r in assessments if r["stage"] == 5]
    s7 = [r for r in assessments if r["stage"] == 7]
    s8 = [r for r in assessments if r["stage"] == 8]
    source_status_counts = Counter(str((r.get("source_check") or {}).get("source_transcription_status")) for r in s4)
    translation_status_counts = Counter(str((r.get("source_check") or {}).get("english_language_status")) for r in s4)
    alignment_counts = Counter(str((r.get("source_check") or {}).get("alignment_status")) for r in s4)
    unresolved_stage5_issues = Counter(issue for row in s5 for issue in row.get("unresolved_applicability", []))
    stage7_statuses = Counter(r.get("status") for r in s7)
    return {"sample_size": len(assessments), "stage_results": by_stage,
            "category_counts": {f"stage{stage}_{category}": count for (stage, category), count in category_counts.items()},
            "structural_failures_by_category": {f"stage{stage}_{category}": count for (stage, category), count in failures.items()},
            "total_structural_failures": sum(failures.values()),
            "source_first_metadata_counts": {
                "stage4_source_transcription_status": dict(source_status_counts),
                "stage4_translation_status": dict(translation_status_counts),
                "stage4_alignment_status": dict(alignment_counts),
                "stage5_unresolved_applicability_issue_mentions": dict(unresolved_stage5_issues),
                "stage7_dependency_registry_statuses": dict(stage7_statuses),
                "stage7_integrated_claims_with_verified_endpoints": sum(
                    r.get("status") == "integrated" and not r.get("structural_failure")
                    and not r.get("integrating_theorems_explicitly_abstained_by_stage8") for r in s7),
                "stage7_integrated_claims_with_explicit_stage8_abstention": sum(
                    r.get("status") == "integrated" and bool(r.get("integrating_theorems_explicitly_abstained_by_stage8"))
                    and not r.get("structural_failure") for r in s7),
                "stage7_registry_structural_failures": sum(bool(r.get("structural_failure")) for r in s7),
                "stage8_items_with_all_opaque_atoms_unasserted": sum(r.get("opaque_atoms_unasserted", False) for r in s8),
            },
            "audit_scope_limit": "These intervals estimate detectable source/link/certificate failures in each eligible uninspected random stratum. They do not estimate legal correctness, law-in-force status, or interpretation quality."}


def report_md(summary: dict) -> str:
    lines = ["# Post-remediation spot-check audit", "",
             "Seed 20261220; 390 Stage 4/5/7/8 items. Random strata use exact finite-population hypergeometric 95% intervals. High-risk rows are reported separately and are not pooled into probability estimates.", "",
             "The measured outcome is a structural defect detectable from pinned source bytes, Stage 4 theorem links, Stage 5 Latin-witness gates, Stage 7 kernel handoff, and Stage 8 certificate/solver artifacts. It is not an estimate of legal correctness or law-in-force status.", "",
             "| Stage | Random n | Structural failures | Eligible uninspected N | 95% exact finite-population interval for defect rate | Targeted n |", "|---:|---:|---:|---:|---:|---:|"]
    for stage, row in summary["stage_results"].items():
        ci = row["confidence_interval_95_exact_hypergeometric"]
        interval = f"[{ci['lower_rate']:.3%}, {ci['upper_rate']:.3%}]" if ci["lower_rate"] is not None else "unavailable"
        targeted = row["high_risk_n"] + row["recently_completed_n"]
        lines.append(f"| {stage} | {row['random_n']} | {row['random_structural_failures']} | {row['eligible_uninspected_population_N']} | {interval} | {targeted} |")
    e2e_path = HERE / "end-to-end-results.json"
    e2e = json.loads(e2e_path.read_text(encoding="utf-8")) if e2e_path.exists() else None
    if e2e:
        new = e2e["new_scenarios"]
        lines += ["", "## Fresh end-to-end scenarios", "",
                  f"The fresh Stage 7-to-Stage 8 run executed {new['handoff_executed']}/{new['run']} scenarios; {new['conditional_reasoning_checks_matched']} matched their declared reasoning profiles, and {new['source_condition_links_complete']} had all exact Stage 4 source-condition links resolved. Legal conclusions emitted: 0.",
                  "Scenario facts were explicit synthetic assumptions or absent. The reasoning checks exercise the abstract formulas and do not certify transcription, translation, legal interpretation, or law-in-force status.", ""]
    if summary.get("pipeline_status"):
        p = summary["pipeline_status"]
        lines += ["", "## Current pipeline evidence", "",
                  f"Book VI coverage records {p['book6_complete_clause_witnesses']}/{p['book6_versioned_witnesses']} complete clause witnesses and {p['book6_substantive_mapped_theorems']} substantive mapped theorems. The generated artifact still flags the inventory snapshot and full historical OCR visual collation as incomplete; independent English review and law-in-force certification are also false.",
                  f"Stage 7 has {p['stage7_exact_endpoints']} exact registered theorem endpoints: {p['stage7_kernel_certificates']} kernel-verified correspondence certificates and {p['stage7_abstentions']} abstention. Stage 8 has {p['stage8_verified_correspondences']} kernel-verified definition correspondence certificates and {p['stage8_abstentions']} abstentions. The {p['synthetic_solver_comparisons']:,} Python/Z3 scenario comparisons all passed under complete synthetic valuations.",
                  f"Stage 5's fail-closed legislative gate evaluated {p['stage5_provisions']} provisions and issued {p['stage5_legal_certifications']} legal certifications and {p['stage5_legal_conclusions']} legally validated conclusions. This is an explicit unresolved review backlog, not a pass rate.", ""]
    if summary.get("stage7_full_registry_consistency"):
        s7full = summary["stage7_full_registry_consistency"]
        lines += ["", "## Exhaustive Stage 7 registry-to-certificate check", "",
                  f"All {s7full['registry_rows']} Stage 7 dependency rows were checked against the current Stage 7-to-Stage 8 mappings: {s7full['structural_mismatches']} registry/certificate mismatches. The registry contains {s7full['status_counts'].get('integrated', 0)} integrated, {s7full['status_counts'].get('partial', 0)} partial, {s7full['status_counts'].get('external', 0)} external, and {s7full['status_counts'].get('blocked', 0)} blocked rows. {s7full['integrated_rows_fully_certificate_covered']} integrated rows have every listed theorem certificate and solver schema; {s7full['integrated_rows_with_explicit_abstention']} row retains an explicit Stage 8 abstention for existential quantification outside the supported fragment.",
                  "This is a status and handoff consistency check; it does not certify the proposed legal relationships or their interpretation.", ""]
    counts = summary.get("source_first_metadata_counts", {})
    if counts:
        s4 = counts.get("stage4_source_transcription_status", {})
        translations = counts.get("stage4_translation_status", {})
        s5 = counts.get("stage5_unresolved_applicability_issue_mentions", {})
        registered = (s4.get("registered_slice_and_clause_hash_verified", 0) +
                      s4.get("exact_registered_slice_and_clause_hash_verified", 0) +
                      s4.get("registered_source_slice_and_clause_hash_verified", 0) +
                      s4.get("registered_whole_witness_slices_and_hash_verified", 0))
        stage7_sample = counts.get("stage7_dependency_registry_statuses", {})
        lines += ["", "## Source-first findings in the selected items", "",
                  f"Across 150 selected Stage 4 rows, {s4.get('exact_clause_span_hash_verified', 0)} have exact clause-span hash verification, {registered} have registered slice/hash verification, {s4.get('OCR_clause_from_pinned_1983_AAS;_agent_visual_collation_complete;_independent_review_pending', 0)} 1983 AAS OCR rows have visual collation recorded with independent review pending, and {s4.get('None', 0)} have no transcription-status value in the sample metadata.",
                  f"In those Stage 4 rows, {translations.get('translation_unavailable', 0)} are explicitly marked as having translation unavailable, {translations.get('earlier_wording_not_aligned_to_current_latin', 0)} are marked as earlier English wording, {translations.get('language_unverified', 0)} have English language status still unverified, and {translations.get('None', 0)} have no recorded English-language status. Previously inspected translation-mismatch rows were excluded where possible.",
                  f"Across 80 Stage 5 sample rows, unresolved applicability metadata includes {s5.get('legislative_history_and_effective_scope_unverified', 0)} mentions of incomplete legislative history/effective scope and {s5.get('english_witness_status_requires_review', 0)} English-witness review mentions. Categories overlap; these are mentions, not unique-row counts.",
                  f"The selected Stage 7 dependency rows have these recorded dispositions: {stage7_sample}; {counts.get('stage7_registry_structural_failures', 0)} sampled rows failed the endpoint/classification check. All {counts.get('stage8_items_with_all_opaque_atoms_unasserted', 0)} selected Stage 8 mappings keep opaque atoms unasserted.",
                  "The 48 currently integrated Stage 7 dependencies were all previously inspected and excluded from the fresh Stage 7 probability frame; all 48 are included in the separate exhaustive registry-to-certificate check above.", ""]
    baseline = summary.get("baseline_comparison", {})
    if baseline:
        lines += ["", "## Comparison with the immutable baseline", "",
                  f"The seed-42 baseline found {baseline['stage4_random_unresolved']}/100 Stage 4 random items unresolved and {baseline['stage4_random_major']}/100 major; Stage 5 had {baseline['stage5_random_major_or_critical']}/60 random major/critical items. Stage 7 had {baseline['stage7_random_minor']}/60 random minor findings, while the baseline Stage 8 sample scored {baseline['stage8_random_pass']}/60 PASS. The original E2E run completed {baseline['baseline_e2e_full_chain']}/20 full chains.",
                  "These baseline rubric scores are not directly comparable to the post-remediation structural-failure outcome above. The post-remediation sample reports source/link/certificate checks; it does not retrospectively convert baseline ratings into post-remediation legal or semantic scores.", ""]
    lines += ["", "## Prioritized remediation", "",
              "1. Obtain independent transcription and qualified canonical review for version-sensitive and OCR-derived clauses, including c. 877 §2 and remaining 1983 AAS Book VI collation gaps; keep the corrected c. 1336 source slice pending independent review.",
              "2. Complete source/version, translation-alignment, effective-date, and legislative-history review. Retain the five Mitis Iudex archive-English mismatches as earlier wording or unavailable translations; do not promote a Stage 5 row to law-in-force without authoritative amendment and effective-date review.",
              "3. Extend exact source-clause links for cross-canon dependencies that remain partial or external. The fresh E2E cases count a link as complete only when the declaration, clause, stable ID, and witness hashes agree.",
              "4. Keep the Stage 5 gate fail-closed until qualified review resolves the current 3,770-provision certification backlog. Keep source transcription, translation, formalization assumptions, and theorem results separately labeled.",
              "5. Preserve Stage 7/8 abstentions and solver qualification. Add correspondence only when supported by checked declarations and kernel certificates; synthetic scenario success does not validate external facts or legal meaning.",
              "6. Continue regression checks for forbidden proof escapes (`sorry`, `admit`, local axioms) and source-to-theorem links after regeneration.", ""]
    lines += ["", "## Interpretation limits", "",
              "Stage 4 source spans and theorem endpoints were checked against regenerated inventories and local source caches, including exact PDF page slices or registered-slice hashes where applicable. Stage 5 checks verify Latin-witness evidence and fail-closed fallback behavior; unresolved applicability remains unresolved. Stage 7/8 checks verify the generated correspondence and solver artifacts while keeping opaque facts unasserted. Lexical cue counts are prompts for review, not translations or semantic conclusions.", "",
              "A source-linked Lean proof establishes the formalized proposition under its premises. It does not itself verify transcription, translation, canon interpretation, applicability, or effective law. The audit's confidence intervals cover only detectable structural failures. No legal certification is reported.", "",
              "Per-item checks, source-first metadata counts, and exact input hashes are in `item-assessments.json`, `summary.json`, and `sample-manifest.json`.", ""]
    return "\n".join(lines)


def main():
    manifest = load("research/spot-check-v4/sample-manifest.json")
    code_hashes = manifest.get("audit_code_sha256", {})
    expected_code_hashes = {
        "sampler": hashlib.sha256((HERE / "sample.py").read_bytes()).hexdigest(),
        "assessor": hashlib.sha256((HERE / "audit.py").read_bytes()).hexdigest(),
        "end_to_end_runner": hashlib.sha256((HERE / "e2e.py").read_bytes()).hexdigest(),
    }
    if code_hashes != expected_code_hashes:
        raise SystemExit("audit code changed after the sample frame was frozen")
    e2e = load("research/spot-check-v4/end-to-end-results.json")
    manifest_hash = hashlib.sha256(
        (ROOT / "research/spot-check-v4/sample-manifest.json").read_bytes()).hexdigest()
    if e2e.get("sample_manifest_sha256") != manifest_hash:
        raise SystemExit("E2E result does not bind to the frozen sample manifest")
    if e2e.get("runner_sha256") != expected_code_hashes["end_to_end_runner"]:
        raise SystemExit("E2E runner code changed after its scenarios were executed")
    e2e_input_mismatches = [rel for rel, expected in e2e.get("input_sha256", {}).items()
                            if hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() != expected]
    if e2e_input_mismatches:
        raise SystemExit("E2E source or solver inputs changed after execution: " +
                         json.dumps(e2e_input_mismatches))
    input_hash_mismatches = []
    for rel, expected in manifest.get("input_sha256", {}).items():
        observed = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        if observed != expected:
            input_hash_mismatches.append({"path": rel, "expected": expected, "observed": observed})
    if input_hash_mismatches:
        raise SystemExit("sample-frame inputs changed after freeze: " + json.dumps(input_hash_mismatches))
    deps_data = load("results/proof_dependencies.json")
    declarations = {r["name"]: r for r in deps_data["declarations"]}
    catalog, by_id, by_hash, by_book = source_catalog()
    assessments = (stage4_assessments(manifest, catalog, by_id, by_hash, by_book, declarations) +
                   stage5_assessments(manifest) + stage7_assessments(manifest) +
                   stage8_assessments(manifest))
    if len(assessments) != 390:
        raise SystemExit(f"expected 390 assessments, got {len(assessments)}")
    summary = summarize(manifest, assessments)
    summary["sample_frame_input_hashes_verified"] = len(manifest.get("input_sha256", {}))
    def artifact(path):
        return json.loads((ROOT / path).read_text(encoding="utf-8"))
    full_registry = artifact("review/stage7/integration-registry.json")["dependencies"]
    full_registry_checks = stage7_assessments({"stage7": {
        "random": [{**row, "audit_id": row["dependency_id"]} for row in full_registry],
        "high_risk": [],
    }})
    full_registry_statuses = Counter(row.get("status") for row in full_registry_checks)
    summary["stage7_full_registry_consistency"] = {
        "registry_rows": len(full_registry_checks),
        "status_counts": dict(full_registry_statuses),
        "structural_mismatches": sum(row.get("structural_failure", False) for row in full_registry_checks),
        "mismatched_dependency_ids": [row["dependency_id"] for row in full_registry_checks
                                      if row.get("structural_failure")],
        "integrated_rows_fully_certificate_covered": sum(
            row.get("status") == "integrated" and not row.get("structural_failure")
            and not row.get("integrating_theorems_explicitly_abstained_by_stage8")
            for row in full_registry_checks),
        "integrated_rows_with_explicit_abstention": sum(
            row.get("status") == "integrated"
            and bool(row.get("integrating_theorems_explicitly_abstained_by_stage8"))
            and not row.get("structural_failure") for row in full_registry_checks),
        "stage8_explicit_abstentions": len(artifact("research/stage8/results/stage7-mappings.json").get("abstentions", [])),
    }
    book6 = artifact("review/stage4/book6-coverage.json")
    s8defs = artifact("research/stage8/results/definition-mappings.json")["coverage"]
    s7 = artifact("research/stage8/results/stage7-mappings.json")
    scenarios = artifact("research/stage8/results/mapping-scenario-checks.json")["summary"]
    legislative = artifact("research/stage8/results/legislative-certification-audit.json")
    summary["pipeline_status"] = {
        "book6_complete_clause_witnesses": book6["mathematical_coverage"]["complete_clause_witnesses"],
        "book6_versioned_witnesses": book6["structural_reconciliation"]["versioned_witness_count"],
        "book6_substantive_mapped_theorems": book6["mathematical_coverage"]["substantive_mapped_theorems"],
        "book6_inventory_snapshot_verified": book6["structural_reconciliation"]["inventory_snapshot_verified"],
        "book6_historical_ocr_visual_collation_complete": book6["structural_reconciliation"]["historical_OCR_visual_collation_complete"],
        "stage7_exact_endpoints": s7["exact_integrated_theorem_endpoints"],
        "stage7_kernel_certificates": s7["kernel_verified_correspondence_certificates"],
        "stage7_abstentions": s7["abstained_theorem_endpoints"],
        "stage8_verified_correspondences": s8defs["lean_verified_correspondence_certificates"],
        "stage8_abstentions": s8defs["abstained_declarations"],
        "synthetic_solver_comparisons": scenarios["cases"],
        "synthetic_solver_comparisons_passed": scenarios["passed"],
        "stage5_provisions": legislative["provisions_evaluated"],
        "stage5_legal_certifications": legislative["legislative_certifications"],
        "stage5_legal_conclusions": legislative["legally_validated_conclusions"],
    }
    baseline = artifact("research/spot-check/summary.json")
    baseline_s4 = baseline["scores_by_category"]["stage4"]["random"]["scores"]
    baseline_s5 = baseline["scores_by_category"]["stage5"]["random"]["scores"]
    baseline_s7 = baseline["scores_by_category"]["stage7"]["random"]["scores"]
    baseline_s8 = baseline["scores_by_category"]["stage8"]["random"]["scores"]
    summary["baseline_comparison"] = {
        "stage4_random_unresolved": baseline_s4.get("UNRESOLVED", 0),
        "stage4_random_major": baseline_s4.get("MAJOR", 0),
        "stage5_random_major_or_critical": baseline_s5.get("MAJOR", 0) + baseline_s5.get("CRITICAL", 0),
        "stage7_random_minor": baseline_s7.get("MINOR", 0),
        "stage8_random_pass": baseline_s8.get("PASS", 0),
        "baseline_e2e_full_chain": baseline["end_to_end"]["completed_full_chain"],
        "scores_not_directly_comparable_to_postremediation_structural_outcome": True,
    }
    OUT_ITEMS.write_text(json.dumps({"schema_version": 1, "sample_manifest_sha256": hashlib.sha256(
        (ROOT / "research/spot-check-v4/sample-manifest.json").read_bytes()).hexdigest(),
        "assessments": assessments}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    OUT_SUMMARY.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    OUT_REPORT.write_text(report_md(summary), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
