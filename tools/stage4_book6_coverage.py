"""Build Book VI source/version inventory and conservative coverage reports.

The 1983 archive and the 2021 replacement are separate witnesses. A revised
clause can count complete only through its own exact version row, clause model,
and substantive derived theorem. Book II c.695 §1 is retained as an external
2022 cross-reference dependency and is not counted as Book VI scope.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import (  # noqa: E402
    digest, exact_span, pinned_page, read,
)
from edition_registry import split_registered_witness  # noqa: E402
from source_parser import normalize  # noqa: E402

MODULE = ROOT / "CanonLaw/Stage4/PenalLaw.lean"
DECLARATIONS: dict[tuple[int, str], list[str]] = {
      (1347, "p1"): ["CensurePrerequisitesByCanon1347", "ValidCensureImpositionByCanon1347",
                       "canon1347p1_censure_requires_warning_and_adequate_repentance_time",
                       "canon1347p1_warning_omission_blocks_valid_censure"],
      (1347, "p2"): ["CensurePrerequisitesByCanon1347", "ContumacyDepartedByCanon1347p2",
                       "canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise"],
      (1352, "p1"): ["PenaltyObservanceByCanon1352", "SuspensionByDangerOfDeathByCanon1352p1",
                       "canon1352p1_danger_of_death_suspends_sacramental_prohibition"],
      (1352, "p2"): ["PenaltyObservanceByCanon1352", "ObservanceDutySuspendedByCanon1352p2",
                       "canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension"],
      (1355, "p1"): ["RemissionAuthorityRoleByCanon1355", "RemissionCaseByCanon1355",
                       "CanRemitByCanon1355",
                       "canon1355p1_promoting_ordinary_remits_unreserved_penalty"],
      (1355, "p2"): ["RemissionAuthorityRoleByCanon1355", "RemissionCaseByCanon1355",
                       "CanRemitByCanon1355",
                       "canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession"],
      (1333, "p2"): ["SuspensionDispositionByCanon1333", "GovernanceActInvalidByCanon1333p2",
                       "canon1333p2_suspension_alone_does_not_make_governance_act_invalid"],
      (1333, "p4"): ["SuspensionDispositionByCanon1333", "DutyToRestoreByCanon1333p4",
                       "canon1333p4_illicit_receipt_triggers_restoration_duty",
                       "canon1333p4_bona_fides_does_not_cancel_restoration_duty"],
      (1334, "p2"): ["AutomaticSuspensionRuleByCanon1334p2",
                       "UndeterminedAutomaticSuspensionByCanon1334p2",
                       "canon1334p2_precept_cannot_establish_undetermined_automatic_suspension"],
      (1335, "p2"): ["CensureEmergencyByCanon1335p2", "ProhibitionSuspendedByCanon1335p2",
                       "canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary",
                       "canon1335p2_undeclared_latae_censure_suspends_on_just_request"],
      (1331, "p1"): ["ExcommunicationDispositionByCanon1331", "ExcommunicatedByCanon1331p1",
                       "ExcommunicationForbiddenActByCanon1331p1", "AdditionalEffectsByCanon1331p2",
                       "canon1331p2_additional_effects_require_imposition_or_declaration",
                       "canon1331_undeclared_automatic_excommunication_has_no_additional_effects"],
      (1331, "p2i2"): ["GovernanceActInvalidByCanon1331p2i2",
                         "canon1331p2i2_governance_invalidity_requires_public_stage_and_governance_act"],
    (1313, "p1"): ["LexMitiorAssessment", "ApplicablePenalLawByCanon1313p1",
                    "canon1313p1_selects_later_law_when_reviewed_as_more_favorable",
                    "canon1313p1_does_not_select_later_law_without_favorability_finding"],
    (1313, "p2"): ["PenaltyContinuesAfterChangeByCanon1313p2",
                    "canon1313p2_abolition_ends_penalty_continuation"],
    (1314, "main"): ["PenaltyMode", "PenaltyModeByCanon1314", "PenaltyDisposition",
                      "AutomaticPenaltyRouteByCanon1314", "ImposedPenaltyRouteByCanon1314",
                      "PenaltyIncurredByCanon1314", "automaticallyIncurredUndeclaredPenalty",
                      "canon1314_automatic_mode_requires_express_text",
                      "canon1314_ordinary_mode_waits_for_imposition",
                      "canon1314_automatic_incurrence_and_later_declaration_are_distinct"],
    (1321, "p2"): ["OffenseAssessment", "ExternalViolationEstablishedByCanon1321",
                    "GraveImputabilityByCanon1321", "PunishableByCanon1321p2",
                    "canon1321p2_punishment_requires_proved_external_violation_and_grave_imputability",
                    "canon1321p2_occurrence_alone_does_not_establish_punishability"],
    (1321, "p1"): ["InnocencePresumptionStatus", "InnocenceStatusByCanon1321p1",
                    "canon1321p1_innocence_remains_presumed_without_contrary_proof",
                    "canon1321p1_proof_rebutting_presumption_changes_only_presumption_status"],
    (1321, "p4"): ["ImputabilityStatus", "ImputabilityStatusByCanon1321p4",
                    "ImputabilityPresumedByCanon1321p4",
                    "canon1321p4_external_violation_supports_only_rebuttable_imputability_presumption",
                    "canon1321p4_external_violation_presumption_is_rebuttable"],
    (1323, "maini1"): ["AgeExemptionByCanon1323", "UnderSixteenByCanon1323",
                        "ExemptFromPenaltyByCanon1323",
                        "canon1323maini1_under_sixteen_is_exempt_from_penalty",
                        "canon1323maini1_sixteen_year_boundary"],
    (1323, "maini2"): ["InculpableIgnoranceByCanon1323i2", "IgnoranceExemptionByCanon1323i2",
                        "canon1323i2_inadvertence_or_error_without_fault_exempts",
                        "canon1323i2_faulty_ignorance_does_not_meet_the_exemption"],
    (1323, "maini3"): ["PhysicalForceOrFortuitousEventByCanon1323i3",
                        "ForceOrFortuitousExemptionByCanon1323i3",
                        "canon1323i3_foreseeable_event_alone_is_not_the_accident_route"],
    (1323, "maini4"): ["NecessityOrGraveFearByCanon1323i4", "NecessityExemptionByCanon1323i4",
                        "canon1323i4_grave_pressure_exemption_keeps_both_exclusions",
                        "canon1323i4_intrinsic_evil_falls_outside_exception"],
    (1323, "maini5"): ["LegitimateDefenseByCanon1323i5", "DefenseExemptionByCanon1323i5",
                        "canon1323i5_excessive_defense_is_outside_this_exemption"],
    (1324, "p1i4"): ["MinorMitigationByCanon1324p1i4", "MinorMitigatingCircumstanceByCanon1324p1i4",
                      "canon1324p1i4_minor_completed_sixteen_but_under_eighteen_mitigates",
                      "canon1324p1i4_eighteen_is_outside_this_minor_ground"],
    (1324, "p3"): ["ListedMitigationOutcomeByCanon1324p3", "OutcomeForListedMitigationByCanon1324p3",
                    "exampleMinorLataePenaltyOutcome",
                    "canon1324p3_listed_mitigation_removes_latae_binding_but_allows_other_response",
                    "canon1324p3_minor_countermodel_separates_mitigation_from_exemption"],
    (1341, "main"): ["PenalInitiationAssessment", "DutyToPromotePenalProcedureByCanon1341",
                      "canon1341_pastoral_insufficiency_triggers_procedure_duty",
                      "canon1341_no_duty_until_all_three_penal_ends_are_unattainable"],
}
SUBSTANTIVE_DECLARATIONS: set[str] = {
      "canon1347p1_warning_omission_blocks_valid_censure",
      "canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise",
      "canon1352p1_danger_of_death_suspends_sacramental_prohibition",
      "canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension",
      "canon1355p1_promoting_ordinary_remits_unreserved_penalty",
      "canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession",
      "canon1333p2_suspension_alone_does_not_make_governance_act_invalid",
      "canon1333p4_bona_fides_does_not_cancel_restoration_duty",
      "canon1334p2_precept_cannot_establish_undetermined_automatic_suspension",
      "canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary",
      "canon1335p2_undeclared_latae_censure_suspends_on_just_request",
      "canon1355p1_promoting_ordinary_remits_unreserved_penalty",
      "canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession",
    "canon1313p1_selects_later_law_when_reviewed_as_more_favorable",
    "canon1313p1_does_not_select_later_law_without_favorability_finding",
    "canon1313p2_abolition_ends_penalty_continuation",
    "canon1314_automatic_mode_requires_express_text",
    "canon1314_ordinary_mode_waits_for_imposition",
    "canon1314_automatic_incurrence_and_later_declaration_are_distinct",
    "canon1321p2_occurrence_alone_does_not_establish_punishability",
    "canon1321p1_innocence_remains_presumed_without_contrary_proof",
    "canon1321p1_proof_rebutting_presumption_changes_only_presumption_status",
    "canon1321p4_external_violation_presumption_is_rebuttable",
    "canon1323maini1_sixteen_year_boundary",
    "canon1323i2_faulty_ignorance_does_not_meet_the_exemption",
    "canon1323i3_foreseeable_event_alone_is_not_the_accident_route",
    "canon1323i4_intrinsic_evil_falls_outside_exception",
    "canon1323i5_excessive_defense_is_outside_this_exemption",
    "canon1324p1i4_eighteen_is_outside_this_minor_ground",
    "canon1324p3_minor_countermodel_separates_mitigation_from_exemption",
    "canon1341_no_duty_until_all_three_penal_ends_are_unattainable",
}
_SOURCE_BLOCK_CACHE: dict[str, tuple[list[str], dict]] = {}


def _source_blocks(source_id: str, source: dict) -> tuple[list[str], dict]:
    if source_id in _SOURCE_BLOCK_CACHE:
        return _SOURCE_BLOCK_CACHE[source_id]
    raw = (ROOT / source["cache_path"]).read_bytes()
    if digest(raw) != source["sha256"]:
        raise ValueError(f"Registered source hash mismatch: {source_id}")
    if source.get("format") == "pdf":
        from io import BytesIO
        from pypdf import PdfReader
        blocks = [normalize(page.extract_text() or "") for page in PdfReader(BytesIO(raw)).pages]
        if source.get("strip_latin_page_numbers"):
            blocks = [re.sub(r"^\s*___\s*\d+\s*", "", block) for block in blocks]
    else:
        soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
        blocks = [normalize(x.get_text(" ", strip=True)) for x in soup.select(source.get("block_selector", "p"))]
    _SOURCE_BLOCK_CACHE[source_id] = (blocks, source)
    return blocks, source


def _registered_text(version: dict, registry: dict, language: str) -> tuple[str, dict, dict, list[str]] | None:
    witness = next((w for w in version["witnesses"] if w["language"] == language), None)
    if witness is None:
        return None
    source = registry["sources"][witness["source_id"]]
    blocks, source = _source_blocks(witness["source_id"], source)
    segments = []
    for sl in witness["slices"]:
        segment = blocks[sl["paragraph_index"]][sl["start"]:sl["end"]]
        if digest(segment) != sl["sha256"]:
            raise ValueError(f"Registered source slice mismatch: {witness['source_id']}")
        segments.append(segment)
    text = " ".join(segments)
    if text != witness["text"] or digest(text) != witness["text_sha256"]:
        raise ValueError(f"Registered witness reconstruction mismatch: {witness['source_id']}")
    return text, witness, source, segments


def registered_clauses(version: dict, registry: dict) -> list[dict]:
    reconstructed = _registered_text(version, registry, "la")
    if reconstructed is None:
        raise ValueError(f"Missing registered Latin witness: {version['id']}")
    text, witness, source, segments = reconstructed
    target = version["target"]
    clauses = (split_registered_witness(text, int(target["canon"]), "la")
               if target.get("paragraph") is None else
               [{"id": f"p{target['paragraph']}" + (f"i{target['item']}" if target.get("item") is not None else ""), "text": text}])
    output = []
    search_cursor = 0
    for clause in clauses:
        clause_start = text.find(clause["text"], search_cursor)
        if clause_start < 0:
            raise ValueError(f"Registered clause is not located in source order: {version['id']} {clause['id']}")
        clause_end = clause_start + len(clause["text"])
        search_cursor = clause_end
        segment_ranges = []
        cursor = 0
        for segment in segments:
            segment_ranges.append((cursor, cursor + len(segment)))
            cursor += len(segment) + 1
        pieces = []
        reconstructed_pieces = []
        for sl, segment, (global_start, global_end) in zip(witness["slices"], segments, segment_ranges):
            overlap_start = max(clause_start, global_start)
            overlap_end = min(clause_end, global_end)
            if overlap_start < overlap_end:
                local_start, local_end = overlap_start - global_start, overlap_end - global_start
                piece = segment[local_start:local_end]
                pieces.append({"paragraph_index": sl["paragraph_index"],
                               "start": sl["start"] + local_start, "end": sl["start"] + local_end,
                               "text_sha256": digest(piece), "registered_slice_sha256": sl["sha256"]})
                reconstructed_pieces.append(piece)
        reconstructed_clause = " ".join(reconstructed_pieces)
        if reconstructed_clause != clause["text"]:
            raise ValueError(f"Registered clause source slices do not reconstruct: {version['id']} {clause['id']}")
        output.append({"clause": clause["id"], "latin_text": clause["text"],
                       "source_witness": {"source_id": witness["source_id"], "source_url": source["url"],
                           "source_sha256": source["sha256"], "coordinate": "normalized_registered_block_text_slices",
                           "clause_text_sha256": digest(clause["text"]), "slices": pieces}})
    return output


def registered_translation(version: dict, registry: dict, clause: dict) -> dict | None:
    reconstructed = _registered_text(version, registry, "en")
    if reconstructed is None:
        return None
    text, witness, source, _segments = reconstructed
    target = version["target"]
    translation = (text if target.get("paragraph") is not None else
                   next((c["text"] for c in split_registered_witness(text, int(target["canon"]), "en")
                         if c["id"] == clause["clause"]), None))
    if translation is None:
        return None
    return {"text": translation, "source_id": witness["source_id"], "source_url": source["url"],
            "source_sha256": source["sha256"], "text_sha256": digest(translation),
            "language_status": "language_unverified"}


def _decl_kinds() -> dict[str, str]:
    text = MODULE.read_text(encoding="utf-8") if MODULE.exists() else ""
    return {name: kind for kind, name in re.findall(
        r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)", text, re.M
    )}


def _matching_spans(text: str, parent: dict, page: str, source: dict) -> list[dict]:
    start, end = parent["start"], parent["end"]
    positions, position = [], page.find(text, start, end)
    while position >= 0:
        positions.append(position)
        position = page.find(text, position + 1, end)
    return [{"source_url": source["url"], "source_sha256": source["sha256"],
             "source_lock_sha256": source["lock_sha256"], "coordinate": "normalized_page_text",
             "start": pos, "end": pos + len(text), "clause_text_sha256": digest(text),
             "containing_canon_span": {"start": start, "end": end}}
            for pos in positions]


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    sources = {s["url"]: s for s in read("data/processed/sources.json")}
    registry = read("data/editions/registry.json")
    versions = [v for v in read("data/processed/provision_versions.json")
                if 1311 <= int(v["target"]["canon"]) <= 1399]
    all_canons = {int(c["id"]): c for c in corpus["canons"]}
    cb = {n: c for n, c in all_canons.items() if 1311 <= n <= 1399}
    rb = {int(c["id"]): c for c in reconciled["canons"] if 1311 <= int(c["id"]) <= 1399}
    kinds = _decl_kinds()
    rows: list[dict] = []
    page_cache: dict[str, str] = {}

    for canon_number in range(1311, 1400):
        if canon_number not in cb or canon_number not in rb:
            raise ValueError(f"Missing pinned Book VI canon {canon_number}")
        canon = cb[canon_number]
        reconciled_clauses = {c["id"]: c for c in rb[canon_number]["clauses"]}
        parsed_clauses = canon["clauses"]
        duplicate_counts = {}
        for parsed in parsed_clauses:
            clause_text = reconciled_clauses.get(parsed["id"], parsed).get("latin_text")
            duplicate_counts[clause_text] = duplicate_counts.get(clause_text, 0) + 1
        duplicate_ordinals = {}
        for clause in parsed_clauses:
            cid = clause["id"]
            selected = reconciled_clauses.get(cid, clause)
            latin_edition = canon.get("latin") or {}
            span = None
            if latin_edition.get("source_span") and selected.get("latin_text"):
                url = latin_edition["url"]
                if url not in page_cache:
                    page_cache[url] = pinned_page(sources[url])
                span = exact_span(selected["latin_text"], latin_edition["source_span"],
                                  page_cache[url], sources[url])
                repeated_resolution = None
                if span is None:
                    ordinal = duplicate_ordinals.get(selected["latin_text"], 0)
                    duplicate_ordinals[selected["latin_text"]] = ordinal + 1
                    candidates = _matching_spans(selected["latin_text"], latin_edition["source_span"],
                                                 page_cache[url], sources[url])
                    expected = duplicate_counts[selected["latin_text"]]
                    if len(candidates) == expected and ordinal < expected:
                        span = candidates[ordinal]
                        repeated_resolution = {"method": "ordered_occurrence_alignment_within_exact_pinned_canon_span",
                                               "occurrence_ordinal": ordinal + 1,
                                               "identical_clause_text_occurrences": expected,
                                               "source_mapping_reviewed": False}
            stable_hash = span["source_sha256"][:12] if span else "unspanned"
            rows.append({
                "stable_id": f"CIC:{canon_number}:{cid}@archive-{stable_hash}",
                "canon": canon_number, "clause": cid,
                "version_track": "pinned_1983_archive_witness",
                "latin_text": selected.get("latin_text"),
                "english_text": selected.get("english_text"),
                "source_witness": span,
                "alignment_status": selected.get("alignment_status"),
                "source_transcription_status": "exact_clause_span_hash_verified" if span else "unverified_clause_span",
                "source_inventory_snapshot_verified": reconciled.get("snapshot_verified"),
                "legislative_applicability": "historical_archive_only_not_current_law",
                "mathematical_formalization": "partial",
                "source_linked_clause_model": False,
                "lean_module": "CanonLaw/Stage4/PenalLaw.lean",
                "lean_declarations": [], "proved_theorem_declarations": [],
                "substantive_theorem_declarations": [],
                "blocker": "Superseded archive witness retained separately; no archive-version-specific formalization is mapped." if span else
                    "Superseded archive witness has no exact recoverable clause span; no archive-version-specific formalization is mapped.",
            })
            if repeated_resolution:
                rows[-1]["repeated_text_span_resolution"] = repeated_resolution

    replacement_rows = []
    for version in versions:
        canon_number = int(version["target"]["canon"])
        for clause in registered_clauses(version, registry):
            key = (canon_number, clause["clause"])
            mapped = DECLARATIONS.get(key, [])
            theorem_names = [x for x in mapped if kinds.get(x) in {"theorem", "lemma"}]
            missing = [x for x in mapped if x not in kinds]
            substantive = [x for x in theorem_names if x in SUBSTANTIVE_DECLARATIONS]
            translation = registered_translation(version, registry, clause)
            instrument = registry["instruments"][version["instrument_id"]]
            linked = bool(mapped and theorem_names and not missing)
            complete = bool(linked and substantive)
            blocker = None if complete else (
                f"No clause-specific rule mapping for revised canon {canon_number}:{clause['clause']}."
                if not linked else
                "Mapped theorem only restates its supplied rule hypothesis; substantive consequence or counterexample is missing."
            )
            row = {
                "stable_id": f"CIC:{canon_number}:{clause['clause']}@{version['id']}",
                "canon": canon_number, "clause": clause["clause"],
                "version_track": "registered_2021_replacement_witness",
                "latin_text": clause["latin_text"],
                "english_text": translation.get("text") if translation else None,
                "source_witness": clause["source_witness"],
                "translation_witness": translation,
                "alignment_status": "registered_bilingual_unreviewed" if translation else "registered_latin_only",
                "source_transcription_status": "registered_slice_and_clause_hash_verified",
                "source_version": {
                    "id": version["id"], "instrument_id": version["instrument_id"],
                    "operation": version.get("operation"),
                    "promulgation_date": instrument.get("promulgation_date"),
                    "effective_date": instrument.get("effective_date"),
                    "earlier_history_complete": version.get("earlier_history_complete", False),
                    "law_in_force_certified": False,
                },
                "legislative_applicability": "not_certified",
                "mathematical_formalization": "complete" if complete else "partial",
                "source_linked_clause_model": linked,
                "lean_module": "CanonLaw/Stage4/PenalLaw.lean",
                "lean_declarations": mapped,
                "proved_theorem_declarations": theorem_names,
                "substantive_theorem_declarations": substantive,
                "blocker": blocker,
            }
            replacement_rows.append(row)
    rows.extend(replacement_rows)

    external = build_c695_dependency(versions, registry, all_canons, sources, page_cache)
    complete_count = sum(r["mathematical_formalization"] == "complete" for r in rows)
    return {
        "scope": "Book VI canons 1311-1399; 1983 archive and 2021 replacement witnesses kept distinct",
        "structural_reconciliation": {
            "archive_canon_count": 89,
            "archive_clause_witness_count": len(rows) - len(replacement_rows),
            "registered_2021_replacement_canon_count": len(versions),
            "registered_2021_replacement_clause_count": len(replacement_rows),
            "versioned_witness_count": len(rows),
            "pinned_source_hashes_verified": True,
            "inventory_snapshot_verified": reconciled.get("snapshot_verified"),
        },
        "legislative_versions": {
            "1983_code": {"status": "superseded_archive_witness", "applicability_certified": False},
            "2021_pascite_gregem_dei": {
                "instrument_id": "pascite_gregem_dei_2021", "promulgation_date": "2021-06-01",
                "effective_date": "2021-12-08", "witnesses_kept_separate": True,
                "applicability_certified": False,
            },
            "subsequent_registered_amendments": [
                {"id": "recognitum_2022", "target": "CIC 695 §1 (Book II cross-reference)",
                 "effective_date": "2022-04-26", "included_as_book_vi_clause": False,
                 "relation": "updates religious dismissal cross-reference to cc.1395, 1397, 1398",
                 "witness_kept_separate": True}
            ],
            "registry_review_limit": "No later Book VI-specific amendment was present in the local registered provision-version inventory; this is not a complete law-in-force certification.",
        },
        "mathematical_coverage": {
            "complete_clause_witnesses": complete_count,
            "partial_clause_witnesses": len(rows) - complete_count,
            "source_linked_clause_models": sum(bool(r["source_linked_clause_model"]) for r in rows),
            "substantive_mapped_theorems": len({n for r in rows for n in r["substantive_theorem_declarations"]}),
            "coverage_rate": complete_count / len(rows),
            "penal_law_theorem_declarations": sum(k in {"theorem", "lemma"} for k in kinds.values()),
        },
        "source_certification": {
            "pinned_hashes_and_available_spans_verified": True,
            "english_translation_independently_reviewed": False,
            "original_retrieval_times_known": False,
            "law_in_force_certified": False,
            "book_vii_procedure_certified": False,
        },
        "external_cross_book_dependencies": [external],
        "provisions": rows,
    }


def build_c695_dependency(versions, registry, canons, sources, page_cache):
    version = next(v for v in read("data/processed/provision_versions.json") if v["id"] == "CIC:695:p1:recognitum_2022")
    latin_clause = registered_clauses(version, registry)[0]
    witness = next(w for w in version["witnesses"] if w["language"] == "la")
    source = registry["sources"][witness["source_id"]]
    archived = canons[695]
    archive_span = None
    if archived.get("latin", {}).get("source_span"):
        url = archived["latin"]["url"]
        if url not in page_cache:
            page_cache[url] = pinned_page(sources[url])
        archive_span = exact_span(archived["latin"]["text"], archived["latin"]["source_span"],
                                  page_cache[url], sources[url])
    instrument = registry["instruments"][version["instrument_id"]]
    return {
        "stable_id": f"CIC:695:p1@{version['id']}", "canon": 695, "clause": "p1",
        "scope_relation": "external_book_ii_amendment_relevant_to_book_vi_offense_cross_references",
        "version_track": "registered_2022_external_amendment_witness",
        "archive_witness": {"version_track": "pinned_1983_archive_witness",
                            "latin_text": archived["latin"]["text"], "source_witness": archive_span},
        "amendment_witness": {"latin_text": latin_clause["latin_text"],
                               "source_witness": latin_clause["source_witness"],
                               "source_version": {"id": version["id"], "instrument_id": version["instrument_id"],
                                                  "promulgation_date": instrument.get("promulgation_date"),
                                                  "effective_date": instrument.get("effective_date"),
                                                  "earlier_history_complete": version.get("earlier_history_complete", False),
                                                  "law_in_force_certified": False}},
        "source_text_difference": archived["latin"]["text"] != latin_clause["latin_text"],
        "relevant_book_vi_references": [1395, 1397, 1398],
        "interpretive_status": "cross-reference dependency recorded; no conclusion about an individual religious dismissal",
    }


def write_reports(result: dict) -> None:
    out = ROOT / "review/stage4"
    out.mkdir(parents=True, exist_ok=True)
    (out / "book6-coverage.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    blockers = [
        {"stable_id": r["stable_id"], "canon": r["canon"], "clause": r["clause"], "version_track": r["version_track"], "blocker": r["blocker"]}
        for r in result["provisions"] if r["mathematical_formalization"] != "complete"
    ]
    blockers.append({"stable_id": "CIC:BOOKVII:penal-procedure", "canon": None, "clause": None,
                     "version_track": "cross_book_dependency", "blocker": "Procedural conclusions require explicit Book VII due-process predicates and must not be inferred from a penal norm alone."})
    blockers.append({"stable_id": "CIC:BOOKII:695:p1@recognitum_2022", "canon": 695, "clause": "p1",
                     "version_track": "external_cross_book_amendment", "blocker": "The amendment is source-registered as a separate cross-reference witness; application to particular religious-dismissal cases is outside this Book VI formalization and needs qualified review."})
    (out / "book6-blockers.json").write_text(json.dumps({
        "scope": result["scope"], "mathematical_blockers": blockers,
        "source_and_legal_certification_limitations": [
            "The local pinned archive caches have exact hashes but unknown original retrieval times.",
            "The 2021 revised text is registered with an 8 December 2021 effective date; legislative history and case-specific law-in-force status are not certified.",
            "The 2022 c.695 §1 amendment is a separate Book II cross-reference dependency, not silently merged into Book VI.",
            "English alignment, offense fact-finding, imputability determinations, and Book VII procedural validity require independent review.",
        ],
    }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c, s = result["mathematical_coverage"], result["structural_reconciliation"]
    (out / "book6-progress.md").write_text(f"""# Stage 4G Book VI progress

Updated: 2026-12-18

## Scope and source versions

- Canons 1311-1399: 89 canons.
- 1983 archive clause witnesses: {s['archive_clause_witness_count']}.
- Registered 2021 replacement clauses: {s['registered_2021_replacement_clause_count']}.
- Versioned source witnesses: {s['versioned_witness_count']}; the 1983 text and 2021 revision remain separate.
- The revised Book VI was promulgated on 1 June 2021 and entered into force on 8 December 2021. The local registry also records the 2022 amendment to Book II c.695 §1 as an external cross-reference dependency for cc.1395, 1397, and 1398.
- No later Book VI-specific amendment appears in the local version inventory; that inventory is not a complete certification of current law.

## Formalization and coverage

- Source-linked clause models: {c['source_linked_clause_models']}.
- Complete under the substantive-proof gate: {c['complete_clause_witnesses']}/{s['versioned_witness_count']} ({c['coverage_rate']:.1%}); partial: {c['partial_clause_witnesses']}.
- Substantive mapped theorem declarations: {c['substantive_mapped_theorems']}.
- Wrappers that merely restate an assumed norm are tracked as source-linked, not complete.
- Penal procedure is kept dependent on explicit Book VII predicates; no procedural validity is assumed.

## Verification

Verification will be updated after each implementation batch. See `book6-blockers.json` for clause-specific source, interpretation, and procedure blockers.
""", encoding="utf-8")
    print(json.dumps({"witnesses": s["versioned_witness_count"], **c}, ensure_ascii=False))


if __name__ == "__main__":
    write_reports(build())
