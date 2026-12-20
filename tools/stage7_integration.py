#!/usr/bin/env python3
"""Build the Stage 7 cross-book integration registry from reviewed inventories.

The output preserves Stage 2 candidates without upgrading parser/reference
evidence to a verified legal relationship. Existing theorem mappings are
recognized only when source and target rule names both occur in a current
cross-canon theorem dependency record.
"""

from __future__ import annotations

import hashlib
import json
import re
from functools import lru_cache
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review" / "stage7" / "integration-registry.json"


def read_json(relative: str):
    path = ROOT / relative
    return json.loads(path.read_text(encoding="utf-8"))


def sha256(relative: str) -> str:
    return hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()


def book_of(canon: int) -> int:
    for book, last_canon in enumerate((203, 746, 833, 1253, 1310, 1399, 1752), start=1):
        if canon <= last_canon:
            return book
    return 0


def source_reference_map(interactions: list[dict]) -> tuple[dict, list[dict]]:
    """Index exact rule-to-rule cross-canon theorem bridges."""
    exact: dict[tuple[int, int, str, str], list[str]] = {}
    normalized = []
    for item in interactions:
        deps = item.get("dependencies_by_canon", {})
        canons = sorted(int(c) for c in item.get("referenced_canons", []))
        targets = item.get("candidate_target_rules", [])
        validation = validate_stage7_endpoint(item)
        if item.get("kind") == "theorem" and validation["valid"]:
            for source_canon, source_names in deps.items():
                for target_canon, target_names in deps.items():
                    if source_canon == target_canon:
                        continue
                    for source_name in source_names:
                        for target_name in target_names:
                            key = (int(source_canon), int(target_canon), source_name, target_name)
                            exact.setdefault(key, []).append(item["declaration"])
        normalized.append({
            "declaration": item["declaration"],
            "kind": item["kind"],
            "file": item["file"],
            "canons": canons,
            "books": sorted({book_of(c) for c in canons}),
            "cross_book": len({book_of(c) for c in canons}) > 1,
            "dependencies_by_canon": deps,
            "status": (
                "integrated" if item["kind"] == "theorem" and validation["valid"]
                else "partial" if item["kind"] != "theorem" and validation["valid"]
                else "blocked"
            ),
            "qualification": "Lean theorem mapping; source transcription and legal correctness remain uncertified",
            "endpoint_validation": validation,
        })
    return exact, normalized


def stage4_coverage_summary() -> list[dict]:
    paths = ["review/stage4/coverage.json"] + [
        f"review/stage4/book{book}-coverage.json" for book in range(2, 8)
    ]
    result = []
    for book, relative in enumerate(paths, start=1):
        data = read_json(relative)
        rows = data.get("provisions", [])
        formalization = Counter(
            row.get("mathematical_formalization", "unreported") for row in rows
        )
        mapping_field = "proved_theorem_declarations" if any(
            "proved_theorem_declarations" in row for row in rows
        ) else "lean_declarations"
        mapped = sum(bool(row.get(mapping_field)) for row in rows)
        result.append({
            "book": book,
            "source_file": relative,
            "sha256": sha256(relative),
            "provision_rows": len(rows),
            "mathematical_formalization_counts": dict(sorted(formalization.items())),
            "rows_with_named_declarations": mapped,
            "declaration_mapping_field": mapping_field,
            "legislative_applicability_certified": False,
        })
    return result


def stage4_clause_links(candidate: dict) -> list[dict]:
    """Resolve the execution bridge to exact Stage 4 witness rows.

    The link is deliberately narrow: it records the clause row and theorem
    declaration used by the Stage 7 proof. It does not certify transcription,
    interpretation, or legislative applicability.
    """
    source = candidate.get("source_rule")
    source_canon = candidate.get("source_canon")
    target_canon = candidate.get("target_canon")
    target_rules = candidate.get("candidate_target_rules", [])
    expected = None

    if (source == "CanonLaw.BookVI.Canon1363.executionPrescriptionGate"
            and source_canon == 1363 and target_canon == 1651
            and "CanonLaw.BookVII.Canon1651.executionDecreeGate" in target_rules):
        expected = [
        {
            "role": "source",
            "canon": 1363,
            "clause": "p1",
            "declaration": "CanonLaw.Stage4.PenalLaw.canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement",
        },
        {
            "role": "source",
            "canon": 1363,
            "clause": "p2",
            "declaration": "CanonLaw.Stage4.PenalLaw.canon1363_extra_judicial_penalty_uses_same_execution_limitation",
        },
        {
            "role": "target",
            "canon": 1651,
            "clause": "main",
            "declaration": "CanonLaw.BookVII.Parallel.Agent2.canon1651_no_execution_without_executory_decree",
        },
        ]
    elif (source == "CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate"
            and source_canon == 1342 and target_canon == 1720
            and "CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate" in target_rules):
        expected = [
            {"role": "source", "canon": 1342, "clause": "p1",
             "declaration": "CanonLaw.Stage4.PenalLaw.canon1342p1_1983_just_cause_and_procedure_allow_penalty_decree",
             "stable_id": "CIC:1342:p1@1983-aas-85cd71a9fcf1",
             "source_version_scope": "1983 original text; Stage 7 Book VI input is not edition-selecting"},
            {"role": "source", "canon": 1342, "clause": "p1",
             "declaration": "CanonLaw.Stage4.PenalLaw.canon1342p1_no_just_cause_blocks_penalty_decree_route",
             "stable_id": "CIC:1342:p1@CIC:1342:whole:pascite_gregem_dei_2021",
             "source_version_scope": "Pascite 2021 text; Stage 7 Book VI input is not edition-selecting"},
            {"role": "target", "canon": 1720, "clause": "main",
             "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1720_only_selected_decree_route_triggers_extrajudicial_procedure",
             "source_version_scope": "1983 archive text"},
            {"role": "target", "canon": 1720, "clause": "maini1",
             "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1720i1_no_defense_without_properly_summoned_nonappearance_blocks_decree",
             "source_version_scope": "1983 archive text"},
            {"role": "target", "canon": 1720, "clause": "maini2",
             "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1720i2_two_assessors_and_complete_careful_review_are_required",
             "source_version_scope": "1983 archive text"},
            {"role": "target", "canon": 1720, "clause": "maini3",
             "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1720i3_decree_requires_certain_unexpired_delict_and_reasoned_book_vi_safeguards",
             "source_version_scope": "1983 archive text"},
        ]
    elif (source == "CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty"
            and source_canon == 535 and target_canon == 1133
            and "CanonLaw.BookIV.Canon1133.secretRegisterDuty" in target_rules):
        expected = [
            {"role": "source", "canon": 535, "clause": "p2",
             "declaration": "CanonLaw.Stage4.ParochialMinistry.canon535p2_baptism_record_tracks_canonical_status_changes_and_certificate",
             "stable_id": "CIC:535:p2@archive-be259afe3e25",
             "source_version_scope": "1983 archive text; marriage entry is expressly subject to c.1133"},
            {"role": "source", "canon": 535, "clause": "p2",
             "declaration": "CanonLaw.Stage4.ParochialMinistry.canon535p2_baptism_record_tracks_canonical_status_changes_and_certificate",
             "stable_id": "CIC:535:p2@CIC:535:p2:de_concordia_2016",
             "source_version_scope": "2016 amendment row; Stage 7 Book II input is not edition-selecting"},
            {"role": "target", "canon": 1133, "clause": "main",
             "declaration": "CanonLaw.Stage4.Matrimony.canon1133_secret_marriage_uses_secret_curial_register",
             "source_version_scope": "1983 archive text"},
        ]
    elif (source == "CanonLaw.BookVII.Parallel.Agent2Supplement.selectedPenalRouteCompliesWithCanon1342"
            and source_canon == 1728 and target_canon == 1342):
        expected = [
            {"role": "source", "canon": 1728, "clause": "p1",
             "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards",
             "source_version_scope": "1983 archive text"},
            {"role": "target", "canon": 1342, "clause": "p1",
             "declaration": "CanonLaw.Stage4.PenalLaw.canon1342p1_1983_just_cause_and_procedure_allow_penalty_decree",
             "source_version_scope": "1983 original text; direct Stage 4 penalty predicate"},
        ]
    elif (source == "CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate"
            and source_canon == 1720 and target_canon == 1321):
        expected = [
            {"role": "source", "canon": 1720, "clause": "maini3",
             "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1720i3_decree_requires_certain_unexpired_delict_and_reasoned_book_vi_safeguards",
             "source_version_scope": "1983 archive text"},
            {"role": "target", "canon": 1321, "clause": "p1",
             "declaration": "CanonLaw.Stage4.PenalLaw.canon1321p1_1983_proved_external_violation_and_grave_fault_required",
             "stable_id": "CIC:1321:p1@1983-aas-85cd71a9fcf1",
             "source_version_scope": "1983 original text; Stage 7 Book VI input is not edition-selecting"},
            {"role": "target", "canon": 1321, "clause": "p2",
             "declaration": "CanonLaw.Stage4.PenalLaw.canon1321p2_punishment_requires_proved_external_violation_and_grave_imputability",
             "stable_id": "CIC:1321:p2@CIC:1321:whole:pascite_gregem_dei_2021",
             "source_version_scope": "Pascite 2021 text; Stage 7 Book VI input is not edition-selecting"},
        ]

    if expected is None:
        return []
    links = []
    for link in expected:
        book = book_of(link["canon"])
        relative = (
            "review/stage4/coverage.json" if book == 1
            else f"review/stage4/book{book}-coverage.json"
        )
        rows = read_json(relative).get("provisions", [])
        short_name = link["declaration"].rsplit(".", 1)[-1]
        matches = []
        for row in rows:
            declarations = set(row.get("lean_declarations", []))
            declarations.update(row.get("proved_theorem_declarations", []))
            if (row.get("canon") == link["canon"]
                    and row.get("clause") == link["clause"]
                    and (not link.get("stable_id")
                         or row.get("stable_id") == link["stable_id"])
                    and short_name in declarations):
                matches.append(row)
        if len(matches) != 1:
            raise RuntimeError(
                f"Expected one exact Stage 4 row for {link['declaration']}; found {len(matches)}"
            )
        row = matches[0]
        witness = row.get("source_witness") or row.get("source_provenance") or {}
        if not row.get("stable_id") or not witness.get("clause_text_sha256"):
            raise RuntimeError(f"Stage 4 row lacks a stable source witness: {link['declaration']}")
        links.append({
            **link,
            "stable_id": row["stable_id"],
            "source_url": witness.get("source_url"),
            "source_sha256": witness.get("source_sha256"),
            "source_clause_sha256": witness.get("clause_text_sha256"),
            "coordinate": witness.get("coordinate"),
            "link_validation": "unique_stage4_clause_row_and_named_theorem",
        })
    return links


def lean_dependency_graph_summary() -> dict:
    summary = read_json("review/stage2/lean-dependency-summary.json")
    return {
        "summary_source": "review/stage2/lean-dependency-summary.json",
        "constant_inventory_source": "review/stage2/lean-constant-dependencies.json",
        "declaration_edge_source": "review/stage2/lean-declaration-edges.json",
        "project_boundary_edge_source": "review/stage2/lean-project-boundary-dependencies.json",
        "audited_declarations": summary.get("audited_declarations"),
        "direct_audited_declaration_edges": summary.get("direct_audited_declaration_edges"),
        "cross_canon_declaration_edges_reported": summary.get("cross_canon_declaration_edges"),
        "project_boundary_dependencies": summary.get("project_boundary_dependencies"),
        "unique_external_constants": summary.get("unique_external_constants"),
        "semantic_correctness_certified": summary.get("semantic_correctness_certified"),
        "interpretation": "The Stage 2 Lean dependency edge audit reported zero cross-canon declaration edges; Stage 7 preserves the separate source-reference candidates and theorem interaction inventory instead of treating that zero as proof of no cross-canon dependencies.",
    }


@lru_cache(maxsize=None)
def lean_declaration_availability(constant: str, file_hint: str | None = None) -> dict:
    """Check an exact declaration in its recorded Lean file and namespace."""
    parts = constant.split(".")
    if len(parts) < 3 or parts[0] != "CanonLaw":
        return {"constant": constant, "declared": False, "lean_file": None, "declaration_kind": None}
    relative = Path(file_hint) if file_hint else Path(*parts[:-1]).with_suffix(".lean")
    path = ROOT / relative
    if not path.is_file():
        return {"constant": constant, "declared": False, "lean_file": None, "declaration_kind": None}
    name = re.escape(parts[-1])
    namespace = re.escape(".".join(parts[:-1]))
    pattern = re.compile(
        rf"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(def|theorem|lemma|opaque|axiom|structure|inductive|class|abbrev)\s+{name}(?:\s|$)",
        re.MULTILINE,
    )
    source = path.read_text(encoding="utf-8")
    namespace_match = re.search(rf"^\s*namespace\s+{namespace}\s*$", source, re.MULTILINE)
    match = pattern.search(source, namespace_match.end() if namespace_match else 0) if namespace_match else None
    return {
        "constant": constant,
        "declared": match is not None,
        "lean_file": relative.as_posix() if match else None,
        "declaration_kind": match.group(1) if match else None,
    }


def validate_stage7_endpoint(item: dict) -> dict:
    """Require an exact declared endpoint and declared rule dependencies.

    Stage 7's hand-authored registry rows are claims about compiled Lean
    declarations. Validate the exact constant, source file, declaration kind,
    and every named canon-rule endpoint before retaining an integrated label.
    This is a declaration/link check; Lake compilation and legal correctness
    remain separate checks.
    """
    endpoint = lean_declaration_availability(item["declaration"], item.get("file"))
    dependencies = sorted({
        constant
        for constants in item.get("dependencies_by_canon", {}).values()
        for constant in constants
    })
    dependency_availability = [lean_declaration_availability(c) for c in dependencies]
    file_matches = endpoint["lean_file"] == item.get("file")
    endpoint_has_expected_kind = endpoint["declared"] and endpoint["declaration_kind"] == item.get("kind")
    dependencies_declared = all(row["declared"] for row in dependency_availability)
    valid = endpoint_has_expected_kind and file_matches and dependencies_declared and bool(dependencies)
    return {
        "valid": valid,
        "endpoint": endpoint,
        "expected_file": item.get("file"),
        "file_matches": file_matches,
        "dependencies_declared": dependencies_declared,
        "dependency_availability": dependency_availability,
        "meaning": "Exact Lean endpoint and named rule dependencies are present; compilation and substantive correctness are assessed separately.",
    }


def build() -> dict:
    candidates = read_json("review/stage2/semantic-dependency-candidates.json")
    interaction_data = read_json("review/stage2/cross-canon-interactions.json")
    external_mentions = read_json("review/stage2/external-legal-mentions.json")
    exact, interactions = source_reference_map(interaction_data["interactions"])
    administrator_bridge = [
        "CanonLaw.Stage7.AdministratorOfficeIntegration.timely_profession_and_accepted_election_keep_both_predicates",
        "CanonLaw.Stage7.AdministratorOfficeIntegration.missed_profession_does_not_alter_the_local_power_gate",
        "CanonLaw.Stage7.AdministratorOfficeIntegration.profession_duty_alone_does_not_establish_power",
    ]
    exact[(427, 833, "CanonLaw.BookII.Canon427.obtainsPower",
           "CanonLaw.BookIII.Canon833.administratorProfessionDuty")] = administrator_bridge
    contract_evidence_bridge = [
        "CanonLaw.Stage7.ContractEvidenceIntegration.canon1290_exception_and_canon1547_evidence_route_are_distinct",
        "CanonLaw.Stage7.ContractEvidenceIntegration.received_contract_norms_do_not_supply_evidence_direction",
    ]
    exact[(1290, 1547, "CanonLaw.BookV.Canon1290.civilContractNormReception",
           "CanonLaw.BookVII.Canon1547.witnessProofRoute")] = contract_evidence_bridge
    liturgical_bridge = [
        "CanonLaw.Stage7.LiturgicalEditionIntegration.translation_publication_gate_requires_roman_confirmation",
        "CanonLaw.Stage7.LiturgicalEditionIntegration.approved_translation_uses_both_books",
        "CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_recognition_is_not_translation_confirmation",
        "CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_without_recognition_is_blocked",
    ]
    exact[(826, 838, "CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty",
           "CanonLaw.BookIV.Canon838.translationPublicationGate")] = liturgical_bridge
    exact[(826, 838, "CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty",
           "CanonLaw.BookIV.Canon838.adaptationRecognitionGate")] = liturgical_bridge
    specified_faculty_bridge = [
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_confession_faculty_satisfies_canon966_gate",
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.doubt_without_listed_faculty_does_not_supply_confession_faculty",
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_priest_fails_minister_gate",
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_faculty_positive_case",
    ]
    exact[(144, 966, "CanonLaw.BookI.Canon144.specifiedFacultySupplied",
           "CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate")] = specified_faculty_bridge
    exact[(144, 966, "CanonLaw.BookI.Canon144.specifiedFacultySupplied",
           "CanonLaw.BookIV.Canon966.confessionFacultySource")] = specified_faculty_bridge
    confirmation_faculty_bridge = [
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_confirmation_faculty_satisfies_canon882_gate",
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.bishop_route_does_not_depend_on_supplied_faculty",
    ]
    exact[(144, 882, "CanonLaw.BookI.Canon144.specifiedFacultySupplied",
           "CanonLaw.BookIV.Canon882.ministerValidityGate")] = confirmation_faculty_bridge
    initiating_presbyter_bridge = [
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_canon883_faculty_composes_with_recipient_conditions",
        "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_same_recipient_is_blocked",
    ]
    exact[(144, 883, "CanonLaw.BookI.Canon144.specifiedFacultySupplied",
           "CanonLaw.BookIV.Canon883.initiatingPresbyterFaculty")] = initiating_presbyter_bridge
    ordinary_competence_bridge = [
        "CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_competence_and_local_conditions_establish_power",
        "CanonLaw.Stage7.OrdinaryCompetenceIntegration.reservation_blocks_local_power_despite_named_competence",
        "CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_ordinary_positive_case",
    ]
    exact[(134, 381, "CanonLaw.BookI.Canon134.namedBishopCompetence",
           "CanonLaw.BookII.Canon381.ordinaryPowerGate")] = ordinary_competence_bridge
    pastoral_confirmation_bridge = [
        "CanonLaw.Stage7.PastoralConfirmationIntegration.entrusted_pastor_and_death_faculty_coincide_in_case",
        "CanonLaw.Stage7.PastoralConfirmationIntegration.death_faculty_does_not_require_entrusted_parish_function",
        "CanonLaw.Stage7.PastoralConfirmationIntegration.pastor_confirmation_positive_case",
    ]
    exact[(530, 883, "CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction",
           "CanonLaw.BookIV.Canon883.deathFaculty")] = pastoral_confirmation_bridge
    parish_goods_positive = "CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set"
    parish_goods_extraordinary = "CanonLaw.Stage7.ParishGoodsIntegration.administration_duty_does_not_validate_extraordinary_act"
    parish_goods_litigation = "CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_does_not_grant_litigation_permission"
    exact[(532, 1281, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
           "CanonLaw.BookV.Canon1281.extraordinaryActInvalidity")] = [parish_goods_extraordinary]
    exact[(532, 1282, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
           "CanonLaw.BookV.Canon1282.administratorLegalDuty")] = [parish_goods_positive]
    for target_rule in [
        "CanonLaw.BookV.Canon1283.priorInventoryDuty",
        "CanonLaw.BookV.Canon1283.priorOathDuty",
        "CanonLaw.BookV.Canon1283.inventoryPreparationDuty",
    ]:
        exact[(532, 1283, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
               target_rule)] = [parish_goods_positive]
    for target_rule in [
        "CanonLaw.BookV.Canon1284.annualReportDuty",
        "CanonLaw.BookV.Canon1284.diligentAdministrationDuty",
    ]:
        exact[(532, 1284, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
               target_rule)] = [parish_goods_positive]
    exact[(532, 1287, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
           "CanonLaw.BookV.Canon1287.annualAccountingDuty")] = [parish_goods_positive]
    exact[(532, 1288, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
           "CanonLaw.BookV.Canon1288.civilLitigationPermissionGate")] = [parish_goods_litigation]
    parish_goods_charity = "CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_composes_with_charitable_gift_conditions"
    parish_goods_stable_exception = "CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_does_not_authorize_stable_patrimony_gift"
    parish_goods_labor = "CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_with_workers_has_labor_duties"
    exact[(532, 1285, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
           "CanonLaw.BookV.Canon1285.charitableDonationGate")] = [parish_goods_charity, parish_goods_stable_exception]
    for target_rule in [
        "CanonLaw.BookV.Canon1286.justWageDuty",
        "CanonLaw.BookV.Canon1286.civilLaborLawDuty",
    ]:
        exact[(532, 1286, "CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty",
               target_rule)] = [parish_goods_labor]
    seminary_confession_bridge = [
        "CanonLaw.Stage7.SeminaryConfessionIntegration.resident_confession_exception_excludes_rector_route",
        "CanonLaw.Stage7.SeminaryConfessionIntegration.rector_route_when_exception_conditions_fail",
        "CanonLaw.Stage7.SeminaryConfessionIntegration.resident_exception_counterexample",
    ]
    exact[(262, 985, "CanonLaw.BookII.Canon262.rectorPastorGate",
           "CanonLaw.BookIV.Canon985.residentConfessionException")] = seminary_confession_bridge
    ordinary_classification_bridge = [
        "CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_joint_classification",
        "CanonLaw.Stage7.OrdinaryClassificationIntegration.contrary_indication_blocks_only_default_analogy",
        "CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_case",
    ]
    exact[(134, 368, "CanonLaw.BookI.Canon134.ordinaryClassification",
           "CanonLaw.BookII.Canon368.particularChurchAnalogue")] = ordinary_classification_bridge
    collection_competence_bridge = [
        "CanonLaw.Stage7.CollectionCompetenceIntegration.distinct_competences_and_remittance_route",
        "CanonLaw.Stage7.CollectionCompetenceIntegration.seminary_tax_power_does_not_supply_collection_competence",
        "CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_does_not_imply_seminary_tax_need",
        "CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_positive_case",
    ]
    exact[(264, 1266, "CanonLaw.BookII.Canon264.seminaryTaxCompetence",
           "CanonLaw.BookV.Canon1266.specialCollectionCompetence")] = collection_competence_bridge
    exact[(264, 1266, "CanonLaw.BookII.Canon264.seminaryTaxCompetence",
           "CanonLaw.BookV.Canon1266.collectionRemittanceDuty")] = collection_competence_bridge
    marriage_register_bridge = [
        "CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route",
        "CanonLaw.Stage7.MarriageRegisterIntegration.ordinary_marriage_uses_status_register_route",
        "CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_counterexample_to_ordinary_route",
    ]
    exact[(535, 1133, "CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty",
           "CanonLaw.BookIV.Canon1133.secretRegisterDuty")] = marriage_register_bridge
    pious_goods_bridge = [
        "CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route",
        "CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence",
        "CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case",
    ]
    exact[(325, 1301, "CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight",
           "CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence")] = pious_goods_bridge
    exact[(325, 1301, "CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight",
           "CanonLaw.BookV.Canon1301.ordinaryExecutionOversightDuty")] = pious_goods_bridge
    consent_procedure_bridge = [
        "CanonLaw.Stage7.ConsentProcedureIntegration.canon127_group_consent_supplies_canon627_condition",
        "CanonLaw.Stage7.ConsentProcedureIntegration.absent_majority_blocks_dependent_consent_condition",
        "CanonLaw.Stage7.ConsentProcedureIntegration.group_consent_positive_case",
    ]
    exact[(627, 127, "CanonLaw.BookII.Canon627.validConsentGate",
           "CanonLaw.BookI.Canon127.groupConsentGate")] = consent_procedure_bridge
    urgent_dispensation_bridge = [
        "CanonLaw.Stage7.UrgentDispensationIntegration.canon291_exception_blocks_urgent_ordinary_route",
        "CanonLaw.Stage7.UrgentDispensationIntegration.urgent_route_exception_counterexample",
    ]
    exact[(87, 291, "CanonLaw.BookI.Canon87.urgentOrdinaryMayDispense",
           "CanonLaw.BookII.Canon291.celibacyDispensationNotImplied")] = urgent_dispensation_bridge
    institute_church_bridge = [
        "CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_and_construction_permissions_compose",
        "CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_without_church_permissions_is_insufficient",
        "CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_counterexample_to_permission",
    ]
    for target_rule in [
        "CanonLaw.BookIV.Canon1215.constructionPermissionGate",
        "CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty",
    ]:
        exact[(611, 1215, "CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight",
               target_rule)] = institute_church_bridge
    offering_records_bridge = [
        "CanonLaw.Stage7.OfferingRecordsIntegration.mass_offerings_receive_both_record_routes",
        "CanonLaw.Stage7.OfferingRecordsIntegration.foundation_record_does_not_imply_mass_register",
        "CanonLaw.Stage7.OfferingRecordsIntegration.mass_offering_records_positive_case",
    ]
    exact[(1307, 958, "CanonLaw.BookV.Canon1307.separateObligationRecordDuty",
           "CanonLaw.BookIV.Canon958.massOfferingRegisterDuty")] = offering_records_bridge
    exact[(1307, 958, "CanonLaw.BookV.Canon1307.separateObligationRecordDuty",
           "CanonLaw.BookIV.Canon958.annualBookInspection")] = offering_records_bridge
    execution_prescription_bridge = [
        "CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription",
        "CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route",
        "CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route",
        "CanonLaw.Stage7.ExecutionPrescriptionIntegration.current_period_preserves_modeled_execution_route",
        "CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample",
    ]
    exact[(1363, 1651, "CanonLaw.BookVI.Canon1363.executionPrescriptionGate",
           "CanonLaw.BookVII.Canon1651.executionDecreeGate")] = execution_prescription_bridge
    c1342_c1720_bridge = [
        "CanonLaw.Stage7.PenalIntegration.c1720_procedure_supplies_c1342_procedure_premise",
        "CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate",
    ]
    exact[(1342, 1720, "CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate",
           "CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate")] = c1342_c1720_bridge
    finance_officer_bridge = [
        "CanonLaw.Stage7.FinanceOfficerIntegration.appointed_officer_delegation_and_accounting_route",
        "CanonLaw.Stage7.FinanceOfficerIntegration.delegated_function_without_expense_authorization_is_blocked",
        "CanonLaw.Stage7.FinanceOfficerIntegration.finance_officer_positive_case",
    ]
    for target_rule in [
        "CanonLaw.BookII.Canon494.financeOfficerAppointmentGate",
        "CanonLaw.BookII.Canon494.financeOfficerExpenseGate",
        "CanonLaw.BookII.Canon494.financeOfficerAnnualAccountDuty",
    ]:
        exact[(1278, 494, "CanonLaw.BookV.Canon1278.financeOfficerDelegation",
               target_rule)] = finance_officer_bridge
    foundation_purpose_bridge = [
        "CanonLaw.Stage7.FoundationPurposeIntegration.canon114_purpose_derives_canon1303_purpose_input",
        "CanonLaw.Stage7.FoundationPurposeIntegration.competent_erection_without_ecclesial_purpose_is_insufficient",
        "CanonLaw.Stage7.FoundationPurposeIntegration.autonomous_foundation_positive_case",
    ]
    exact[(1303, 114, "CanonLaw.BookV.Canon1303.autonomousFoundationClass",
           "CanonLaw.BookI.Canon114.ecclesialPurposeGate")] = foundation_purpose_bridge
    alienation_permission_bridge = [
        "CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_and_institute_alienation_gates_compose",
        "CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_consent_without_holy_see_permission_is_insufficient",
        "CanonLaw.Stage7.AlienationPermissionIntegration.alienation_positive_case",
    ]
    exact[(1292, 638, "CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate",
           "CanonLaw.BookII.Canon638.alienationGate")] = alienation_permission_bridge
    clergy_support_bridge = [
        "CanonLaw.Stage7.ClergySupportIntegration.institute_duty_and_cleric_remuneration_right_coexist",
        "CanonLaw.Stage7.ClergySupportIntegration.alternative_arrangement_does_not_remove_remuneration_right",
        "CanonLaw.Stage7.ClergySupportIntegration.clergy_support_positive_case",
    ]
    for target_rule in [
        "CanonLaw.BookII.Canon281.remunerationRight",
        "CanonLaw.BookII.Canon281.clericSocialSupportRight",
    ]:
        exact[(1274, 281, "CanonLaw.BookV.Canon1274.diocesanClergySupportInstituteDuty",
               target_rule)] = clergy_support_bridge
    confirmation_register_bridge = [
        "CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose",
        "CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry",
        "CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case",
    ]
    exact[(895, 535, "CanonLaw.BookIV.Canon895.confirmationNoticeDuty",
           "CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty")] = confirmation_register_bridge
    ordination_register_bridge = [
        "CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose",
        "CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry",
        "CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case",
    ]
    exact[(1054, 535, "CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty",
           "CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty")] = ordination_register_bridge
    pastoral_anointing_bridge = [
        "CanonLaw.Stage7.PastoralAnointingIntegration.entrusted_pastor_function_and_pastoral_duty_coincide",
        "CanonLaw.Stage7.PastoralAnointingIntegration.other_priest_liceity_does_not_transfer_pastor_function",
        "CanonLaw.Stage7.PastoralAnointingIntegration.pastoral_anointing_positive_case",
    ]
    exact[(530, 1003, "CanonLaw.BookII.Canon530.viaticumAnointingBlessingEntrustedFunction",
           "CanonLaw.BookIV.Canon1003.pastoralAnointingDutyRight")] = pastoral_anointing_bridge
    exact[(530, 1003, "CanonLaw.BookII.Canon530.viaticumAnointingBlessingEntrustedFunction",
           "CanonLaw.BookIV.Canon1003.otherPriestAnointingLiceity")] = pastoral_anointing_bridge

    dependencies = []
    for candidate in candidates:
        source = candidate["source_rule"]
        target_canon = candidate["target_canon"]
        target_rules = candidate.get("candidate_target_rules", [])
        bridges = sorted({
            theorem
            for target_rule in target_rules
            for theorem in exact.get((candidate["source_canon"], target_canon, source, target_rule), [])
        })
        evidence = candidate.get("evidence", [])
        source_book = book_of(candidate["source_canon"])
        target_book = book_of(target_canon)
        stable_payload = json.dumps(candidate, sort_keys=True, separators=(",", ":"))
        stable_id = hashlib.sha256(stable_payload.encode("utf-8")).hexdigest()[:16]
        if bridges:
            status = "integrated"
            disposition = "Exact source-to-target rule dependency appears in an existing cross-canon Lean theorem."
        elif "linked_provision_explicit_reference" in evidence:
            status = "blocked"
            disposition = "A textual cross-canon reference is recorded, but no exact verified source-to-target theorem mapping was found."
        else:
            status = "external"
            disposition = "Identifier-based candidate only; no explicit cross-canon textual reference or verified semantic relationship is established."
        dependency = {
            "dependency_id": f"stage2-{stable_id}",
            "source_rule": source,
            "source_canon": candidate["source_canon"],
            "source_book": source_book,
            "target_canon": target_canon,
            "target_book": target_book,
            "cross_book": source_book != target_book,
            "evidence": evidence,
            "potentially_related_inputs": candidate.get("potentially_related_inputs", []),
            "candidate_target_rules": target_rules,
            "selected_target_rule": candidate.get("selected_target_rule"),
            "legal_relationship": candidate.get("legal_relationship"),
            "stage2_semantic_dependency_verified": candidate["semantic_dependency_verified"],
            "status": status,
            "integrating_theorems": bridges,
            "disposition": disposition,
        }
        exact_clause_links = stage4_clause_links(candidate)
        if exact_clause_links:
            dependency["stage4_clause_links"] = exact_clause_links
        dependencies.append(dependency)

    stage7_declarations = [
        {
            "declaration": "CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_and_institute_alienation_gates_compose",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/AlienationPermissionIntegration.lean",
            "canons": [1292, 638],
            "books": [5, 2],
            "cross_book": True,
            "dependencies_by_canon": {"1292": ["CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate"], "638": ["CanonLaw.BookII.Canon638.alienationGate"]},
            "status": "integrated",
            "qualification": "Conditional gate composition for the same goods; all shared and additional written-consent inputs remain explicit.",
        },
        {
            "declaration": "CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_consent_without_holy_see_permission_is_insufficient",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/AlienationPermissionIntegration.lean",
            "canons": [1292, 638],
            "books": [5, 2],
            "cross_book": True,
            "dependencies_by_canon": {"1292": ["CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate"], "638": ["CanonLaw.BookII.Canon638.alienationGate"]},
            "status": "integrated",
            "qualification": "Counterexample preserves c.638 special-goods Holy See requirement despite the c.1292 diocesan consent route.",
        },
        {
            "declaration": "CanonLaw.Stage7.AlienationPermissionIntegration.alienation_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/AlienationPermissionIntegration.lean",
            "canons": [1292, 638],
            "books": [5, 2],
            "cross_book": True,
            "dependencies_by_canon": {"1292": ["CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate"], "638": ["CanonLaw.BookII.Canon638.alienationGate"]},
            "status": "integrated",
            "qualification": "Concrete positive local permission-gate composition; no conclusion on actual transaction validity outside these predicates.",
        },
        {
            "declaration": "CanonLaw.Stage7.FoundationPurposeIntegration.canon114_purpose_derives_canon1303_purpose_input",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/FoundationPurposeIntegration.lean",
            "canons": [1303, 114],
            "books": [5, 1],
            "cross_book": True,
            "dependencies_by_canon": {"1303": ["CanonLaw.BookV.Canon1303.autonomousFoundationClass"], "114": ["CanonLaw.BookI.Canon114.ecclesialPurposeGate"]},
            "status": "integrated",
            "qualification": "Derives only the purpose input; competent erection as a juridic person remains explicit.",
        },
        {
            "declaration": "CanonLaw.Stage7.FoundationPurposeIntegration.competent_erection_without_ecclesial_purpose_is_insufficient",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/FoundationPurposeIntegration.lean",
            "canons": [1303, 114],
            "books": [5, 1],
            "cross_book": True,
            "dependencies_by_canon": {"1303": ["CanonLaw.BookV.Canon1303.autonomousFoundationClass"], "114": ["CanonLaw.BookI.Canon114.ecclesialPurposeGate"]},
            "status": "integrated",
            "qualification": "Counterexample: competent erection does not replace c.114's ecclesial-purpose condition.",
        },
        {
            "declaration": "CanonLaw.Stage7.FoundationPurposeIntegration.autonomous_foundation_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/FoundationPurposeIntegration.lean",
            "canons": [1303, 114],
            "books": [5, 1],
            "cross_book": True,
            "dependencies_by_canon": {"1303": ["CanonLaw.BookV.Canon1303.autonomousFoundationClass"], "114": ["CanonLaw.BookI.Canon114.ecclesialPurposeGate"]},
            "status": "integrated",
            "qualification": "Concrete conditional classification case.",
        },
        {
            "declaration": "CanonLaw.Stage7.FinanceOfficerIntegration.appointed_officer_delegation_and_accounting_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/FinanceOfficerIntegration.lean",
            "canons": [1278, 494],
            "books": [5, 2],
            "cross_book": True,
            "dependencies_by_canon": {"1278": ["CanonLaw.BookV.Canon1278.financeOfficerDelegation"], "494": ["CanonLaw.BookII.Canon494.financeOfficerAppointmentGate", "CanonLaw.BookII.Canon494.financeOfficerAnnualAccountDuty"]},
            "status": "integrated",
            "qualification": "Same identified finance officer; appointment conditions, specified delegation, and year-end accounting are proved as distinct predicates.",
        },
        {
            "declaration": "CanonLaw.Stage7.FinanceOfficerIntegration.delegated_function_without_expense_authorization_is_blocked",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/FinanceOfficerIntegration.lean",
            "canons": [1278, 494],
            "books": [5, 2],
            "cross_book": True,
            "dependencies_by_canon": {"1278": ["CanonLaw.BookV.Canon1278.financeOfficerDelegation"], "494": ["CanonLaw.BookII.Canon494.financeOfficerExpenseGate"]},
            "status": "integrated",
            "qualification": "Counterexample: delegated function does not supply separate budgeted legitimate expense authority.",
        },
        {
            "declaration": "CanonLaw.Stage7.FinanceOfficerIntegration.finance_officer_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/FinanceOfficerIntegration.lean",
            "canons": [1278, 494],
            "books": [5, 2],
            "cross_book": True,
            "dependencies_by_canon": {"1278": ["CanonLaw.BookV.Canon1278.financeOfficerDelegation"], "494": ["CanonLaw.BookII.Canon494.financeOfficerAppointmentGate", "CanonLaw.BookII.Canon494.financeOfficerAnnualAccountDuty"]},
            "status": "integrated",
            "qualification": "Concrete positive finance-officer appointment, delegation, and accounting case.",
        },
        {
            "declaration": "CanonLaw.Stage7.PenalIntegration.c1720_procedure_supplies_c1342_procedure_premise",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PenalIntegration.lean",
            "canons": [1342, 1720],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1342": ["CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate"], "1720": ["CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate"]},
            "status": "integrated",
            "qualification": "Derives only c.1342's procedure1720Observed input; just reasons, defense, and moral certainty remain explicit. No guilt or penalty judgment.",
        },
        {
            "declaration": "CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PenalIntegration.lean",
            "canons": [1342, 1720],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1342": ["CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate"], "1720": ["CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate"]},
            "status": "integrated",
            "qualification": "Counterexample shows procedural readiness does not supply c.1342's independent just-reasons condition.",
        },
        {
            "declaration": "CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ExecutionPrescriptionIntegration.lean",
            "canons": [1363, 1651],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1363": ["CanonLaw.BookVI.Canon1363.executionPrescriptionGate"], "1651": ["CanonLaw.BookVII.Canon1651.executionDecreeGate"]},
            "status": "integrated",
            "qualification": "Same decree and judgment; the c.1651 necessary gate does not override c.1363's modeled prescription bar.",
        },
        {
            "declaration": "CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ExecutionPrescriptionIntegration.lean",
            "canons": [1363, 1651],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1363": ["CanonLaw.BookVI.Canon1363.executionPrescriptionGate"], "1651": ["CanonLaw.BookVII.Canon1651.executionDecreeGate"]},
            "status": "integrated",
            "qualification": "Final-sentence execution path; finality, notice, elapsed period, decree identity, and judgment identity remain explicit inputs.",
        },
        {
            "declaration": "CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ExecutionPrescriptionIntegration.lean",
            "canons": [1363, 1651],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1363": ["CanonLaw.BookVI.Canon1363.executionPrescriptionGate"], "1651": ["CanonLaw.BookVII.Canon1651.executionDecreeGate"]},
            "status": "integrated",
            "qualification": "Extra-judicial execution path; route status, notice, elapsed period, decree identity, and judgment identity remain explicit inputs.",
        },
        {
            "declaration": "CanonLaw.Stage7.ExecutionPrescriptionIntegration.current_period_preserves_modeled_execution_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ExecutionPrescriptionIntegration.lean",
            "canons": [1363, 1651],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1363": ["CanonLaw.BookVI.Canon1363.executionPrescriptionGate"], "1651": ["CanonLaw.BookVII.Canon1651.executionDecreeGate"]},
            "status": "integrated",
            "qualification": "When the applicable period has not expired, the modeled c.1363 bar is false; this is not a complete execution judgment.",
        },
        {
            "declaration": "CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ExecutionPrescriptionIntegration.lean",
            "canons": [1363, 1651],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1363": ["CanonLaw.BookVI.Canon1363.executionPrescriptionGate"], "1651": ["CanonLaw.BookVII.Canon1651.executionDecreeGate"]},
            "status": "integrated",
            "qualification": "Concrete case with an issued decree but expired execution action.",
        },
        {
            "declaration": "CanonLaw.Stage7.OfferingRecordsIntegration.mass_offerings_receive_both_record_routes",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OfferingRecordsIntegration.lean",
            "canons": [1307, 958],
            "books": [5, 4],
            "cross_book": True,
            "dependencies_by_canon": {"1307": ["CanonLaw.BookV.Canon1307.separateObligationRecordDuty"], "958": ["CanonLaw.BookIV.Canon958.massOfferingRegisterDuty", "CanonLaw.BookIV.Canon958.annualBookInspection"]},
            "status": "integrated",
            "qualification": "Same pastor/rector and record year; mass offerings are an explicit subset of pious foundation obligations.",
        },
        {
            "declaration": "CanonLaw.Stage7.OfferingRecordsIntegration.foundation_record_does_not_imply_mass_register",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OfferingRecordsIntegration.lean",
            "canons": [1307, 958],
            "books": [5, 4],
            "cross_book": True,
            "dependencies_by_canon": {"1307": ["CanonLaw.BookV.Canon1307.separateObligationRecordDuty"], "958": ["CanonLaw.BookIV.Canon958.massOfferingRegisterDuty"]},
            "status": "integrated",
            "qualification": "Counterexample: the general foundation record duty does not activate the special register absent regular mass offerings.",
        },
        {
            "declaration": "CanonLaw.Stage7.OfferingRecordsIntegration.mass_offering_records_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OfferingRecordsIntegration.lean",
            "canons": [1307, 958],
            "books": [5, 4],
            "cross_book": True,
            "dependencies_by_canon": {"1307": ["CanonLaw.BookV.Canon1307.separateObligationRecordDuty"], "958": ["CanonLaw.BookIV.Canon958.massOfferingRegisterDuty", "CanonLaw.BookIV.Canon958.annualBookInspection"]},
            "status": "integrated",
            "qualification": "Concrete positive combined recordkeeping case.",
        },
        {
            "declaration": "CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_and_construction_permissions_compose",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/InstituteChurchPermissionIntegration.lean",
            "canons": [611, 1215],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"611": ["CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight"], "1215": ["CanonLaw.BookIV.Canon1215.constructionPermissionGate", "CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty"]},
            "status": "integrated",
            "qualification": "For one institute/church project, the institute right, construction consent, and prior-house consent remain separate conditions.",
        },
        {
            "declaration": "CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_without_church_permissions_is_insufficient",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/InstituteChurchPermissionIntegration.lean",
            "canons": [611, 1215],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"611": ["CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight"], "1215": ["CanonLaw.BookIV.Canon1215.constructionPermissionGate", "CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty"]},
            "status": "integrated",
            "qualification": "Counterexample: the institute right does not substitute for express written construction or prior-house consent.",
        },
        {
            "declaration": "CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_counterexample_to_permission",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/InstituteChurchPermissionIntegration.lean",
            "canons": [611, 1215],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"611": ["CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight"], "1215": ["CanonLaw.BookIV.Canon1215.constructionPermissionGate", "CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty"]},
            "status": "integrated",
            "qualification": "Concrete church-project counterexample with institute right but no c.1215 permissions.",
        },
        {
            "declaration": "CanonLaw.Stage7.UrgentDispensationIntegration.canon291_exception_blocks_urgent_ordinary_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/UrgentDispensationIntegration.lean",
            "canons": [87, 291],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"87": ["CanonLaw.BookI.Canon87.urgentOrdinaryMayDispense"], "291": ["CanonLaw.BookII.Canon291.celibacyDispensationNotImplied"]},
            "status": "integrated",
            "qualification": "The c.291 state-loss condition blocks only the local c.87 urgent route; no actual dispensation or full reserved-competence judgment.",
        },
        {
            "declaration": "CanonLaw.Stage7.UrgentDispensationIntegration.urgent_route_exception_counterexample",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/UrgentDispensationIntegration.lean",
            "canons": [87, 291],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"87": ["CanonLaw.BookI.Canon87.urgentOrdinaryMayDispense"], "291": ["CanonLaw.BookII.Canon291.celibacyDispensationNotImplied"]},
            "status": "integrated",
            "qualification": "Concrete exception witness with other emergency inputs set true.",
        },
        {
            "declaration": "CanonLaw.Stage7.ConsentProcedureIntegration.canon127_group_consent_supplies_canon627_condition",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ConsentProcedureIntegration.lean",
            "canons": [627, 127],
            "books": [2, 1],
            "cross_book": True,
            "dependencies_by_canon": {"627": ["CanonLaw.BookII.Canon627.validConsentGate"], "127": ["CanonLaw.BookI.Canon127.groupConsentGate"]},
            "status": "integrated",
            "qualification": "Derives only c.627's modeled c.127 group-consent input; does not establish other validity requirements.",
        },
        {
            "declaration": "CanonLaw.Stage7.ConsentProcedureIntegration.absent_majority_blocks_dependent_consent_condition",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ConsentProcedureIntegration.lean",
            "canons": [627, 127],
            "books": [2, 1],
            "cross_book": True,
            "dependencies_by_canon": {"627": ["CanonLaw.BookII.Canon627.validConsentGate"], "127": ["CanonLaw.BookI.Canon127.groupConsentGate"]},
            "status": "integrated",
            "qualification": "Negative route composes c.127 majority failure into the dependent c.627 consent condition.",
        },
        {
            "declaration": "CanonLaw.Stage7.ConsentProcedureIntegration.group_consent_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ConsentProcedureIntegration.lean",
            "canons": [627, 127],
            "books": [2, 1],
            "cross_book": True,
            "dependencies_by_canon": {"627": ["CanonLaw.BookII.Canon627.validConsentGate"], "127": ["CanonLaw.BookI.Canon127.groupConsentGate"]},
            "status": "integrated",
            "qualification": "Concrete positive case for one consent-requiring act.",
        },
        {
            "declaration": "CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PiousGoodsIntegration.lean",
            "canons": [325, 1301],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"325": ["CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight"], "1301": ["CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence", "CanonLaw.BookV.Canon1301.ordinaryExecutionOversightDuty"]},
            "status": "integrated",
            "qualification": "For one disposition under explicit shared pious-gift and ordinary-authority facts, oversight and execution gates both hold.",
        },
        {
            "declaration": "CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PiousGoodsIntegration.lean",
            "canons": [325, 1301],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"325": ["CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight"], "1301": ["CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence", "CanonLaw.BookV.Canon1301.contraryTestamentClauseEffect"]},
            "status": "integrated",
            "qualification": "Keeps pious-goods oversight and ordinary executor rights despite a contrary testamentary stipulation.",
        },
        {
            "declaration": "CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PiousGoodsIntegration.lean",
            "canons": [325, 1301],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"325": ["CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight"], "1301": ["CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence", "CanonLaw.BookV.Canon1301.ordinaryExecutionOversightDuty"]},
            "status": "integrated",
            "qualification": "Concrete positive pious-legacy case.",
        },
        {
            "declaration": "CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/MarriageRegisterIntegration.lean",
            "canons": [535, 1133],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"535": ["CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty"], "1133": ["CanonLaw.BookIV.Canon1133.secretRegisterDuty"]},
            "status": "integrated",
            "qualification": "Same marriage event; the secret-marriage exception blocks the modeled ordinary status-register route and activates the special register route.",
        },
        {
            "declaration": "CanonLaw.Stage7.MarriageRegisterIntegration.ordinary_marriage_uses_status_register_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/MarriageRegisterIntegration.lean",
            "canons": [535, 1133],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"535": ["CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty"], "1133": ["CanonLaw.BookIV.Canon1133.secretRegisterDuty"]},
            "status": "integrated",
            "qualification": "Ordinary marriage case preserves the distinct non-secret and secret-register statuses.",
        },
        {
            "declaration": "CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_counterexample_to_ordinary_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/MarriageRegisterIntegration.lean",
            "canons": [535, 1133],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"535": ["CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty"], "1133": ["CanonLaw.BookIV.Canon1133.secretRegisterDuty"]},
            "status": "integrated",
            "qualification": "Concrete exception witness for one parish and marriage event.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_confirmation_faculty_satisfies_canon882_gate",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 882],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "882": ["CanonLaw.BookIV.Canon882.ministerValidityGate"]},
            "status": "integrated",
            "qualification": "Under explicit same-case supplied-faculty and priest premises, the c.882 minister gate holds; this is not complete sacramental validity.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.bishop_route_does_not_depend_on_supplied_faculty",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 882],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "882": ["CanonLaw.BookIV.Canon882.ministerValidityGate"]},
            "status": "integrated",
            "qualification": "The c.882 bishop route passes independently of the c.144 faculty-supply route.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_canon883_faculty_composes_with_recipient_conditions",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 883],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "883": ["CanonLaw.BookIV.Canon883.initiatingPresbyterFaculty"]},
            "status": "integrated",
            "qualification": "The supplied faculty composes with c.883 only when presbyter, eligible-action, and same-recipient inputs also hold.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_same_recipient_is_blocked",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 883],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "883": ["CanonLaw.BookIV.Canon883.initiatingPresbyterFaculty"]},
            "status": "integrated",
            "qualification": "Negative case preserves c.883's same-recipient condition despite faculty supply.",
        },
        {
            "declaration": "CanonLaw.Stage7.CollectionCompetenceIntegration.distinct_competences_and_remittance_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/CollectionCompetenceIntegration.lean",
            "canons": [264, 1266],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"264": ["CanonLaw.BookII.Canon264.seminaryTaxCompetence"], "1266": ["CanonLaw.BookV.Canon1266.specialCollectionCompetence", "CanonLaw.BookV.Canon1266.collectionRemittanceDuty"]},
            "status": "integrated",
            "qualification": "One identified ordinary; seminary tax competence, collection competence, and remittance are separate local gates with their own premises.",
        },
        {
            "declaration": "CanonLaw.Stage7.CollectionCompetenceIntegration.seminary_tax_power_does_not_supply_collection_competence",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/CollectionCompetenceIntegration.lean",
            "canons": [264, 1266],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"264": ["CanonLaw.BookII.Canon264.seminaryTaxCompetence"], "1266": ["CanonLaw.BookV.Canon1266.specialCollectionCompetence"]},
            "status": "integrated",
            "qualification": "Counterexample: tax competence does not remove c.1266's habitually-open church condition.",
        },
        {
            "declaration": "CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_does_not_imply_seminary_tax_need",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/CollectionCompetenceIntegration.lean",
            "canons": [264, 1266],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"264": ["CanonLaw.BookII.Canon264.seminaryTaxCompetence"], "1266": ["CanonLaw.BookV.Canon1266.specialCollectionCompetence"]},
            "status": "integrated",
            "qualification": "Counterexample: collection competence does not establish c.264's diocesan seminary tax need.",
        },
        {
            "declaration": "CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/CollectionCompetenceIntegration.lean",
            "canons": [264, 1266],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"264": ["CanonLaw.BookII.Canon264.seminaryTaxCompetence"], "1266": ["CanonLaw.BookV.Canon1266.specialCollectionCompetence", "CanonLaw.BookV.Canon1266.collectionRemittanceDuty"]},
            "status": "integrated",
            "qualification": "Concrete positive combined authority and remittance case for one ordinary.",
        },
        {
            "declaration": "CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_joint_classification",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OrdinaryClassificationIntegration.lean",
            "canons": [134, 368],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"134": ["CanonLaw.BookI.Canon134.ordinaryClassification"], "368": ["CanonLaw.BookII.Canon368.particularChurchAnalogue"]},
            "status": "integrated",
            "qualification": "Same identified jurisdiction; equivalent-head identity is shared and contrary indication is explicitly false.",
        },
        {
            "declaration": "CanonLaw.Stage7.OrdinaryClassificationIntegration.contrary_indication_blocks_only_default_analogy",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OrdinaryClassificationIntegration.lean",
            "canons": [134, 368],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"134": ["CanonLaw.BookI.Canon134.ordinaryClassification"], "368": ["CanonLaw.BookII.Canon368.particularChurchAnalogue"]},
            "status": "integrated",
            "qualification": "Counterexample preserves c.134 classification while c.368's default analogy is blocked by contrary indication.",
        },
        {
            "declaration": "CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OrdinaryClassificationIntegration.lean",
            "canons": [134, 368],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"134": ["CanonLaw.BookI.Canon134.ordinaryClassification"], "368": ["CanonLaw.BookII.Canon368.particularChurchAnalogue"]},
            "status": "integrated",
            "qualification": "Concrete positive classification case for one jurisdiction.",
        },
        {
            "declaration": "CanonLaw.Stage7.SeminaryConfessionIntegration.resident_confession_exception_excludes_rector_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SeminaryConfessionIntegration.lean",
            "canons": [262, 985],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"262": ["CanonLaw.BookII.Canon262.rectorPastorGate"], "985": ["CanonLaw.BookIV.Canon985.residentConfessionException"]},
            "status": "integrated",
            "qualification": "Same resident-confession case; the c.985 exception is passed to the explicit c.262 exclusion input.",
        },
        {
            "declaration": "CanonLaw.Stage7.SeminaryConfessionIntegration.rector_route_when_exception_conditions_fail",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SeminaryConfessionIntegration.lean",
            "canons": [262, 985],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"262": ["CanonLaw.BookII.Canon262.rectorPastorGate"], "985": ["CanonLaw.BookIV.Canon985.residentConfessionException"]},
            "status": "integrated",
            "qualification": "Positive rector route requires the same-case c.985 exception to fail, plus c.262 residence, role, and non-matrimonial conditions.",
        },
        {
            "declaration": "CanonLaw.Stage7.SeminaryConfessionIntegration.resident_exception_counterexample",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SeminaryConfessionIntegration.lean",
            "canons": [262, 985],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"262": ["CanonLaw.BookII.Canon262.rectorPastorGate"], "985": ["CanonLaw.BookIV.Canon985.residentConfessionException"]},
            "status": "integrated",
            "qualification": "Concrete exception witness for one resident and confession event.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1282, 1283, 1284, 1287],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1282": ["CanonLaw.BookV.Canon1282.administratorLegalDuty"], "1283": ["CanonLaw.BookV.Canon1283.priorInventoryDuty", "CanonLaw.BookV.Canon1283.priorOathDuty", "CanonLaw.BookV.Canon1283.inventoryPreparationDuty"], "1284": ["CanonLaw.BookV.Canon1284.annualReportDuty", "CanonLaw.BookV.Canon1284.diligentAdministrationDuty"], "1287": ["CanonLaw.BookV.Canon1287.annualAccountingDuty"]},
            "status": "integrated",
            "qualification": "Same identified pastor-administrator; explicit legitimate title, pre-function timing, and no-exemption evidence are premises.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.administration_duty_does_not_validate_extraordinary_act",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1281],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1281": ["CanonLaw.BookV.Canon1281.extraordinaryActInvalidity"]},
            "status": "integrated",
            "qualification": "Counterexample separates parish administration duty from validity of an extraordinary act without prior written faculty.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_does_not_grant_litigation_permission",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1288],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1288": ["CanonLaw.BookV.Canon1288.civilLitigationPermissionGate"]},
            "status": "integrated",
            "qualification": "Counterexample separates administration duty from written permission for public juridic person litigation.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.parish_administrator_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1282, 1283, 1284, 1287],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1282": ["CanonLaw.BookV.Canon1282.administratorLegalDuty"], "1283": ["CanonLaw.BookV.Canon1283.priorInventoryDuty", "CanonLaw.BookV.Canon1283.priorOathDuty", "CanonLaw.BookV.Canon1283.inventoryPreparationDuty"], "1284": ["CanonLaw.BookV.Canon1284.annualReportDuty", "CanonLaw.BookV.Canon1284.diligentAdministrationDuty"], "1287": ["CanonLaw.BookV.Canon1287.annualAccountingDuty"]},
            "status": "integrated",
            "qualification": "Concrete positive administration-duty and accountability-route case.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_composes_with_charitable_gift_conditions",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1285],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1285": ["CanonLaw.BookV.Canon1285.charitableDonationGate"]},
            "status": "integrated",
            "qualification": "Charitable-donation gate requires movable goods outside stable patrimony and the named purpose condition.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_does_not_authorize_stable_patrimony_gift",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1285],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1285": ["CanonLaw.BookV.Canon1285.charitableDonationGate"]},
            "status": "integrated",
            "qualification": "Negative case keeps the stable-patrimony restriction distinct from general parish administration duty.",
        },
        {
            "declaration": "CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_with_workers_has_labor_duties",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ParishGoodsIntegration.lean",
            "canons": [532, 1286],
            "books": [2, 5],
            "cross_book": True,
            "dependencies_by_canon": {"532": ["CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty"], "1286": ["CanonLaw.BookV.Canon1286.justWageDuty", "CanonLaw.BookV.Canon1286.civilLaborLawDuty"]},
            "status": "integrated",
            "qualification": "For the identified parish administrator, worker employment activates both modeled labor duties.",
        },
        {
            "declaration": "CanonLaw.Stage7.PastoralConfirmationIntegration.entrusted_pastor_and_death_faculty_coincide_in_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PastoralConfirmationIntegration.lean",
            "canons": [530, 883],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"530": ["CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction"], "883": ["CanonLaw.BookIV.Canon883.deathFaculty"]},
            "status": "integrated",
            "qualification": "For one minister and event, the c.530 entrusted pastoral function and c.883 faculty both hold under explicit pastor, parish, priest, and danger facts.",
        },
        {
            "declaration": "CanonLaw.Stage7.PastoralConfirmationIntegration.death_faculty_does_not_require_entrusted_parish_function",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PastoralConfirmationIntegration.lean",
            "canons": [530, 883],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"530": ["CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction"], "883": ["CanonLaw.BookIV.Canon883.deathFaculty"]},
            "status": "integrated",
            "qualification": "A non-pastor priest in danger of death passes c.883 while the c.530 entrusted-parish function fails.",
        },
        {
            "declaration": "CanonLaw.Stage7.PastoralConfirmationIntegration.pastor_confirmation_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PastoralConfirmationIntegration.lean",
            "canons": [530, 883],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {"530": ["CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction"], "883": ["CanonLaw.BookIV.Canon883.deathFaculty"]},
            "status": "integrated",
            "qualification": "Concrete positive joint case for the same minister and confirmation event.",
        },
        {
            "declaration": "CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_competence_and_local_conditions_establish_power",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OrdinaryCompetenceIntegration.lean",
            "canons": [134, 381],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"134": ["CanonLaw.BookI.Canon134.namedBishopCompetence"], "381": ["CanonLaw.BookII.Canon381.ordinaryPowerGate"]},
            "status": "integrated",
            "qualification": "For one identified diocesan bishop, local ordinary power additionally requires entrusted jurisdiction, pastoral matter, and no reservation.",
        },
        {
            "declaration": "CanonLaw.Stage7.OrdinaryCompetenceIntegration.reservation_blocks_local_power_despite_named_competence",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OrdinaryCompetenceIntegration.lean",
            "canons": [134, 381],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"134": ["CanonLaw.BookI.Canon134.namedBishopCompetence"], "381": ["CanonLaw.BookII.Canon381.ordinaryPowerGate"]},
            "status": "integrated",
            "qualification": "Reservation counterexample preserves the distinction between named competence and local power.",
        },
        {
            "declaration": "CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_ordinary_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/OrdinaryCompetenceIntegration.lean",
            "canons": [134, 381],
            "books": [1, 2],
            "cross_book": True,
            "dependencies_by_canon": {"134": ["CanonLaw.BookI.Canon134.namedBishopCompetence"], "381": ["CanonLaw.BookII.Canon381.ordinaryPowerGate"]},
            "status": "integrated",
            "qualification": "Concrete positive joint gate for one identified bishop and jurisdiction.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_confession_faculty_satisfies_canon966_gate",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 966],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "966": ["CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate", "CanonLaw.BookIV.Canon966.confessionFacultySource"]},
            "status": "integrated",
            "qualification": "Under explicit same-case listed-faculty and priest premises, c.144 specified-faculty supply satisfies the c.966 minister gate only; it is not complete sacramental validity.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.doubt_without_listed_faculty_does_not_supply_confession_faculty",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 966],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "966": ["CanonLaw.BookIV.Canon966.confessionFacultySource"]},
            "status": "integrated",
            "qualification": "Negative case keeps positive/probable doubt distinct from the listed-faculty identity premise.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_priest_fails_minister_gate",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 966],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "966": ["CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate"]},
            "status": "integrated",
            "qualification": "Counterexample preserves the separate priest condition at c.966.",
        },
        {
            "declaration": "CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_faculty_positive_case",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean",
            "canons": [144, 966],
            "books": [1, 4],
            "cross_book": True,
            "dependencies_by_canon": {"144": ["CanonLaw.BookI.Canon144.specifiedFacultySupplied"], "966": ["CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate"]},
            "status": "integrated",
            "qualification": "Concrete witness-relative positive minister-gate case.",
        },
        {
            "declaration": "CanonLaw.Stage7.LiturgicalEditionIntegration.translation_publication_gate_requires_roman_confirmation",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/LiturgicalEditionIntegration.lean",
            "canons": [826, 838],
            "books": [3, 4],
            "cross_book": True,
            "dependencies_by_canon": {"826": ["CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty", "CanonLaw.BookIII.Canon826.liturgicalReprintGate"], "838": ["CanonLaw.BookIV.Canon838.translationPublicationGate"]},
            "status": "integrated",
            "qualification": "The local translation route requires attestation and both translation-approval inputs; no law-in-force assessment.",
        },
        {
            "declaration": "CanonLaw.Stage7.LiturgicalEditionIntegration.approved_translation_uses_both_books",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/LiturgicalEditionIntegration.lean",
            "canons": [826, 838],
            "books": [3, 4],
            "cross_book": True,
            "dependencies_by_canon": {"826": ["CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty", "CanonLaw.BookIII.Canon826.liturgicalReprintGate"], "838": ["CanonLaw.BookIV.Canon838.translationPublicationGate"]},
            "status": "integrated",
            "qualification": "Concrete witness-relative positive route under the local models.",
        },
        {
            "declaration": "CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_recognition_is_not_translation_confirmation",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/LiturgicalEditionIntegration.lean",
            "canons": [826, 838],
            "books": [3, 4],
            "cross_book": True,
            "dependencies_by_canon": {"826": ["CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty"], "838": ["CanonLaw.BookIV.Canon838.adaptationRecognitionGate", "CanonLaw.BookIV.Canon838.translationPublicationGate"]},
            "status": "integrated",
            "qualification": "Counterexample preserves recognitio and confirmatio as distinct predicates.",
        },
        {
            "declaration": "CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_without_recognition_is_blocked",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/LiturgicalEditionIntegration.lean",
            "canons": [826, 838],
            "books": [3, 4],
            "cross_book": True,
            "dependencies_by_canon": {"826": ["CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty"], "838": ["CanonLaw.BookIV.Canon838.adaptationRecognitionGate"]},
            "status": "integrated",
            "qualification": "Negative route in the explicitly named adaptation case.",
        },
        {
            "declaration": "CanonLaw.Stage7.ContractEvidenceIntegration.canon1290_exception_and_canon1547_evidence_route_are_distinct",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ContractEvidenceIntegration.lean",
            "canons": [1290, 1547],
            "books": [5, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1290": ["CanonLaw.BookV.Canon1290.civilContractNormReception"], "1547": ["CanonLaw.BookVII.Canon1547.witnessProofRoute"]},
            "status": "integrated",
            "qualification": "An identified dispute keeps norm reception separate from judge-directed evidence; no contract-validity or proof-sufficiency judgment.",
        },
        {
            "declaration": "CanonLaw.Stage7.ContractEvidenceIntegration.received_contract_norms_do_not_supply_evidence_direction",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ContractEvidenceIntegration.lean",
            "canons": [1290, 1547],
            "books": [5, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1290": ["CanonLaw.BookV.Canon1290.civilContractNormReception"], "1547": ["CanonLaw.BookVII.Canon1547.witnessProofRoute"]},
            "status": "integrated",
            "qualification": "A positive norm-reception gate does not itself set the separate evidence-direction input.",
        },
        {
            "declaration": "CanonLaw.Stage7.AdministratorOfficeIntegration.timely_profession_and_accepted_election_keep_both_predicates",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/AdministratorOfficeIntegration.lean",
            "canons": [427, 833],
            "books": [2, 3],
            "cross_book": True,
            "dependencies_by_canon": {"427": ["CanonLaw.BookII.Canon427.obtainsPower"], "833": ["CanonLaw.BookIII.Canon833.administratorProfessionDuty"]},
            "status": "integrated",
            "qualification": "Same person and explicit profession/acceptance timeline; source/fact inputs remain visible.",
        },
        {
            "declaration": "CanonLaw.Stage7.AdministratorOfficeIntegration.missed_profession_does_not_alter_the_local_power_gate",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/AdministratorOfficeIntegration.lean",
            "canons": [427, 833],
            "books": [2, 3],
            "cross_book": True,
            "dependencies_by_canon": {"427": ["CanonLaw.BookII.Canon427.obtainsPower"], "833": ["CanonLaw.BookIII.Canon833.administratorProfessionDuty"]},
            "status": "integrated",
            "qualification": "Counterexample in the local predicates only; makes no conclusion about office liceity or validity.",
        },
        {
            "declaration": "CanonLaw.Stage7.AdministratorOfficeIntegration.profession_duty_alone_does_not_establish_power",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/AdministratorOfficeIntegration.lean",
            "canons": [427, 833],
            "books": [2, 3],
            "cross_book": True,
            "dependencies_by_canon": {"427": ["CanonLaw.BookII.Canon427.obtainsPower"], "833": ["CanonLaw.BookIII.Canon833.administratorProfessionDuty"]},
            "status": "integrated",
            "qualification": "Shows the c.833 duty predicate does not provide the c.427 election input in the formal model.",
        },
        {
            "declaration": "CanonLaw.Stage7.SacramentalProcedure.unbaptized_person_may_act_without_other_sacrament_validity",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SacramentalProcedure.lean",
            "canons": [842, 1476],
            "books": [4, 7],
            "cross_book": True,
            "dependencies_by_canon": {"842": ["CanonLaw.BookIV.Canon842.otherSacramentValidityGate"], "1476": ["CanonLaw.BookVII.ProceduralRules.mayBringCanonicalAction"]},
            "status": "integrated",
            "qualification": "One-person identity and baptismal-status correspondence are explicit premises; procedural capacity and sacramental validity remain separate.",
        },
        {
            "declaration": "CanonLaw.Stage7.SacramentalProcedure.contradictory_baptism_status_is_rejected",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/SacramentalProcedure.lean",
            "canons": [842, 1476],
            "books": [4, 7],
            "cross_book": True,
            "dependencies_by_canon": {"842": ["CanonLaw.BookIV.Canon842.otherSacramentValidityGate"], "1476": ["CanonLaw.BookVII.ProceduralRules.BaptismalStatus"]},
            "status": "integrated",
            "qualification": "A contradictory status report conflicts with the explicit shared-person status correspondence.",
        },
        {
            "declaration": "CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards",
            "kind": "theorem",
            "file": "CanonLaw/BookVII/Parallel/Agent2Supplement.lean",
            "canons": [1342, 1728],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1342": ["CanonLaw.Stage4.PenalLaw.DecreeMayImposeOrDeclarePenaltyByCanon1342"], "1728": ["CanonLaw.BookVII.Parallel.Agent2Supplement.selectedPenalRouteCompliesWithCanon1342"]},
            "status": "integrated",
            "qualification": "Existing Stage 4 theorem-level bridge; substantive correctness remains subject to its explicit source and interpretation limits.",
        },
        {
            "declaration": "CanonLaw.Stage7.PenalIntegration.decree_procedure_readiness_requires_external_violation",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PenalIntegration.lean",
            "canons": [1321, 1720],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1321": ["CanonLaw.BookVI.Canon1321.punishmentNecessaryGate"], "1720": ["CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate"]},
            "status": "integrated",
            "qualification": "Conditional bridge; the certainty-to-external-violation link is an explicit source/fact premise.",
        },
        {
            "declaration": "CanonLaw.Stage7.PenalIntegration.procedure_ready_does_not_establish_grave_imputability",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PenalIntegration.lean",
            "canons": [1321, 1720],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1321": ["CanonLaw.BookVI.Canon1321.punishmentNecessaryGate"], "1720": ["CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate"]},
            "status": "integrated",
            "qualification": "A procedural gate does not prove the separate grave-imputability input.",
        },
        {
            "declaration": "CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PenalIntegration.lean",
            "canons": [1321, 1323, 1324, 1720],
            "books": [6, 7],
            "cross_book": True,
            "dependencies_by_canon": {"1321": ["CanonLaw.BookVI.Canon1321.punishmentNecessaryGate"], "1323": ["CanonLaw.BookVI.Canon1323.ageExemption"], "1324": ["CanonLaw.BookVI.Canon1324.automaticPenaltyExcluded"], "1720": ["CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate"]},
            "status": "integrated",
            "qualification": "Concrete counterexample keeps offender/offense identity fixed across responsibility and procedure.",
        },
        {
            "declaration": "CanonLaw.Stage7.PenalIntegration.mitigation_blocks_automatic_route",
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PenalIntegration.lean",
            "canons": [1321, 1324],
            "books": [6],
            "cross_book": False,
            "dependencies_by_canon": {"1321": ["CanonLaw.BookVI.Canon1321.punishmentNecessaryGate"], "1324": ["CanonLaw.BookVI.Canon1324.automaticPenaltyExcluded"]},
            "status": "integrated",
            "qualification": "Integrated exception case; source classification of mitigation remains an input.",
        },
        *[
            {
                "declaration": declaration,
                "kind": "theorem",
                "file": "CanonLaw/Stage7/ClergySupportIntegration.lean",
                "canons": [1274, 281],
                "books": [5, 2],
                "cross_book": True,
                "dependencies_by_canon": {
                    "1274": ["CanonLaw.BookV.Canon1274.diocesanClergySupportInstituteDuty"],
                    "281": targets,
                },
                "status": "integrated",
                "qualification": qualification,
            }
            for declaration, targets, qualification in [
                ("CanonLaw.Stage7.ClergySupportIntegration.institute_duty_and_cleric_remuneration_right_coexist", ["CanonLaw.BookII.Canon281.remunerationRight"], "Coexistence of institutional duty and individual remuneration right on one identified diocese/cleric/period case."),
                ("CanonLaw.Stage7.ClergySupportIntegration.alternative_arrangement_does_not_remove_remuneration_right", ["CanonLaw.BookII.Canon281.remunerationRight"], "An alternative arrangement removes only the modeled default institute duty; the individual remuneration condition remains."),
                ("CanonLaw.Stage7.ClergySupportIntegration.clergy_support_positive_case", ["CanonLaw.BookII.Canon281.remunerationRight", "CanonLaw.BookII.Canon281.clericSocialSupportRight"], "Concrete joint support predicates only; no unmodeled entitlement or law-in-force conclusion."),
            ]
        ],
    ]
    stage7_declarations.extend([
        {
            "declaration": declaration,
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ConfirmationRegisterIntegration.lean",
            "canons": [895, 535],
            "books": [4, 2],
            "cross_book": True,
            "dependencies_by_canon": {
                "895": ["CanonLaw.BookIV.Canon895.confirmationNoticeDuty"],
                "535": ["CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty"],
            },
            "status": "integrated",
            "qualification": qualification,
        }
        for declaration, qualification in [
            ("CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose", "Same identified person and confirmation; baptism-parish identity and register availability remain explicit."),
            ("CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry", "Counterexample preserves c.535's register condition when c.895 notice is due."),
            ("CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case", "Concrete local recordkeeping gates only; no sacramental-validity or source-certification conclusion."),
        ]
    ])
    stage7_declarations.extend([
        {
            "declaration": declaration,
            "kind": "theorem",
            "file": "CanonLaw/Stage7/PastoralAnointingIntegration.lean",
            "canons": [530, 1003],
            "books": [2, 4],
            "cross_book": True,
            "dependencies_by_canon": {
                "530": ["CanonLaw.BookII.Canon530.viaticumAnointingBlessingEntrustedFunction"],
                "1003": targets,
            },
            "status": "integrated",
            "qualification": qualification,
        }
        for declaration, targets, qualification in [
            ("CanonLaw.Stage7.PastoralAnointingIntegration.entrusted_pastor_function_and_pastoral_duty_coincide", ["CanonLaw.BookIV.Canon1003.pastoralAnointingDutyRight"], "Connects the pastor's entrusted function to the separate pastoral duty/right for the same faithful person and event."),
            ("CanonLaw.Stage7.PastoralAnointingIntegration.other_priest_liceity_does_not_transfer_pastor_function", ["CanonLaw.BookIV.Canon1003.otherPriestAnointingLiceity"], "Counterexample keeps another priest's local liceity route separate from the pastor's function and duty."),
            ("CanonLaw.Stage7.PastoralAnointingIntegration.pastoral_anointing_positive_case", ["CanonLaw.BookIV.Canon1003.pastoralAnointingDutyRight"], "Concrete pastoral predicates only; no sacramental-validity judgment."),
        ]
    ])
    stage7_declarations.extend([
        {
            "declaration": declaration,
            "kind": "theorem",
            "file": "CanonLaw/Stage7/ConfirmationRegisterIntegration.lean",
            "canons": [1054, 535],
            "books": [4, 2],
            "cross_book": True,
            "dependencies_by_canon": {
                "1054": ["CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty"],
                "535": ["CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty"],
            },
            "status": "integrated",
            "qualification": qualification,
        }
        for declaration, qualification in [
            ("CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose", "Same identified person and ordination; parish identity and baptism-register availability remain explicit."),
            ("CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry", "Counterexample preserves c.535's register condition when c.1054 notice is due."),
            ("CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case", "Concrete local recordkeeping gates only; no ordination-validity or source-certification conclusion."),
        ]
    ])
    for declaration in stage7_declarations:
        validation = validate_stage7_endpoint(declaration)
        declaration["endpoint_validation"] = validation
        if declaration["status"] == "integrated" and not validation["valid"]:
            declaration["status"] = "blocked"
            declaration["disposition"] = (
                "The prior integrated label is withheld because the exact theorem endpoint, "
                "declared file, or named canon-rule endpoint did not validate."
            )
    interactions.extend(stage7_declarations)
    dependencies.append({
        "dependency_id": "stage2-interaction-booki-bookvi-age-penalty-boundary",
        "source_rule": "CanonLaw.BookI.Canon97.major",
        "source_canon": 97,
        "source_book": 1,
        "target_canon": 1323,
        "target_book": 6,
        "cross_book": True,
        "evidence": ["Stage 2 exact cross-canon theorem inventory", "same-age boundary scenario"],
        "potentially_related_inputs": ["completed years of age", "penal exemption", "penal mitigation"],
        "candidate_target_rules": ["CanonLaw.BookVI.Canon1323.ageExemption", "CanonLaw.BookVI.Canon1324.minorMitigation"],
        "selected_target_rule": "CanonLaw.BookVI.Canon1323.ageExemption",
        "legal_relationship": "The same completed-age scenario shows the Book I major-age boundary alongside the distinct Book VI exemption and mitigation boundaries.",
        "stage2_semantic_dependency_verified": False,
        "status": "integrated",
        "integrating_theorems": ["CanonLaw.ContinuationInteractions.minor_penal_boundary"],
        "disposition": "Existing theorem links age predicates for the stated boundary examples; it does not make penal liability turn on the major-age classification.",
    })
    dependencies.append({
        "dependency_id": "stage7-bridge-bookiv-bookvii-baptismal-status",
        "source_rule": "CanonLaw.BookVII.ProceduralRules.mayBringCanonicalAction",
        "source_canon": 1476,
        "source_book": 7,
        "target_canon": 842,
        "target_book": 4,
        "cross_book": True,
        "evidence": ["Stage 7 conditional theorem bridge", "shared physical-person identity", "explicit baptismal-status correspondence"],
        "potentially_related_inputs": ["unbaptized party's judicial standing", "baptism prerequisite for other-sacrament validity"],
        "candidate_target_rules": ["CanonLaw.BookIV.Canon842.otherSacramentValidityGate"],
        "selected_target_rule": "CanonLaw.BookIV.Canon842.otherSacramentValidityGate",
        "legal_relationship": "The same person's procedural action capacity is kept distinct from the baptismal validity prerequisite for reception of another sacrament.",
        "stage2_semantic_dependency_verified": False,
        "status": "integrated",
        "integrating_theorems": [
            "CanonLaw.Stage7.SacramentalProcedure.unbaptized_person_may_act_without_other_sacrament_validity",
            "CanonLaw.Stage7.SacramentalProcedure.contradictory_baptism_status_is_rejected",
        ],
        "disposition": "Conditional bridge over an explicit status correspondence; no broader sacramental or procedural conclusion is inferred.",
    })
    dependencies.append({
        "dependency_id": "stage4-bridge-bookvii-bookvi-canon1728-1342",
        "source_rule": "CanonLaw.BookVII.Parallel.Agent2Supplement.selectedPenalRouteCompliesWithCanon1342",
        "source_canon": 1728,
        "source_book": 7,
        "target_canon": 1342,
        "target_book": 6,
        "cross_book": True,
        "evidence": ["Stage 4 exact clause mapping", "proved cross-book theorem"],
        "potentially_related_inputs": ["extrajudicial penal route", "communication and defense safeguards", "moral certainty"],
        "candidate_target_rules": ["CanonLaw.Stage4.PenalLaw.DecreeMayImposeOrDeclarePenaltyByCanon1342"],
        "selected_target_rule": "CanonLaw.Stage4.PenalLaw.DecreeMayImposeOrDeclarePenaltyByCanon1342",
        "legal_relationship": "An extrajudicial route is connected to the Book VI c.1342 decree safeguards through the identified procedure case.",
        "stage2_semantic_dependency_verified": False,
        "status": "integrated",
        "integrating_theorems": ["CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards"],
        "disposition": "Existing Stage 4 theorem bridge; no new legal interpretation is certified by Stage 7.",
    })
    dependencies.append({
        "dependency_id": "stage7-bridge-bookvi-bookvii-penal",
        "source_rule": "CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate",
        "source_canon": 1720,
        "source_book": 7,
        "target_canon": 1321,
        "target_book": 6,
        "cross_book": True,
        "evidence": ["Stage 7 conditional theorem bridge", "shared offender and offense event identity"],
        "potentially_related_inputs": ["delict certainty review", "grave imputability", "external violation"],
        "candidate_target_rules": ["CanonLaw.BookVI.Canon1321.punishmentNecessaryGate"],
        "selected_target_rule": "CanonLaw.BookVI.Canon1321.punishmentNecessaryGate",
        "legal_relationship": "Procedural readiness and the separate Book VI responsibility threshold are connected under explicit case-identity and source/fact premises.",
        "stage2_semantic_dependency_verified": False,
        "status": "integrated",
        "integrating_theorems": [
            "CanonLaw.Stage7.PenalIntegration.decree_procedure_readiness_requires_external_violation",
            "CanonLaw.Stage7.PenalIntegration.procedure_ready_does_not_establish_grave_imputability",
            "CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold",
        ],
        "disposition": "Stage 7 verified conditional bridge; it does not infer liability, guilt, or penalty from procedural readiness.",
    })

    for dependency in dependencies:
        if dependency["dependency_id"] not in {
            "stage4-bridge-bookvii-bookvi-canon1728-1342",
            "stage7-bridge-bookvi-bookvii-penal",
        }:
            continue
        dependency["stage4_clause_links"] = stage4_clause_links({
            "source_rule": dependency["source_rule"],
            "source_canon": dependency["source_canon"],
            "target_canon": dependency["target_canon"],
            "candidate_target_rules": dependency["candidate_target_rules"],
        })
        if not dependency["stage4_clause_links"]:
            raise RuntimeError(
                f"Stage 4 source mapping missing for {dependency['dependency_id']}"
            )

    source_availability_counts = Counter()
    target_availability_counts = Counter()
    unbridged_formalized_targets = []
    for dependency in dependencies:
        source_info = lean_declaration_availability(dependency["source_rule"])
        target_info = [
            lean_declaration_availability(rule)
            for rule in dependency.get("candidate_target_rules", [])
        ]
        dependency["source_rule_availability"] = source_info
        dependency["target_rule_availability"] = target_info
        dependency["declared_candidate_target_rules"] = [
            row["constant"] for row in target_info if row["declared"]
        ]
        has_target = any(row["declared"] for row in target_info)
        if (
            dependency["status"] == "blocked"
            and source_info["declared"]
            and has_target
            and "linked_provision_explicit_reference" in dependency.get("evidence", [])
        ):
            dependency["status"] = "partial"
            dependency["disposition"] = (
                "The source rule and at least one candidate target rule are declared in Lean, "
                "but the proposed cross-canon relationship has no exact theorem bridge."
            )
        source_availability_counts["declared" if source_info["declared"] else "not_found"] += 1
        target_availability_counts["has_declared_target" if has_target else "no_declared_target"] += 1
        if has_target and dependency["status"] in ("partial", "blocked", "external"):
            unbridged_formalized_targets.append({
                "dependency_id": dependency["dependency_id"],
                "source_rule": dependency["source_rule"],
                "source_rule_declared": source_info["declared"],
                "target_canon": dependency["target_canon"],
                "declared_candidate_target_rules": dependency["declared_candidate_target_rules"],
                "status": dependency["status"],
                "meaning": "Target rule exists in Lean, but no theorem validates this candidate dependency.",
            })

    # These records are legal mentions explicitly tagged as external by Stage 2,
    # rather than guessed canon-to-canon edges. Retain their source text and
    # classification for future bridge work.
    external_premises = [
        {"premise_id": f"stage2-external-{i:03d}", **item, "status": "external"}
        for i, item in enumerate(external_mentions, start=1)
    ]

    statuses = Counter(item["status"] for item in dependencies)
    declaration_statuses = Counter(item["status"] for item in interactions)
    cross_book_dependencies = [item for item in dependencies if item["cross_book"]]
    cross_book_statuses = Counter(item["status"] for item in cross_book_dependencies)
    book_pair_groups: dict[tuple[int, int], list[dict]] = {}
    for item in cross_book_dependencies:
        book_pair_groups.setdefault((item["source_book"], item["target_book"]), []).append(item)
    book_pair_coverage = []
    for (source_book, target_book), rows in sorted(book_pair_groups.items()):
        row_statuses = Counter(row["status"] for row in rows)
        book_pair_coverage.append({
            "source_book": source_book,
            "target_book": target_book,
            "dependency_rows": len(rows),
            "status_counts": dict(sorted(row_statuses.items())),
            "integrating_theorems": sorted({
                theorem for row in rows for theorem in row.get("integrating_theorems", [])
            }),
        })
    source_files = {
        "review/stage2/semantic-dependency-candidates.json",
        "review/stage2/cross-canon-interactions.json",
        "review/stage2/external-legal-mentions.json",
        "review/stage2/lean-dependency-summary.json",
        "review/stage2/lean-constant-dependencies.json",
        "review/stage2/lean-declaration-edges.json",
        "review/stage2/lean-project-boundary-dependencies.json",
        "review/stage4/seven-book-assessment.json",
        "review/stage4/coverage.json",
        *[f"review/stage4/book{book}-coverage.json" for book in range(2, 8)],
        "review/stage5/progress.json",
        "CanonLaw/Stage5/LegislativeApplicability.lean",
        "CanonLaw/Stage5/BooksIVVIIApplicability.lean",
        "CanonLaw/Versions/Generated.lean",
        "CanonLaw/Stage7/PenalIntegration.lean",
        "CanonLaw/Stage7/SacramentalProcedure.lean",
        "CanonLaw/Stage7/AdministratorOfficeIntegration.lean",
        "CanonLaw/BookVII/Parallel/Agent2Supplement.lean",
        "CanonLaw.lean",
        *[item["file"] for item in interactions],
    }
    return {
        "schema_version": 1,
        "registry": "Papam Leanum Stage 7 cross-book mathematical integration",
        "generated_by": "tools/stage7_integration.py",
        "scope": {
            "books": [1, 2, 3, 4, 5, 6, 7],
            "stage2_candidate_rows": len(candidates),
            "stage4_existing_bridge_rows": 1,
            "stage7_batch_added_dependencies": 2,
            "stage7_bridged_stage2_dependencies": 34,
            "stage2_interaction_bridge_rows": 1,
            "dependency_registry_rows": len(dependencies),
            "unique_source_target_canon_pairs": len({(d["source_canon"], d["target_canon"]) for d in dependencies}),
            "cross_book_candidate_rows": sum(1 for d in dependencies if d["cross_book"]),
            "cross_book_unique_source_target_pairs": len({(d["source_canon"], d["target_canon"]) for d in cross_book_dependencies}),
            "existing_cross_canon_declarations": len(interactions),
            "semantic_correctness_certified": False,
            "law_in_force_certified": False,
        },
        "status_vocabulary": {
            "integrated": "An exact source-rule to target-rule dependency is used by a Lean theorem; this certifies only the encoded conditional mathematics.",
            "partial": "The source and candidate target rules are formalized, but no exact theorem establishes the proposed dependency.",
            "external": "The relationship or premise remains externally supplied, or the candidate is identifier-based without semantic confirmation.",
            "blocked": "An explicit reference or known candidate lacks a verified target-rule mapping, source support, or review needed to formalize it responsibly.",
        },
        "source_records": {
            relative: {"sha256": sha256(relative)}
            for relative in sorted(source_files)
        },
        "stage4_coverage": stage4_coverage_summary(),
        "lean_dependency_graph": lean_dependency_graph_summary(),
        "dependency_counts": dict(sorted(statuses.items())),
        "source_rule_availability_counts": dict(sorted(source_availability_counts.items())),
        "target_rule_availability_counts": dict(sorted(target_availability_counts.items())),
        "integration_declaration_counts": dict(sorted(declaration_statuses.items())),
        "cross_book_dependency_counts": dict(sorted(cross_book_statuses.items())),
        "book_pair_coverage": book_pair_coverage,
        "dependencies": dependencies,
        "unbridged_formalized_targets": unbridged_formalized_targets,
        "existing_cross_canon_integrations": interactions,
        "external_premises": external_premises,
        "shared_model_interfaces": [
            {"interface": "person", "lean_namespace": "CanonLaw.Ontology.PhysicalPersonId / SubjectId", "status": "partial", "note": "Shared identity carrier exists; local legacy Person adapters remain in use."},
            {"interface": "juridic person", "lean_namespace": "CanonLaw.Ontology.JuridicPersonId", "status": "partial", "note": "Stage 4 patrimony and governance reuse this identity; not all legacy structures are migrated."},
            {"interface": "office and jurisdiction", "lean_namespace": "CanonLaw.Ontology.OfficeId / JurisdictionId", "status": "partial", "note": "Shared identity types exist; authority and competence remain provision-specific predicates."},
            {"interface": "events and time", "lean_namespace": "CanonLaw.Ontology.EventId / Instant", "status": "partial", "note": "Shared event and instant types exist; calendar conversion and factual event identity remain explicit inputs."},
            {"interface": "version and applicability", "lean_namespace": "CanonLaw.Versions.Version / CanonLaw.Stage5.LegislativeApplicability", "status": "partial", "note": "Recorded selection and multi-gate findings compose with identified Book IV/VII routes; no law-in-force certification."},
            {"interface": "legal effects", "lean_namespace": "CanonLaw.ActStatus / CanonLaw.Modality", "status": "external", "note": "Legacy sum types coexist with distinct proposition-valued validity, liceity, permission, obligation, prohibition, and evidence models."},
        ],
        "stage7_public_interfaces": [
            "CanonLaw.Stage7.PenalIntegration.PenalMatter",
            "CanonLaw.Stage7.PenalIntegration.Canon1321NecessaryThreshold",
            "CanonLaw.Stage7.PenalIntegration.Canon1323Exempt",
            "CanonLaw.Stage7.PenalIntegration.Canon1324Mitigated",
            "CanonLaw.Stage7.PenalIntegration.AutomaticPenaltyScreen",
            "CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady",
            "CanonLaw.Stage7.PenalIntegration.Canon1342NecessaryDecreeGate",
            "CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase",
            "CanonLaw.Stage7.SacramentalProcedure.MayBringCanonicalAction",
            "CanonLaw.Stage7.SacramentalProcedure.OtherSacramentValidityGate",
            "CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase",
            "CanonLaw.Stage7.AdministratorOfficeIntegration.PowerGateByCanon427",
            "CanonLaw.Stage7.AdministratorOfficeIntegration.ProfessionDutyByCanon833",
            "CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase",
            "CanonLaw.Stage7.ContractEvidenceIntegration.CivilContractNormsReceivedByCanon1290",
            "CanonLaw.Stage7.ContractEvidenceIntegration.WitnessEvidenceRouteByCanon1547",
            "CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind",
            "CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase",
            "CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionPublicationGate",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.FacultySuppliedByCanon144",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.AbsolutionMinisterGateByCanon966",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultyCase",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationMinisterGateByCanon882",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase",
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterRouteByCanons144And883",
            "CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase",
            "CanonLaw.Stage7.OrdinaryCompetenceIntegration.NamedCompetenceByCanon134",
            "CanonLaw.Stage7.OrdinaryCompetenceIntegration.LocalOrdinaryPowerByCanon381",
            "CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase",
            "CanonLaw.Stage7.PastoralConfirmationIntegration.EntrustedDangerConfirmationByCanon530",
            "CanonLaw.Stage7.PastoralConfirmationIntegration.ConfirmationFacultyByCanon883",
            "CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase",
            "CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532",
            "CanonLaw.Stage7.ParishGoodsIntegration.AdministrationDutyByCanon1282",
            "CanonLaw.Stage7.ParishGoodsIntegration.InitialInventoryAndOathDutiesByCanon1283",
            "CanonLaw.Stage7.ParishGoodsIntegration.ExtraordinaryActInvalidByCanon1281",
            "CanonLaw.Stage7.ParishGoodsIntegration.CivilLitigationPermissionByCanon1288",
            "CanonLaw.Stage7.ParishGoodsIntegration.CharitableDonationGateByCanon1285",
            "CanonLaw.Stage7.ParishGoodsIntegration.WorkerDutiesByCanon1286",
            "CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase",
            "CanonLaw.Stage7.SeminaryConfessionIntegration.ResidentConfessionExceptionByCanon985",
            "CanonLaw.Stage7.SeminaryConfessionIntegration.RectorPastorRouteByCanon262",
            "CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase",
            "CanonLaw.Stage7.OrdinaryClassificationIntegration.OrdinaryByCanon134",
            "CanonLaw.Stage7.OrdinaryClassificationIntegration.ParticularChurchAnalogueByCanon368",
            "CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase",
            "CanonLaw.Stage7.CollectionCompetenceIntegration.SeminaryTaxCompetenceByCanon264",
            "CanonLaw.Stage7.CollectionCompetenceIntegration.SpecialCollectionCompetenceByCanon1266",
            "CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionRemittanceDutyByCanon1266",
            "CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase",
            "CanonLaw.Stage7.MarriageRegisterIntegration.OrdinaryStatusRegisterDutyByCanon535",
            "CanonLaw.Stage7.MarriageRegisterIntegration.SecretMarriageRegisterDutyByCanon1133",
            "CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase",
            "CanonLaw.Stage7.PiousGoodsIntegration.OversightByCanon325",
            "CanonLaw.Stage7.PiousGoodsIntegration.ExecutorCompetenceByCanon1301",
            "CanonLaw.Stage7.PiousGoodsIntegration.ExecutionOversightByCanon1301",
            "CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase",
            "CanonLaw.Stage7.ConsentProcedureIntegration.ConsentObtainedByCanon127",
            "CanonLaw.Stage7.ConsentProcedureIntegration.ConsentConditionByCanon627",
            "CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase",
            "CanonLaw.Stage7.UrgentDispensationIntegration.CelibacyNotImpliedByCanon291",
            "CanonLaw.Stage7.UrgentDispensationIntegration.UrgentOrdinaryRouteByCanon87",
            "CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase",
            "CanonLaw.Stage7.InstituteChurchPermissionIntegration.ChurchMinistryRightByCanon611",
            "CanonLaw.Stage7.InstituteChurchPermissionIntegration.ConstructionPermissionByCanon1215",
            "CanonLaw.Stage7.InstituteChurchPermissionIntegration.AdditionalHousePermissionByCanon1215",
            "CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase",
            "CanonLaw.Stage7.OfferingRecordsIntegration.FoundationRecordDutyByCanon1307",
            "CanonLaw.Stage7.OfferingRecordsIntegration.MassOfferingRegisterDutyByCanon958",
            "CanonLaw.Stage7.OfferingRecordsIntegration.AnnualOfferingRegisterInspectionByCanon958",
            "CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase",
            "CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutoryDecreeGateByCanon1651",
            "CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363",
            "CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651",
            "CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase",
            "CanonLaw.Stage7.FinanceOfficerIntegration.AppointmentGateByCanon494",
            "CanonLaw.Stage7.FinanceOfficerIntegration.DelegatedFunctionByCanon1278",
            "CanonLaw.Stage7.FinanceOfficerIntegration.AnnualAccountDutyByCanon494",
            "CanonLaw.Stage7.FinanceOfficerIntegration.ExpenseAuthorityByCanon494",
            "CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase",
            "CanonLaw.Stage7.FoundationPurposeIntegration.EcclesialPurposeByCanon114",
            "CanonLaw.Stage7.FoundationPurposeIntegration.AutonomousFoundationClassByCanon1303",
            "CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase",
            "CanonLaw.Stage7.AlienationPermissionIntegration.DiocesanAlienationConsentByCanon1292",
            "CanonLaw.Stage7.AlienationPermissionIntegration.InstituteAlienationGateByCanon638",
            "CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase",
            "CanonLaw.Stage7.ClergySupportIntegration.SupportInstituteDutyByCanon1274",
            "CanonLaw.Stage7.ClergySupportIntegration.RemunerationRightByCanon281",
            "CanonLaw.Stage7.ClergySupportIntegration.SocialSupportRightByCanon281",
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase",
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon895",
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.BaptismStatusEntryDutyByCanon535",
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase",
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon1054",
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationEntryDutyByCanon535",
            "CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase",
            "CanonLaw.Stage7.PastoralAnointingIntegration.EntrustedAnointingFunctionByCanon530",
            "CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingDutyByCanon1003",
            "CanonLaw.Stage7.PastoralAnointingIntegration.OtherPriestLiceityByCanon1003",
        ],
        "stage5": {
            "integration": "Use recorded version selection and Stage 5 applicability only through explicit reviewed case gates; apply provision-specific precedence and exceptions.",
            "available_book_iv_vii_routes": ["CIC:604:p3:all", "CIC:1071:p1:all", "CIC:1630:p1:all", "CIC:1675:whole:all"],
            "case_gated_routes": [
                {"provision": "CIC:604:p3:all", "status": "integrated", "declarations": ["CanonLaw.Stage5.BooksIVVIIApplicability.canon604_day_before_recorded_effect_is_unresolved", "CanonLaw.Stage5.BooksIVVIIApplicability.canon604_recorded_effect_day_selects_amendment", "CanonLaw.Stage5.BooksIVVIIApplicability.canon604_diocesan_route_requires_its_own_territory", "CanonLaw.Stage5.BooksIVVIIApplicability.canon604_national_route_requires_conference_territory"], "scope": "Recorded amendment selection and assessed territorial authority; no law-in-force certification."},
                {"provision": "CIC:1071:p1:all", "status": "integrated", "declarations": ["CanonLaw.Stage5.BooksIVVIIApplicability.canon1071_restricted_case_needs_license_or_necessity"], "scope": "Confirmed Stage 5 case plus source-specific license/necessity route; not a marriage-invalidity judgment."},
                {"provision": "CIC:1630:p1:all", "status": "integrated", "declarations": ["CanonLaw.Stage5.BooksIVVIIApplicability.canon1630_sixteenth_usable_day_has_no_route"], "scope": "Confirmed Stage 5 case plus a usable-day deadline; no recorded amendment selector is available for this provision."},
            ],
            "recorded_version_boundaries": [
                {"provision": "CIC:1675:whole:all", "status": "integrated", "declarations": ["CanonLaw.Stage5.BooksIVVIIApplicability.canon1675_day_before_recorded_effect_is_unresolved", "CanonLaw.Stage5.BooksIVVIIApplicability.canon1675_recorded_effect_day_selects_replacement"], "scope": "Recorded replacement boundary only; it does not establish every procedural consequence of the amendment."},
            ],
            "version_scoped_dependencies": [
                {"source_provision": "CIC:826:p1-2:all", "target_provision": "CIC:838:p1-4:all", "status": "external", "stage5_selector_available": False, "scope": "The bridge composes local Book III/IV predicates only. Book IV c.838 §3's local module marks amended wording, but this registry has no Stage 5 version selector for c.838 and does not certify the amendment or current applicability."},
            ],
            "law_in_force_certified": False,
        },
    }


def main() -> None:
    OUT.parent.mkdir(parents=True, exist_ok=True)
    data = build()
    OUT.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}: {len(data['dependencies'])} dependency rows; {data['dependency_counts']}")


if __name__ == "__main__":
    main()
