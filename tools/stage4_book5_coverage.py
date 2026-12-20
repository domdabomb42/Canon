"""Build a source-spanned Book V work inventory without asserting current law."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from bs4 import BeautifulSoup

from edition_registry import split_registered_witness
from source_parser import normalize

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review/stage4"

DECLARATIONS = {
    (1254, "p1"): ["EcclesialGoodsCapacity", "CapacityByCanons1254And1255", "canonical_capacity_preserves_legal_mode_condition"],
    (1254, "p2"): ["EcclesialPurpose"],
    (1255, "main"): ["SubjectKind", "CapacityByCanons1254And1255"],
    (1256, "main"): ["Acquisition", "OwnerByCanon1256", "lawful_acquirer_is_attributed_ownership", "lack_of_lawful_acquisition_does_not_establish_title"],
    (1257, "p1"): ["SubjectKind", "BookVTemporalGoodsRegime"],
    (1257, "p2"): ["BookVTemporalGoodsRegime", "private_goods_need_an_express_book_v_provision"],
    (1258, "main"): ["ChurchTermScope", "ChurchByCanon1258"],
    (1259, "main"): ["AcquisitionByCanon1259", "EcclesialAcquisitionModeAvailable"],
    (1260, "main"): ["NecessaryContribution", "MayDemandByCanon1260", "canon1260_does_not_establish_demand_beyond_proper_need"],
    (1261, "p1"): ["FaithfulOffering", "ContributionRightsAndDutiesByCanons1261And1262"],
    (1261, "p2"): ["FaithfulOffering", "ContributionRightsAndDutiesByCanons1261And1262"],
    (1262, "main"): ["FaithfulOffering", "ContributionRightsAndDutiesByCanons1261And1262"],
    (1263, "main"): ["DiocesanTaxCase", "TaxPermittedByCanon1263", "tax_on_other_person_requires_grave_necessity"],
    (1264, "main"): ["ProvincialOblationRegulation", "OblationRegulationByCanon1264"],
    (1264, "maini1"): ["ProvincialOblationRegulation", "OblationRegulationByCanon1264"],
    (1264, "maini2"): ["ProvincialOblationRegulation", "OblationRegulationByCanon1264"],
    (1265, "p1"): ["FundraisingPermit", "MaySolicitByCanon1265", "private_fundraiser_needs_two_written_licenses"],
    (1265, "p2"): ["FundraisingPermit", "ConferenceFundraisingNormCompliance"],
    (1266, "main"): ["HabituallyOpenChurchCollection", "SpecialCollectionByCanon1266"],
    (1267, "p1"): ["OblationReceipt", "PresumedRecipientByCanon1267p1", "contrary_evidence_deactivates_recipient_presumption"],
    (1267, "p2"): ["OblationAcceptance", "MayRejectOblation", "important_public_oblation_rejection_needs_cause_and_license"],
    (1267, "p3"): ["PurposeId", "PurposeBoundOblation", "RespectsCanon1267p3", "diverted_purpose_bound_oblation_violates_designation", "same_broad_class_does_not_make_designated_purpose_identical"],
    (1268, "main"): ["PrescriptionSubjectCase", "ReceivesCivilPrescriptionByCanon197", "c199_exclusion_blocks_civil_prescription", "unsurveyed_exceptions_do_not_establish_canon197_route"],
    (1269, "main"): ["SacredThingUse", "SacredThingAcquisitionByCanon1269", "SacredThingUseByCanon1269"],
    (1270, "main"): ["PrescriptionPeriodCase", "LongPrescriptionByCanon1270", "apostolic_see_property_uses_hundred_year_period", "other_public_person_property_uses_thirty_year_period"],
    (1271, "main"): ["ApostolicSeeContribution", "EpiscopalContributionByCanon1271"],
    (1272, "main"): ["BenefitRegulation", "BenefitsByCanon1272"],
    (1273, "main"): ["RomanPontiffSupremeAdministratorByCanon1273"],
    (1274, "p1"): ["DiocesanSupportInstitutions", "InstitutionalSupportsByCanon1274"],
    (1274, "p2"): ["DiocesanSupportInstitutions", "InstitutionalSupportsByCanon1274"],
    (1274, "p3"): ["DiocesanSupportInstitutions", "InstitutionalSupportsByCanon1274"],
    (1274, "p4"): ["DiocesanSupportInstitutions", "InstitutionalSupportsByCanon1274"],
    (1274, "p5"): ["DiocesanSupportInstitutions", "InstitutionalSupportsByCanon1274"],
    (1275, "main"): ["SharedDiocesanFund", "SharedFundAdministrationByCanon1275"],
    (1276, "p1"): ["OversightCase", "OversightByCanon1276"],
    (1276, "p2"): ["OversightCase", "OversightByCanon1276"],
    (1277, "main"): ["AdministrationAct", "CompliesWithCanon1277Consultation", "CompliesWithCanon1277Consent", "no_exception_extraordinary_act_requires_both_consents"],
    (1278, "main"): ["EconomusDelegation", "EconomusTaskByCanon1278", "DelegatedByCanon1278"],
    (1279, "p1"): ["ManagerAssignmentCase", "AdministrationAssignmentByCanon1279"],
    (1279, "p2"): ["ManagerAssignmentCase", "AdministrationAssignmentByCanon1279"],
    (1280, "main"): ["FinanceCouncilCase", "CouncilByCanon1280"],
    (1282, "main"): ["AdministratorMandate", "MandateByCanon1282"],
    (1286, "maini1"): ["EmploymentByEcclesiasticalGoods", "EmploymentDutiesByCanon1286"],
    (1286, "maini2"): ["EmploymentByEcclesiasticalGoods", "wage_duty_includes_honest_remuneration_and_sufficiency"],
    (1281, "p1"): ["AdministrationAct", "ValidUnderCanon1281", "extraordinary_act_needs_prior_written_permission"],
    (1281, "p2"): ["AdministrationAct", "DefinesOrdinaryBoundaryByCanon1281p2"],
    (1281, "p3"): ["InvalidActLiability", "LiabilityConsistentWithCanon1281p3", "unprovided_liability_rule_leaves_other_cases_open"],
    (1283, "maini1"): ["EntryInventory", "EntryRequirementsByCanon1283"],
    (1283, "maini2"): ["EntryInventory", "EntryRequirementsByCanon1283"],
    (1283, "maini3"): ["EntryInventory", "EntryRequirementsByCanon1283"],
    (1283, "main"): ["EntryInventory", "EntryRequirementsByCanon1283"],
    (1284, "p1"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p3"): ["AnnualAccountsCase", "BudgetAccountsByCanon1284p3"],
    (1284, "p2i1"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i2"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i3"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i4"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i5"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i6"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i7"): ["AdministrationDiligence", "DiligentByCanon1284", "absent_books_breaks_encoded_diligence"],
    (1284, "p2i8"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1284, "p2i9"): ["AdministrationDiligence", "DiligentByCanon1284"],
    (1285, "main"): ["CharitableGift", "GiftPermittedByCanon1285", "stable_patrimony_gift_is_outside_canon1285_permission", "immovable_gift_is_outside_canon1285_permission"],
    (1286, "main"): ["EmploymentByEcclesiasticalGoods", "EmploymentDutiesByCanon1286"],
    (1287, "p1"): ["AnnualAccountsCase", "AnnualReportingByCanon1287"],
    (1287, "p2"): ["AnnualAccountsCase", "AnnualReportingByCanon1287"],
    (1288, "main"): ["MayBeginCivilLitigationByCanon1288"],
    (1289, "main"): ["ResignationRequiresCauseByCanon1289", "arbitrary_resignation_causing_damage_requires_restitution"],
    (1291, "main"): ["AlienationCase", "NeedsCanon1291Permission", "public_stable_threshold_case_requires_permission"],
    (1292, "p1"): ["AlienationCase", "Canon1292CompetenceRequirements"],
    (1292, "p2"): ["AlienationCase", "NeedsCanon1292HolySeePermission", "above_maximum_requires_separate_holy_see_permission"],
    (1292, "p3"): ["Canon1292p3Requirements", "divisible_property_requires_prior_parts_disclosure"],
    (1292, "p4"): ["AlienationCounselDisclosure", "InformedAlienationAdviceByCanon1292p4", "alienation_advice_requires_full_financial_and_transaction_history"],
    (1293, "p1i1"): ["Canon1293Requirements", "minimum_value_triggers_just_cause"],
    (1293, "p1i2"): ["Canon1293Requirements", "minimum_value_triggers_written_expert_valuation"],
    (1293, "p1"): ["Canon1293Requirements"],
    (1293, "p2"): ["Canon1293Requirements"],
    (1294, "p1"): ["Canon1294Requirements"],
    (1294, "p2"): ["Canon1294Requirements"],
    (1295, "main"): ["Canon1295Applies", "ExtendedRequirementsByCanon1295", "AlienationAction"],
    (1296, "main"): ["DefectiveAlienationRemedy", "RemedyCaseByCanon1296", "civil_validity_does_not_imply_canonical_solemnities"],
    (1290, "main"): ["CivilContractApplication", "CivilContractsByCanon1290"],
    (1297, "main"): ["LeaseNormsByConference", "EcclesialLeaseNormByCanon1297"],
    (1298, "main"): ["ConflictSaleOrLease", "C1298Requirements", "conflict_sale_needs_special_license_outside_de_minimis_case"],
    (1300, "main"): ["AcceptedPiousDisposition", "FulfilledByCanon1300", "wrong_application_fails_canon1300_model"],
    (1299, "p1"): ["PiousDisposition", "PermittedByCanon1299p1", "pious_disposition_requires_capacity_and_purpose"],
    (1299, "p2"): ["PiousDisposition", "HeirNoticeByCanon1299p2"],
    (1301, "p1"): ["PiousExecutorCase", "OversightByCanon1301"],
    (1301, "p2"): ["PiousExecutorCase", "OversightByCanon1301"],
    (1301, "p3"): ["PiousExecutorCase", "contrary_clause_cannot_remove_ordinary_oversight"],
    (1302, "p1"): ["FiduciaryPiousGoods", "FiduciaryDutiesByCanon1302"],
    (1302, "p2"): ["FiduciaryPiousGoods", "FiduciaryDutiesByCanon1302"],
    (1302, "p3"): ["FiduciaryOrdinarySelection", "OrdinaryForFiduciaryGoodsByCanon1302p3"],
    (1303, "p1"): ["FoundationKind", "FoundationExists"],
    (1303, "p1i1"): ["FoundationKind", "FoundationExists"],
    (1303, "p1i2"): ["FoundationKind", "FoundationExists"],
    (1303, "p2"): ["NonAutonomousFoundationEnd", "AllocationAtEndByCanon1303p2"],
    (1304, "p1"): ["FoundationAcceptance", "ValidAcceptanceByCanon1304", "underfunded_foundation_must_not_be_accepted_under_modeled_gate"],
    (1304, "p2"): ["FurtherFoundationConditionsByCanon1304p2"],
    (1305, "main"): ["FoundationDepositAndInvestment", "CompliesWithCanon1305"],
    (1306, "p1"): ["FoundationRecords", "FoundationRecordDuties"],
    (1306, "p2"): ["FoundationRecords", "FoundationRecordDuties"],
    (1307, "p1"): ["FoundationRecords", "FoundationRecordDuties"],
    (1307, "p2"): ["FoundationRecords", "FoundationRecordDuties"],
    (1308, "p1"): ["MassObligationReduction", "Canon1308Version", "Canon1308AuthorityAndCause", "bishop_route_changes_between_archived_and_2022_witnesses"],
    (1308, "p2"): ["ArchivedCanon1308p2Route"],
    (1308, "p3"): ["ArchivedCanon1308p3Route"],
    (1308, "p4"): ["ArchivedCanon1308p4Route"],
    (1308, "p5"): ["ArchivedCanon1308p5Route"],
    (1309, "main"): ["MassObligationTransfer", "TransferMassObligationsByCanon1309", "canon1309_transfer_needs_suitable_cause"],
    (1310, "p1"): ["PiousWillModification", "Canon1310Version", "archived_first_route_requires_express_founder_delegation"],
    (1310, "p2"): ["PiousWillModification", "CanOrdinaryModifyCanon1310"],
    (1310, "p3"): ["PiousWillModification", "RecourseRequiredByCanon1310"],
}

VERSIONED_DECLARATIONS = {
    (1308, "p1"): ["MassObligationReduction", "Canon1308Version", "Canon1308AuthorityAndCause", "bishop_route_changes_between_archived_and_2022_witnesses", "canon1308_p1_2022_substantive"],
    (1308, "p2"): ["AmendedCanon1308p2Route", "amended_independent_legacy_route_keeps_revenue_duration_and_compulsion_conditions", "canon1308_p2_2022_substantive"],
    (1308, "p3"): ["MassObligationReduction", "AmendedCanon1308p3Route", "canon1308_p3_2022_substantive"],
    (1308, "p4"): ["MassObligationReduction", "AmendedCanon1308p4Route", "canon1308_p4_2022_substantive"],
    (1310, "p1"): ["PiousWillModification", "CanOrdinaryModifyCanon1310", "amended_rule_can_apply_without_archived_express_delegation", "canon1310_p1_2022_substantive"],
    (1310, "p2"): ["PiousWillModification", "CanOrdinaryModifyCanon1310", "RecourseRequiredByCanon1310", "canon1310_p2_2022_substantive"],
}

STAGE4_MODULES = {
    **{n: "TemporalGoods" for n in range(1254, 1273)},
    **{n: "EcclesiasticalAdministration" for n in range(1273, 1290)},
    **{n: "Alienation" for n in range(1290, 1299)},
    **{n: "PiousFoundations" for n in range(1299, 1311)},
}
STAGE4_MODULES[1285] = "TemporalGoods"
DECLARATION_MODULES = {(1268, "main"): "CanonLaw/Stage4/PrescriptionSubjects.lean"}
SUBSTANTIVE_MODULE = "CanonLaw/Stage4/BookVSubstantive.lean"
SOURCE_CONTEXT_ONLY = {
    (1283, "main"): "The source phrase 'Antequam administratores suum munus ineant' is a heading introducing the numbered duties, not an independent operative provision."
}


def archive_substantive_name(number: int, clause_id: str) -> str:
    return f"canon{number}_{clause_id}_substantive"


def amendment_substantive_name(number: int, clause_id: str) -> str:
    return f"canon{number}_{clause_id}_2022_substantive"


def read(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def sha(value: str | bytes) -> str:
    if isinstance(value, str):
        value = value.encode("utf-8")
    return hashlib.sha256(value).hexdigest()


def structural_role(clause_id: str, clause_ids: set[str]) -> dict:
    parent = re.sub(r"i\d+$", "", clause_id) if re.search(r"i\d+$", clause_id) else None
    children = sorted(x for x in clause_ids if x.startswith(clause_id + "i"))
    return {
        "role": "numbered_subclause" if parent else
                "parent_with_numbered_subclauses" if children else "clause",
        "parent_clause": parent,
        "child_clauses": children,
    }


def page_text(source: dict) -> str:
    raw = (ROOT / source["cache"]).read_bytes()
    if sha(raw) != source["sha256"] or source["sha256"] != source["lock_sha256"]:
        raise ValueError(f"Pinned source hash mismatch: {source['url']}")
    return normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True))


def archive_span(canon: dict, clause_text: str, text: str, source: dict, language: str) -> dict:
    edition = canon[language]
    parent = edition["source_span"]
    start, end = parent["start"], parent["end"]
    needle = clause_text
    candidates = []
    pos = text.find(needle, start, end)
    while pos >= 0:
        candidates.append(pos)
        pos = text.find(needle, pos + 1, end)
    if len(candidates) != 1:
        raise ValueError(f"Expected one exact archive clause span for {canon['id']}:{clause['id']}, found {len(candidates)}")
    pos = candidates[0]
    return {
        "source_url": edition["url"],
        "source_sha256": source["sha256"],
        "source_lock_sha256": source["lock_sha256"],
        "coordinate": "normalized_page_text",
        "start": pos,
        "end": pos + len(needle),
        "clause_text_sha256": sha(needle),
        "containing_canon_span": {"start": start, "end": end},
    }


def amendment_clause_spans(version: dict, canon: int, source_registry: dict, language: str) -> dict[str, dict]:
    witness = next(w for w in version["witnesses"] if w["language"] == language)
    source = source_registry["sources"][witness["source_id"]]
    raw = (ROOT / source["cache_path"]).read_bytes()
    if sha(raw) != source["sha256"]:
        raise ValueError(f"Registered amendment source hash mismatch: {witness['source_id']}")
    soup = BeautifulSoup(raw.decode(source["encoding"]), "html.parser")
    blocks = soup.select(source.get("block_selector", "p"))
    block_texts = [normalize(block.get_text(" ", strip=True)) for block in blocks]
    extracted = []
    for slice_info in witness["slices"]:
        block = block_texts[slice_info["paragraph_index"]]
        segment = block[slice_info["start"]:slice_info["end"]]
        if sha(segment) != slice_info["sha256"]:
            raise ValueError(f"Registered {language} evidence slice hash mismatch: {witness['source_id']}")
        extracted.append(segment)
    reconstructed = " ".join(extracted)
    if sha(reconstructed) != witness["text_sha256"] or reconstructed != witness["text"]:
        raise ValueError(f"Registered {language} witness text hash mismatch: {witness['source_id']}")
    parsed = split_registered_witness(witness["text"], canon, language)
    spans = {}
    for clause in parsed:
        matches = []
        for slice_info in witness["slices"]:
            block = block_texts[slice_info["paragraph_index"]]
            segment = block[slice_info["start"]:slice_info["end"]]
            offset = segment.find(clause["text"])
            if offset >= 0:
                matches.append((slice_info, offset))
        if len(matches) != 1:
            raise ValueError(f"Expected one exact amendment span for {canon}:{clause['id']}, found {len(matches)}")
        slice_info, offset = matches[0]
        start = slice_info["start"] + offset
        end = start + len(clause["text"])
        spans[clause["id"]] = {
        "source_id": witness["source_id"],
            "source_url": source["url"],
            "source_sha256": source["sha256"],
        "coordinate": "normalized_html_block_text",
            "paragraph_index": slice_info["paragraph_index"],
            "start": start,
            "end": end,
            "clause_text_sha256": sha(clause["text"]),
            "registered_slice_sha256": slice_info["sha256"],
        }
    return spans


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    reconciled = read("data/processed/reconciled-candidate-inventory.json")
    source_manifest = {s["url"]: s for s in read("data/processed/sources.json")}
    versions = read("data/processed/provision_versions.json")
    edition_registry = read("data/editions/registry.json")
    amendments = read("data/amendments/ledger.json")["reviewed_instruments"]
    amendment_dates = {x["id"]: x["effective_date"] for x in amendments}
    canon_reconciled = {c["id"]: c for c in reconciled["canons"]}
    version_by_id = {v["id"]: v for v in versions}
    latin_page = "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html"
    page_source = source_manifest[latin_page]
    normalized_page = page_text(page_source)
    declaration_kinds = {}
    module_paths = {f"CanonLaw/Stage4/{name}.lean" for name in set(STAGE4_MODULES.values())}
    module_paths |= {SUBSTANTIVE_MODULE, "CanonLaw/Stage4/PrescriptionSubjects.lean"}
    for module_path in module_paths:
        path = ROOT / module_path
        declaration_kinds[module_path] = {
            name: kind for kind, name in re.findall(
                r"^[ \t]*(def|theorem|lemma|abbrev|structure|inductive)[ \t\n]+([\w'!?]+)",
                path.read_text(encoding="utf-8"), re.M)
        }

    provisions = []
    archive_count = 0
    amendment_count = 0
    replaced_archive_entries = []
    absent_archive_labels = []
    for canon in corpus["canons"]:
        number = int(canon["id"])
        if not 1254 <= number <= 1310:
            continue
        selected = canon_reconciled[canon["id"]]["clauses"]
        selected_by_id = {p["id"]: p for p in selected}
        source_clause_ids = {p["id"] for p in canon["clauses"]}
        for clause in canon["clauses"]:
            span = archive_span(canon, clause["latin_text"], normalized_page, page_source, "latin")
            english_span = None
            if clause["english_text"] is not None:
                english_source = source_manifest[canon["english"]["url"]]
                english_page = page_text(english_source)
                english_span = archive_span(canon, clause["english_text"], english_page, english_source, "english")
            archive_count += 1
            provision_id = f"CIC:{number}:{clause['id']}@archive-{page_source['sha256'][:12]}"
            context_only_note = SOURCE_CONTEXT_ONLY.get((number, clause["id"]))
            base_declarations = DECLARATIONS.get((number, clause["id"]), [])
            substantive_name = archive_substantive_name(number, clause["id"])
            mapped_declarations = [] if context_only_note else base_declarations + [substantive_name]
            module_path = (DECLARATION_MODULES.get((number, clause["id"]),
                           f"CanonLaw/Stage4/{STAGE4_MODULES[number]}.lean")
                           if base_declarations else f"CanonLaw/BookV/Canon{number}.lean")
            missing = [name for name in mapped_declarations
                       if name not in declaration_kinds.get(module_path, {})
                       and name not in declaration_kinds[SUBSTANTIVE_MODULE]]
            theorem_declarations = [name for name in mapped_declarations
                                    if declaration_kinds.get(module_path, {}).get(name) in {"theorem", "lemma"}
                                    or declaration_kinds[SUBSTANTIVE_MODULE].get(name) in {"theorem", "lemma"}]
            declaration_locations = []
            for name in dict.fromkeys(mapped_declarations):
                if name in declaration_kinds.get(module_path, {}):
                    location = module_path
                    kind = declaration_kinds[module_path][name]
                elif name in declaration_kinds[SUBSTANTIVE_MODULE]:
                    location = SUBSTANTIVE_MODULE
                    kind = declaration_kinds[SUBSTANTIVE_MODULE][name]
                else:
                    continue
                declaration_locations.append({"name": name, "module": location, "kind": kind})
            supporting_modules = list(dict.fromkeys(x["module"] for x in declaration_locations))
            complete = bool(not context_only_note and span and not missing and substantive_name in theorem_declarations)
            provision = {
                "stable_id": provision_id,
                "canon": number,
                "clause": clause["id"],
                "structural_position": structural_role(clause["id"], source_clause_ids),
                "version_track": "archived_edition_witness",
                "latin_text": clause["latin_text"],
                "english_text": clause["english_text"],
                "alignment_status": clause["alignment_status"],
                "english_language_status": clause["english_language_status"],
                "source_witness": span,
                "translation_witness": english_span,
                "translation_source_status": "exact_local_witness_span_hash_verified" if english_span else "unavailable",
                "source_transcription_status": "exact_local_witness_span_hash_verified",
                "legislative_applicability": "not_certified",
                "mathematical_formalization": "context_only" if context_only_note else ("complete" if complete else "partial"),
                "source_scope_status": "heading_context_only" if context_only_note else "operative_clause",
                "independent_legal_interpretation": "not_approved",
                "lean_module": module_path,
                "supporting_lean_modules": supporting_modules,
                "lean_declarations": mapped_declarations,
                "declaration_locations": declaration_locations,
                "proved_theorem_declarations": theorem_declarations,
                "substantive_theorem_declarations": [substantive_name] if substantive_name in theorem_declarations else [],
                "blocker": context_only_note if context_only_note else (None if complete else ("Missing clause-specific substantive theorem or declaration mapping." if not missing else f"Missing declarations: {missing}")),
            }
            reconciled_clause = selected_by_id.get(clause["id"])
            if reconciled_clause is None:
                provision["reconciliation_status"] = "historical_archive_clause_excluded_from_selected_amendment_witness"
                provision["blocker"] = "This archived wording is retained separately; its full legislative history and applicability are not certified."
                absent_archive_labels.append(provision_id)
                replaced_archive_entries.append(provision_id)
            elif clause["latin_text"] != reconciled_clause.get("latin_text"):
                provision["reconciliation_status"] = "same_clause_label_different_version_text"
                provision["candidate_replacement_version_id"] = reconciled_clause.get("source_version_id")
                provision["blocker"] = "The clause label recurs in the amendment witness with different Latin text; both witness versions remain separate."
                replaced_archive_entries.append(provision_id)
            else:
                provision["reconciliation_status"] = "retained_in_reconciled_witness_set"
            provisions.append(provision)

        version_ids = sorted({q["source_version_id"] for q in selected if q.get("source_version_id")})
        for version_id in version_ids:
            version = version_by_id[version_id]
            spans = amendment_clause_spans(version, number, edition_registry, "la")
            instrument_id = version["instrument_id"]
            latin_parts = split_registered_witness(next(w for w in version["witnesses"] if w["language"] == "la")["text"], number, "la")
            for amended_clause in latin_parts:
                clause_id = amended_clause["id"]
                latin_text = amended_clause["text"]
                if clause_id not in spans:
                    raise ValueError(f"No precise amendment span for {number}:{clause_id}")
                english = next((w for w in version["witnesses"] if w["language"] == "en"), None)
                en_clause = None
                english_span = None
                if english:
                    en_parts = split_registered_witness(english["text"], number, "en")
                    en_clause = next((p["text"] for p in en_parts if p["id"] == clause_id), None)
                    english_spans = amendment_clause_spans(version, number, edition_registry, "en")
                    english_span = english_spans.get(clause_id)
                provision_id = f"CIC:{number}:{clause_id}@{version_id}"
                versioned_declarations = VERSIONED_DECLARATIONS.get((number, clause_id), [])
                stage_module = f"CanonLaw/Stage4/{STAGE4_MODULES[number]}.lean"
                versioned_theorems = [name for name in versioned_declarations
                                      if declaration_kinds[SUBSTANTIVE_MODULE].get(name) in {"theorem", "lemma"}
                                      or declaration_kinds.get(stage_module, {}).get(name) in {"theorem", "lemma"}]
                versioned_missing = [name for name in versioned_declarations
                                    if name not in declaration_kinds[SUBSTANTIVE_MODULE]
                                    and name not in declaration_kinds.get(stage_module, {})]
                versioned_locations = []
                for name in dict.fromkeys(versioned_declarations):
                    if name in declaration_kinds.get(stage_module, {}):
                        location = stage_module
                        kind = declaration_kinds[stage_module][name]
                    elif name in declaration_kinds[SUBSTANTIVE_MODULE]:
                        location = SUBSTANTIVE_MODULE
                        kind = declaration_kinds[SUBSTANTIVE_MODULE][name]
                    else:
                        continue
                    versioned_locations.append({"name": name, "module": location, "kind": kind})
                complete = bool(versioned_theorems and not versioned_missing)
                provisions.append({
                    "stable_id": provision_id,
                    "canon": number,
                    "clause": clause_id,
                    "structural_position": structural_role(clause_id, {p["id"] for p in latin_parts}),
                    "version_track": "registered_amendment_witness",
                    "latin_text": latin_text,
                    "english_text": en_clause,
                    "alignment_status": "registered_amendment_bilingual_unreviewed" if en_clause else "registered_amendment_english_unavailable",
                    "english_language_status": "unverified_translation",
                    "source_witness": spans[clause_id],
                    "translation_witness": english_span,
                    "translation_source_status": "exact_registered_slice_and_clause_hash_verified" if english_span else "unavailable",
                    "source_version": {
                        "id": version_id,
                        "instrument_id": instrument_id,
                        "article": version["article"],
                        "operation": version["operation"],
                        "effective_date_recorded": amendment_dates.get(instrument_id),
                        "history_complete": False,
                        "source_version_certified": False,
                        "law_in_force_certified": False,
                    },
                    "source_transcription_status": "exact_registered_slice_and_clause_hash_verified",
                    "legislative_applicability": "not_certified",
                    "mathematical_formalization": "complete" if complete else "partial",
                    "independent_legal_interpretation": "not_approved",
                    "lean_module": f"CanonLaw/Stage4/{STAGE4_MODULES[number]}.lean",
                    "lean_declarations": versioned_declarations,
                    "declaration_locations": versioned_locations,
                    "proved_theorem_declarations": versioned_theorems,
                    "substantive_theorem_declarations": versioned_theorems,
                    "supporting_lean_modules": list(dict.fromkeys(x["module"] for x in versioned_locations)),
                    "blocker": None if complete else f"Missing version-specific substantive declarations: {versioned_missing}",
                })
                amendment_count += 1

    if archive_count != 114:
        raise ValueError(f"Expected 114 archived parser entries, got {archive_count}")
    if len(replaced_archive_entries) != 8 or len(absent_archive_labels) != 2:
        raise ValueError(f"Expected eight archived clauses changed or displaced in the amendment witnesses, got {len(replaced_archive_entries)}")
    if amendment_count != 6:
        raise ValueError(f"Expected six 2022 replacement clauses, got {amendment_count}")
    for row in provisions:
        if not row["lean_declarations"]:
            continue
        declared = set()
        for module_path in row.get("supporting_lean_modules", [row["lean_module"]]):
            declared.update(declaration_kinds.get(module_path, {}))
        missing = set(row["lean_declarations"]) - declared
        if missing:
            raise ValueError(f"Missing mapped declarations for {row['stable_id']}: {sorted(missing)}")
    result = {
        "scope": "Book V canons 1254-1310, with archived page wording and registered amendment wording represented as separate witnesses",
        "source_certification": "local_pinned_bytes_and_clause_spans_verified; legal_transcription_and_applicability_not_certified",
        "structural_reconciliation": {
            "archived_parser_entries": archive_count,
            "archived_clauses_retained_as_distinct_witnesses": archive_count,
            "archived_clauses_not_in_registered_replacement_text": replaced_archive_entries,
            "archived_clause_labels_absent_from_replacement": absent_archive_labels,
            "archived_labels_reused_with_different_latin_text": [
                p["stable_id"] for p in provisions
                if p.get("reconciliation_status") == "same_clause_label_different_version_text"
            ],
            "registered_2022_replacement_clauses": amendment_count,
            "total_versioned_clause_witnesses": len(provisions),
            "reconciled_candidate_clause_count": sum(len(c["clauses"]) for c in reconciled["canons"] if 1254 <= int(c["id"]) <= 1310),
            "archived_parents_with_numbered_subclauses": [
                p["stable_id"] for p in provisions
                if p["version_track"] == "archived_edition_witness"
                and p["structural_position"]["role"] == "parent_with_numbered_subclauses"
            ],
            "archived_numbered_subclauses": sum(
                p["structural_position"]["role"] == "numbered_subclause"
                for p in provisions if p["version_track"] == "archived_edition_witness"
            ),
            "parser_structure_and_versioned_structure_are_identical": False,
        },
        "counts": {
            "complete_relative_to_local_witness": sum(p["mathematical_formalization"] == "complete" for p in provisions),
            "partial": sum(p["mathematical_formalization"] == "partial" for p in provisions),
            "context_only": sum(p["mathematical_formalization"] == "context_only" for p in provisions),
            "unstarted": 0,
        },
        "blocked_by_interpretation": 0,
        "provisions": provisions,
    }
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "book5-coverage.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    partial_ids = [p["stable_id"] for p in provisions if p["mathematical_formalization"] == "partial"]
    blockers = {
        "scope": "Book V canons 1254-1310; archived and registered amendment witnesses tracked separately",
        "source_certification": "Pinned local bytes and exact clause spans hash-verified; transcription, completeness, and legal applicability still require qualified review.",
        "blockers": [
            {
                "id": "book5-translation-and-transcription-review-open",
                "kind": "qualified_source_review",
                "scope": "all 120 versioned clause witnesses",
                "detail": "Hashes and spans establish correspondence to pinned local bytes, not Latin transcription accuracy, translation quality, legal interpretation, or exhaustive clause completeness.",
            },
            {
                "id": "book5-legislative-applicability-not-certified",
                "kind": "legislative_version",
                "scope": "all",
                "detail": "The archived codex page and registered instruments are distinct witnesses. Registry history is incomplete and no consolidated law-in-force certification is recorded.",
            },
            {
                "id": "canon1310-and-1308-2022-amendment-review",
                "kind": "legislative_version_and_interpretation",
                "scope": "canons 1308 and 1310",
                "detail": "2022 Competentias quasdam decernere, arts. 9-10, is recorded as replacing the targeted provisions with effective date 2022-02-15. The archive wording and six amendment clauses are kept separately; replacement history completeness and case-specific applicability remain uncertified.",
            },
            {
                "id": "book5-external-law-and-fact-dependencies",
                "kind": "external_rule_dependency",
                "scope": "where each canon refers to supplied norms or adjudicated facts",
                "detail": "Civil law, particular law, conference thresholds, statutes, custom, founder/donor terms, competent-authority findings, values, and factual predicates must be supplied as applicable, versioned inputs.",
            },
        ],
    }
    (OUT / "book5-blockers.json").write_text(json.dumps(blockers, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return result


if __name__ == "__main__":
    result = build()
    print(json.dumps(result["structural_reconciliation"], indent=2))
