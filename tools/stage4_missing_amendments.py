"""Add registered amendment witnesses omitted by book-local Stage 4 generators.

This preserves Stage 5's recorded source/version identity. It does not upgrade
the registered text to an independently verified source span or a theorem.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

from stage5_applicability_review import registered_version_rows
from stage4_book4_coverage import registered_clauses, registered_translation

ROOT = Path(__file__).resolve().parents[1]

# These amendment texts change a condition or add a channel. Their models are
# separate from the older archive wording even where the same case structure
# is reused. All four require a verified registered Latin source slice.
VERSIONED_MODELS = {
    "CIC:694:main@CIC:694:whole:communis_vita_2019": (
        "ReligiousDismissal", ["C694Case", "C694MarriageGround", "C694AbsenceGround", "C694AutomaticGround",
            "C694AutomaticDismissalBy2019Witness", "canon694_three_ground_2019_witness_requires_ipso_facto_dismissal_status",
            "canon694p1i1_notorious_defection_is_a_dismissal_ground",
            "canon694p1i2_attempted_or_contracted_marriage_is_a_dismissal_ground",
            "canon694p1i3_absence_ground_has_twelve_continuous_month_threshold",
            "C694GroundApplies", "C694ActualDeclaredGroundsCoherent", "C694ConcurrentDeclarationByReading",
            "canon694p2_all_ground_reading_includes_established_absence",
            "C694Declaration", "canon694p2_declaration_includes_superior_council_and_collected_proofs",
            "canon694p2_absence_only_fact_declaration_identifies_absence_ground",
            "C694p3ConfirmationCompetence", "C694p3Confirmation", "canon694p3_confirmation_route_depends_on_institute_right",
            "canon694p3_same_declaration_confirmation_under_either_reading",
            "canon694p3_juridical_establishment_under_absence_ground_requires_issued_confirmed_declaration"]),
    "CIC:695:p1@CIC:695:p1:recognitum_2022": (
        "ReligiousDismissal", ["C695Case", "C695CitedDelict", "C695ExceptionEligibleDelict", "C695NarrowException",
            "C695MandatoryDismissal", "C695DismissalDutyByCanon695p1",
            "canon695p1_mandatory_grounds_and_narrow_exception_are_separate",
            "canon695p1_narrow_exception_requires_all_three_aims_and_nonnecessity",
            "canon695p1_established_unexcepted_cited_delict_creates_dismissal_duty"]),
    "CIC:699:p2@CIC:699:p2:competentias_2022": (
        "ReligiousDismissal", ["C699p2RevisedCase", "C699p2RevisedAuthority", "C699p2RevisedDecision",
            "canon699p2_2022_route_uses_major_superior_and_council_consent",
            "canon699p2_revised_actual_decision_requires_source_authority"]),
    "CIC:700:main@CIC:700:whole:competentias_2022": (
        "ReligiousDismissal", ["C700NotificationCase", "C700NotificationEffect", "C700RecourseWindow2022", "C700RecourseBy2022",
            "canon700_effect_on_notification_of_issued_valid_decree", "canon700_2022_recoursal_term_is_ten_days",
            "canon700_2022_valid_decree_must_indicate_competent_authority_recourse_with_ten_day_term",
            "canon700_2022_timely_actual_recourse_has_suspensive_effect"]),
    "CIC:700:main@CIC:700:whole:expedit_2023": (
        "ReligiousDismissal", ["C700NotificationCase", "C700NotificationEffect", "C700RecourseWindow2023", "C700RecourseBy2023",
            "canon700_effect_on_notification_of_issued_valid_decree", "canon700_2023_recoursal_term_is_thirty_days",
            "canon700_2023_valid_decree_must_indicate_thirty_day_recourse_without_prior_petition",
            "canon700_2023_prior_canon1734p1_petition_not_required", "canon700_2023_timely_actual_recourse_has_suspensive_effect"]),
    "CIC:729:main@CIC:729:whole:communis_vita_2019": (
        "ReligiousDismissal", ["C729FirstTwoAutomaticGrounds", "C729OtherCause", "C729SecularDismissalRoute",
            "C729SecularDismissalRules", "C729AdditionalConstitutionalDuty",
            "canon729_dismissal_route_reuses_referenced_canons_and_proper_constitutions",
            "canon729_dismissal_applies_canon701_effects"]),
    "CIC:111:main@CIC:111:whole:de_concordia_2016": (
        "BaptismalAscription", ["BaptismalAscriptionCase", "AscribedByCanon111p1",
            "canon111p1_de_concordia_2016_parental_conditions_determine_ascription",
            "canon111p1_requires_both_catholic_parents",
            "SoleCatholicParentCase", "AscribedByCanon111p2",
            "sole_catholic_father_ascribes_child_to_fathers_church",
            "sole_catholic_mother_ascribes_child_to_mothers_church",
            "canon111p2_sole_parent_excludes_canon111p1",
            "AdolescentBaptismChoiceCase", "AscribedByCanon111p3Latin",
            "BaptismChoicePermittedByCanon111p3",
            "canon111p3_candidate_can_choose_latin_before_baptism",
            "canon111p3_ascription_requires_received_baptism_and_free_choice",
            "fourteenth_birthday_allows_identified_choice"]),
    "CIC:111:p1@CIC:111:whole:de_concordia_2016": (
        "BaptismalAscription", ["BaptismalAscriptionCase", "AscribedByCanon111p1",
            "canon111p1_de_concordia_2016_parental_conditions_determine_ascription",
            "canon111p1_requires_both_catholic_parents"]),
    "CIC:112:main@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["ChurchTransferCase", "TransferByCanon112p1",
            "IdentifiedRouteByCanon112p1", "canon112p1_transfer_iff_identified_route",
            "ApostolicPermissionRoute", "apostolic_permission_identifies_person_and_target_church",
            "SpouseDeclarationRoute", "MayReturnToLatinAfterMarriageByCanon112n2",
            "spouse_declaration_during_marriage_supplies_transfer_route",
            "UnderFourteenAtGround", "TransferredParentChildRoute", "MixedMarriageChildRoute",
            "MayReturnAtFourteenByCanon112n3", "child_of_transferred_parent_supplies_transfer_route",
            "mixed_marriage_child_of_transferred_catholic_parent_supplies_route",
            "practice_alone_does_not_supply_transfer_route",
            "practice_without_any_legal_ground_does_not_have_effect",
            "TransferDeclarationCase", "TransferDeclarationEvidence",
            "ReturnGroundByCanon112", "TransferGroundByCanon112", "DeclarationGroundByCanon112",
            "OrdinaryDeclarationFormByCanon112p3",
            "ApplicableRescriptByCanon112p3", "EffectByCanon112p3Latin", "BaptismRegisterDutyByCanon112p3Latin",
            "BaptismRegisterCompliantByCanon112p3Latin",
            "one_witness_does_not_meet_ordinary_declaration_form",
            "ordinary_declared_transfer_takes_effect_at_declaration",
            "unrecorded_effective_transfer_violates_register_duty"]),
    "CIC:686:p1@CIC:686:p1:competentias_2022": (
        "ReligiousSeparation", ["VoluntaryExclaustrationCase",
            "CommonOrdinaryExclaustrationConditions",
            "ExclaustrationDurationWithinYearLimit",
            "ExclaustrationDurationExceedsYearLimit",
            "ReservedExclaustrationAuthorityByCanon686p1",
            "OrdinaryExclaustrationByCanon686p1Revised2022",
            "RevisedExtensionOrOverlimitByCanon686p1",
            "revised_four_year_request_is_new_ordinary_window",
            "revised_ordinary_exclaustration_excludes_over_five_years",
            "revised_ordinary_exclaustration_excludes_five_years_with_residual_time",
            "cleric_without_prior_consent_has_no_ordinary_exclaustration_route",
            "revised_extension_needs_reserved_authority",
            "no_holy_see_or_diocesan_bishop_blocks_reserved_route"]),
    "CIC:688:p2@CIC:688:p2:competentias_2022": (
        "ReligiousSeparation", ["TemporaryDepartureIndultCase",
            "CommonTemporaryDepartureConditions",
            "RevisedDeparturePermissionByCanon688p2",
            "RevisedConfirmationConditionByCanon688p2",
            "RevisedDepartureGrantByCanon688p2",
            "revised_temporary_departure_grant_requires_source_permission_conditions",
            "revised_temporary_departure_requires_grave_cause_and_council",
            "revised_autonomous_monastery_indult_needs_confirmation",
            "revised_diocesan_nonmonastery_route_differs_from_archive"]),
    "CIC:111:p2@CIC:111:whole:de_concordia_2016": (
        "BaptismalAscription", ["SoleCatholicParentCase", "AscribedByCanon111p2",
            "sole_catholic_father_ascribes_child_to_fathers_church",
            "sole_catholic_mother_ascribes_child_to_mothers_church",
            "canon111p2_sole_parent_excludes_canon111p1",
            "neither_catholic_parent_has_no_canon111p2_route"]),
    "CIC:111:p3@CIC:111:whole:de_concordia_2016": (
        "BaptismalAscription", ["AdolescentBaptismChoiceCase", "AscribedByCanon111p3Latin",
            "BaptismChoicePermittedByCanon111p3",
            "canon111p3_candidate_can_choose_latin_before_baptism",
            "canon111p3_ascription_requires_received_baptism_and_free_choice",
            "fourteenth_birthday_allows_identified_choice",
            "thirteen_completed_years_do_not_meet_choice_route"]),
    "CIC:112:p1i1@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["ChurchTransferCase", "TransferByCanon112p1",
            "ApostolicPermissionRoute", "apostolic_permission_identifies_person_and_target_church"]),
    "CIC:112:p1@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["ChurchTransferCase", "TransferByCanon112p1",
            "IdentifiedRouteByCanon112p1", "canon112p1_transfer_iff_identified_route"]),
    "CIC:112:p1i2@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["ChurchTransferCase", "TransferByCanon112p1",
            "SpouseDeclarationRoute", "MayReturnToLatinAfterMarriageByCanon112n2",
            "spouse_declaration_during_marriage_supplies_transfer_route",
            "spouse_declaration_must_target_spouses_church"]),
    "CIC:112:p1i3@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["ChurchTransferCase", "TransferByCanon112p1",
            "UnderFourteenAtGround", "TransferredParentChildRoute", "MixedMarriageChildRoute",
            "MayReturnAtFourteenByCanon112n3", "child_of_transferred_parent_supplies_transfer_route",
            "mixed_marriage_child_of_transferred_catholic_parent_supplies_route",
            "child_under_fourteen_cannot_use_fourteen_year_return_route",
            "identified_under_fourteen_child_of_transferred_parent_has_transfer_route",
            "identified_under_fourteen_mixed_marriage_child_has_transfer_route"]),
    "CIC:112:p2@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["ChurchTransferCase", "TransferByCanon112p1",
            "practice_alone_does_not_supply_transfer_route",
            "practice_without_any_legal_ground_does_not_have_effect",
            "mere_practice_with_no_permission_declaration_or_recorded_child_age_cannot_transfer"]),
    "CIC:112:p3@CIC:112:whole:de_concordia_2016": (
        "ChurchAscriptionTransfer", ["TransferDeclarationCase", "TransferDeclarationEvidence",
            "ReturnGroundByCanon112", "TransferGroundByCanon112", "DeclarationGroundByCanon112",
            "OrdinaryDeclarationFormByCanon112p3",
            "ApplicableRescriptByCanon112p3", "EffectByCanon112p3Latin", "BaptismRegisterDutyByCanon112p3Latin",
            "BaptismRegisterCompliantByCanon112p3Latin",
            "one_witness_does_not_meet_ordinary_declaration_form",
            "ordinary_declared_transfer_takes_effect_at_declaration",
            "unrecorded_effective_transfer_violates_register_duty"]),
    "CIC:237:p2@CIC:237:p2:competentias_2022": (
        "SeminaryFormation", ["SeminaryApostolicInterventionKind", "SeminaryApostolicInterventionObject",
            "InterdiocesanSeminaryApplicant", "ApostolicSeminaryInterventionReceipt", "InterdiocesanSeminaryErectionCase",
            "InterdiocesanSeminaryApplicantByCanon237p2", "PriorApostolicSeminaryInterventionByCanon237p2",
            "HasPriorApostolicSeminaryInterventionByCanon237p2", "InterdiocesanErectionByCanon237p2Revised2022",
            "ErectionProhibitedByRevisedCanon237p2",
            "ActualInterdiocesanSeminaryErectionByCanon237p2", "ActualErectionMeetsRevisedCanon237p2Gate",
            "revised_interdiocesan_seminary_needs_confirmation_and_statutes"]),
    "CIC:242:p1@CIC:242:p1:competentias_2022": (
        "SeminaryFormation", ["FormationProgramAction", "NationalFormationProgramCase",
            "NationalFormationProgramDutyByCanon242p1", "ActualNationalFormationProgramActionByCanon242p1",
            "ActualHolySeeProgramInterventionByCanon242p1", "FormationProgramByCanon242p1Revised2022",
            "revised_new_formation_program_circumstances_need_confirmation"]),
    "CIC:265:main@CIC:265:whole:competentias_2022": (
        "ClericalIncardination", ["PermittedAttachmentByCanon265Revised2022",
            "IncardinatedClericByCanon265Revised2022",
            "revised_cleric_must_have_permitted_canonical_attachment",
            "revised_association_attachment_requires_apostolic_see_faculty",
            "revised_association_with_apostolic_faculty_is_permitted_channel"]),
    "CIC:775:p2@CIC:775:p2:competentias_2022": (
        "TeachingAuthority", ["ConferenceCatechismProvisionRevised2022",
            "revised_conference_catechism_requires_prior_confirmation",
            "canon775p2_2022_conference_cares_for_territorial_catechism_when_useful"]),
}

SOURCE_IDENTICAL_MODEL_REUSE = {
    stable_id for stable_id in VERSIONED_MODELS
    if "de_concordia_2016" in stable_id and stable_id not in {
        "CIC:111:main@CIC:111:whole:de_concordia_2016",
        "CIC:111:p1@CIC:111:whole:de_concordia_2016",
        "CIC:112:main@CIC:112:whole:de_concordia_2016",
    }
}


def append_missing(rows: list[dict], first_canon: int, last_canon: int) -> int:
    known = {r.get("stable_id") for r in rows}
    stage5 = json.loads((ROOT / "review/stage5/progress.json").read_text(encoding="utf-8"))
    assessed_ids = {p["stable_id"] for r in stage5["records"] for p in r["provisions"]}
    registry = json.loads((ROOT / "data/editions/registry.json").read_text(encoding="utf-8"))
    versions_by_id = {v["id"]: v for v in json.loads(
        (ROOT / "data/processed/provision_versions.json").read_text(encoding="utf-8"))}
    reconciled = {int(c["id"]): {q["id"]: q for q in c["clauses"]}
        for c in json.loads((ROOT / "data/processed/reconciled-candidate-inventory.json")
            .read_text(encoding="utf-8"))["canons"]}
    added = 0
    for canon, versions in registered_version_rows().items():
        if not first_canon <= canon <= last_canon:
            continue
        for version in versions:
            stable_id = version["stable_id"]
            parent_id = f"CIC:{canon}:main@{version['source_version']['id']}"
            if stable_id in known or (stable_id not in assessed_ids and parent_id not in assessed_ids):
                continue
            source_verified = None
            try:
                clauses = registered_clauses(versions_by_id[version["source_version"]["id"]],
                                             registry, include_whole=True)
                source_verified = next((c for c in clauses if c["clause"] == version["clause"]
                                        and c["latin_text"] == version["latin_text"]), None)
            except ValueError:
                pass
            reuse = next((r for r in rows if source_verified and r["canon"] == canon
                and r["clause"] == version["clause"] and r.get("latin_text") == version["latin_text"]
                and r.get("mathematical_formalization") in ("complete", "complete_relative_to_local_witness")
                and r.get("proved_theorem_declarations")), None)
            version_model = VERSIONED_MODELS.get(stable_id) if source_verified else None
            if version_model and stable_id in SOURCE_IDENTICAL_MODEL_REUSE:
                local = reconciled[canon][version["clause"]]
                if local.get("latin_text") != version["latin_text"]:
                    raise ValueError(f"Registered and local Latin clauses differ: {stable_id}")
            if version_model:
                module, names = version_model
                source = (ROOT / "CanonLaw" / "Stage4" / f"{module}.lean").read_text(encoding="utf-8")
                declarations = {name: kind for kind, name in re.findall(
                    r"^[ \t]*(def|theorem|lemma|abbrev|structure|inductive)[ \t\n]+([\w'!?]+)",
                    source, re.M)}
                if any(name not in declarations for name in names) or not any(
                    declarations[name] in ("theorem", "lemma") for name in names):
                    raise ValueError(f"Version-specific model declaration missing: {stable_id}")
                version_theorems = [name for name in names if declarations[name] in ("theorem", "lemma")]
            else:
                module, names, version_theorems = None, [], []
            mapped = list(reuse.get("proved_theorem_declarations", [])) if reuse else version_theorems
            translation = version.get("translation_witness")
            verified_registered_english = False
            if source_verified and stable_id in {
                "CIC:237:p2@CIC:237:p2:competentias_2022",
                "CIC:242:p1@CIC:242:p1:competentias_2022",
            }:
                registered = versions_by_id[version["source_version"]["id"]]
                english = registered_translation(registered, registry, source_verified)
                if not english or english["text"] != version.get("english_text"):
                    raise ValueError(f"Version-specific registered English text mismatch: {stable_id}")
                witness = next(w for w in registered["witnesses"] if w["source_id"] == english["source_id"] and w["language"] == "en")
                translation = {
                    "source_id": english["source_id"], "source_url": english["source_url"],
                    "source_sha256": english["source_sha256"], "coordinate": "normalized_registered_block_text",
                    "slices": [{"paragraph_index": s["paragraph_index"], "start": s["start"],
                                "end": s["end"], "slice_sha256": s["sha256"]} for s in witness["slices"]],
                    "witness_text_sha256": english["text_sha256"], "clause_text_sha256": english["text_sha256"],
                }
                verified_registered_english = True
            rows.append({**version,
                "source_witness": source_verified["source_witness"] if source_verified else version["source_witness"],
                "translation_witness": translation,
                "alignment_status": ("registered_bilingual_witness_span_verified" if verified_registered_english else
                    "registered_translation_unreviewed" if version.get("english_text") else "registered_latin_only"),
                "source_transcription_status": ("registered_whole_witness_slices_and_hash_verified"
                    if source_verified and version["clause"] == "main" else
                    "registered_slice_and_clause_hash_verified") if source_verified else
                    "registered_text_hash_recorded_span_not_independently_verified",
                "stage5_registered_addition": True,
                "model_reuse": {"from_stable_id": reuse["stable_id"], "basis": "same canon, clause, and exact Latin text; registered source slice hash verified"}
                    if reuse else None,
                "version_specific_model": {"source_version_id": version["source_version"]["id"],
                    "registered_slice_hash_verified": True} if version_model else None,
                "legislative_applicability": "not_certified",
                "independent_legal_interpretation": "not_approved",
                "mathematical_formalization": "complete" if reuse or version_model else "unstarted",
                "lean_module": reuse.get("lean_module") if reuse else
                    f"CanonLaw/Stage4/{module}.lean" if module else None,
                "lean_declarations": list(reuse.get("lean_declarations", [])) if reuse else names,
                "proved_theorem_declarations": mapped,
                "substantive_theorem_declarations": list(reuse.get("substantive_theorem_declarations", mapped)) if reuse else mapped,
                "blocker": None if reuse or version_model else "Registered amendment witness lacks a version-specific Stage 4 theorem mapping; source, context, and legal scope require review."})
            known.add(stable_id)
            added += 1
    return added
