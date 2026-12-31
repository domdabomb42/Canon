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
import pymupdf

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import (  # noqa: E402
    digest, exact_span, pinned_page, read,
)
from edition_registry import split_registered_witness  # noqa: E402
from source_parser import normalize  # noqa: E402
from book6_1983_witnesses import (  # noqa: E402
    build as build_1983_witnesses, normalize_fragment,
    EDITORIALLY_NORMALIZED_HASHES,
)
from book6_translation_witness import verify_historical_translation  # noqa: E402

MODULE = ROOT / "CanonLaw/Stage4/PenalLaw.lean"
HISTORICAL_TRANSLATIONS = ROOT / "data/historical_translation_witnesses.json"


def historical_translation_for(clause: dict) -> dict | None:
    """Verify and return a narrowly registered historical English witness."""
    stable_id = f"CIC:{clause['canon']}:{clause['clause']}@1983-aas-85cd71a9fcf1"
    manifest = read(HISTORICAL_TRANSLATIONS)
    entry = next((item for item in manifest["witnesses"]
                  if item["stable_id"] == stable_id), None)
    if entry is None:
        return None
    normalized = verify_historical_translation(ROOT, entry)
    return {
        "text": normalized,
        "witness": {
            "source_url": entry["source_url"],
            "source_sha256": entry["source_sha256"],
            "coordinate": "pymupdf_pdf_page_clip",
            "page_zero_based": entry["page_zero_based"],
            "printed_page": entry["printed_page"],
            "column": entry["column"],
            "clause_bbox": entry["clause_bbox"],
            "raw_text_sha256": entry["raw_text_sha256"],
            "normalization": entry["normalization"],
            "text_sha256": entry["text_sha256"],
            "language_status": "verified_historical_comparative_translation",
            "scope": entry["scope"],
            "semantic_scope_review": entry.get("semantic_scope_review"),
            "translation_difference": entry.get("translation_difference"),
        },
    }

CANON1315_DETERMINATION_MODEL = [
    "Canon1315TextVersion", "Canon1315DeterminationMode",
    "ModePermittedByCanon1315", "Canon1315DeterminationCase",
    "LawSelectedModeByCanon1315", "PenaltyDeterminedByCanon1315",
    "canon1315_fixed_law_penalty_is_already_determined",
    "canon1315_delegation_without_judicial_act_leaves_penalty_undetermined",
    "canon1315_judicial_route_requires_prudent_assessment",
    "canon1315_incompetent_judge_cannot_complete_delegated_determination",
    "canon1315_prudent_judicial_act_completes_delegated_determination",
]

# A direct, version-specific historical proof is separate from the guarded
# exact-whole-canon theorem reuse list below. Both Latin clause hashes are
# checked before mapping; no legal applicability or interpretation is certified.
HISTORICAL_DIRECT_PROOFS = {
    (1311, "main"): {
        "clause_sha256": "f1a1e2573488a25de91d21d1c8a04bb2a532ca7d8e5e20d05b1f1b1574d20dfd",
        "declarations": ["Canon1311OriginalCoercionCase",
            "OriginalPenalCoercionRightByCanon1311",
            "canon1311_1983_church_has_penal_coercion_right_for_faithful_offender",
            "canon1311_1983_no_offense_blocks_this_penal_coercion_right",
            "canon1311_1983_nonfaithful_actor_is_outside_this_right"],
        "substantive": ["canon1311_1983_church_has_penal_coercion_right_for_faithful_offender",
            "canon1311_1983_no_offense_blocks_this_penal_coercion_right",
            "canon1311_1983_nonfaithful_actor_is_outside_this_right"],
    },
    (1315, "p2"): {
        "clause_sha256": "f0726154278ff6f75f1e95ea6794ad291ed71010c4f55e0cbe14af190448d0e8",
        "declarations": CANON1315_DETERMINATION_MODEL +
            ["canon1315p2_1983_law_has_both_specification_choices"],
        "substantive": ["canon1315p2_1983_law_has_both_specification_choices",
            "canon1315_delegation_without_judicial_act_leaves_penalty_undetermined",
            "canon1315_judicial_route_requires_prudent_assessment",
            "canon1315_incompetent_judge_cannot_complete_delegated_determination"],
    },
    (1316, "main"): {
        "clause_sha256": "30844056ccea3ae4fa12817229dbec3fce1ed5e2d8fff34616db5415000e82a9",
        "declarations": ["Canon1316TextVersion", "Canon1316UniformityCase",
            "UniformityCareRequiredByCanon1316",
            "canon1316_original_requires_planned_penal_legislation",
            "canon1316_original_bishop_with_possible_planned_laws_has_uniformity_duty",
            "canon1316_impossibility_blocks_this_uniformity_duty"],
        "substantive": ["canon1316_original_requires_planned_penal_legislation",
            "canon1316_original_bishop_with_possible_planned_laws_has_uniformity_duty",
            "canon1316_impossibility_blocks_this_uniformity_duty"],
    },
    (1317, "main"): {
        "clause_sha256": "e6a9ae11771d4be4fd871f6685ae98a824b310b736ccdc79bec4ba977b7f22ea",
        "declarations": ["Canon1317OriginalLegislationCase",
            "OriginalPenaltyLegislationPermittedByCanon1317",
            "canon1317_1983_necessary_nondismissal_penalty_can_be_established",
            "canon1317_1983_unnecessary_penalty_cannot_be_established",
            "canon1317_1983_particular_law_cannot_establish_clerical_dismissal"],
        "substantive": ["canon1317_1983_necessary_nondismissal_penalty_can_be_established",
            "canon1317_1983_unnecessary_penalty_cannot_be_established",
            "canon1317_1983_particular_law_cannot_establish_clerical_dismissal"],
    },
    (1318, "main"): {
        "clause_sha256": "d353d6a550061e75239ebaaaa825f4558da18fb59aa12c17038aae89875f9a2c",
        "declarations": ["Canon1318OriginalLegislationCase",
            "PassesOriginalCanon1318AutomaticFilter",
            "PassesOriginalCanon1318CensureFilter",
            "PassesOriginalCanon1318Filters",
            "canon1318_1983_ordinary_noncensure_penalty_passes_both_special_filters",
            "canon1318_1983_automatic_penalty_needs_exceptional_intentional_offense",
            "canon1318_1983_censure_needs_moderation_and_graver_offense"],
        "substantive": ["canon1318_1983_ordinary_noncensure_penalty_passes_both_special_filters",
            "canon1318_1983_automatic_penalty_needs_exceptional_intentional_offense",
            "canon1318_1983_censure_needs_moderation_and_graver_offense"],
    },
}

# Foundational penal-law batch: each entry is tied to a visually checked
# original AAS clause hash and a version-specific kernel theorem. Shared
# factual types are reused only where their original qualifiers agree.
_HISTORICAL_DIRECT_BATCHES = {
    (1315, "p1"): ("b0b8f58cdfbbc1e7bf82c6589af3397a4cde3047b2183c7a56a37c501f59cd33",
        ["OriginalCanon1315NormKind", "OriginalCanon1315p1Case",
         "MayEnactOriginalPenalLawByCanon1315p1", "MayReinforceOriginalNormByCanon1315p1"],
        ["canon1315p1_1983_legislator_may_enact_within_competence",
         "canon1315p1_1983_each_named_norm_can_receive_congruent_penalty",
         "canon1315p1_1983_own_law_is_not_a_named_reinforcement_target",
         "canon1315p1_1983_no_competence_blocks_this_penal_power"]),
    (1315, "p3"): ("91a74eca6c1ce66eb65aec9c9aa9700ebe3fcb27deb1ac5958d1d0ed62d55efc",
        ["OriginalCanon1315p3Case", "MayAddPenaltyByOriginalCanon1315p3",
         "MayReplacePenaltyByOriginalCanon1315p3"],
        ["canon1315p3_1983_gravest_necessity_allows_additional_penalty",
         "canon1315p3_1983_no_gravest_necessity_blocks_addition",
         "canon1315p3_1983_indeterminate_or_optional_universal_penalty_may_be_replaced",
         "canon1315p3_1983_fixed_mandatory_universal_penalty_not_replaced_here"]),
    (1312, "p1"): ("5854129d05d98d7208f89f3533b07700a1b8352f94202d3cab196367ca62aa6b",
        ["OriginalSanctionClassByCanon1312", "PrincipalPenalClassByCanon1312p1"],
        ["canon1312p1_1983_two_principal_classes_distinct"]),
    (1312, "p1i1"): ("d273fb1b0ad179157bbd122d8549b65ea12f6a733ea7a9e6c36fceceb7881d1f",
        ["OriginalSanctionClassByCanon1312", "OriginalCensureReferenceByCanon1312"],
        ["canon1312p1i1_1983_censure_class_and_references"]),
    (1312, "p1i2"): ("4dcff089865c80f53cf3a26210fbbf91dde97cdfcbe015328ca692045d005f75",
        ["OriginalSanctionClassByCanon1312", "OriginalExpiatoryReferenceByCanon1312"],
        ["canon1312p1i2_1983_expiatory_class_and_reference"]),
    (1312, "p2"): ("8214d892901863c57fcdc810fdf5a6fab23b0507d2ae75e8d3be7a90fbdb2e70",
        ["OtherExpiatoryPenaltyByCanon1312p2", "OtherExpiatoryPenaltyPermittedByCanon1312p2",
         "OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2"],
        ["canon1312p2_1983_other_expiatory_penalty_requires_law_deprivation_and_purpose",
         "canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility",
         "canon1312p2_1983_law_may_consider_eligible_other_penalty_before_enactment",
         "canon1312p2_1983_nonfaithful_target_outside_constitution_conditions"]),
    (1312, "p3"): ("a042ac9395a5146f4793469f34ce9691fb8e6c846f9e3a96746f9561d7fc0c99",
        ["PenalMeasurePurposeByCanon1312p3", "PurposeEmphasizedForPenalRemedyByCanon1312p3", "PurposeEmphasizedForPenanceByCanon1312p3"],
        ["canon1312p3_1983_remedy_and_penance_emphasized_purposes"]),
    (1314, "main"): ("7d44ac69ae2204a5d0ef2c17f65af394c2ddeaf2280ebb4c030f50472fb2e0ab",
        ["OriginalPenaltyModeByCanon1314", "PenaltyDisposition", "ExpressAutomaticTextByCanon1314",
         "AutomaticPenaltyRouteByCanon1314", "ImposedPenaltyRouteByCanon1314", "PenaltyIncurredByCanon1314"],
        ["canon1314_1983_express_text_selects_automatic_mode",
         "canon1314_1983_without_express_text_ordinary_imposed_mode_applies",
         "canon1314_1983_imposed_mode_requires_imposition",
         "canon1314_1983_automatic_incurrence_from_offense_and_express_text",
         "canon1314_1983_missing_imposition_blocks_ordinary_incurrence"]),
    (1319, "p1"): ("6913e8e38c5f449722c75a66d9f83bf384cf79c4cb114c1906c726d967102fed",
        ["Canon1319OriginalPreceptCase", "OriginalPreceptThreatPermittedByCanon1319p1"],
        ["canon1319p1_1983_competent_determinate_nonperpetual_precept_route",
         "canon1319p1_1983_indeterminate_penalty_cannot_be_threatened_here",
         "canon1319p1_1983_perpetual_expiatory_penalty_is_excluded"]),
    (1319, "p2"): ("7e35158394c33bd9cd9e0cfdb36adabf1df601c800cbd242fab32cbd966aea49",
        ["Canon1319OriginalPreceptCase", "OriginalPreceptIssueConditionsByCanon1319p2",
         "PreceptPenaltyProposalIdentityByCanon1319", "PreceptReferenceReviewByCanon1319",
         "PreceptReferenceReviewMatchesByCanon1319"],
        ["canon1319p2_1983_maturely_considered_precept_retains_related_limits",
         "canon1319p2_1983_unconsidered_precept_fails_required_conditions",
         "canon1319p2_1983_canon1317_limits_remain_required",
         "canon1319p2_1983_canon1318_limits_remain_required",
         "canon1319p2_1983_particular_dismissal_exclusion_applies_to_precept",
         "canon1319p2_1983_mismatched_reference_proposal_blocks_precept"]),
    (1321, "p1"): ("93ca3bc0a79d9c3d878f250ba8474d1038551890719e36d865e1e5a5038419f1",
        ["OffenseAssessment", "ExternalViolationOccurredByCanon1321", "GraveImputabilityByCanon1321",
         "SubstantivePunishmentThresholdByOriginalCanon1321p1"],
        ["canon1321p1_1983_actual_external_violation_and_grave_fault_required",
         "canon1321p1_1983_external_violation_without_grave_fault_below_threshold"]),
    (1321, "p2"): ("c3f868e819090f296d7cb26ea0b1a6c8ca915255ee38cd5f517d34ce731d9080",
        ["PenaltyLiabilityByCanon1321p3", "BoundByOriginalCanon1321p2"],
        ["canon1321p2_1983_deliberate_violation_binds_prescribed_penalty",
         "canon1321p2_1983_negligence_without_exception_not_bound"]),
    (1321, "p3"): ("c737f6d3f7bbc9d0ecf35f7824c12455a3ec2e1c6bbc86594964ea7db50b0d19",
        ["OffenseAssessment", "OriginalCanon1321p3Presumption"],
        ["canon1321p3_1983_external_violation_gives_rebuttable_presumption",
         "canon1321p3_1983_contrary_evidence_blocks_presumption"]),
    (1323, "main"): ("67fd19eb846a33069a30e6a64b274187330d30d9a0fe6d1f2ecc9495b7766750",
        ["Canon1323OriginalExemptionGrounds", "AnyOriginalExemptionGroundByCanon1323", "PunishableAfterOriginalCanon1323Review"],
        ["canon1323main_1983_established_ground_excludes_penalty"]),
    (1323, "maini1"): ("aaf68e79894086ba674a7a75d138a746f1291fa61b96fd4cef3ca85546d5b24c",
        ["AgeExemptionByCanon1323", "ExemptFromPenaltyByCanon1323"],
        ["canon1323i1_1983_under_sixteen_exempt", "canon1323maini1_sixteen_year_boundary"]),
    (1323, "maini2"): ("4909a9ae4e684beef6e4171539013de1d8a07d4b3fe1fd8e68754389f664f771",
        ["InculpableIgnoranceByCanon1323i2", "IgnoranceExemptionByCanon1323i2"],
        ["canon1323i2_1983_inculpable_ignorance_error_or_inadvertence_exempts",
         "canon1323i2_faulty_ignorance_does_not_meet_the_exemption"]),
    (1323, "maini3"): ("cf65e08a0420bd4d70420d1b8411671d71822476c512dacdfae4d45e857aa29d",
        ["PhysicalForceOrFortuitousEventByCanon1323i3", "ForceOrFortuitousExemptionByCanon1323i3"],
        ["canon1323i3_1983_unforeseeable_or_unavoidable_fortuity_exempts",
         "canon1323i3_foreseeable_event_alone_is_not_the_accident_route"]),
    (1323, "maini4"): ("16b6103f2798edcac106f4d91abdd60d31e71c24f2a6fd8533c50f5d46c9e113",
        ["NecessityOrGraveFearByCanon1323i4", "QualifyingPressureByCanon1323i4", "NecessityExemptionByCanon1323i4"],
        ["canon1323i4_1983_grave_pressure_retains_both_exclusions",
         "canon1323i4_intrinsic_evil_falls_outside_exception"]),
    (1323, "maini5"): ("5c2614a588fc45e1240a4639f424bdc94d52a28b1d9334289e668a4f050e321b",
        ["LegitimateDefenseByCanon1323i5", "DefenseExemptionByCanon1323i5"],
        ["canon1323i5_1983_unjust_attack_and_due_moderation_exempt",
         "canon1323i5_excessive_defense_is_outside_this_exemption"]),
    (1323, "maini6"): ("50aa40b07c277cee3b114bd5e79a3573b8d1127df0d18646e84404c49a4bf69a",
        ["OriginalLackOfReasonByCanon1323i6", "OriginalLackOfReasonExemptionByCanon1323i6"],
        ["canon1323i6_1983_lack_of_reason_retains_cross_references",
         "canon1323i6_1983_canon1325_restriction_blocks_lack_of_reason_ground",
         "canon1323i6_1983_canon1324p1i2_restriction_blocks_lack_of_reason_ground"]),
    (1323, "maini7"): ("299d75873325ea80759d42393aa930d06f4b9230ab6c83b7a0d4cfa39978e29b",
        ["MistakenExemptingCircumstanceByCanon1323i7",
         "ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7"],
        ["canon1323i7_1983_inculpable_belief_about_i4_or_i5_exempts",
         "canon1323i7_culpable_mistake_does_not_meet_exemption"]),
    (1325, "main"): ("e6fcb9d222b12a2dd3ecb638bf528aa8240d535bba54a883a50c9c163c2c9d5c",
        ["OriginalCanon1325Condition", "MayCountUnderOriginalCanon1325"],
        ["canon1325_1983_unaffected_conditions_remain_eligible_for_review",
         "canon1325_1983_sought_disturbance_is_excluded",
         "canon1325_1983_voluntarily_nourished_passion_is_excluded"]),
    (1326, "p1"): ("4bfa1ccdefcacbc0687a74f14cb3609bc3aebb74399637e76c9e13697f2da100",
        ["AggravatingFactsByCanon1326p1", "OriginalAggravatingGroundByCanon1326p1",
         "AggravationContextByCanon1326p1", "OriginalMayIncreasePenaltyByCanon1326p1"],
        ["canon1326p1_1983_any_original_ground_permits_aggravation",
         "canon1326p1_1983_fourth_revised_ground_alone_does_not_permit_aggravation",
         "canon1326p1_1983_no_context_no_aggravation_permission"]),
    (1326, "p1i1"): ("c66c97d7471c6bdd2c554c99298a8f0c57587beb70044edf58821a9df86be2d0",
        ["OriginalAggravatingGroundByCanon1326p1", "OriginalMayIncreasePenaltyByCanon1326p1",
         "PersistentOffendingGroundByCanon1326p1i1"],
        ["canon1326p1_1983_first_ground_permits_aggravation"]),
    (1326, "p1i2"): ("7ef6fee280357ba1e7ef063de3b69dbd23a265fe315a5eb64249b84c9628c9d9",
        ["OriginalAggravatingGroundByCanon1326p1", "OriginalMayIncreasePenaltyByCanon1326p1",
         "DignityOrAbuseGroundByCanon1326p1i2"],
        ["canon1326p1_1983_dignity_or_office_abuse_permits_aggravation"]),
    (1326, "p1i3"): ("8a594d4b8839437bfe5b11cd7fb4a2e9850b5419d2e1bad1fbb63720435029f8",
        ["OriginalAggravatingGroundByCanon1326p1", "OriginalMayIncreasePenaltyByCanon1326p1",
         "ForeseenCulpableOffenseGroundByCanon1326p1i3"],
        ["canon1326p1_1983_foreseen_culpable_result_and_omitted_precautions_permit_aggravation"]),
    (1326, "p2"): ("b877f35ecf96d1601300b7233e8b1675b3c8a9d8be64589d00bf008634d0a606",
        ["OriginalAdditionalPenaltyOrPenanceByCanon1326p2", "AdditionalMeasureByCanon1326p2",
         "OriginalAdditionalMeasurePermittedByCanon1326p2"],
        ["canon1326p2_1983_automatic_penalty_with_original_ground_allows_addition",
         "canon1326p2_1983_no_established_prescribed_penalty_no_addition_ground"]),
    (1327, "main"): ("22bd5a4071b1b2be02ead6a31ad4ccbd1dbf989a5b2567d50abbbdb4a86bcf0a",
        ["OriginalCanon1327LawForm", "Canon1327LawForm", "Canon1327NormSource", "Canon1327CircumstanceEffect",
         "CircumstanceRuleByCanon1327", "Canon1327Case", "OriginalCanon1327Case",
         "CircumstanceRuleAuthorizedByCanon1327", "OriginalCircumstanceRuleAuthorizedByCanon1327"],
        ["canon1327_1983_particular_law_may_add_each_effect_in_either_form",
         "canon1327_1983_precept_own_penalty_route",
         "canon1327_1983_precept_effect_requires_its_own_penalty"]),
    (1329, "p1"): ("d00df1cafc3f06f47574fd8bd8fc2605b95d6140abec39d4542f2c2c009ed9a2",
        ["AccompliceAssessmentByCanon1329", "FerendaeAccomplicePenaltyRequiredByCanon1329p1",
         "AccomplicePenaltySelectionByCanon1329p1", "AccomplicePenaltySelectionWithinScopeByCanon1329p1",
         "AccompliceOutcomeByCanon1329p1", "FerendaeAccompliceSelectionCompliesByCanon1329p1",
         "OriginalCanon1329Outcome", "OriginalFerendaeAccomplicePenaltyByCanon1329p1"],
        ["canon1329p1_1983_established_case_requires_ferendae_penalty",
         "canon1329p1_1983_common_plan_permits_same_or_lesser_gravity",
         "canon1329p1_1983_graver_accomplice_penalty_is_outside_this_route",
         "canon1329p1_1983_participation_and_constituted_principal_penalty_required"]),
    (1329, "p2"): ("6464ab7e85ce337439845cadca492340ae6a4aba4bd97edf9e80a4358557123f",
        ["AccompliceAssessmentByCanon1329", "UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2",
         "UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2",
         "FerendaeFallbackPermittedByCanon1329p2",
         "OriginalLataeAccomplicePenaltyByCanon1329p2", "OriginalFerendaeFallbackPermittedByCanon1329p2"],
        ["canon1329p2_1983_indispensable_suitable_cooperator_incurs_automatic_penalty",
         "canon1329p2_1983_nonessential_cooperator_has_imposed_fallback",
         "canon1329p2_1983_unsuitable_automatic_penalty_has_imposed_fallback",
         "canon1329p2_1983_no_attached_penalty_no_incurrence_or_fallback"]),
}
_ORIGINAL_1324_ITEMS = {
    "p1i1": ("6b6e6395e1a49fcf6a3eb3fb7b8b1ff683a6996581791cd94842e955e2a9f26c",
        "canon1324p1i1_1983_imperfect_reason_creates_directive"),
    "p1i2": ("a985abba79e18af3e5833c84ad66ff8491addfae44328f0389f42d928a89bf87",
        "canon1324p1i2_1983_culpable_disturbance_creates_directive"),
    "p1i3": ("6dfb0b9c185a32a57c9dd7da914d6e8b8af42b6cc1d1ef01c1e5b117079aee0f",
        "canon1324p1i3_1983_grave_unexcited_passion_creates_directive"),
    "p1i4": ("7d4b08a1004ec79517b5f87ea97e0cf60007cfeeebfdcb07024bb484a8ab8ca9",
        "canon1324p1i4_1983_minor_over_sixteen_creates_directive"),
    "p1i5": ("e0d75ff2cadf4d52904c3893c2b9a7975ff84937750b01ec1dd84233f5a98322",
        "canon1324p1i5_1983_grave_pressure_with_excluded_act_creates_directive"),
    "p1i6": ("0ceaf05714b3237e8ca634d237eb4ad40d177b0b9c59d92790e3f6c8e21672d6",
        "canon1324p1i6_1983_excessive_defense_creates_directive"),
    "p1i7": ("d358cfd7f69eb15c4ee4707b5301a0b905d77264085736a786f0279f69cef123",
        "canon1324p1i7_1983_unjust_provocation_creates_directive"),
    "p1i8": ("63c2763ab3d052567c6e5f0ef6f337babd900a9d3dc298b2a8104903cfacc190",
        "canon1324p1i8_1983_culpable_mistake_creates_directive"),
    "p1i9": ("6236eb5f504f6f7593891d2333147ebc3a44d9f6b7f4a1a2c9f7cce16ce6113e",
        "canon1324p1i9_1983_inculpable_penalty_ignorance_creates_directive"),
    "p1i10": ("ec3c7822f704d787b671a8e4ba0ef2d356a32f2277f172b5a7bcd594da565667",
        "canon1324p1i10_1983_grave_incomplete_imputability_creates_directive"),
}
for _clause, (_hash, _theorem) in _ORIGINAL_1324_ITEMS.items():
    _HISTORICAL_DIRECT_BATCHES[(1324, _clause)] = (_hash,
        ["MitigatingFactsByCanon1324p1", "MitigationResponseByCanon1324p1",
         "ListedMitigationGroundByCanon1324", "MitigationDirectiveByCanon1324",
         *(["CulpableReasonLossByCanon1324p1i2", "OriginalMitigatesByCanon1324p1i2"]
           if _clause == "p1i2" else []),
         *(["QualifyingPressureByCanon1323i4", "MitigatesByCanon1324p1i5"]
           if _clause == "p1i5" else []),
         *(["LegitimateDefenseByCanon1323i5", "MitigatesByCanon1324p1i6"]
           if _clause == "p1i6" else []),
         *(["MitigatesByCanon1324p1i7"] if _clause == "p1i7" else []),
         *(["MitigatesByCanon1324p1i8"] if _clause == "p1i8" else [])],
        [_theorem, "canon1324p1_untempered_unsubstituted_response_fails_directive",
         *(["canon1324p1i3_voluntarily_excited_passion_is_excluded",
            "canon1324p1i3_voluntarily_nourished_passion_is_excluded"] if _clause == "p1i3" else [])])
_HISTORICAL_DIRECT_BATCHES[(1324, "p1")] = (
    "f31e4d31f8577355745ffb44bc6c83a11d4ff79fb7c9105c2c36e7670f2cc6b3",
    ["Canon1324TextVersion", "MitigationResponseByCanon1324p1", "ListedMitigationGroundByCanon1324",
     "MitigationDirectiveByCanon1324", "MitigationDirectiveCompliedWithByCanon1324"],
    ["canon1324p1_1983_listed_ground_creates_mitigation_directive",
     "canon1324p1_1983_mitigation_does_not_erase_established_liability",
     "canon1324p1_untempered_unsubstituted_response_fails_directive",
     "canon1324p1_no_committed_delict_no_mitigation_directive",
     "canon1324p1_no_prescribed_penalty_no_mitigation_directive"])
_HISTORICAL_DIRECT_BATCHES[(1324, "p2")] = (
    "dc007cc725b98e612e59661193529fed9b854f2e93de26c64757b8556082dd86",
    ["OtherMitigationByCanon1324p2", "JudgeMayApplyOtherMitigationByCanon1324p2", "OtherMitigationPermissionByCanon1324p2"],
    ["canon1324p2_1983_other_gravity_reducing_circumstance_permits_judge"])
_HISTORICAL_DIRECT_BATCHES[(1324, "p3")] = (
    "44047e76f611fca7affd3ceb0f0f77c1c81c0cded10ee85067fa2b24405eb2d3",
    ["OriginalLataeExclusionGroundByCanon1324p3", "ListedMitigationGroundByCanon1324"],
    ["canon1324p3_1983_listed_mitigation_precludes_automatic_binding"])
_CENSURE_1331_HASHES = {
    "p1": "50a405d6671bddb22789a59d75a5acf47a83296832043dcbae92f0fee6698c4b",
    "p1i1": "4efc019a162c548d6fcfa8de2de6502935282a4c78fb09faa912ef84f0dd1d38",
    "p1i2": "5c9211912c8a46b6cb629005f3d37a3954f536fc2c7d82b6f22ee16febf85226",
    "p1i3": "871d85b6edde4b3057d1344b15c2c5f4e2a26692e930df5f0f3113255f154507",
    "p2": "f0770948119f26b75328be9bf7ae4257afa9d317c3080696866831092ce8036d",
    "p2i1": "2b7e948045eadb2980f647009deb6f94252664377b5fbd382e24497522c16ff2",
    "p2i2": "4ecfcedde02ae775f1793c0dbaad35d40200d74fc700f42de62c49811764eca4",
    "p2i3": "6c4a5ab2f4226ef5e6768fe09eb831b0ca20e8be71c3725db3ef94fb72038f6d",
    "p2i4": "870b16cdec34686bd48e1047047529458571c2fa85a3aa237a29e59ff92c6afe",
    "p2i5": "adf78afed7afda2e8ff00129ecc5d52ae5f32a05f3465f7543523003031219cb",
}
_CENSURE_1331_THEOREMS = {
    "p1": "canon1331p1_1983_all_three_catalogue_groups_follow_excommunication",
    "p1i1": "canon1331p1i1_1983_ministerial_participation_in_worship_prohibited",
    "p1i2": "canon1331p1i2_1983_sacramental_celebration_and_reception_prohibited",
    "p1i3": "canon1331p1i3_1983_office_ministry_and_governance_prohibited",
    "p2": "canon1331p2_1983_later_effects_require_imposition_or_declaration",
    "p2i1": "canon1331p2i1_1983_wishes_to_contravene_first_item_triggers_required_response",
    "p2i2": "canon1331p2i2_1983_governance_invalidity_needs_public_stage",
    "p2i3": "canon1331p2i3_1983_previously_granted_privileges_forbidden",
    "p2i4": "canon1331p2i4_1983_cannot_validly_acquire_listed_church_title",
    "p2i5": "canon1331p2i5_1983_listed_source_fruits_not_acquired_as_own",
}
for _clause, _hash in _CENSURE_1331_HASHES.items():
    _models = (["ExcommunicationDispositionByCanon1331", "ExcommunicatedByCanon1331p1",
        "OriginalExcommunicationProhibitionByCanon1331p1",
        "OriginalExcommunicationProhibitsByCanon1331p1"]
        if _clause.startswith("p1") else
        ["ExcommunicationDispositionByCanon1331", "ExcommunicatedByCanon1331p1",
         "OriginalAdditionalEffectsByCanon1331p2",
         "OriginalExcommunicationPublicCaseByCanon1331p2",
         "OriginalExcommunicationPublicEffectByCanon1331p2",
         "OriginalPublicEffectTriggeredByCanon1331p2"])
    if _clause == "p1i1":
        _models += ["OriginalWorshipCelebrationKindByCanon1331p1i1",
                    "OriginalWorshipParticipationByCanon1331p1i1",
                    "OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1",
                    "OriginalMinisterialParticipationProhibitedByCanon1331p1i1"]
    if _clause == "p1i2":
        _models += ["OriginalSacramentalActByCanon1331p1i2",
                    "OriginalSacramentalActWithinSourceScopeByCanon1331p1i2",
                    "OriginalSacramentalActProhibitedByCanon1331p1i2"]
    if _clause == "p1i3":
        _models += ["OriginalOfficeOrGovernanceActByCanon1331p1i3",
                    "OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3"]
    if _clause == "p2i1":
        _models += ["OriginalMinisterialParticipationProhibitedByCanon1331p1i1",
                    "LiturgicalRestraintOrCessationResponseByCanon1331p2i1",
                    "LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1"]
    if _clause == "p2i2":
        _models += ["OriginalOfficeOrGovernanceActByCanon1331p1i3",
                    "OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3",
                    "CensureRestrictionIdentityByCanon1335", "IdentifiedCensureExceptionByCanon1335",
                    "RestrictionSurvivesCanon1335Review",
                    "OriginalGovernanceInvalidityReviewedByCanon1331p2i2And1335"]
    if _clause == "p2i4":
        _models += ["OriginalChurchAcquisitionKindByCanon1331p2i4",
                    "OriginalChurchAcquisitionKindListedByCanon1331p2i4"]
    if _clause == "p2i5":
        _models += ["OriginalFruitSourceKindByCanon1331p2i5",
                    "OriginalFruitSourceQualifiesByCanon1331p2i5"]
    _HISTORICAL_DIRECT_BATCHES[(1331, _clause)] = (
        _hash, _models, [_CENSURE_1331_THEOREMS[_clause],
            *(["canon1331p1_1983_without_current_excommunication_no_catalogue_prohibition"]
               if _clause == "p1" else []),
            *(["canon1331p1i1_1983_nonministerial_participation_outside_this_prohibition"]
               if _clause == "p1i1" else []),
            *(["canon1331p1i2_1983_receiving_sacramentals_outside_this_item"]
               if _clause == "p1i2" else []),
            *(["canon1331p1i3_1983_unrelated_act_outside_this_prohibition"]
               if _clause == "p1i3" else []),
            *(["canon1331p2_1983_current_excommunication_and_either_public_route",
               "canon1331p2_1983_no_current_excommunication_no_public_stage_effect"]
               if _clause == "p2" else []),
            *(["canon1331p2i1_1983_grave_cause_blocks_this_response_duty",
               "canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative"]
               if _clause == "p2i1" else []),
            *(["canon1331p2i2_1983_no_actual_illicit_governance_act_no_invalidity_ground",
               "canon1331p2i2_1983_suspended_prohibition_blocks_reviewed_invalidity_ground"]
               if _clause == "p2i2" else []),
            *(["canon1331p2i3_1983_no_previous_grant_no_prohibition_under_this_item"]
               if _clause == "p2i3" else []),
            *(["canon1331p2i4_1983_outside_church_or_unlisted_acquisition_no_incapacity_under_item"]
               if _clause == "p2i4" else []),
            *(["canon1331p2i5_1983_unlinked_or_nonqualifying_source_no_nonacquisition_under_item"]
               if _clause == "p2i5" else [])])
_HISTORICAL_DIRECT_BATCHES.update({
    (1332, "main"): ("18ccb205ba84bca2b901bd9702f6a4e97811cb1775765e5818b0434d72dca995",
        ["OriginalInterdictCaseByCanon1332", "OriginalInterdictActByCanon1332",
         "OriginalInterdictActWithinReferencedItemsByCanon1332",
         "OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1",
         "OriginalSacramentalActWithinSourceScopeByCanon1331p1i2",
         "OriginalInterdictProhibitsByCanon1332", "OriginalInterdictRestraintByCanon1332",
         "CensureRestrictionIdentityByCanon1335", "IdentifiedCensureExceptionByCanon1335",
         "RestrictionSurvivesCanon1335Review", "OriginalInterdictProhibitionReviewedByCanon1332And1335",
         "OriginalInterdictRestraintReviewedByCanon1332And1335",
         "LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1"],
        ["canon1332_1983_interdict_carries_two_original_excommunication_groups",
         "canon1332_1983_public_interdict_adds_liturgical_restraint",
         "canon1332_1983_no_current_interdict_no_liturgical_restraint_duty",
         "canon1332_1983_exception_blocks_reviewed_interdict_prohibition",
         "canon1332_1983_exception_blocks_reviewed_interdict_restraint",
         "canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative"]),
    (1334, "p1"): ("4edd7e1c172d539c1b8f84707e32689ec3aaee51c236de7ccdd22de8067d7391",
        ["SuspensionScopeDeterminationByCanon1334p1", "SuspensionScopeDeterminedByCanon1334p1"],
        ["canon1334p1_1983_law_precept_sentence_or_decree_sets_limited_scope",
         "canon1334p1_scope_must_be_determined_within_canon1333_limits"]),
    (1334, "p2"): ("60847bae7851646219e32384a1908c6de810c5991c38abe4301360991f15e86a",
        ["AutomaticSuspensionInstrumentByCanon1334p2", "AutomaticSuspensionRuleByCanon1334p2",
         "MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2",
         "UndeterminedAutomaticSuspensionByCanon1334p2", "UndeterminedAutomaticSuspensionFullScopeByCanon1334p2",
         "SuspensionEffectByCanon1333p1", "SuspensionEffectSpecifiedByCanon1333p1",
         "OriginalUndeterminedSuspensionEffectByCanon1334p2"],
        ["canon1334p2_1983_law_may_establish_unrestricted_automatic_suspension",
         "canon1334p2_1983_unrestricted_automatic_suspension_has_each_c1333p1_effect",
         "canon1334p2_precept_cannot_establish_undetermined_automatic_suspension",
         "canon1334p2_1983_proposal_alone_has_no_constituted_penalty_effects"]),
    (1335, "main"): ("d10cd7747e46aff63db8f9a42ae50cc8b443f59c9912b82c6e2ca06199c3290f",
        ["CensureExceptionActByCanon1335", "CensureEmergencyByCanon1335p2",
         "CensureExceptionActWithinSourceByCanon1335", "FaithfulRequestPermittedByCanon1335",
         "ReviewedRequestConditionByCanon1335", "ProhibitionSuspendedByCanon1335p2"],
        ["canon1335_1983_danger_of_death_suspends_prohibition",
         "canon1335_1983_undeclared_automatic_censure_suspends_on_just_request",
         "canon1335_1983_faithful_may_request_for_any_just_cause",
         "canon1335_1983_unlisted_act_no_this_suspension"]),
})
_SUSPENSION_1333_HASHES = {
    "p1": "d348b4cc34b274b52d9619d5d20a800498f76dcde1bdf6d9b7c9cd2189d3ecb1",
    "p1i1": "42438c4a3e8c6056730a5715d4da9647d71af8e7b3bfd6a52fe256717840f4cf",
    "p1i2": "a16e9b2679dc468826afee2d06dafeb6349b8ffa9edb0e382f5771a325cd343b",
    "p1i3": "670a8c458906a5064d91fdc12415fcd852ac4ad3fa82d1658b3edb4c0872f81b",
    "p2": "62501e60c279d36b0251c0bb4b1dbb15ccc2bb2069f0dbe7936a78141dfda955",
    "p3": "38a79bfbb7d94796ade9df1e11df7ad1f6d982d5e65acd4ed9a30e08da775ebf",
    "p3i1": "0f52145a8fd4f1930175b645b77f4e58b30b1e8011e8dd2d431aab8471c1ee3e",
    "p3i2": "9f33a124480bf8fae546e1dfcc7c1dabee966144ca3263fa565c2f5df32cd93c",
    "p3i3": "5824315cd30b1750d1885d646298c34bfe98eb80bb9865a5a1cce4c4730dafac",
    "p4": "581f360fca7e78444e73d874a7555fe676accc42223c8ba980efeeeb74c2e53c",
}
_SUSPENSION_1333_THEOREMS = {
    "p1": "canon1333p1_1983_suspension_only_affects_clerics",
    "p1i1": "canon1333p1i1_1983_specified_order_acts_prohibited",
    "p1i2": "canon1333p1i2_1983_specified_governance_acts_prohibited",
    "p1i3": "canon1333p1i3_1983_specified_office_right_or_duty_prohibited",
    "p2": "canon1333p2_1983_governance_invalidity_needs_special_rule_and_sentence",
    "p3": "canon1333p3_1983_all_three_exclusions_are_typed",
    "p3i1": "canon1333p3i1_1983_office_or_governance_outside_constituting_superior_unaffected",
    "p3i2": "canon1333p3i2_1983_office_attached_residence_is_unaffected",
    "p3i3": "canon1333p3i3_1983_automatic_penalty_excludes_office_goods_administration",
    "p4": "canon1333p4_1983_illicit_receipt_requires_restoration_even_in_good_faith",
}
for _clause, _hash in _SUSPENSION_1333_HASHES.items():
    _models = (["OriginalSuspensionCaseByCanon1333p1", "OriginalSuspensionTargetCoveredByCanon1333p1",
        "SuspensionScopeByCanon1333p1", "SuspensionEffectByCanon1333p1",
        "SuspensionEffectSpecifiedByCanon1333p1", "OriginalSuspensionProhibitsByCanon1333p1"]
        if _clause.startswith("p1") else
        ["SuspensionValidityRuleSourceByCanon1333p2", "SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2",
         "SuspensionDecisionKindByCanon1333p2", "SuspensionDecisionEffectEventByCanon1333p2",
         "SuspensionDecisionEffectEstablishedByCanon1333p2", "SuspensionGovernanceValidityCaseByCanon1333p2",
         "SuspensionValidityRestrictionCaseByCanon1333p2", "OriginalSuspensionGovernanceValidityCaseByCanon1333p2",
         "OriginalCannotValidlyPlaceGovernanceActByCanon1333p2"]
        if _clause == "p2" else
        ["SuspensionExclusionKindByCanon1333p3", "OriginalSuspensionExclusionByCanon1333p3",
         "OriginalSuspensionExclusionAppliesByCanon1333p3"]
        if _clause.startswith("p3") else
        ["SuspensionReceiptKindByCanon1333p4", "SuspensionDispositionByCanon1333",
         "ListedReceiptByCanon1333p4", "DutyToRestoreByCanon1333p4"])
    if _clause in ("p1i1", "p1i2", "p1i3"):
        _models += ["SuspensionActScopeByCanon1333p1", "SuspensionActIncludedByCanon1333p1"]
    if _clause == "p1i3":
        _models += ["OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3"]
    if _clause == "p3":
        _models += ["SuspensionExclusionByCanon1333p3", "OriginalSuspensionRestrictionReviewByCanon1333p3",
                    "AnyOriginalSuspensionExclusionByCanon1333p3",
                    "OriginalSuspensionScopeSurvivesExclusionsByCanon1333p3"]
    if _clause == "p3i1":
        _models += ["SuspensionExclusionByCanon1333p3", "SuspensionRestrictionObjectByCanon1333p3i1",
                    "OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1"]
    if _clause == "p3i2":
        _models += ["SuspensionExclusionByCanon1333p3", "OfficeBasedResidenceRightExcludedByCanon1333p3i2"]
    if _clause == "p3i3":
        _models += ["SuspensionExclusionByCanon1333p3", "ExcludedFromSuspensionByCanon1333p3i3"]
    _HISTORICAL_DIRECT_BATCHES[(1333, _clause)] = (
        _hash, _models, [_SUSPENSION_1333_THEOREMS[_clause],
            *(["canon1333p1_1983_currently_suspended_cleric_prohibited_for_specified_scope",
               "canon1333p1_1983_no_current_suspension_no_local_prohibition"]
               if _clause == "p1" else []),
            *(["canon1333p1i1_1983_unselected_order_act_no_prohibition_under_this_scope"]
               if _clause == "p1i1" else []),
            *(["canon1333p1i2_1983_unselected_governance_act_no_prohibition_under_this_scope"]
               if _clause == "p1i2" else []),
            *(["canon1333p1i3_1983_unselected_office_attached_exercise_no_scope_prohibition"]
               if _clause == "p1i3" else []),
            *(["canon1333p2_1983_decree_alone_outside_sentence_condition",
               "canon1333p2_1983_before_or_at_sentence_no_incapacity_under_this_rule",
             "canon1333p2_1983_no_effect_event_no_incapacity_under_this_rule"]
               if _clause == "p2" else []),
            *(["canon1333p3_1983_any_established_exclusion_blocks_the_reviewed_scope_ground"]
               if _clause == "p3" else []),
            *(["canon1333p3i1_1983_unrelated_object_no_this_exclusion"]
               if _clause == "p3i1" else []),
            *(["canon1333p3i2_1983_no_held_residence_right_no_this_exclusion"]
               if _clause == "p3i2" else []),
            *(["canon1333p3i3_1983_missing_right_or_office_goods_no_this_exclusion"]
               if _clause == "p3i3" else []),
            *(["canon1333p4_1983_no_suspension_prohibition_of_receipt_no_this_duty"]
               if _clause == "p4" else [])])
_EXPIATORY_1336_1344 = {
    (1336, "p1"): ("1350340d5a7dc08e60c9dde459d32b54e0f3ee5ff5f7377a076101251af2811b", "canon1336p1_1983_five_listed_kinds_with_three_durations"),
    (1336, "p1i1"): ("7c0178b76cf7bbaec0df6e29e59667c38448dfc2697bb3a7b55cd08829bbdb2d", "canon1336p1i1_1983_residence_penalty_is_listed"),
    (1336, "p1i2"): ("1d7813a34d2bb93e6a91957690f03461785d98c61ec549fe6a85f759a6542764", "canon1336p1i2_1983_deprivation_is_listed"),
    (1336, "p1i3"): ("4ca825d9a7a3b32e7845a25fa5ea43215ff3cf400e847b007baf16f94146e5e8", "canon1336p1i3_1983_exercise_prohibition_is_listed_without_nullity"),
    (1336, "p1i4"): ("de899881410998767cb51bb69f94ee155bfbf786000855c8bb32f9c50d5fdb8d", "canon1336p1i4_1983_penal_office_transfer_is_listed"),
    (1336, "p1i5"): ("93fedfb7b2b7dc9de97f60eeff31be641132919d3d0aeb7f2b8d47f8244c1423", "canon1336p1i5_1983_clerical_dismissal_is_listed"),
    (1336, "p2"): ("150b7dca2abfb430a59c5f02ca6bbbe25e5409e7b201679194518315189c5323", "canon1336p2_1983_deprivation_cannot_use_automatic_route"),
    (1337, "p1"): ("c06069238777c6a2b603e5c873a67882855b4895e171cf29929d4fb549a15854", "canon1337p1_1983_residence_prescription_for_religious_needs_constitutional_scope"),
    (1337, "p2"): ("b5ed90a41feed4149ab831abb0852e0f0204561cce671e14248d10313df6cb3f", "canon1337p2_1983_absent_consent_and_exception_blocks_prescription"),
    (1338, "p1"): ("f0c223020c9877fb06eb1c0fcdaae3ecab8bb135ba7d23c8b33d73f93f3d3905", "canon1338p1_1983_deprivation_or_prohibition_requires_superior_competence"),
    (1338, "p2"): ("87ddb31baf64f206fa42213d9eb7eadf2f383e34733bc0a783a4caedf8261361", "canon1338p2_1983_order_power_and_academic_degree_deprivation_forbidden"),
    (1338, "p3"): ("21943bb0e31507840dee0853e4af6e68b688d0eba5ccf1cd8ea5b999e4105aac", "canon1338p3_1983_original_c1336_n3_prohibition_observes_c1335_emergency"),
    (1339, "p1"): ("0f4f9dd346066a84941a2cc315f3997f678e7f91e639aa0b381d253737e4629e", "canon1339p1_1983_proximity_or_investigated_suspicion_allows_warning"),
    (1339, "p2"): ("5f20f68db39363c4cfba2860ba82f0b4f1fa9628a37fae56a0ce69473b24d72b", "canon1339p2_1983_scandal_or_grave_disturbance_allows_adapted_correction"),
    (1339, "p3"): ("4db1be4eb475e328f0752294f37c5ecce39e3a76a0cac1455cfb3f2aaba81f18", "canon1339p3_1983_warning_or_correction_must_have_secret_record"),
    (1340, "p3"): ("b128ffea12bbeed62df5e4ab2e0914110d2256b4cc0090077f13d07a0bcd0cbf", "canon1340p3_1983_ordinary_may_add_penance_to_warning_or_correction"),
    (1341, "main"): ("38332b5d4ae8a14ae5d4bb19171ebe5d4e832e408bf51351946279ebd9eca912", "canon1341_1983_no_finding_blocks_this_procedure_route"),
    (1342, "p1"): ("8d371734695ccda91b623988761579278d022715ea3f5316144dc10c2fdfe684", "canon1342p1_1983_just_cause_opens_imposition_or_declaration_source_route"),
    (1342, "p2"): ("b42ed4fefd7987786d3f5e836d7c814c716c31911b9d13c82af6f6370d41171e", "canon1342p2_1983_perpetual_or_forbidden_penalty_cannot_use_decree"),
    (1342, "p3"): ("aa4817d6efefef9e9ee75f3a151867a7e0969894cc3e59d4450536bfc53319a8", "canon1342p3_1983_nonprocedural_judge_rule_transfers_to_decree_superior"),
    (1343, "main"): ("eda3796ca122c2fdb15316c7849fad0619ca202265edda47969f945c998aaed1", "canon1343_1983_no_choice_blocks_both_adjustments"),
    (1344, "main"): ("f82bec927a465706644a4e368d2ce0a797f0b4c181d4def4609321ea5b8de0d2", "canon1344main_1983_mandatory_words_do_not_remove_listed_judicial_options"),
    (1344, "maini1"): ("48a3720ef47bb8ac2ef303fe6d4812c28f62fcab7589eeb8206dfbedc996b34d", "canon1344i1_1983_foreseen_greater_evils_allow_deferment"),
    (1344, "maini2"): ("21e1e2b8326fb809d97264128dcea460ba3eab429c6b473194e5058844ce6186", "canon1344i2_1983_reform_and_scandal_repair_or_civil_penalty_allow_mitigation"),
    (1344, "maini3"): ("95c9e4561bb84fe5dbf65cb645582079d456334e4886cf24eea2b45ceae646bd", "canon1344i3_1983_first_offense_suspension_preserves_relapse_condition"),
}
_EXPIATORY_1336_1344_MODELS = {
    1336: ["OriginalListedExpiatoryKindByCanon1336", "OriginalExpiatoryPenaltyByCanon1336", "OriginalExpiatorySourcePermittedByCanon1336p1", "OriginalAutomaticExpiatoryKindByCanon1336p2"],
    1337: ["ResidencePenaltyKindByCanon1337p1", "TargetCoveredByResidencePenaltyByCanon1337p1", "ResidencePrescriptionByCanon1337p2", "ResidencePrescriptionPermittedByCanon1337p2"],
    1338: ["ExpiatoryEffectScopeByCanon1338p1", "OrderExerciseProhibitionRecognizedByCanon1338p2", "DeprivationExcludedByCanon1338p2", "OriginalExpiatoryProhibitionEmergencyByCanon1338p3", "OriginalProhibitionSuspendedByCanon1338p3"],
    1339: [ "WarningCaseByCanon1339p1", "WarningPermittedByCanon1339p1", "CorrectionCaseByCanon1339p2", "CorrectionPermittedByCanon1339p2", "RemedyRecordCaseByCanon1339p3", "RemedyHasRequiredRecordByCanon1339p3", "RemedyRecordRequiredByCanon1339p3", "RemedyRecordDutyUnfulfilledByCanon1339p3"],
    1340: ["OrdinaryPenanceAdditionByCanon1340p3", "PenanceAdditionPowerByCanon1340p3", "PenanceAdditionPrudentChoiceScreenByCanon1340p3"],
    1341: ["PastoralEndAdequacyByCanon1341", "PastoralRouteReviewByCanon1341", "PastoralRouteInsufficientByCanon1341",
           "Canon1341VersionedReview", "OriginalProcedurePromotionConditionByCanon1341",
           "OriginalProcedurePromotionDirectedByCanon1341", "ProcedurePromotionResponseByCanon1341",
           "OriginalProcedurePromotionConformsByCanon1341", "OriginalPromotionOutsideOnlyWhenConditionByCanon1341"],
    1342: ["OriginalCanon1342DecreeCase", "OriginalDecreeSourceRouteByCanon1342p1", "DecreeMayImposeOrDeclarePenaltyByCanon1342", "Canon1342p3TransferCase", "JudgeRuleTransferredToSuperiorByCanon1342p3"],
    1343: ["OriginalCanon1343Adjustment", "JudicialChoiceInstrumentKindByCanon1343", "JudicialPenaltyChoiceGrantByCanon1343",
           "JudicialPenaltyChoicePowerByCanon1343", "OriginalCanon1343ChoiceCase",
           "OriginalJudicialAdjustmentPowerByCanon1343", "OriginalAdjustmentPermittedByCanon1343"],
    1344: ["Canon1344JudicialOption", "JudicialDiscretionContextByCanon1344", "ReviewedJudicialDiscretionByCanon1344",
           "OriginalCanon1344Case", "OriginalOptionGroundByCanon1344", "OriginalOptionAvailableByCanon1344"],
}
for (_canon, _clause), (_hash, _theorem) in _EXPIATORY_1336_1344.items():
    _HISTORICAL_DIRECT_BATCHES[(_canon, _clause)] = (
        _hash,
        _EXPIATORY_1336_1344_MODELS[_canon] + (
            ["ExpiatoryPenaltyDurationByCanon1336p1", "OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1"]
            if (_canon, _clause) == (1336, "p1") else []) + (
            ["ResidencePenaltyKindByCanon1337p1", "ResidencePenaltyLocationByCanon1336",
             "ResidencePenaltyScopeByCanon1336", "OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1"]
            if (_canon, _clause) == (1336, "p1i1") else []) + (
            ["OriginalExpiatoryRestrictedObjectByCanon1336p1i2", "OriginalExpiatoryObjectAtIssueByCanon1336p1i2",
             "OriginalDeprivationCatalogueEntryByCanon1336p1i2"]
            if (_canon, _clause) == (1336, "p1i2") else []) + (
            ["OriginalExpiatoryRestrictedObjectByCanon1336p1i2", "OriginalExpiatoryObjectAtIssueByCanon1336p1i2",
             "OriginalDeprivationCatalogueEntryByCanon1336p1i2", "OriginalExerciseProhibitionLocationByCanon1336p1i3",
             "OriginalExerciseProhibitionByCanon1336p1i3", "OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3",
             "OriginalExerciseProhibitionCoversByCanon1336p1i3", "OriginalExerciseProhibitionUnderNullityByCanon1336p1i3"]
            if (_canon, _clause) == (1336, "p1i3") else []) + (
            ["OriginalPenalOfficeTransferByCanon1336p1i4", "OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4"]
            if (_canon, _clause) == (1336, "p1i4") else []) + (
            ["OriginalAutomaticExpiatoryCandidateByCanon1336p2", "OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2",
             "OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3"]
            if (_canon, _clause) == (1336, "p2") else []) + (
            ["ResidencePenaltyClericalStatusByCanon1337p1", "ResidencePenaltyTargetByCanon1337p1",
             "ResidencePenaltyScopeByCanon1336", "OriginalResidencePenaltyPersonalAndLocationScopeByCanon1337p1"]
            if (_canon, _clause) == (1337, "p1") else []) + (
            ["ResidencePenaltyLocationByCanon1336", "LocalOrdinaryConsentByCanon1337p2", "DesignatedHouseExceptionByCanon1337p2"]
            if (_canon, _clause) == (1337, "p2") else []) + (
            ["ConstitutingSuperiorAuthorityStatusByCanon1338p1", "OriginalExpiatoryEffectCaseByCanon1338p1",
             "ExpiatoryAuthorityReviewMatchesByCanon1338p1", "OriginalExpiatoryEffectWithinReferenceByCanon1338p1",
             "OriginalExpiatoryEffectExcludedByCanon1338p1", "OriginalExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1"]
            if (_canon, _clause) == (1338, "p1") else []) + (
            ["ExpiatoryRestrictionExceptionReviewedByCanon1338p3", "IdentifiedCensureExceptionByCanon1335",
             "ProhibitionSuspendedByCanon1335p2", "OriginalListedExpiatoryKindByCanon1336"]
            if (_canon, _clause) == (1338, "p3") else []),
        [_theorem] + (
            ["canon1336p1_1983_listed_or_other_law_constituted_penalty_qualifies_catalogue",
             "canon1336p1_1983_no_listed_or_law_constituted_kind_no_catalogue_ground"]
            if (_canon, _clause) == (1336, "p1") else []) + (
            ["canon1336p1i1_1983_either_residence_mode_requires_a_specified_location",
             "canon1336p1i1_1983_no_specified_location_no_this_catalogue_entry"]
            if (_canon, _clause) == (1336, "p1i1") else []) + (
            ["canon1336p1i2_1983_each_listed_object_is_a_deprivation_catalogue_entry",
             "canon1336p1i2_1983_unrelated_object_no_deprivation_catalogue_entry"]
            if (_canon, _clause) == (1336, "p1i2") else []) + (
            ["canon1336p1i3_1983_referenced_object_exercise_in_source_scope",
             "canon1336p1i3_1983_different_object_no_this_exercise_prohibition",
             "canon1336p1i3_1983_covered_exercise_has_no_nullity_from_this_prohibition"]
            if (_canon, _clause) == (1336, "p1i3") else []) + (
            ["canon1336p1i4_1983_penal_transfer_to_distinct_office_is_catalogue_entry",
             "canon1336p1i4_1983_same_office_no_this_penal_transfer"]
            if (_canon, _clause) == (1336, "p1i4") else []) + (
            ["canon1336p2_1983_automatic_candidate_requires_item3_classification",
             "canon1336p2_1983_no_item3_prohibition_no_automatic_catalogue_ground",
             "canon1336p2_1983_only_exercise_prohibition_can_be_automatic"]
            if (_canon, _clause) == (1336, "p2") else []) + (
            ["canon1337p1_1983_residence_prohibition_covers_cleric_and_religious",
             "canon1337p1_1983_specified_residence_and_personal_scope_qualify"]
            if (_canon, _clause) == (1337, "p1") else []) + (
            ["canon1337p2_1983_local_consent_or_designated_house_permits_prescription"]
            if (_canon, _clause) == (1337, "p2") else []) + (
            ["canon1338p1_1983_outside_constituting_superior_excludes_referenced_effect",
             "canon1338p1_1983_excluded_effect_cannot_survive_authority_screen"]
            if (_canon, _clause) == (1338, "p1") else []) + (
            ["canon1338p3_1983_unlisted_penalty_no_suspension_under_this_referral",
             "canon1338p3_1983_mismatched_restriction_or_unestablished_exception_no_suspension"]
            if (_canon, _clause) == (1338, "p3") else []) + (
            ["canon1341_1983_promotion_requires_reviewed_pastoral_insufficiency",
             "canon1341_1983_reviewed_insufficiency_triggers_promotion_direction",
             "canon1341_1983_no_reviewed_route_insufficiency_blocks_this_direction",
             "canon1341_1983_response_without_finding_violates_only_when_condition"]
            if (_canon, _clause) == (1341, "main") else []) + (
            ["canon1343_1983_choice_permits_tempering_or_penance",
             "canon1343_1983_unreviewed_conscience_or_prudence_no_adjustment_screen"]
            if (_canon, _clause) == (1343, "main") else []) + (
            ["canon1344main_1983_no_reviewed_judicial_discretion_no_option_screen"]
            if (_canon, _clause) == (1344, "main") else []))
# Keep these versioned clause mappings scoped to the reviewed provision,
# including the direct source theorem and its precise positive/negative support.
for _clause, _models, _support in (
    ("p1",
     ["ExpiatoryEffectScopeByCanon1338p1", "ConstitutingSuperiorAuthorityStatusByCanon1338p1",
      "OriginalExpiatoryEffectCaseByCanon1338p1", "ExpiatoryAuthorityReviewMatchesByCanon1338p1",
      "OriginalExpiatoryEffectWithinReferenceByCanon1338p1", "OriginalExpiatoryEffectExcludedByCanon1338p1",
      "OriginalExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1"],
     ["canon1338p1_1983_outside_constituting_superior_excludes_referenced_effect",
      "canon1338p1_1983_excluded_effect_cannot_survive_authority_screen"]),
    ("p2",
     ["Canon1338PenaltyEffect", "OrderExerciseProhibitionRecognizedByCanon1338p2",
      "DeprivationExcludedByCanon1338p2"],
     ["canon1338p2_recognized_order_prohibition_not_excluded_deprivation"]),
    ("p3",
     ["OriginalExpiatoryProhibitionEmergencyByCanon1338p3", "OriginalProhibitionSuspendedByCanon1338p3",
      "ExpiatoryRestrictionExceptionReviewedByCanon1338p3", "IdentifiedCensureExceptionByCanon1335",
      "ProhibitionSuspendedByCanon1335p2", "OriginalListedExpiatoryKindByCanon1336"],
     ["canon1338p3_1983_unlisted_penalty_no_suspension_under_this_referral",
      "canon1338p3_1983_mismatched_restriction_or_unestablished_exception_no_suspension"]),
):
    _hash, _theorem = _EXPIATORY_1336_1344[(1338, _clause)]
    _HISTORICAL_DIRECT_BATCHES[(1338, _clause)] = (_hash, _models, [_theorem, *_support])

for _clause, _models, _support in (
    ("p1",
     ["RemedyOrdinaryActorByCanon1339", "OrdinaryActsPersonallyOrThroughAnotherByCanon1339",
      "WarningCaseByCanon1339p1", "InvestigatedGraveSuspicionByCanon1339p1",
      "WarningPermittedByCanon1339p1"],
     ["canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route",
      "canon1339p1_warning_permission_requires_ordinary_or_mandated_actor"]),
    ("p2",
     ["CorrectionCaseByCanon1339p2", "CorrectionGroundByCanon1339p2",
      "CorrectionModeAdaptedByCanon1339p2", "CorrectionPermittedByCanon1339p2"],
     ["canon1339p2_wrong_person_or_fact_no_source_correction_permission"]),
    ("p3",
     ["RecordedRemedyKindByCanon1339p3", "RemedyRecordCaseByCanon1339p3",
      "RemedyRecordRequiredByCanon1339p3", "RemedyHasRequiredRecordByCanon1339p3",
      "RemedyRecordDutyUnfulfilledByCanon1339p3"],
     ["canon1339p3_same_document_and_relevant_secret_archive_fulfils_record_requirement",
      "canon1339p3_undocumented_warning_or_correction_lacks_required_record"]),
):
    _hash, _theorem = _EXPIATORY_1336_1344[(1339, _clause)]
    _HISTORICAL_DIRECT_BATCHES[(1339, _clause)] = (_hash, _models, [_theorem, *_support])

_hash, _theorem = _EXPIATORY_1336_1344[(1342, "p1")]
_HISTORICAL_DIRECT_BATCHES[(1342, "p1")] = (
    _hash,
    ["OriginalCanon1342DecreeAct", "OriginalCanon1342DecreeCase", "OriginalDecreeSourceRouteByCanon1342p1"],
    [_theorem, "canon1342p1_1983_just_cause_and_procedure_allow_penalty_decree",
     "canon1342p1_1983_remedy_or_penance_decree_has_no_just_cause_gate",
     "canon1342p1_1983_no_just_cause_no_penalty_decree_source_route"],
)

_hash, _theorem = _EXPIATORY_1336_1344[(1342, "p2")]
_HISTORICAL_DIRECT_BATCHES[(1342, "p2")] = (
    _hash,
    ["DecreePenaltyDurationStatusByCanon1342p2", "ConstitutingInstrumentKindByCanon1342p2",
     "ConstitutingDecreeBarStatusByCanon1342p2", "DecreePenaltyExclusionReviewByCanon1342p2",
     "DecreeConstitutingInstrumentMatchesByCanon1342p2", "DecreePenaltyHasExclusionByCanon1342p2",
     "DecreePenaltySurvivesExclusionReviewByCanon1342p2", "DecreePenaltyActExcludedByCanon1342p2"],
    [_theorem, "canon1342p2_established_exclusion_no_survival",
     "canon1342p2_1983_excluded_penalty_blocks_combined_decree_screen"],
)

_hash, _theorem = _EXPIATORY_1336_1344[(1342, "p3")]
_HISTORICAL_DIRECT_BATCHES[(1342, "p3")] = (
    _hash,
    ["JudgeRuleInstrumentKindByCanon1342p3", "JudgeRuleContraryStatusByCanon1342p3",
     "JudgeRuleProcedureStatusByCanon1342p3", "Canon1342p3TransferCase",
     "JudgeRuleTransferredToSuperiorByCanon1342p3", "ApplicableTransferredRuleUnobservedByCanon1342p3"],
    [_theorem, "canon1342p3_procedure_only_rule_does_not_transfer",
     "canon1342p3_contrary_established_rule_does_not_transfer"],
)

_hash, _theorem = _EXPIATORY_1336_1344[(1344, "maini1")]
_HISTORICAL_DIRECT_BATCHES[(1344, "maini1")] = (
    _hash,
    ["PenaltyDefermentReviewByCanon1344i1", "DefermentReviewedGroundByCanon1344i1",
     "OriginalDeferPenaltyByCanon1344i1", "OriginalOptionAvailableByCanon1344"],
    [_theorem, "canon1344i1_1983_reviewed_later_opportunity_authorizes_deferment",
     "canon1344i1_1983_same_or_earlier_time_no_deferment"],
)

_hash, _theorem = _EXPIATORY_1336_1344[(1344, "maini2")]
_HISTORICAL_DIRECT_BATCHES[(1344, "maini2")] = (
    _hash,
    ["PenaltyMitigationReviewByCanon1344i2", "CivilPenaltyStatusByCanon1344i2",
     "OffenderReformedAndRepairedScandalByCanon1344i2", "CivilPunishmentGroundByCanon1344i2",
     "OriginalAbstainMitigateOrPenanceByCanon1344i2", "OriginalOptionAvailableByCanon1344"],
    [_theorem, "canon1344i2_1983_mitigation_ground_opens_three_reviewed_options",
     "canon1344i2_1983_no_reform_repair_and_no_civil_ground"],
)

_hash, _theorem = _EXPIATORY_1336_1344[(1344, "maini3")]
_HISTORICAL_DIRECT_BATCHES[(1344, "maini3")] = (
    _hash,
    ["ExpiatorySuspensionReviewByCanon1344i3", "JudgeSetRelapsePeriodByCanon1344i3",
     "JudgeSetPeriodReviewMatchesByCanon1344i3", "ExpiatorySuspensionGroundByCanon1344i3",
     "PenalRelapseReviewByCanon1344i3", "RelapseWithinSameJudgeSetPeriodByCanon1344i3",
     "PriorPenalActionPrescriptionStatusByCanon1344i3", "PriorPenalActionNotPrescribedByCanon1344i3",
     "OriginalSuspendExpiatoryPenaltyByCanon1344i3", "RelapseRequiresPenaltyForBothOffensesByCanon1344i3",
     "OriginalOptionAvailableByCanon1344"],
    [_theorem, "canon1344i3_relapse_under_actual_suspension_and_unprescribed_prior_action",
     "canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty",
     "canon1344i3_no_actual_suspension_no_cumulative_relapse_duty"],
)

_APPLICATION_1345_1356 = {
    (1345, "main"): ("9d25162b76ea4cdd5c40c6e3a8c5bfc0781918ee4fc8b1ee625751d936e1cef8", "canon1345_1983_no_better_reform_finding_blocks_this_permission"),
    (1346, "main"): ("5cec0a512512aa3e06978bd23dce8a89c27942e144cfffa59a75c37eafa287de", "canon1346_1983_multiple_excessive_penalties_allow_equitable_moderation"),
    (1347, "p1"): ("6339e20397c5467e94b06b1ad12f2fe7a0598cbbe16703d9a56536f60e32e9ef", "canon1347p1_1983_warning_and_time_satisfy_censure_validity_requirement"),
    (1347, "p2"): ("d43dc2902bab4791a4a81a16b7faeaf7ca18de7aae7af03580b01aa09ddcc118", "canon1347p2_1983_repentance_and_reparation_or_promise_end_contumacy"),
    (1349, "main"): ("b0d364abc9ba6842769806f622fcef93458192945fd87adac33463503073ee1e", "canon1349_1983_graver_indeterminate_penalty_needs_whole_gravity"),
    (1350, "p1"): ("6642a55ed6735c07ea0231135f8d547cfaaf782d5e411fad2c1fef80a003c788", "canon1350p1_1983_nondismissal_penalty_protects_clerical_sustenance"),
    (1350, "p2"): ("d1fdb6289f3792ef317628edf429b387474feabadad44557f368af812fed2d0f", "canon1350p2_1983_need_creates_care_duty_without_assuming_provision"),
    (1351, "main"): ("a86d2a95021088996d73ff12a993d3cf0cdd393f44df2d5290df3cfaa4dfb100", "canon1351_1983_penalty_binds_everywhere_after_authority_ceases"),
    (1352, "p1"): ("0a3b0446a50f241be4721e275bd32f45ec945d0f295a36890913a0e37b01b0ad", "canon1352p1_1983_danger_of_death_suspends_sacrament_prohibition"),
    (1352, "p2"): ("89a264982ab2127816a6c0d7fd12afd50a07453ff9ad53d9b2d581b771611560", "canon1352p2_1983_undeclared_nonnotorious_penalty_suspends_only_for_risk"),
    (1354, "p1"): ("0adc5e92b4a783f13a0f22a590e042752080305c25d1c16f8f20ff4f85edd517", "canon1354p1_1983_dispensation_or_exemption_is_additional_remission_power"),
    (1354, "p2"): ("3af6bd8956c954d8c8444bdcb192603cb160cc09d55aadf751bb134d036bcb4e", "canon1354p2_1983_law_or_precept_can_grant_other_remission_power"),
    (1354, "p3"): ("17743ac7dbb4691fe68e8dcd4f0082a58a03d33256af81ad182a45d743528141", "canon1354p3_1983_reserved_remission_requires_strict_interpretation"),
    (1355, "p1"): ("4623e0f4797a8bf8be7bb47eae39cc1faefe328c2289a44f945b18c4ad136cfe", "canon1355p1_1983_only_imposed_or_declared_unreserved_law_penalty_uses_first_route"),
    (1355, "p1i1"): ("629137f40ddb4d99fff01b7246d6c1927db626ace3d03e50ab45d14766652c69", "canon1355p1i1_1983_promoting_ordinary_has_first_remission_route"),
    (1355, "p1i2"): ("4ece8376cea493a1c998935f50cce06ed75a8e49fb6c717e172648a7d9e3bd14", "canon1355p1i2_1983_local_ordinary_needs_presence_and_consultation"),
    (1355, "p2"): ("b173ab0d542e3d0c014d6a0a064ae2e6f7d79566fdffcd3e25cb888f7cbb1bce", "canon1355p2_1983_undeclared_automatic_law_penalty_has_three_routes"),
    (1356, "p1"): ("b376a4d847d7dd45636c73655ab18f80ad72782af685cab4843f4a5f72361a51", "canon1356p1_1983_apostolic_precept_excludes_both_listed_routes"),
    (1356, "p1i1"): ("4b04efa38fbe6d64e67ad1d69c3d38c57c21aff799f4215b98804c6bda7ccaee", "canon1356p1i1_1983_local_ordinary_requires_local_presence"),
    (1356, "p1i2"): ("29f758a0f1894e23218d69ea23f1f661fc9920dd296d9f004f7021582b1adf19", "canon1356p1i2_1983_promoting_ordinary_needs_imposed_or_declared_penalty"),
    (1356, "p2"): ("0c4f4c95b531facdc6e38e8a95ebbf32e246d51944a3174c6c391d0f054c5479", "canon1356p2_1983_no_author_consultation_needs_extraordinary_impossibility"),
}
_APPLICATION_1345_1356_MODELS = {
    1345: ["OriginalAbstentionCaseByCanon1345", "OriginalAbstentionGroundByCanon1345",
           "BetterReformFindingForThisOffenderByCanon1345", "OriginalMayAbstainByCanon1345"],
    1346: ["PenaltyAssignmentByCanon1346", "OffensePenaltyAggregationCaseByCanon1346", "ActualOffenseScopeByCanon1346",
           "FerendaeAccumulationScopeByCanon1346", "OriginalPenaltyAggregationByCanon1346",
           "OriginalModerationPowerByCanon1346", "OriginalModerationPermittedByCanon1346"],
    1347: ["CensureWarningCaseByCanon1347", "CensureValidityRequirementByCanon1347", "CensureContumacyCaseByCanon1347", "ContumacyDepartedByCanon1347p2"],
    1349: ["PenaltyDeterminationStatusByCanon1349", "IndeterminatePenaltyCandidateByCanon1349",
           "OriginalIndeterminateSelectionByCanon1349", "AbsoluteGravityReviewByCanon1349",
           "OriginalAbsoluteGravityReviewByCanon1349", "OriginalIndeterminateSelectionScreenByCanon1349"],
    1350: ["ClericalSustenanceCaseByCanon1350p1", "ClericalSustenanceMustBeProtectedByCanon1350p1", "DismissalCareCaseByCanon1350p2", "OriginalCareDutyByCanon1350p2"],
    1351: ["AuthorityRoleByCanon1351", "ExpressExceptionReviewByCanon1351", "ContinuingPenaltyByCanon1351",
           "PersonalPenaltyContinuityGroundByCanon1351", "PenaltyBindsAtLocationByCanon1351", "PenaltyContinuesByCanon1351",
           "OriginalContinuingPenaltyByCanon1351", "OriginalPenaltyStillBindsByCanon1351", "OriginalAuthorityRightEndedForPenaltyByCanon1351"],
    1352: ["SacramentalProhibitionActByCanon1352p1", "SacramentalReceptionProhibitionCaseByCanon1352p1",
           "SuspensionByDangerOfDeathByCanon1352p1", "PenaltyObservanceByCanon1352", "ObservanceDutySuspendedByCanon1352p2"],
    1354: ["PenalNormByCanon1354", "DispensationRemissionCaseByCanon1354p1", "PenalNormRemissionGrantByCanon1354p2", "ApostolicRemissionReservationByCanon1354p3", "ReservationRespectedByCanon1354p3"],
    1355: ["OriginalLawRemissionCaseByCanon1355", "OriginalLawRemissionRoleByCanon1355", "OriginalMayRemitLawPenaltyByCanon1355"],
    1356: ["OriginalPreceptRemissionCaseByCanon1356", "OriginalPreceptRemissionRoleByCanon1356", "OriginalMayRemitPreceptPenaltyByCanon1356", "OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2"],
}
for (_canon, _clause), (_hash, _theorem) in _APPLICATION_1345_1356.items():
    _HISTORICAL_DIRECT_BATCHES[(_canon, _clause)] = (
        _hash, _APPLICATION_1345_1356_MODELS[_canon], [_theorem])
_hash, _theorem = _APPLICATION_1345_1356[(1345, "main")]
_HISTORICAL_DIRECT_BATCHES[(1345, "main")] = (
    _hash, _APPLICATION_1345_1356_MODELS[1345],
    [_theorem, "canon1345_1983_each_listed_ground_allows_reform_based_abstention",
     "canon1345_1983_no_listed_ground_no_abstention_screen"])
_hash, _theorem = _APPLICATION_1345_1356[(1346, "main")]
_HISTORICAL_DIRECT_BATCHES[(1346, "main")] = (
    _hash, _APPLICATION_1345_1356_MODELS[1346],
    [_theorem, "canon1346_1983_wrong_mode_or_unrelated_penalty_no_this_moderation"])
_hash, _theorem = _APPLICATION_1345_1356[(1347, "p1")]
_HISTORICAL_DIRECT_BATCHES[(1347, "p1")] = (
    _hash, ["CensureWarningCaseByCanon1347", "CensureValidityRequirementByCanon1347"], [_theorem])
_hash, _theorem = _APPLICATION_1345_1356[(1347, "p2")]
_HISTORICAL_DIRECT_BATCHES[(1347, "p2")] = (
    _hash, ["CensureContumacyCaseByCanon1347", "ContumacyDepartedByCanon1347p2"], [_theorem])
_hash, _theorem = _APPLICATION_1345_1356[(1349, "main")]
_HISTORICAL_DIRECT_BATCHES[(1349, "main")] = (
    _hash, _APPLICATION_1345_1356_MODELS[1349],
    [_theorem, "canon1349_1983_perpetual_penalty_never_selected_on_this_route",
     "canon1349_1983_nonperpetual_ordinary_or_gravity_required_selection_meets_screen"])
_hash, _theorem = _APPLICATION_1345_1356[(1350, "p1")]
_HISTORICAL_DIRECT_BATCHES[(1350, "p1")] = (
    _hash, ["ClericalPenaltyKindByCanon1350", "ClericalSustenanceCaseByCanon1350p1",
            "ClericalSustenanceMustBeProtectedByCanon1350p1", "NecessaryMeansForDecentSustenancePreservedByCanon1350p1",
            "ClericalSustenanceSafeguardSatisfiedByCanon1350p1"],
    [_theorem, "canon1350p1_dismissal_is_outside_the_general_support_protection",
     "canon1350p1_no_required_means_may_be_lost_under_safeguard"])
_hash, _theorem = _APPLICATION_1345_1356[(1350, "p2")]
_HISTORICAL_DIRECT_BATCHES[(1350, "p2")] = (
    _hash, ["DismissalCareCaseByCanon1350p2", "OriginalCareDutyByCanon1350p2", "DismissalAssistanceKindByCanon1350p2",
            "DismissalAssistanceMethodByCanon1350p2", "DismissalCareProposalByCanon1350p2",
            "OriginalFeasibleCareMethodByCanon1350p2", "OriginalBestPossibleCareScreenByCanon1350p2"],
    [_theorem, "canon1350p2_1983_best_possible_care_proposal_meets_local_screen"])
_hash, _theorem = _APPLICATION_1345_1356[(1351, "main")]
_HISTORICAL_DIRECT_BATCHES[(1351, "main")] = (
    _hash, _APPLICATION_1345_1356_MODELS[1351],
    [_theorem, "canon1351_1983_authoritys_right_ending_does_not_end_penalty",
     "canon1351_express_legal_exception_blocks_continuity_rule"])
_hash, _theorem = _APPLICATION_1345_1356[(1352, "p1")]
_HISTORICAL_DIRECT_BATCHES[(1352, "p1")] = (
    _hash, ["SacramentalProhibitionActByCanon1352p1", "SacramentalReceptionProhibitionCaseByCanon1352p1",
            "SuspensionByDangerOfDeathByCanon1352p1"],
    [_theorem, "canon1352p1_no_current_danger_no_suspension_under_this_clause"])
_hash, _theorem = _APPLICATION_1345_1356[(1352, "p2")]
_HISTORICAL_DIRECT_BATCHES[(1352, "p2")] = (
    _hash, ["DeclarationReviewByCanon1352p2", "NotorietyReviewByCanon1352p2", "PenaltyObservanceByCanon1352",
            "UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2", "ObservanceDutySuspendedByCanon1352p2",
            "WholeObservanceDutySuspendedByCanon1352p2", "PartialObservanceDutySuspendedByCanon1352p2"],
    [_theorem, "canon1352p2_1983_whole_suspension_requires_every_component",
     "canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension"])
_hash, _theorem = _APPLICATION_1345_1356[(1354, "p1")]
_HISTORICAL_DIRECT_BATCHES[(1354, "p1")] = (
    _hash, ["PenalNormByCanon1354", "DispensationRemissionCaseByCanon1354p1",
            "DispensationOrExemptionPowerByCanon1354p1", "RemissionCompetenceByCanon1354p1"],
    [_theorem, "canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence"])
_hash, _theorem = _APPLICATION_1345_1356[(1354, "p2")]
_HISTORICAL_DIRECT_BATCHES[(1354, "p2")] = (
    _hash, ["PenalNormByCanon1354", "PenalNormRemissionGrantByCanon1354p2",
            "MayGrantRemissionPowerByCanon1354p2", "RemissionCompetenceByCanon1354p2"],
    [_theorem, "canon1354p2_1983_actual_grant_establishes_additional_competence",
     "canon1354p2_without_specific_law_or_precept_empowerment_no_competence"])
_hash, _theorem = _APPLICATION_1345_1356[(1354, "p3")]
_HISTORICAL_DIRECT_BATCHES[(1354, "p3")] = (
    _hash, ["ReservedRemissionRecipientByCanon1354p3", "ApostolicRemissionReservationByCanon1354p3",
            "StrictReservationInterpretationDutyByCanon1354p3", "ReservationRespectedByCanon1354p3"],
    [_theorem, "canon1354p3_1983_qualified_matching_strict_scope_respects_reservation",
     "canon1354p3_no_extra_case_under_respected_strict_interpretation"])
_common_1355 = ["LawPenaltyAttachmentStageByCanon1355", "ApostolicReservationStatusByCanon1355",
                "LawPenaltyRemissionCaseByCanon1355", "RemissionCaseByCanon1355"]
_earlier_1355 = [*_common_1355, "OriginalLawRemissionCaseByCanon1355", "OriginalLawRemissionRoleByCanon1355",
                 "OriginalMayRemitLawPenaltyByCanon1355"]
_participation_1355 = ["RemissionRelevantPenaltyActionByCanon1355p1i1", "RemissionOrdinaryParticipationReviewByCanon1355p1i1",
                       "PromotingOrdinaryForPenaltyByCanon1355p1i1", "DecreeingOrdinaryForPenaltyByCanon1355p1i1"]
_consultation_1355 = ["LocalOrdinaryConsultationReviewByCanon1355p1i2", "LocalOrdinaryWithConsultationByCanon1355p1i2"]
_undeclared_1355 = ["UndeclaredAutomaticLawPenaltyScopeByCanon1355p2", "UndeclaredRemissionRelationsByCanon1355p2",
                    "OrdinaryOfSubjectByCanon1355p2", "OrdinaryOfTerritoryOrOffenseByCanon1355p2",
                    "BishopInSacramentalConfessionByCanon1355p2"]
_HISTORICAL_DIRECT_BATCHES[(1355, "p1")] = (
    _APPLICATION_1345_1356[(1355, "p1")][0], [*_earlier_1355, "OriginalLawPenaltyScopeByCanon1355p1"],
    ["canon1355p1_1983_only_imposed_or_declared_unreserved_law_penalty_uses_first_route",
     "canon1355p1_1983_law_and_actual_stage_and_no_apostolic_reservation_establish_scope"])
_HISTORICAL_DIRECT_BATCHES[(1355, "p1i1")] = (
    _APPLICATION_1345_1356[(1355, "p1i1")][0], [*_earlier_1355, "OriginalLawPenaltyScopeByCanon1355p1", *_participation_1355],
    ["canon1355p1i1_1983_promoting_ordinary_has_first_remission_route",
     "canon1355p1i1_1983_decree_imposing_ordinary_has_separate_remission_route",
     "canon1355p1i1_1983_promoting_route_requires_that_ordinary_to_promote"])
_HISTORICAL_DIRECT_BATCHES[(1355, "p1i2")] = (
    _APPLICATION_1345_1356[(1355, "p1i2")][0], [*_earlier_1355, "OriginalLawPenaltyScopeByCanon1355p1",
      *_participation_1355, *_consultation_1355],
    ["canon1355p1i2_1983_local_ordinary_needs_presence_and_consultation"])
_HISTORICAL_DIRECT_BATCHES[(1355, "p2")] = (
    _APPLICATION_1345_1356[(1355, "p2")][0], [*_earlier_1355, *_undeclared_1355],
    ["canon1355p2_1983_undeclared_automatic_law_penalty_has_three_routes"])
_scope_1356 = ["PreceptIssuerReviewByCanon1356", "PreceptPenaltyScopeByCanon1356",
    "PreceptPenaltyAttachedForRemissionByCanon1356", "ParentPreceptPenaltyScopeByCanon1356p1"]
_local_1356 = ["LocalOrdinaryPresenceByCanon1356", "ActualLocalOrdinaryByCanon1356"]
_participation_1356 = ["RemissionOrdinaryParticipationReviewByCanon1355p1i1",
    "PromotingOrdinaryForIdentifiedPenalty", "DecreeingOrdinaryForIdentifiedPenalty",
    "OrdinaryParticipatedForPreceptPenaltyByCanon1356"]
_consultation_1356 = ["PreceptRemissionConsultationByCanon1356", "PriorConsultationForPreceptRemissionByCanon1356",
    "ExtraordinaryConsultationImpossibilityByCanon1356"]
_original_1356 = ["OriginalPreceptRemissionRoleByCanon1356", "OriginalPreceptRemissionCaseByCanon1356",
    "OriginalPreceptCompetenceByCanon1356p1", "OriginalMayRemitPreceptPenaltyByCanon1356",
    "OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2"]
_revised_1356 = ["PreceptRemissionRoleByCanon1356", "PreceptPenaltyRemissionByCanon1356",
    "CanRemitPreceptPenaltyByCanon1356p1", "RevisedPreceptAuthorityRoleByCanon1356",
    "RevisedPreceptCompetenceByCanon1356p1", "MayRemitPreceptPenaltyByCanon1356p1p2", "MayRemitByCanon1356Role"]
_HISTORICAL_DIRECT_BATCHES[(1356, "p1")] = (
    _APPLICATION_1345_1356[(1356,"p1")][0], [*_scope_1356, *_original_1356],
    ["canon1356p1_1983_actual_precept_penalty_and_nonapostolic_author_establish_scope",
     "canon1356p1_1983_apostolic_precept_excludes_both_listed_routes"])
_HISTORICAL_DIRECT_BATCHES[(1356, "p1i1")] = (
    _APPLICATION_1345_1356[(1356,"p1i1")][0], [*_scope_1356, *_original_1356, *_local_1356],
    ["canon1356p1i1_1983_local_ordinary_requires_local_presence"])
_HISTORICAL_DIRECT_BATCHES[(1356, "p1i2")] = (
    _APPLICATION_1345_1356[(1356,"p1i2")][0], [*_scope_1356, *_original_1356, *_participation_1356,
        "ImposedOrDeclaredPreceptPenaltyByCanon1356"],
    ["canon1356p1i2_1983_promoting_ordinary_needs_imposed_or_declared_penalty"])
_HISTORICAL_DIRECT_BATCHES[(1356, "p2")] = (
    _APPLICATION_1345_1356[(1356,"p2")][0], [*_scope_1356, *_original_1356, *_consultation_1356],
    ["canon1356p2_1983_no_author_consultation_needs_extraordinary_impossibility",
     "canon1356p2_1983_actual_author_consulted_before_remission",
     "canon1356p2_1983_extraordinary_circumstances_cause_impossibility"])

_confessional_1357 = ["ConfessionalCensureByCanon1357", "ConfessionalCensureCaseByCanon1357",
    "ConfessionalRemissionByCanon1357", "ConfessionalRemissionHardshipByCanon1357p1",
    "RemissionPermittedInConfessionByCanon1357p1"]
_confessional_1357_theorems = [
    "canon1357p1_undeclared_excommunication_with_faculty_and_hardship_permits_remission",
    "canon1357p1_undeclared_interdict_with_faculty_and_hardship_permits_remission",
    "canon1357p1_suspension_has_no_confessional_exception_route",
    "canon1357p1_declared_censure_cannot_use_undeclared_confessional_remission_route"]
_referral_1357 = ["ConfessionalRemissionByCanon1357", "ConfessionalReferralReviewByCanon1357",
    "ReferralRepairKindByCanon1357", "ActualConfessionalRemissionByCanon1357",
    "QualifiedRecipientForConfessionalRecourse", "QualifiedRecourseRecipientByCanon1357p2",
    "AnonymousConfessorRecourseByCanon1357p2", "TimelyIdentifiedConfessionalRecourse", "TimelyRecourseByCanon1357p2",
    "ReferralRepairRequiredByCanon1357p2", "ReferralBurdenByCanon1357p2",
    "ReferralObligationByCanon1357p2", "ReferralDutyByCanon1357p2"]
_referral_1357_theorems = ["canon1357p2_urgent_repair_extent_requires_imposition",
    "canon1357p2_anonymous_recourse_via_confessor_is_permitted",
    "canon1357p2_failure_to_refer_within_month_fails_referral_burden"]
_danger_1357 = ["Canon976RemittedCensureCaseByCanon1357p3", "RemittedImposedDeclaredOrReservedCensureByCanon1357p3",
    "SameRecourseObligationByCanon1357p3", "SameRecourseBurdenFulfilledByCanon1357p3",
    "TimelyIdentifiedConfessionalRecourse"]
_scope_1358 = ["CensureRemissionScopeByCanon1358", "CensureContumacyCaseByCanon1347",
    "ContumacyDepartedByCanon1347p2", "SameCensureContumacyDepartedByCanon1358p1",
    "QualifiedCensureRemitterByCanon1358"]
_REMISSION_1357_1366 = {
    (1357, "p1"): ("69a8e465a079b3de7f03714280283203bd83c223f4005b8646e99805e01acd7f", "canon1357p1_1983_only_undeclared_automatic_excommunication_or_interdict"),
    (1357, "p2"): ("dd9214df1d545f6e57be5fde70ea18952fef7f84268bb64ec8bdaed68b7669e3", "canon1357p2_1983_remission_creates_referral_duty"),
    (1357, "p3"): ("94d46244fb9dcf79a285876804bc8c0ec03aad16e6e2e73d0cd5979b442483d0", "canon1357p3_1983_recovery_creates_same_referral_duty"),
    (1358, "p1"): ("73212b30cd81b6ff280412cfabb176f3e3dbc984d7acdc47302da819d52c8e20", "canon1358p1_1983_departure_creates_non_denial_duty"),
    (1358, "p2"): ("3c88222a2b20544e2dfa562f9221f4158b55eb2d3992d78b3c60a6df3a087eed", "canon1358p2_1983_remitter_may_add_remedy_or_penance"),
    (1359, "main"): ("be6dc9443a975cfbaff094092382ee96cc8a9747cc573fcd2b217120e2182a93", "canon1359_1983_general_remission_excludes_bad_faith_omission"),
    (1360, "main"): ("25005126de247303cc1304a8b4ef2fcefee5bd910de875c1def61bbaca63affe", "canon1360_1983_grave_fear_extortion_invalidates_remission"),
    (1361, "p1"): ("e0d61391188c75c154153d4d4a6157daea1734e778e362064d38ee5d96884ba7", "canon1361p1_1983_absence_and_condition_are_independent_permissions"),
    (1361, "p2"): ("1ef1dbaebe043fa38b680a14be9c53eab321116117cacbeaa52da20dbc130a64", "canon1361p2_1983_external_forum_needs_writing_or_grave_cause"),
    (1361, "p3"): ("fb86e58551c70e8776dd5e9551739ad95f5bba14c7b01a53cc51f6e149927a7f", "canon1361p3_1983_disclosure_needs_reputation_or_scandal_reason"),
    (1362, "p1"): ("80377064a15cd6170e210ae65d00a63f9af27320bbbc5e12d232b814d3390de0", "canon1362p1_1983_general_action_has_three_year_term"),
    (1362, "p1i1"): ("62a64e0e073c45350acee6ee604b0bde1a32028ceff52337f19cb5212096049e", "canon1362p1i1_1983_reserved_offense_not_assigned_general_term"),
    (1362, "p1i2"): ("bcb9364c312386acd366bf1f92e0bc8fe32f8a105f597b79f391470d79005b9c", "canon1362p1i2_1983_four_listed_canons_have_five_year_term"),
    (1362, "p1i3"): ("5bd8a542288805f4a4f0a1e0743ddada432fcb27f87a1eefef233af2ba005cca", "canon1362p1i3_1983_particular_law_supplies_its_own_term"),
    (1362, "p2"): ("bc620a0cd013c2771884078affd492980c9c3bb629cb66cffe1b4f364d81657f", "canon1362p2_1983_permanent_or_habitual_clock_begins_at_cessation"),
    (1363, "p1"): ("8c64b3d9db0676dfa2d6fac1ce1b93dfccdedef08c469d1e708d7dd87a7c3f34", "canon1363p1_1983_unnotified_execution_after_original_term_extinguishes_action"),
    (1363, "p2"): ("a75774c1c1061ae50febc811060def47e93375bd0d31e1c4b6c4cfd1717ff892", "canon1363p2_1983_extra_judicial_decree_uses_same_execution_term"),
    (1364, "p1"): ("9f30be607de96111a203db9c2ecadf63a220f77d1f9655e13be29b7d34f8b629", "canon1364p1_1983_original_three_supplemental_penalty_families_are_clerical"),
    (1364, "p2"): ("ce91cc4d941c8d6ba3f415b6cd967f4d548fc0ffaceb004f97b1e4e3e1678023", "canon1364p2_1983_no_contumacy_or_grave_scandal_blocks_addition"),
    (1365, "main"): ("e62d69e839d30902207d544f2cd7894127d3816496b4c664a4a317f4558d1daa", "canon1365_1983_forbidden_sacred_communication_creates_just_penalty_duty"),
    (1366, "main"): ("4ca2ea1f809b13f954930fd20c89a32679c1823564b9911d8508d1997385b352", "canon1366_1983_parental_handover_creates_censure_or_just_penalty_duty"),
}
_REMISSION_1357_1366_MODELS = {
    1357: ["ConfessionalRemissionByCanon1357", "ReferralDutyByCanon1357p2", "OriginalCanon976RecoveryByCanon1357p3", "OriginalReferralDutyByCanon1357p3"],
    1358: ["OriginalCensureRemissionByCanon1358", "OriginalNonDenialDutyByCanon1358p1", "OriginalRemedyAdditionPermittedByCanon1358p2"],
    1359: ["MultiplePenaltyRemissionByCanon1359", "PenaltyRemittedByCanon1359"],
    1360: ["OriginalGraveFearRemissionByCanon1360", "OriginalRemissionInvalidByCanon1360"],
    1361: ["OriginalRemissionFormByCanon1361", "OriginalRecipientModePermittedByCanon1361p1", "OriginalExternalFormCompliesByCanon1361p2", "OriginalDisclosurePermittedByCanon1361p3"],
    1362: ["OriginalPrescriptionClassByCanon1362", "OriginalPrescriptionTermByCanon1362p1", "OriginalFiveYearOffenseByCanon1362p1i2", "StatutoryPrescriptionStartDayByCanon1362p2"],
    1363: ["OriginalExecutionLimitByCanon1363", "OriginalExecutionActionExtinguishedByCanon1363"],
    1364: ["OriginalFaithOffenseByCanon1364", "OriginalListedExpiatoryKindByCanon1336", "OriginalAutomaticExcommunicationByCanon1364p1", "OriginalAdditionalPenaltyPermittedByCanon1364p2"],
    1365: ["OriginalForbiddenSacredCommunicationByCanon1365", "OriginalJustPenaltyDutyByCanon1365"],
    1366: ["OriginalChildUpbringingOffenseByCanon1366", "OriginalCensureOrJustPenaltyDutyByCanon1366"],
}
for (_canon, _clause), (_hash, _theorem) in _REMISSION_1357_1366.items():
    _HISTORICAL_DIRECT_BATCHES[(_canon, _clause)] = (
        _hash, _REMISSION_1357_1366_MODELS[_canon], [_theorem])
_OFFENSES_1367_1385 = {
    (1367, "main"): ("c3c94e46cb4425bc5de421c68f5ff7442e827a3228e0763f3e1e0a585afba297", ["canon1367_1983_three_species_acts_trigger_reserved_automatic_excommunication", "canon1367_1983_cleric_may_receive_additional_penalty_including_dismissal"]),
    (1368, "main"): ("af85f98b8237188ce694c4913e9106ceb74457de4756d2854b7b4cf450d37940", ["canon1368_1983_perjury_before_ecclesiastical_authority_requires_just_penalty"]),
    (1369, "main"): ("4d1ce4387c05a37ffc09cf89280a5779ad31e1804511a89312e0ba7ce6b8f6a7", ["canon1369_1983_four_public_offense_forms_require_just_penalty"]),
    (1370, "p1"): ("82dd687bf5b686976c7e564aa37f71cab837858d0926be51e443528d999ff61e", ["canon1370p1_1983_pontiff_violence_triggers_reserved_excommunication", "canon1370p1_1983_cleric_additional_penalty_depends_on_pontiff_offense"]),
    (1370, "p2"): ("e3a79efd30079048851feee035da4d978577c0cbbfd989785e36a7c3632e49fa", ["canon1370p2_1983_episcopal_character_violence_with_automatic_conditions_triggers_interdict", "canon1370p2_1983_bishop_violence_triggers_interdict_and_cleric_suspension"]),
    (1370, "p3"): ("5910bc1f6d4ca08e6ecdd4544578ece3c3960d00155f5678815f29558efb0a00", ["canon1370p3_1983_cleric_or_religious_violence_needs_contempt_ground"]),
    (1371, "main"): ("8e7ad63fa9d87f5032c7d158009a4551181d995b637474be661c40d37559bf98", ["canon1371main_1983_each_named_case_has_just_penalty_route"]),
    (1371, "maini1"): ("b4fc21991d94302ce220929142a6d94c2ef936ee761c462157607b870448786c", ["canon1371i1_1983_unretracted_admonished_doctrine_requires_just_penalty"]),
    (1371, "maini2"): ("6a1dc05f14f2c58f89b4e3d64bb24adc92c99deb4e0ab1a5ec812b754ab5d517", ["canon1371i2_1983_persistent_disobedience_requires_just_penalty"]),
    (1372, "main"): ("5720b709870fcfb8c174b1d95e001df02454bfce94d86fcf6533ec80a2858ddc", ["canon1372_1983_appeal_against_pontifical_act_requires_censure"]),
    (1373, "main"): ("fd46a8b03ca1c1666af04b0a7630aa24ffea47b43e627d2b955dd59103a02127", ["canon1373_1983_hatred_or_disobedience_creates_interdict_or_just_penalty_duty", "canon1373_1983_unreviewed_scope_does_not_establish_hostility_route"]),
    (1374, "main"): ("fd45dd7e9a335f00549ffd8b918455bb59de489f23eaee6a033642a6a4f39785", ["canon1374_1983_member_just_penalty_route", "canon1374_1983_promoter_interdict_route", "canon1374_1983_member_and_promoter_have_distinct_penalty_routes"]),
    (1375, "main"): ("1db9ba60e54c65359b80dccdb8152bfe4b126b28889732db8f74e8959d42ba96", ["canon1375_1983_listed_interference_permits_just_penalty", "canon1375_1983_prior_exercise_must_precede_intimidation"]),
    (1376, "main"): ("c1a84157c5df3a621f82dd61d45b5254d5c05d8390ba830ddbba779b9c159438", ["canon1376_1983_profanation_of_sacred_thing_requires_just_penalty", "canon1376_1983_no_same_object_profanation_no_duty"]),
    (1377, "main"): ("150468ea412bb44fb38fce52e1743a0ecc812a6e66df4bb5732727474d132b96", ["canon1377_1983_unlicensed_alienation_requires_just_penalty", "canon1377_1983_no_missing_prescribed_licence_no_duty"]),
    (1378, "p1"): ("b266100b101b8d0c97a1af20c4ebb4d893642cd34b821c608173bfb90bcbf9f9", ["canon1378p1_1983_reviewed_c977_violation_triggers_reserved_excommunication"]),
    (1378, "p2"): ("986c01cf84f085b8d2327194773642295e7931b9c31347483cacb5253569f99d", ["canon1378p2_1983_listed_attempts_trigger_status_specific_automatic_penalty", "canon1378p2_1983_clerical_status_selects_suspension_over_interdict"]),
    (1378, "p2i1"): ("12117b2736cf9eb722f90069a252e36ba01b1ead22d2dc06fc9b23e11837c331", ["canon1378p2i1_1983_nonpriest_eucharistic_attempt_is_listed_offense"]),
    (1378, "p2i2"): ("5347f08ec0a4814088feebfca5dc2d7fff62bc259a81ce40a227a4eac0015c8d", ["canon1378p2i2_1983_incapacity_and_actual_conduct_outside_p1_is_listed_offense"]),
    (1378, "p3"): ("a4e24da8375eebf03011c358e8ae28f16f6f84588339828029c3607971955552", ["canon1378p3_1983_gravity_permits_additional_penalty_after_p2"]),
    (1379, "main"): ("86ac31a11792e741d3d2690daf97acb98e3d86c50218c0d5629be070784f0386", ["canon1379_1983_other_sacrament_simulation_requires_just_penalty"]),
    (1380, "main"): ("83ba31b9652d34171f93df001c0bdfc65df8478e1ec0673ee4415ba30e8285e6", ["canon1380_1983_simony_in_sacrament_requires_interdict_or_suspension"]),
    (1381, "p1"): ("e766ee8643a7327abecb836c8bbedbb1f4fe79340a2459f3757166bf780e3e44", ["canon1381p1_1983_office_usurpation_requires_just_penalty"]),
    (1381, "p2"): ("c36031a8cb74b90115740009c6502503900a4fea7b33e1eb649f9ec7e6df538c", ["canon1381p2_1983_illegitimate_retention_counts_as_usurpation"]),
    (1382, "main"): ("a61de3852ddf7c8022c7932d5702f8083b7288e7a06b0b0178e39965f655a367", ["canon1382_1983_unmandated_episcopal_consecration_triggers_reserved_excommunication"]),
    (1383, "main"): ("194799eab8ebcbe652ffed384eb199649346cd559691418fb08182d4310c9f92", ["canon1383_1983_bishop_has_one_year_prohibition", "canon1383_1983_recipient_has_automatic_received_order_suspension"]),
    (1384, "main"): ("dc305608e6d8846f1dd5234d656c8b8aa58d703e2b02ee4ae58caf68d9a984eb", ["canon1384_1983_other_illicit_sacred_ministry_permits_just_penalty"]),
    (1385, "main"): ("d81593c3ca117e45ae4270bd37a95a0166fa6ead1966771ad25d84502453110b", ["canon1385_1983_illegitimate_mass_stipend_profit_requires_censure_or_just_penalty"]),
}
_OFFENSES_1367_1385_MODELS = {
    1367: ["OriginalConsecratedSpeciesCaseByCanon1367", "OriginalReservedExcommunicationByCanon1367", "OriginalClericAdditionalPenaltyPermittedByCanon1367"],
    1368: ["OriginalPerjuryCaseByCanon1368", "OriginalJustPenaltyDutyByCanon1368"],
    1369: ["OriginalPublicOffenseByCanon1369", "OriginalJustPenaltyDutyByCanon1369"],
    1370: ["OriginalViolenceCaseByCanon1370", "OriginalPenaltyKindByCanon1370", "OriginalPenaltyByCanon1370", "OriginalAdditionalPenaltyPermittedByCanon1370p1"],
    1371: ["OriginalDisobedienceCaseByCanon1371", "OriginalJustPenaltyDutyByCanon1371"],
    1372: ["OriginalPontificalAppealByCanon1372", "AppealDestinationByCanon1366", "AppealAgainstPontificalActByCanon1366", "CensureTriggerByCanon1366", "OriginalCensureDutyByCanon1372", "OriginalCensureDutyFulfilledByCanon1372"],
    1373: ["OriginalIncitementScopeByCanon1373", "OriginalProvocationByCanon1373", "OriginalTargetByCanon1373", "OriginalIncitementAudienceScopeByCanon1373", "OriginalHostilityIncitementByCanon1373", "OriginalSubjectDisobedienceProvocationByCanon1373", "OriginalInterdictOrJustPenaltyDutyByCanon1373", "OriginalInterdictOrJustPenaltyDutyFulfilledByCanon1373"],
    1374: ["OriginalAntiChurchAssociationByCanon1374", "OriginalAssociationPenaltyKindByCanon1374", "OriginalAssociationMembershipOffenseByCanon1374", "OriginalAssociationPromotionOrDirectionOffenseByCanon1374", "OriginalAssociationPenaltyByCanon1374", "OriginalAssociationPenaltyDutiesFulfilledByCanon1374"],
    1375: ["OriginalLibertyCaseByCanon1375", "ElectionInterferenceCaseByCanon1372p1i2", "OriginalMinistryPowerOrGoodsImpedimentByCanon1375", "OriginalElectionFreedomImpedimentByCanon1375", "OriginalElectionParticipantIntimidationByCanon1375", "OriginalPriorMinistryOrPowerIntimidationByCanon1375", "OriginalLibertyInterferenceByCanon1375", "OriginalJustPenaltyPermittedByCanon1375", "OriginalPermittedJustPenaltyActuallyImposedByCanon1375"],
    1376: ["SacredObjectIdByCanon1369", "SacredObjectKindByCanon1369", "OriginalSacredThingProfanationByCanon1376", "OriginalSacredObjectProfanationOffenseByCanon1376", "OriginalJustPenaltyDutyByCanon1376", "OriginalJustPenaltyDutyFulfilledByCanon1376"],
    1377: ["GoodsIdByCanon1376", "OriginalAlienationByCanon1377", "OriginalMissingPrescribedLicenceByCanon1377", "OriginalUnlicensedAlienationOffenseByCanon1377", "OriginalJustPenaltyDutyByCanon1377", "OriginalJustPenaltyDutyFulfilledByCanon1377"],
    1378: ["OriginalSacramentalOffenseByCanon1378", "OriginalCanon1378PenaltyKind", "OriginalPenaltyByCanon1378"],
    1379: ["OriginalSacramentSimulationByCanon1379", "OriginalJustPenaltyDutyByCanon1379"],
    1380: ["OriginalSimonyByCanon1380", "OriginalInterdictOrSuspensionDutyByCanon1380"],
    1381: ["OriginalOfficeUsurpationCaseByCanon1381p1", "OriginalFunctionRetentionCaseByCanon1381p2"],
    1382: ["OriginalEpiscopalConsecrationByCanon1382", "OriginalReservedExcommunicationByCanon1382"],
    1383: ["OriginalOrdinationByCanon1383", "OriginalPenaltyByCanon1383"],
    1384: ["OriginalIllicitMinistryByCanon1384", "OriginalJustPenaltyPermittedByCanon1384"],
    1385: ["OriginalMassStipendProfitByCanon1385", "OriginalCensureOrJustPenaltyDutyByCanon1385"],
}
for (_canon, _clause), (_hash, _theorems) in _OFFENSES_1367_1385.items():
    _HISTORICAL_DIRECT_BATCHES[(_canon, _clause)] = (
        _hash, _OFFENSES_1367_1385_MODELS[_canon], _theorems)
_HISTORICAL_DIRECT_BATCHES[(1399, "main")] = (
    "e4fed5a89ad4221e82b80e9a9e978d125fce6b4dff976a5a70c0808a5fa43f60",
    ["OriginalGeneralExternalViolationByCanon1399", "OriginalPunishableByCanon1399"],
    ["canon1399_1983_special_gravity_and_urgent_scandal_need_are_cumulative",
     "canon1399_1983_missing_either_condition_blocks_residual_punishment"])
_HISTORICAL_DIRECT_BATCHES.update({
    (1386, "main"): ("de18e62fef64a0f623d46f337284df6aa658696f2dc68f63282bf0cdd2a6ef43",
        ["OriginalEcclesiasticalBriberyByCanon1386", "OriginalBriberyOfferByCanon1386",
         "OriginalBriberyAcceptanceByCanon1386", "OriginalBriberyConsequenceByCanon1386"],
        ["canon1386_1983_illicit_office_gift_or_promise_has_penalty_route",
         "canon1386_1983_acceptance_of_such_gift_or_promise_has_penalty_route"]),
    (1387, "main"): ("636b4e689481205d7bbadf4b08461f23c008317e09330225d42eff4c741f8064",
        ["OriginalConfessionalSolicitationByCanon1387", "OriginalSolicitationOffenseByCanon1387",
         "OriginalSolicitationPenaltyKindByCanon1387", "OriginalSolicitationGravityAssessmentByCanon1387",
         "OriginalSolicitationPenaltyConsequenceByCanon1387",
         "OriginalSolicitationDismissalConsequenceByCanon1387"],
        ["canon1387_1983_solicitation_has_gravity_selected_penalty_route",
         "canon1387_1983_graver_solicitation_case_requires_clerical_dismissal"]),
    (1388, "p1"): ("0d928166cb2f52acfc77071c109d274daa57d7bcf98fe37cb5dffc4e5e9b1af9",
        ["OriginalConfessionalSealOffenseByCanon1388", "OriginalDirectSealViolationByCanon1388p1",
         "OriginalIndirectSealViolationByCanon1388p1", "OriginalSealPenaltyKindByCanon1388p1",
         "OriginalSealConsequenceByCanon1388p1"],
        ["canon1388p1_1983_direct_seal_violation_has_reserved_excommunication_route",
         "canon1388p1_1983_indirect_seal_violation_has_gravity_based_penalty_route"]),
    (1388, "p2"): ("de76bbd7a5c0301bcb6a035af02104e805f7f3ba03fa0e13322f0e7063b474e3",
        ["OriginalConfessionalSealOffenseByCanon1388", "OriginalSecretViolationByCanon1388p2",
         "OriginalSecretViolationPenaltyKindByCanon1388p2",
         "OriginalSecretViolationConsequenceByCanon1388p2"],
        ["canon1388p2_1983_secret_violation_has_just_penalty_route",
         "canon1388p2_1983_secret_violation_allows_excommunication_or_other_just_penalty"]),
    (1389, "p1"): ("4aa1c080f7a3c91ea046a24183264f83d2bc06115e6f02c8c53473ead677f9d7",
        ["OriginalPowerAbuseByCanon1389p1", "OriginalAdditionalPenaltyAvailableByCanon1389p1",
         "OriginalOfficeDeprivationAvailableByCanon1389p1"],
        ["canon1389p1_1983_unprovided_power_abuse_allows_gravity_based_penalty",
         "canon1389p1_1983_office_deprivation_is_within_available_penalties"]),
    (1389, "p2"): ("b9c444fdce9acab7ff1ec067e7fb8793a53e6ed1d0097d88615e05339025a738",
        ["OriginalCulpableNegligenceByCanon1389p2", "OriginalJustPenaltyRequiredByCanon1389p2"],
        ["canon1389p2_1983_negligent_illicit_harmful_act_requires_just_penalty"]),
})
_HISTORICAL_DIRECT_BATCHES.update({
    (1390, "p1"): ("92bed637667a17005b348e24777c49447eae5119a09b870e18b342651e80804e",
        ["CalumniousReportByCanon1390"], ["canon1390p1_1983_trigger_exactly_false_confessor_report"]),
    (1390, "p2"): ("ce2d271dd9dc75234ea18d0ec2db2e3af3f6213f521f952b0c2dc680c1d408c2",
        ["CalumniousReportByCanon1390"], ["canon1390p2_1983_other_calumny_exactly_report_or_unlawful_good_name_injury"]),
    (1390, "p3"): ("e8ec30f4ff6ecbcaf4f22f0563d404547bd8b598cd1d68b16f9ef7698036442c",
        ["CalumniousReportByCanon1390"], ["canon1390p3_1983_satisfaction_requirement_is_independent_input"]),
    (1391, "main"): ("362b078af9cc0400402bf23dd21eb416c04371ce5dad68deff8ed710f465fdd1",
        ["EcclesiasticalDocumentOffenseByCanon1391"], ["canon1391_1983_public_document_offense_requires_public_document_and_listed_act"]),
    (1391, "maini1"): ("9c57ad2f65c6052459ba731c15d9abe343cb245342a5f7217ad405964ef6ec81",
        ["EcclesiasticalDocumentOffenseByCanon1391"], ["canon1391_1983_public_document_offense_requires_public_document_and_listed_act"]),
    (1391, "maini2"): ("73975987ecc088aefc13ab9fa8f48c1194e7790161d65e7d516e97d6722db60b",
        ["EcclesiasticalDocumentOffenseByCanon1391"], ["canon1391i2_1983_false_document_route_requires_ecclesiastical_matter"]),
    (1391, "maini3"): ("ba15a2263d07349a802971c60d2115f9ffaedce3e71791417ed13d01ea30f801",
        ["EcclesiasticalDocumentOffenseByCanon1391"], ["canon1391i3_1983_false_assertion_route_requires_public_ecclesial_document"]),
    (1392, "main"): ("907d9db05fd2adfa8d0eb1422a5dd301936a591889bfbd38a23c894d778a054f",
        ["OriginalClericalCommerceByCanon1392", "OriginalCommerceOffenseByCanon1392",
         "OriginalCommerceConsequenceByCanon1392"],
        ["canon1392_1983_prohibited_clerical_commerce_has_gravity_based_penalty_route"]),
    (1393, "main"): ("217699c2a77c91956c5a038dd7174b6ba5d5ddbde278f3e480bd13c57c4de540",
        ["EcclesialEconomicOffenseByCanon1393"], ["canon1393_1983_economic_offense_routes_preserve_distinct_activity_and_harm_conditions"]),
    (1394, "p1"): ("9a7d3fb6901aaae7bdf7d1dc63b8fc90180e65aad10568282eec484e9b31eac0",
        ["AttemptedMarriageByCanon1394"], ["canon1394p1_1983_clerical_attempt_requires_status_attempt_and_reviewed_effects"]),
    (1394, "p2"): ("afa7ed67bb94265b09b49189f91e4b1e7506bec0eb893574c6b69a26fc88705a",
        ["AttemptedMarriageByCanon1394"], ["canon1394p2_1983_nonclerical_perpetual_religious_route_keeps_status_distinct"]),
    (1395, "p1"): ("9d6eb0aadf7ab96dab2a57c88b48c0e7f12193b6e8814c65e551513262dd93d5",
        ["ClericalSexualOffenseByCanon1395"], ["canon1395p1_1983_suspension_trigger_requires_clerical_status_and_specified_conduct"]),
    (1395, "p2"): ("c203aecad19ed142e850630b02f20d6352771cdf17793b183493d1c66f06c4cb",
        ["ClericalSexualOffenseByCanon1395"], ["canon1395p2_1983_public_offense_route_requires_clerical_status",
         "canon1395p3_1983_coercion_threat_or_abuse_route_requires_clerical_status"]),
    (1396, "main"): ("1e9a655cdf23e376d947c103d6529c01953b6522583645e904e007f790b35a60",
        ["ResidenceViolationByCanon1396", "OriginalJustPenaltyDutyByCanon1396"],
        ["canon1396_1983_grave_official_residence_violation_generates_penalty_duty"]),
    (1397, "main"): ("ac7b391efc1bba47d10b5b5ebf80258d826e3e39ee70f52a6bc8b9520d3fff65",
        ["Canon1397ViolentOffenseAssessment", "OriginalViolencePenaltyDutyByCanon1397",
         "OriginalProtectedVictimPenaltyDutyByCanon1397", "OriginalClericalDismissalDutyByCanon1397"],
        ["canon1397_1983_established_violence_generates_penalty_duty",
         "canon1397_1983_homicide_against_protected_person_generates_cross_referenced_penalty_duty",
         "canon1397_1983_grave_clerical_offense_generates_dismissal_duty"]),
    (1398, "main"): ("6a2daa6ac7ecb26268bbe132d09e1b067129c2ed373393f4614bd91c8867afe4",
        ["ProtectedPersonOffenseByCanon1398", "OriginalProtectedPersonPenaltyDutyByCanon1398p1",
         "OriginalAdditionalPenaltyDutyByCanon1398p2"],
        ["canon1398_1983_protected_person_offense_generates_penalty_duty",
         "canon1398_1983_grave_extended_case_generates_additional_penalty_duty"]),
})
_HISTORICAL_DIRECT_BATCHES[(1357, "p1")] = (
    _REMISSION_1357_1366[(1357,"p1")][0], _confessional_1357,
    ["canon1357p1_1983_only_undeclared_automatic_excommunication_or_interdict", *_confessional_1357_theorems])
_HISTORICAL_DIRECT_BATCHES[(1357, "p2")] = (
    _REMISSION_1357_1366[(1357,"p2")][0], _referral_1357,
    ["canon1357p2_1983_remission_creates_referral_duty", *_referral_1357_theorems])
_HISTORICAL_DIRECT_BATCHES[(1357, "p3")] = (
    _REMISSION_1357_1366[(1357,"p3")][0],
    [*_danger_1357, "OriginalCanon976RecoveryByCanon1357p3", "OriginalRecoveryAfterRemissionByCanon1357p3",
     "OriginalReferralDutyByCanon1357p3", "OriginalReferralBurdenAfterRecoveryByCanon1357p3",
     "OriginalSameRecourseObligationByCanon1357p3"],
    ["canon1357p3_1983_recovery_creates_same_referral_duty"])
_HISTORICAL_DIRECT_BATCHES[(1358, "p1")] = (
    _REMISSION_1357_1366[(1358,"p1")][0],
    [*_scope_1358, "OriginalCensureRemissionByCanon1358", "OriginalCensureRemissionEligibleByCanon1358p1",
     "OriginalNonDenialDutyByCanon1358p1"],
    ["canon1358p1_1983_departure_creates_non_denial_duty",
     "canon1358p1_1983_mismatched_contumacy_cannot_establish_remission_condition"])
# Batch 007: independently audited original provisions, with exact clause-specific models.
_scope_remission1358p2 = ["CensureRemissionAccompanimentByCanon1358p2", "ActualCensureRemitterByCanon1358p2",
    "AccompanyingMeasureByCanon1358p2", "AccompanyingMeasureConditionByCanon1358p2", "AccompanyingMeasurePermittedByCanon1358p2"]
_scope_remission1359 = ["MultiplePenaltyRemissionByCanon1359", "SeveralPenaltiesHeldByCanon1359",
    "RemissionScopeReviewByCanon1359", "PenaltyConcealmentReviewByCanon1359",
    "PenaltyWithinRemissionScopeByCanon1359", "PenaltyRemittedByCanon1359"]
_scope_remission1360 = ["PurportedPenaltyRemissionByCanon1360", "ActualPurportedRemissionByCanon1360",
    "GraveFearExtortionReviewByCanon1360", "RemissionExtortedByGraveFearByCanon1360"]
_scope_remission1361p1 = ["ProposedPenaltyRemissionByCanon1361", "QualifiedProposedRemissionByCanon1361",
    "RecipientModeReviewByCanon1361p1", "RemissionRecipientModeByCanon1361p1", "RecipientModePermittedByCanon1361p1"]
_scope_remission1361p2 = ["ProposedPenaltyRemissionByCanon1361", "RemissionForumReviewByCanon1361p2",
    "RemissionWritingReviewByCanon1361p2", "ExternalRemissionFormReviewByCanon1361p2",
    "WritingRequiredByCanon1361p2", "RemissionFormConditionSatisfiedByCanon1361p2"]
_scope_remission1361p3 = ["ProposedPenaltyRemissionByCanon1361", "ConfidentialMatterByCanon1361p3",
    "RemissionDisclosureReviewByCanon1361p3", "CoveredConfidentialMatterByCanon1361p3",
    "DisclosureExceptionAvailableByCanon1361p3", "ActualReviewedDisclosureByCanon1361p3",
    "ConfidentialityRequiredByCanon1361p3", "DisclosureWithinExceptionByCanon1361p3",
    "ConfidentialityConditionSatisfiedByCanon1361p3"]
_scope_prescription1362 = ["CriminalActionPrescriptionCaseByCanon1362", "PrescriptionTermByCanon1362",
    "PrescriptionCompletionReviewByCanon1362", "PrescriptionTermElapsedByCanon1362", "PrescriptionExceptionReviewStatusByCanon1362"]
_scope_start1362p2 = ["OffensePatternReviewByCanon1362p2", "PrescriptionStartDayReviewByCanon1362p2",
    "StatutoryPrescriptionStartDayByCanon1362p2"]
_scope_execution1363 = ["ExecutionPrescriptionSourceTrackByCanon1363", "ExecutionPrescriptionCaseByCanon1363",
    "ExecutionPrescriptionTimeReviewByCanon1363", "ExecutionPeriodElapsedByCanon1363"]
_scope_judicial1363 = ["JudicialExecutionReviewByCanon1363p1", "JudicialExecutionScopeByCanon1363p1",
    "TimelyJudicialExecutionNotificationByCanon1363p1", "NoTimelyJudicialExecutionNotificationByCanon1363p1"]
_scope_extra1363 = ["ExtrajudicialExecutionReviewByCanon1363p2", "ExtrajudicialExecutionScopeByCanon1363p2",
    "TimelyExtrajudicialExecutionNotificationByCanon1363p2", "NoTimelyExtrajudicialExecutionNotificationByCanon1363p2"]
_scope_faith1364 = ["FaithOffenseCaseByCanon1364", "FaithOffenseKindByCanon1364", "FaithOffenseSourceTrackByCanon1364",
    "EstablishedFaithOffenseByCanon1364p1", "AutomaticExcommunicationScopeByCanon1364p1",
    "ConcurrentOfficeRemovalPreservedByCanon1364p1"]
_scope_additional1364 = ["AdditionalFaithPenaltyReviewByCanon1364p2", "AdditionalFaithPenaltyKindByCanon1364p2",
    "AdditionalFaithPenaltyScopeByCanon1364p2"]
_scope_child_handover = ["ChildHandoverOffenseCase", "ChildHandoverPurpose", "ChildHandoverPenaltySourceTrack",
    "ChildHandoverPenaltyDuty", "ChildHandoverPenaltyDutyFulfilled"]
_scope_public_expression = ["PublicReligiousOffenseCase", "PublicReligiousOffenseMedium",
    "PublicReligiousOffenseForm", "ReligionOrChurchOffenseTarget", "PublicReligiousOffenseSourceTrack",
    "PublicReligiousOffensePenaltyDuty", "PublicReligiousOffensePenaltyDutyFulfilled"]
_ORIGINAL_BATCH007_MODELS = {
    (1358, "p2"): ([*_scope_remission1358p2, "OriginalRemedyAdditionPermittedByCanon1358p2"],
        ["canon1358p2_1983_remitter_may_add_remedy_or_penance", "canon1358p2_1983_competence_without_actual_remission_does_not_establish_route"]),
    (1359, "main"): (_scope_remission1359, ["canon1359_1983_general_remission_excludes_bad_faith_omission",
        "canon1359_explicit_remission_does_not_remit_unlisted_penalty", "canon1359_general_remission_includes_held_penalty_not_bad_faith_concealed",
        "canon1359_particular_remission_includes_same_held_expressly_named_penalty"]),
    (1360, "main"): ([*_scope_remission1360, "OriginalGraveFearRemissionByCanon1360", "OriginalRemissionInvalidByCanon1360"],
        ["canon1360_1983_grave_fear_extortion_invalidates_remission"]),
    (1361, "p1"): ([*_scope_remission1361p1, "OriginalRemissionFormByCanon1361", "OriginalRecipientModePermittedByCanon1361p1"],
        ["canon1361p1_1983_absence_and_condition_are_independent_permissions"]),
    (1361, "p2"): ([*_scope_remission1361p2, "OriginalRemissionFormByCanon1361", "OriginalExternalFormCompliesByCanon1361p2"],
        ["canon1361p2_1983_external_forum_needs_writing_or_grave_cause", "canon1361p2_1983_external_writing_establishes_form_condition",
         "canon1361p2_1983_grave_cause_recommending_other_form_is_exception"]),
    (1361, "p3"): ([*_scope_remission1361p3, "OriginalRemissionFormByCanon1361", "OriginalDisclosurePermittedByCanon1361p3",
        "OriginalConfidentialityCompliedWithByCanon1361p3"], ["canon1361p3_1983_disclosure_needs_reputation_or_scandal_reason",
        "canon1361p3_1983_covered_actual_disclosure_without_exception_fails_confidentiality",
        "canon1361p3_1983_covered_matter_disclosure_allowed_with_qualified_exception"]),
    (1362, "p1"): ([*_scope_prescription1362, "OriginalGeneralPrescriptionCaseByCanon1362p1", "OriginalPrescriptionExceptionByCanon1362p1",
        "OriginalGeneralPrescriptionRouteByCanon1362p1", "OriginalPrescriptionTermElapsedByCanon1362",
        "OriginalGeneralCriminalActionExtinguishedByCanon1362p1"], ["canon1362p1_1983_general_action_has_three_year_term",
        "canon1362p1_1983_any_applicable_exception_excludes_general_route"]),
    (1362, "p1i1"): ([*_scope_prescription1362, "OriginalGeneralPrescriptionCaseByCanon1362p1", "OriginalReservedActionByCanon1362p1i1"],
        ["canon1362p1i1_1983_reserved_offense_not_assigned_general_term"]),
    (1362, "p1i2"): ([*_scope_prescription1362, "OriginalGeneralPrescriptionCaseByCanon1362p1",
        "OriginalFiveYearOffenseByCanon1362p1i2", "OriginalListedFiveYearRouteByCanon1362p1i2",
        "OriginalListedFiveYearCriminalActionExtinguishedByCanon1362p1i2"], ["canon1362p1i2_1983_four_listed_canons_have_five_year_term",
        "canon1362p1i2_1983_actual_listed_offense_excludes_general_even_if_label_inconsistent",
        "canon1362p1i2_1983_nonreserved_listed_action_extinguished_after_five_year_term"]),
    (1362, "p1i3"): ([*_scope_prescription1362, "ParticularPrescriptionTermReviewByCanon1362p1i3",
        "QualifyingParticularPrescriptionTermByCanon1362p1i3", "OriginalParticularTermRouteByCanon1362p1i3",
        "OriginalParticularTermCriminalActionExtinguishedByCanon1362p1i3"], ["canon1362p1i3_1983_particular_law_supplies_its_own_term",
        "canon1362p1i3_1983_actual_particular_term_excludes_general_even_if_label_inconsistent",
        "canon1362p1i3_1983_nonreserved_action_extinguished_after_particular_term"]),
    (1362, "p2"): ([*_scope_prescription1362, *_scope_start1362p2, "OriginalPrescriptionStartEstablishedByCanon1362p2"],
        ["canon1362p2_1983_permanent_or_habitual_clock_begins_at_cessation", "canon1362p2_1983_noncontinuing_offense_clock_begins_at_commission_day",
        "canon1362p2_1983_continuing_offense_without_cessation_has_no_established_start"]),
    (1363, "p1"): ([*_scope_execution1363, *_scope_judicial1363, "OriginalExecutionLimitByCanon1363",
        "OriginalExecutionActionExtinguishedByCanon1363"], ["canon1363p1_1983_unnotified_execution_after_original_term_extinguishes_action",
        "canon1363p1_1983_timely_same_sentence_execution_notice_excludes_judicial_expiry"]),
    (1363, "p2"): ([*_scope_execution1363, *_scope_extra1363, "OriginalExecutionLimitByCanon1363",
        "OriginalExecutionActionExtinguishedByCanon1363"], ["canon1363p2_1983_extra_judicial_decree_uses_same_execution_term"]),
    (1364, "p1"): ([*_scope_faith1364, "OriginalFaithOffenseByCanon1364", "OriginalListedExpiatoryKindByCanon1336",
        "OriginalAutomaticExcommunicationByCanon1364p1", "OriginalSupplementalPenaltyPermittedByCanon1364p1"],
        ["canon1364p1_1983_established_faith_offense_and_automatic_conditions_incurs_excommunication",
         "canon1364p1_1983_original_three_supplemental_penalty_families_are_clerical"]),
    (1364, "p2"): ([*_scope_additional1364, "OriginalFaithOffenseByCanon1364", "OriginalAdditionalPenaltyPermittedByCanon1364p2"],
        ["canon1364p2_1983_no_contumacy_or_grave_scandal_blocks_addition", "canon1364p2_1983_qualified_defiant_or_scandalous_faith_offense_permits_addition"]),
    (1365, "main"): (["OriginalForbiddenSacredCommunicationByCanon1365", "OriginalJustPenaltyDutyByCanon1365", "OriginalJustPenaltyDutyFulfilledByCanon1365"],
        ["canon1365_1983_forbidden_sacred_communication_creates_just_penalty_duty"]),
    (1366, "main"): ([*_scope_child_handover, "OriginalChildUpbringingOffenseByCanon1366", "OriginalCensureOrJustPenaltyDutyByCanon1366"],
        ["canon1366_1983_parental_handover_creates_censure_or_just_penalty_duty"]),
    (1367, "main"): (["ConsecratedSpeciesIdByCanon1367", "SupplementalSpeciesPenaltyKindByCanon1367",
        "OriginalConsecratedSpeciesCaseByCanon1367", "OriginalAbicereScopeByCanon1367", "OriginalConsecratedSpeciesOffenseByCanon1367",
        "OriginalReservedExcommunicationByCanon1367", "OriginalClericAdditionalPenaltyPermittedByCanon1367"],
        ["canon1367_1983_three_species_acts_trigger_reserved_automatic_excommunication", "canon1367_1983_cleric_may_receive_additional_penalty_including_dismissal"]),
}
_ORIGINAL_BATCH007_MODELS[(1368, "main")] = (
    ["OriginalPerjuryCaseByCanon1368", "OriginalPerjuryStatementKindByCanon1368", "OriginalJustPenaltyDutyByCanon1368",
     "OriginalJustPenaltyDutyFulfilledByCanon1368"], ["canon1368_1983_perjury_before_ecclesiastical_authority_requires_just_penalty"])
_ORIGINAL_BATCH007_MODELS[(1369, "main")] = (
    [*_scope_public_expression, "OriginalPublicOffenseByCanon1369", "OriginalJustPenaltyDutyByCanon1369"],
    ["canon1369_1983_four_public_offense_forms_require_just_penalty"])
_scope_violence1370 = ["ViolenceSourceTrackByCanon1370", "ScopedViolenceCaseByCanon1370", "Canon1370Effect"]
_scope_pontiff1370p1 = [*_scope_violence1370, "AdditionalViolencePenaltyKindByCanon1370p1",
    "AdditionalPontiffViolencePenaltyByCanon1370p1", "PontiffViolenceOffenseByCanon1370p1",
    "PontiffViolenceReservedExcommunicationByCanon1370p1", "PontiffViolenceAdditionalPenaltyPermittedByCanon1370p1"]
_scope_episcopal1370p2 = [*_scope_violence1370, "EpiscopalCharacterViolenceOffenseByCanon1370p2",
    "EpiscopalCharacterViolenceInterdictByCanon1370p2", "EpiscopalCharacterViolenceSuspensionByCanon1370p2"]
_scope_contempt1370p3 = [*_scope_violence1370, "EcclesialContemptTargetByCanon1370p3", "ContemptViolenceReviewByCanon1370p3",
    "ContemptViolenceTargetAvailableByCanon1370p3", "ContemptViolenceJustPenaltyByCanon1370p3",
    "ContemptViolencePenaltyDutyFulfilledByCanon1370p3"]
_ORIGINAL_BATCH007_MODELS.update({
    (1370, "p1"): ([*_scope_pontiff1370p1, "OriginalViolenceCaseByCanon1370", "OriginalPenaltyKindByCanon1370",
        "OriginalPenaltyByCanon1370", "OriginalAdditionalPenaltyPermittedByCanon1370p1"],
        ["canon1370p1_1983_pontiff_violence_triggers_reserved_excommunication", "canon1370p1_1983_cleric_additional_penalty_depends_on_pontiff_offense"]),
    (1370, "p2"): ([*_scope_episcopal1370p2, "OriginalViolenceCaseByCanon1370", "OriginalPenaltyKindByCanon1370", "OriginalPenaltyByCanon1370"],
        ["canon1370p2_1983_episcopal_character_violence_with_automatic_conditions_triggers_interdict",
        "canon1370p2_1983_bishop_violence_triggers_interdict_and_cleric_suspension"]),
    (1370, "p3"): ([*_scope_contempt1370p3, "OriginalViolenceCaseByCanon1370", "OriginalPenaltyKindByCanon1370", "OriginalPenaltyByCanon1370"],
        ["canon1370p3_1983_cleric_or_religious_violence_needs_contempt_ground"]),
    (1371, "main"): (["OriginalDisobedienceCaseByCanon1371", "OriginalJustPenaltyDutyByCanon1371", "OriginalJustPenaltyDutyFulfilledByCanon1371"],
        ["canon1371main_1983_each_named_case_has_just_penalty_route"]),
})
_scope_original_doctrine1371 = ["TeachingOffenseAssessmentByCanon1365", "Canon1365DoctrineCategory",
    "DoctrineAdmonishingAuthorityByCanon1365", "DoctrineConductByCanon1365", "UnretractedAfterAdmonitionByCanon1365",
    "OriginalDoctrineOffenseByCanon1371i1"]
_ORIGINAL_BATCH007_MODELS[(1371, "main")] = (
    ["OriginalDisobedienceCaseByCanon1371", "OriginalDisobedienceOffenseByCanon1371", "OriginalDoctrineOffenseByCanon1371i1",
     "OriginalJustPenaltyDutyByCanon1371", "OriginalJustPenaltyDutyFulfilledByCanon1371"],
    ["canon1371main_1983_each_named_case_has_just_penalty_route"])
_ORIGINAL_BATCH007_MODELS[(1371, "maini1")] = (
    [*_scope_original_doctrine1371, "OriginalDisobedienceCaseByCanon1371", "OriginalDisobedienceOffenseByCanon1371",
     "OriginalJustPenaltyDutyByCanon1371", "OriginalJustPenaltyDutyFulfilledByCanon1371"],
    ["canon1371i1_1983_unretracted_admonished_doctrine_requires_just_penalty"])
_scope_warned_disobedience1371 = ["WarnedDisobedienceCaseByCanon1371", "DisobedienceDirectiveAuthorityByCanon1371",
    "DisobedienceDirectiveKindByCanon1371", "DisobedienceSourceTrackByCanon1371", "SameWarnedDisobedienceByCanon1371",
    "HistoricalOtherWarnedDisobedienceByCanon1371i2", "OriginalWarnedDisobedienceByCanon1371i2"]
_ORIGINAL_BATCH007_MODELS[(1371, "main")] = (
    ["OriginalDisobedienceCaseByCanon1371", "OriginalDisobedienceOffenseByCanon1371", "OriginalDoctrineOffenseByCanon1371i1",
     *_scope_warned_disobedience1371, "OriginalJustPenaltyDutyByCanon1371", "OriginalJustPenaltyDutyFulfilledByCanon1371"],
    ["canon1371main_1983_each_named_case_has_just_penalty_route"])
_ORIGINAL_BATCH007_MODELS[(1371, "maini2")] = (
    [*_scope_warned_disobedience1371, "OriginalDisobedienceCaseByCanon1371", "OriginalDisobedienceOffenseByCanon1371",
     "OriginalJustPenaltyDutyByCanon1371", "OriginalJustPenaltyDutyFulfilledByCanon1371"],
    ["canon1371i2_1983_persistent_disobedience_requires_just_penalty"])
_ORIGINAL_BATCH007_MODELS[(1378, "p1")] = (
    ["OriginalPriestAbsolutionByCanon1378p1", "OriginalCanon977OffenseByCanon1378p1",
     "OriginalReservedLataeExcommunicationByCanon1378p1"],
    ["canon1378p1_1983_reviewed_c977_violation_triggers_reserved_excommunication",
     "canon1378p1_1983_danger_of_death_excludes_c977_route",
     "canon1378p1_1983_known_general_exclusion_blocks_automatic_route"])
_ORIGINAL_BATCH007_MODELS[(1378, "p2")] = (
    ["OriginalSacramentalActByCanon1378", "OriginalSacramentalOffenseByCanon1378",
     "OriginalCanon1378PenaltyKind", "OriginalPenaltyByCanon1378", "OriginalAutomaticCensureByCanon1378p2",
     "OriginalAutomaticCensureCaseByCanon1378p2", "OriginalCensureStatusGroundByCanon1378p2",
     "OriginalAutomaticCensureRouteByCanon1378p2"],
    ["canon1378p2_1983_listed_attempts_trigger_status_specific_automatic_penalty",
     "canon1378p2_1983_clerical_status_selects_suspension_over_interdict"])
_ORIGINAL_BATCH007_MODELS[(1378, "p2i1")] = (
    ["OriginalSacramentalOffenseByCanon1378", "OriginalNonpriestEucharisticAttemptByCanon1378p2i1",
     "OriginalCanon1378PenaltyKind", "OriginalPenaltyByCanon1378"],
    ["canon1378p2i1_1983_nonpriest_eucharistic_attempt_is_listed_offense",
     "canon1378p2i1_1983_actual_priesthood_excludes_nonpriest_attempt_route"])
_ORIGINAL_BATCH007_MODELS[(1378, "p2i2")] = (
    ["OriginalSacramentalOffenseByCanon1378", "OriginalSacramentalActByCanon1378",
     "OriginalAbsolutionCapacityGroundByCanon1378p2i2", "OriginalActualAbsolutionAttemptByCanon1378p2i2",
     "OriginalActualConfessionHearingByCanon1378p2i2", "OriginalOutsideAccompliceCaseByCanon1378p2i2",
     "OriginalReviewedIncapacityByCanon1378p2i2", "OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2",
     "OriginalCanon1378PenaltyKind", "OriginalPenaltyByCanon1378"],
    ["canon1378p2i2_1983_incapacity_and_actual_conduct_outside_p1_is_listed_offense",
     "canon1378p2i2_1983_known_p1_case_excludes_incapacity_offense",
     "canon1378p2i2_1983_same_case_reviewed_capacity_excludes_offense"])
_ORIGINAL_BATCH007_MODELS[(1378, "p3")] = (
    ["OriginalSacramentalOffenseByCanon1378", "OriginalPenaltyByCanon1378",
     "OriginalAdditionalPenaltyKindByCanon1378p3", "OriginalAdditionalPenaltyClassByCanon1378p3",
     "OriginalAdditionalPenaltyCaseByCanon1378p3", "OriginalAdditionalPenaltyKindConditionByCanon1378p3",
     "OriginalAdditionalPenaltySelectionByCanon1378p3", "OriginalAdditionalPenaltyPermittedByCanon1378p3",
     "OriginalAdditionalPenaltyActuallyImposedByCanon1378p3"],
    ["canon1378p3_1983_gravity_permits_additional_penalty_after_p2",
     "canon1378p3_1983_excommunication_candidate_included_with_censure_conditions"])
_ORIGINAL_BATCH007_MODELS[(1379, "main")] = (
    ["OriginalSpecificSacramentalCaseByCanon1378", "OriginalSacramentSimulationByCanon1379",
     "OriginalResidualSacramentSimulationByCanon1379", "OriginalJustPenaltyDutyByCanon1379",
     "OriginalJustPenaltyDutyFulfilledByCanon1379"],
    ["canon1379_1983_other_sacrament_simulation_requires_just_penalty",
     "canon1379_1983_known_same_canon1378_case_excludes_residual_route"])
_ORIGINAL_BATCH007_MODELS[(1380, "main")] = (
    ["SacramentalSimonyRole", "SacramentalSimonyFacts", "SimoniacalSacramentalConduct",
     "OriginalSimonyByCanon1380", "OriginalInterdictOrSuspensionDutyByCanon1380",
     "OriginalSimonyCensureRouteByCanon1380", "OriginalSimonyCensureDutyFulfilledByCanon1380"],
    ["canon1380_1983_simony_in_sacrament_requires_interdict_or_suspension",
     "canon1380_1983_suspension_route_requires_reviewed_cleric"])
_ORIGINAL_BATCH007_MODELS[(1381, "p1")] = (
    ["OriginalOfficeUsurpationCaseByCanon1381p1", "OriginalOfficeUsurpationOffenseByCanon1381p1",
     "OriginalJustPenaltyDutyByCanon1381p1", "OriginalJustPenaltyDutyFulfilledByCanon1381p1"],
    ["canon1381p1_1983_office_usurpation_requires_just_penalty",
     "canon1381p1_1983_absent_actual_occupation_blocks_usurpation"])
_ORIGINAL_BATCH007_MODELS[(1381, "p2")] = (
    ["EcclesiasticalFunctionIdByCanon1381p2", "OriginalFunctionRetentionCaseByCanon1381p2",
     "OriginalUsurpationEquivalentByCanon1381p2", "OriginalJustPenaltyDutyByCanon1381p2",
     "OriginalJustPenaltyDutyFulfilledByCanon1381p2"],
    ["canon1381p2_1983_illegitimate_retention_counts_as_usurpation",
     "canon1381p2_1983_requires_retention_strictly_after_effective_loss"])
_ORIGINAL_BATCH007_MODELS[(1382, "main")] = (
    ["OriginalEpiscopalConsecrationParticipantByCanon1382", "OriginalEpiscopalConsecrationByCanon1382",
     "OriginalUnmandatedEpiscopalConsecrationByCanon1382",
     "OriginalEpiscopalConsecrationParticipantIdentityByCanon1382", "OriginalReservedExcommunicationByCanon1382"],
    ["canon1382_1983_unmandated_episcopal_consecration_triggers_reserved_excommunication",
     "canon1382_1983_known_same_mandate_excludes_local_automatic_route"])
for _key, (_models, _theorems) in _ORIGINAL_BATCH007_MODELS.items():
    _HISTORICAL_DIRECT_BATCHES[_key] = (_HISTORICAL_DIRECT_BATCHES[_key][0], _models, _theorems)
for _key, (_hash, _models, _theorems) in _HISTORICAL_DIRECT_BATCHES.items():
    HISTORICAL_DIRECT_PROOFS[_key] = {"clause_sha256": _hash,
        "declarations": _models + _theorems, "substantive": _theorems}

REVISED_DIRECT_SOURCE_GUARDS = {
    (1357, "p1"): "69a8e465a079b3de7f03714280283203bd83c223f4005b8646e99805e01acd7f",
    (1367, "main"): "4ca2ea1f809b13f954930fd20c89a32679c1823564b9911d8508d1997385b352",
    (1368, "main"): "4d1ce4387c05a37ffc09cf89280a5779ad31e1804511a89312e0ba7ce6b8f6a7",
    (1369, "main"): "c1a84157c5df3a621f82dd61d45b5254d5c05d8390ba830ddbba779b9c159438",
    (1315, "p1"): "3be5e0ae4d12f59d2a4feca2d724b6e4dff0f00bc0c41d9c656f91b75292f217",
    (1315, "p3"): "15bacc1789cb958afe30efb8943d01b8916d92039dc30aeadaed60a3ce033c52",
    (1316, "main"): "a25e21f572fc61da93ab3f5cad31825bd9c9eeeb23589fb2de427b3850ceca45",
    (1326, "p1"): "07727bedbbb9ea58352036f700d5395e4dec9fe562d1f76946f40ab249fcdc0e",
    (1326, "p1i1"): "f94cc93f611a0b300026e21699ad370933c309079793a8b7283614771fcf2596",
    (1326, "p1i2"): "6a809fd6c6a3caeee1f2a8d1e2674d688bade9e3bec31a2055d53fb2e2261d4b",
    (1326, "p1i3"): "9c6f41e88f5c1530e54f3a6c7765b0d8bf03edf580bd377122a546aaa1c97a77",
    (1326, "p1i4"): "92e1e5cb466cd148c3c85adbb05c91eb4e20dc83ad206de59d5fd1f7dfa7c04b",
}
REVISED_DIRECT_SOURCE_GUARDS.update({
    (1372, "main"): "c85e903573b5c2dc8a1c9fae0aa9177ba1cfc5a9f335f42f4298919dc5c53a6c",
    (1372, "maini1"): "5f4d1f351597cc8d36cb1238be5fbb3dce7d33a80234cd8c1192d373b7d5d286",
    (1372, "maini2"): "7bb18c694505bfb874ee49a9066e4f42fa9a24aa3468bb482e44204006c20430",
    (1373, "main"): "bff68e967cac7c0819e5cd2bfadc23ac37a115580a1ebb0157264483e25e5c59",
    (1374, "main"): "045947c79d8161dc84c18c62e9f7ef9de7dffbc0474f3663ac0c2471251a2609",
    (1375, "p1"): "e766ee8643a7327abecb836c8bbedbb1f4fe79340a2459f3757166bf780e3e44",
    (1375, "p2"): "c36031a8cb74b90115740009c6502503900a4fea7b33e1eb649f9ec7e6df538c",
    (1376, "p1"): "b63c114e5d1d0c3ac1fe7e70ae62c59da0cbcfc8dac8b45ca2a1090ca2cdf791",
    (1376, "p1i1"): "ec2aa27c8b624edda683530e00a57b84523bc1addabe8b86b89570a856b1fe97",
    (1376, "p1i2"): "188ada25d7b33150295c82ff31fd6605a2d4c6fe635eace86513903cc5c69264",
    (1376, "p2"): "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553",
    (1376, "p2i1"): "9f7f62cafbed56e7ccba672663398e55b7714eae662f0c95b388966cb9bb05c7",
    (1376, "p2i2"): "3e6e1afe42353db4fb69d0de4849b195ee6b693d91f6c3d82bea5a758f584743",
    (1377, "p1"): "c5e33d7f444f906e5354ab0222ef2db125a4e46889716316ae309de5d69f8927",
    (1377, "p2"): "45ef045f7487b2ab1abb291737dd9655e663df6b126ae460dd26ce20823377cd",
    (1378, "p1"): "a867b855c924ebfd23c49f0db6be3289dbaf61b280b32245518fb510ab51c20d",
    (1378, "p2"): "9dc1415677591cd695547445a479303c99a8e6e49929d57cc56cab34e4e7adbb",
    (1379, "p1"): "fc10727a0ae23ec69291c5f986325db540beb2c9720f3d0e839d0cee6fe1562a",
    (1379, "p1i1"): "12117b2736cf9eb722f90069a252e36ba01b1ead22d2dc06fc9b23e11837c331",
    (1379, "p1i2"): "c37edb811242bad02ea3384986cacf4b8c314f30023f735036b966ca1b1bbea1",
    (1379, "p2"): "fcc7d21b6e1479fc7552fcdd64a11cd50b9a47e65cd8f1185e0aff54aa719b7d",
    (1379, "p3"): "523cb99b6cc56b1d108b72138952f36e90f0f501d3cf372339bfc382ea1ce23f",
    (1379, "p4"): "ac96b29e775255464da090944eb1814f36b6b96cb0ddc096161898b63c01a323",
    (1379, "p5"): "e03d67ac9d6569ecba1d5867b90b425b244606ae687fb0659f447a37ef85eaab",
    (1380, "main"): "60b0211e63b52d9e8107bd38484d051df415a10666de3a77949a9353c892c71a",
    (1381, "main"): "e62d69e839d30902207d544f2cd7894127d3816496b4c664a4a317f4558d1daa",
    (1382, "p1"): "c3c94e46cb4425bc5de421c68f5ff7442e827a3228e0763f3e1e0a585afba297",
    (1382, "p2"): "f1c7eb84782437e90d73c26959126269ec399598b6eba524a01c72920acc72fc",
    (1383, "main"): "127536505e077f111e4cb014bd937e15d14f3302b18fab5cf2e01dd32ecee680",
    (1384, "main"): "b266100b101b8d0c97a1af20c4ebb4d893642cd34b821c608173bfb90bcbf9f9",
    (1385, "main"): "636b4e689481205d7bbadf4b08461f23c008317e09330225d42eff4c741f8064",
    (1386, "p1"): "f1dd5124a63d44bd74bc912ad5c8ac6a0c7d5867bbb44f89b7782f998ea022cd",
    (1386, "p2"): "de76bbd7a5c0301bcb6a035af02104e805f7f3ba03fa0e13322f0e7063b474e3",
    (1386, "p3"): "77bb78ecf3e6f951414df4e2f97b64a3efce7e7bf58b50d92fc93c3accc0484f",
    (1387, "main"): "a61de3852ddf7c8022c7932d5702f8083b7288e7a06b0b0178e39965f655a367",
    (1388, "p1"): "194799eab8ebcbe652ffed384eb199649346cd559691418fb08182d4310c9f92",
    (1388, "p2"): "5edc574e95b99225cffbfe7068b07b825b999d623ab08e0fb34ae789a00675e6",
    (1389, "main"): "bab85241808eb8daa9601c9297553121e77b994b07260adc8ec313c87a6b5bd5",
    (1390, "p1"): "a379aef70fb1bcbd05d1b5ec6ab435e118d5994a9e04a94e8ee239a829b9fc4f",
    (1390, "p2"): "70dd67ca4e4d3350a0453f853ee1bbaa50918133995c5d6d62d20f7d2da48814",
    (1390, "p3"): "25f988e041b49e0ae2980aaa0da1291ea5f03bd9306415814493272d76668856",
    (1391, "main"): "dcdc79bde37bbaefb4854a4ddcf14912adb5afcbde8587c0d137d8bc08ca44ca",
    (1392, "main"): "ea91c7d1feba200e1cac75979a4d42635476b5b434a1fff7fc3bbf60380ab123",
    (1393, "p1"): "daacd2e32b32e30e912b08e1115c722524633b2367afcce2037fdde0fca36afa",
    (1393, "p2"): "37b2349150022e23a1201ffd8fdb30a061c188b474d43fff37bd6009a746450c",
    (1394, "p1"): "e2846e04915103294a082162523944b4760149c34ee9e23fc856bef6f187e86c",
    (1394, "p2"): "57bebdca86a9b171ed0af9fe19615cabc98ba17e7b617d2024de101c8989f88f",
    (1395, "p2"): "8af1bd63a4f63dad306070999f930d8d21899367ceb34780d891a2e3893638e0",
    (1395, "p3"): "3c4f4cf352048010bcae9f90c0ee16bc6f25996eed0a38c051067e554be19724",
    (1397, "p1"): "d52370dae1ccf1a5256cd97ee55870f0d223e69e0d4e38bcdc8d002aff25e6b5",
    (1397, "p2"): "6a2daa6ac7ecb26268bbe132d09e1b067129c2ed373393f4614bd91c8867afe4",
    (1397, "p3"): "28e12c5846153138efbc03d466b887e68b99c25e7a5c096c9640afa4fa7254a1",
    (1398, "p1"): "2ed1f9264b228694c8296f589072d35813df383210e66ab34bfc5387ef6bbf88",
    (1398, "p1i1"): "96b1e551af9d9026c7889d0ce7008408ab0bdff4d18457dbf02c82e16ba60a0c",
    (1398, "p1i2"): "fb548852d3ed52f8764d0408c18651fe642ab7faeccd2e32054a6cd1bed1998d",
    (1398, "p1i3"): "05b6fedc58a70bffe791ebb62daa9da33eec27ddb6348dc8fb30015267972cd1",
    (1398, "p2"): "155e878f17a68503a93dcd7909f949be678f0c4c47594d1788e7aa8ba684148c",
    (1371, "p1"): "10097db1d7ba4e7d17f06647260343093d38f009112fbbfb17ce347fcf4f5edf",
    (1371, "p2"): "2e86e353e174d4ebbc5ff3a7603c22c04237af695da9fd7b38ad1d4a34ce69b5",
    (1371, "p3"): "af85f98b8237188ce694c4913e9106ceb74457de4756d2854b7b4cf450d37940",
    (1371, "p4"): "138018fc116031b7827ac4a06ba8d8edd5b554952ef6c5eb9a7c13cc3b764ce7",
    (1371, "p5"): "3cda84875671312bd60110d316e2280009049a4734071b993ea05c4f899348b8",
    (1371, "p6"): "2939b230f7e962a241edb8c96b112389b2a809e2d5baf707da292e4ed6adc757",
    (1324, "p1"): "f31e4d31f8577355745ffb44bc6c83a11d4ff79fb7c9105c2c36e7670f2cc6b3",
    (1324, "p1i1"): "6b6e6395e1a49fcf6a3eb3fb7b8b1ff683a6996581791cd94842e955e2a9f26c",
    (1324, "p1i2"): "2a6dc595f3b7f17949645f3e63029fa16c6b85b797d2407220c479d0b34dfa68",
    (1324, "p1i3"): "58c21df26cfbe7dd35983806bee32245c8b02a4155ac8cc84857c6fc576576aa",
    (1324, "p1i4"): "b8537b0571c6d3e7bd7ad9e1d41ce726a62e8fc7895809e90973ea910cb06148",
    (1324, "p1i5"): "847a3349bc1ff2a6423a8a0815d69d05f1b4d5aa9344b23295be43be9c5dc330",
    (1324, "p1i6"): "0dda69984590570c21855b5ead4252060f3f4d6c1f79a0a95fbdcbb2ca1e77ec",
    (1324, "p1i7"): "d358cfd7f69eb15c4ee4707b5301a0b905d77264085736a786f0279f69cef123",
    (1324, "p1i8"): "63c2763ab3d052567c6e5f0ef6f337babd900a9d3dc298b2a8104903cfacc190",
    (1324, "p1i9"): "a80add1cf4b01db3269bbf0bf315884a33ba176b1c6a2837416cddd16cd78608",
    (1324, "p1i10"): "ec3c7822f704d787b671a8e4ba0ef2d356a32f2277f172b5a7bcd594da565667",
    (1324, "p2"): "dc007cc725b98e612e59661193529fed9b854f2e93de26c64757b8556082dd86",
    (1335, "p1"): "a26bce8a76c294abe8faba60d60fdad1b4d42d71b3615ce47bb0070e32a04f10",
    (1340, "p3"): "b128ffea12bbeed62df5e4ab2e0914110d2256b4cc0090077f13d07a0bcd0cbf",
    (1341, "main"): "86a97228a266c633a072e148e38d67388db5ad96c515bbeeff2690d7aa458090",
    (1342, "p3"): "aa4817d6efefef9e9ee75f3a151867a7e0969894cc3e59d4450536bfc53319a8",
    (1344, "main"): "0a7c20eb05a71b32952bf2a8c25b88fb14f2c7591010c478d16092e48e381bfb",
    (1345, "main"): "995a1771d5bcc7390c3e095629d005b259af9f4935e42688d8f9ee797221f85f",
    (1346, "p1"): "80eb38c104f7bd4495a65bf44cad2e0c948df2c833a6669a60f8602095987a15",
    (1347, "p1"): "6339e20397c5467e94b06b1ad12f2fe7a0598cbbe16703d9a56536f60e32e9ef",
    (1347, "p2"): "b0973e4cd01cac4e47de1b9b2688d331557f94ed8e7437a22bcafc06135d61aa",
    (1357, "p2"): "26671463069fa33d104105399fe3a46809b196faec37a843d40c9a5e79256be1",
    (1357, "p3"): "4d09b8fa575a776e5473ea14675355e6e44d20944f73668c60516b0716debf50",
    (1365, "main"): "8a8b8a541316498321b8ebabde82a30eea1ee47ded6dc2d6f27dca5b7319d92c",
    (1366, "main"): "5720b709870fcfb8c174b1d95e001df02454bfce94d86fcf6533ec80a2858ddc",
})

# Only these source-identical 1983 clauses reuse an existing local theorem.
# Each requires unchanged whole-canon Latin, no explicit canon cross-reference,
# an already substantive 2021 mapping, and a named boundary/consequence proof.
# This is mathematical witness reuse, not law-in-force or contextual review.
HISTORICAL_REUSE_THEOREMS: dict[tuple[int, str], list[str]] = {
    (1313, "p1"): ["canon1313p1_selects_later_law_when_reviewed_as_more_favorable",
                     "canon1313p1_does_not_select_later_law_without_favorability_finding",
                     "canon1313p1_selects_earlier_law_when_reviewed_as_more_favorable",
                     "canon1313p1_equal_favorability_has_no_strict_choice",
                     "canon1313p1_no_change_after_offense_has_no_selection"],
    (1313, "p2"): ['canon1313p2_abolition_of_law_gives_cessation_at_effective_instant', 'canon1313p2_abolition_of_penalty_gives_cessation_at_effective_instant', 'canon1313p2_before_effective_instant_no_cessation_ground_from_change', 'canon1313p2_without_either_abolition_no_cessation_ground_from_change'],
    (1320, "main"): ["canon1320_no_subjection_no_local_ordinary_penal_competence"],
    (1322, "main"): ["canon1322_habitual_lack_of_reason_establishes_incapacity_ground", "canon1322_appearance_of_sanity_does_not_defeat_habitual_incapacity"],
    (1328, "p1"): ["canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception",
                    "canon1328p1_voluntary_failure_does_not_meet_involuntary_attempt_protection",
                    "canon1328p1_applicable_contrary_law_or_precept_blocks_this_exclusion"],
    (1328, "p2"): ["canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route",
                    "canon1328p2_harm_after_desistance_allows_lesser_route_and_blocks_remedy_or_penance",
                    "canon1328p2_attempt_permits_either_remedy_or_penance",
                    "canon1328p2_completed_offense_is_outside_attempt_response_routes",
                    "canon1328p2_non_lighter_penalty_is_outside_the_harm_route"],
    (1330, "main"): ["canon1330_unperceived_manifestation_must_be_deemed_not_consummated",
                     "canon1330_perceived_or_unreviewed_has_no_classification_under_this_rule"],
    (1340, "p1"): ["canon1340p1_external_penance_is_work_of_religion_piety_or_charity",
                     "canon1340p1_external_penance_requires_specific_work_and_named_category",
                     "canon1340p1_outside_external_forum_no_this_definition"],
    (1340, "p2"): ["canon1340p2_occult_transgression_never_gets_public_penance",
                     "canon1340p2_nonpublic_penance_outside_this_exclusion"],
    (1348, "main"): ["canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure",
                     "canon1348_penal_remedy_requires_warranting_circumstances",
                     "canon1348_acquittal_does_not_itself_establish_guilt"],
    (1353, "main"): ["canon1353_filed_appeal_or_recourse_suspends_execution",
                     "canon1353_no_appeal_means_no_suspensive_effect_under_this_rule"],
}

# Clause-level reuse is separately guarded when the whole canon changed but
# the exact clause text did not. The clause hash, exact Latin equality,
# visually collated historical witness, and explicit theorem allowlist are all
# required; neighboring clauses and legal applicability are not inferred.
HISTORICAL_CLAUSE_REUSE_THEOREMS: dict[tuple[int, str], list[str]] = {
    (1391, "maini1"): ["canon1391_1983_public_document_offense_requires_public_document_and_listed_act"],
    (1391, "maini2"): ["canon1391i2_1983_false_document_route_requires_ecclesiastical_matter"],
    (1391, "maini3"): ["canon1391i3_1983_false_assertion_route_requires_public_ecclesial_document"],
    (1395, "p1"): ["canon1395p1_1983_suspension_trigger_requires_clerical_status_and_specified_conduct"],
    (1396, "main"): ["canon1396_1983_grave_official_residence_violation_generates_penalty_duty"],
    (1399, "main"): ["canon1399_1983_special_gravity_and_urgent_scandal_need_are_cumulative",
                      "canon1399_1983_missing_either_condition_blocks_residual_punishment"],
}
DECLARATIONS: dict[tuple[int, str], list[str]] = {
    (1311, 'p1'): ['PenalCoercionBasisByCanon1311p1', 'ChurchMayCoerceByPenalSanctionByCanon1311p1', 'canon1311p1_no_committed_offense_no_penal_coercion_basis'],
    (1311, 'p2'): ['Canon1311p2PastoralMeans', 'Canon1311p2Requirement',
                   'Canon1311p2Charge', 'RequiredByCanon1311p2', 'Canon1311p2PenaltyResponse',
                   'Canon1311p2Response', 'Canon1311p2PenaltyObserved',
                   'Canon1311p2RequirementFulfilled', 'ConformsToCanon1311p2',
                   'canon1311p2_leader_has_community_individual_and_pastoral_duties',
                   'canon1311p2_necessity_adds_penalty_requirement',
                   'canon1311p2_no_necessity_gives_no_penalty_requirement',
                   'canon1311p2_necessary_penalty_response_requires_law_equity_and_ends',
                   'canon1311p2_unlawful_penalty_response_cannot_conform',
                   'canon1311p2_outside_charge_incident_no_this_penalty_requirement',
                   'canon1311p2_nonleader_has_no_local_requirements'],
    (1312, 'p1'): ['SanctionKind', 'PrincipalPenalClassByCanon1312p1', 'PrincipalClassOfSanctionByCanon1312p1', 'canon1312p1_medicinal_and_expiatory_classes_are_distinct', 'canon1312p1_penance_and_remedy_are_not_principal_penalty_classes'],
    (1312, 'p1i1'): ['CensureKind', 'PrincipalPenalClassByCanon1312p1', 'PrincipalClassOfSanctionByCanon1312p1', 'canon1312p1i1_censures_are_the_medicinal_penalty_class', 'CensureReferenceByCanon1312p1i1', 'canon1312p1i1_censure_references'],
    (1312, 'p1i2'): ['SanctionKind', 'PrincipalPenalClassByCanon1312p1', 'PrincipalClassOfSanctionByCanon1312p1', 'canon1312p1i2_expiatory_penalties_are_the_other_principal_class', 'ExpiatoryReferenceByCanon1312p1i2', 'canon1312p1i2_expiatory_reference'],
    (1312, 'p2'): ['OtherExpiatoryPenaltyByCanon1312p2', 'OtherExpiatoryPenaltyPermittedByCanon1312p2', 'OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2', 'canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility', 'canon1312p2_constitution_conditions_do_not_require_prior_enactment'],
    (1312, 'p3'): ['PenalMeasurePurposeByCanon1312p3', 'PurposeEmphasizedForPenalRemedyByCanon1312p3', 'PurposeEmphasizedForPenanceByCanon1312p3', 'canon1312p3_emphasized_remedy_purpose_differs_from_emphasized_penance_purposes', 'RemedyAndPenanceReferenceByCanon1312p3', 'canon1312p3_remedy_and_penance_references'],
    (1313, 'p1'): ['LexMitiorFavorability', 'LexMitiorAssessment', 'ApplicablePenalLawByCanon1313p1', 'canon1313p1_selects_later_law_when_reviewed_as_more_favorable', 'canon1313p1_selects_earlier_law_when_reviewed_as_more_favorable', 'canon1313p1_does_not_select_later_law_without_favorability_finding', 'canon1313p1_equal_favorability_has_no_strict_choice', 'canon1313p1_no_change_after_offense_has_no_selection'],
    (1313, 'p2'): ['Canon1313p2AbolitionCase', 'PenaltyCessationGroundByCanon1313p2', 'canon1313p2_abolition_of_law_gives_cessation_at_effective_instant', 'canon1313p2_abolition_of_penalty_gives_cessation_at_effective_instant', 'canon1313p2_before_effective_instant_no_cessation_ground_from_change', 'canon1313p2_without_either_abolition_no_cessation_ground_from_change'],
    (1314, 'main'): ['PenaltyMode', 'PenaltyModeByCanon1314', 'PenaltyDisposition', 'ExpressAutomaticTextByCanon1314', 'AutomaticPenaltyRouteByCanon1314', 'ImposedPenaltyRouteByCanon1314', 'PenaltyIncurredByCanon1314', 'automaticallyIncurredUndeclaredPenalty', 'canon1314_automatic_mode_requires_express_text', 'canon1314_ordinary_mode_waits_for_imposition', 'canon1314_automatic_incurrence_and_later_declaration_are_distinct', 'canon1314_express_law_or_precept_and_offense_gives_automatic_incurrence', 'canon1314_express_automatic_text_cannot_use_ordinary_route'],
    (1315, 'p1'): ['Canon1315p1RevisedDivineLawCase',
                   'MayAttachPenaltyToDivineLawByCanon1315p1',
                   'canon1315p1_revised_penal_legislator_may_reinforce_divine_law',
                   'canon1315p1_revised_no_power_blocks_this_penal_legislation',
                   'canon1315p1_revised_unsuitable_penalty_is_not_authorized_here'],
    (1315, 'p2'): ['PenalLegislationByCanon1317', 'PenalLegislationPermittedByCanon1317', 'LowerPenalLegislativeActByCanon1315p2', 'LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2_all_items_require_lower_legislator_and_canon1317_consideration', 'canon1315p2_same_proposed_penalty_passes_canon1317', 'canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence', 'canon1315p2i2_lower_legislator_adds_penalty_only_to_universal_offense', 'canon1315p2i2_no_universal_penalty_no_lower_added_penalty', 'canon1315p2i3_no_universal_penalty_blocks_either_alteration', 'canon1315p2i3_make_obligatory_uses_source_disjunction', 'canon1315p2i3_determination_uses_source_disjunction'],
    (1315, 'p2i1'): ['PenalLegislationByCanon1317', 'PenalLegislationPermittedByCanon1317', 'LowerPenalLegislativeActByCanon1315p2', 'LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence', 'canon1315p2i1_power_to_reinforce_superior_law_requires_congruent_penalty'],
    (1315, 'p2i2'): ['PenalLegislationByCanon1317', 'PenalLegislationPermittedByCanon1317', 'LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i2_lower_legislator_adds_penalty_only_to_universal_offense', 'canon1315p2i2_no_universal_penalty_no_lower_added_penalty'],
    (1315, 'p2i3'): ['PenalLegislationByCanon1317', 'PenalLegislationPermittedByCanon1317', 'LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i3_no_universal_penalty_blocks_either_alteration', 'canon1315p2i3_make_obligatory_uses_source_disjunction', 'canon1315p2i3_determination_uses_source_disjunction'],
    (1315, 'p3'): CANON1315_DETERMINATION_MODEL +
                   ['canon1315p3_2021_law_has_both_specification_choices'],
    (1316, 'main'): ['Canon1316TextVersion', 'Canon1316UniformityCase',
                     'UniformityCareRequiredByCanon1316',
                     'canon1316_revised_bishop_with_possible_local_uniformity_has_duty',
                     'canon1316_impossibility_blocks_this_uniformity_duty'],
    (1317, 'main'): ['PenalLegislationByCanon1317', 'PenalLegislationPermittedByCanon1317', 'canon1317_inferior_legislator_cannot_establish_clerical_dismissal'],
    (1318, 'main'): ['Canon1318RevisedLegislationCase', 'PassesRevisedCanon1318AutomaticFilter', 'PassesRevisedCanon1318CensureFilter', 'PassesRevisedCanon1318Filters', 'canon1318_automatic_penalty_requires_singular_intentional_offense', 'canon1318_censure_requires_maximum_moderation_and_special_gravity'],
    (1319, 'p1'): ['PenalPreceptByCanon1319', 'PenalPreceptAllowedByCanon1319p1', 'PreceptGovernanceReferenceByCanon1319p1', 'canon1319p1_revised_precept_requires_canons48_through58_conformity', 'canon1319p1_perpetual_expiatory_penalty_cannot_be_threatened_by_precept', 'canon1319p1_indeterminate_penalty_cannot_be_threatened_by_precept', 'canon1319p1_lack_of_precept_competence_blocks_penal_precept'],
    (1319, 'p2'): ['PenalPreceptByCanon1319', 'PenalPreceptAllowedByCanon1319p2', 'PreceptPenaltyProposalIdentityByCanon1319', 'PreceptReferenceReviewByCanon1319', 'PreceptReferenceReviewMatchesByCanon1319', 'canon1319p2_2021_mismatched_reference_proposal_blocks_precept', 'canon1319p2_precept_requires_canon1317_and_canon1318_filters', 'canon1319p2_absent_canon1317_necessity_blocks_penal_precept', 'canon1319p2_failed_canon1318_filter_blocks_penal_precept', 'canon1319p2_unconsidered_matter_fails_precept_conditions'],
    (1320, 'main'): ['ReligiousPenalCompetenceByCanon1320', 'LocalOrdinaryMayImposePenaltyByCanon1320', 'canon1320_no_subjection_no_local_ordinary_penal_competence'],
    (1321, 'p1'): ['InnocencePresumptionStatus', 'InnocenceStatusByCanon1321p1', 'canon1321p1_innocence_remains_presumed_without_contrary_proof', 'canon1321p1_proof_rebutting_presumption_changes_only_presumption_status'],
    (1321, 'p2'): ['OffenseAssessment', 'ExternalViolationOccurredByCanon1321', 'GraveImputabilityByCanon1321', 'SubstantivePunishmentThresholdByCanon1321p2', 'canon1321p2_punishment_requires_actual_external_violation_and_grave_imputability', 'canon1321p2_external_violation_without_grave_imputability_below_threshold'],
    (1321, 'p3'): ['PenaltyLiabilityByCanon1321p3', 'BoundByPenaltyByCanon1321p3', 'canon1321p3_deliberate_violation_is_bound_by_prescribed_penalty', 'canon1321p3_due_diligence_omission_without_explicit_exception_is_not_punished'],
    (1321, 'p4'): ['ImputabilityStatus', 'ImputabilityStatusByCanon1321p4', 'ImputabilityPresumedByCanon1321p4', 'canon1321p4_external_violation_supports_only_rebuttable_imputability_presumption', 'canon1321p4_external_violation_presumption_is_rebuttable'],
    (1322, 'main'): ['HabitualCapacityByCanon1322', 'HabitualIncapacityGroundByCanon1322', 'PassesHabitualCapacityGateByCanon1322', 'canon1322_habitual_lack_of_reason_establishes_incapacity_ground', 'canon1322_appearance_of_sanity_does_not_defeat_habitual_incapacity'],
    (1323, 'main'): ['Canon1323ExemptionGrounds', 'AnyExemptionGroundByCanon1323', 'PunishableAfterCanon1323Review', 'canon1323_any_established_exemption_excludes_c1321_punishability'],
    (1323, 'maini1'): ['AgeExemptionByCanon1323', 'UnderSixteenByCanon1323', 'ExemptFromPenaltyByCanon1323', 'canon1323maini1_under_sixteen_is_exempt_from_penalty', 'canon1323maini1_sixteen_year_boundary'],
    (1323, 'maini2'): ['InculpableIgnoranceByCanon1323i2', 'IgnoranceExemptionByCanon1323i2', 'canon1323i2_inadvertence_or_error_without_fault_exempts', 'canon1323i2_faulty_ignorance_does_not_meet_the_exemption'],
    (1323, 'maini3'): ['PhysicalForceOrFortuitousEventByCanon1323i3', 'ForceOrFortuitousExemptionByCanon1323i3', 'canon1323i3_foreseeable_event_alone_is_not_the_accident_route'],
    (1323, 'maini4'): ['NecessityOrGraveFearByCanon1323i4', 'QualifyingPressureByCanon1323i4', 'NecessityExemptionByCanon1323i4', 'canon1323i4_grave_pressure_exemption_keeps_both_exclusions', 'canon1323i4_intrinsic_evil_falls_outside_exception'],
    (1323, 'maini5'): ['LegitimateDefenseByCanon1323i5', 'DefenseExemptionByCanon1323i5', 'canon1323i5_excessive_defense_is_outside_this_exemption'],
    (1323, 'maini6'): ['LackOfReasonByCanon1323i6', 'ExemptForLackOfReasonByCanon1323i6', 'canon1323i6_cross_referenced_exceptions_must_be_checked', 'canon1323i6_revised_canon1326p1i4_restriction_blocks_lack_of_reason_ground'],
    (1323, 'maini7'): ['MistakenExemptingCircumstanceByCanon1323i7', 'ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7', 'canon1323i7_inculpable_belief_about_exempting_circumstance_exempts', 'canon1323i7_culpable_mistake_does_not_meet_exemption'],
    (1324, 'p1'): ['MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i1'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i1', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i10'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i10', 'canon1324p1i10_non_grave_imputability_is_not_this_partial_imputability_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i2'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i2', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i3'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i3', 'canon1324p1i3_voluntarily_nourished_passion_is_excluded', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i4'): ['MinorMitigationByCanon1324p1i4', 'MinorMitigatingCircumstanceByCanon1324p1i4', 'canon1324p1i4_minor_completed_sixteen_but_under_eighteen_mitigates', 'canon1324p1i4_eighteen_is_outside_this_minor_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i5'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i5', 'canon1324p1i5_grave_pressure_with_intrinsic_evil_or_soul_harm_mitigates', 'canon1324p1i5_without_intrinsic_evil_or_soul_harm_is_not_this_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i6'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i6', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i7'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i7', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i8'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i8', 'canon1324p1i8_faultless_error_does_not_fit_the_culpable_error_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i9'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i9', 'canon1324p1i9_faulty_ignorance_does_not_fit_the_unavoidable_ignorance_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p2'): ['OtherMitigationByCanon1324p2', 'JudgeMayApplyOtherMitigationByCanon1324p2', 'canon1324p2_other_gravity_reducing_circumstance_permits_mitigation'],
    (1324, 'p3'): ['ListedMitigationOutcomeByCanon1324p3', 'RevisedLataeExclusionGroundByCanon1324p3', 'MilderPenaltyOrPenancePermittedByCanon1324p3', 'canon1324p3_2021_listed_mitigation_precludes_automatic_binding', 'canon1324p3_2021_milder_response_permitted_for_either_purpose', 'canon1324p3_2021_no_named_purpose_blocks_milder_response_permission'],
    (1325, 'main'): ['IgnoranceQualityByCanon1325', 'IgnoranceConsideredUnder1323or1324ByCanon1325', 'canon1325_gross_ignorance_is_never_counted_for_exemption_or_mitigation', 'canon1325_affected_ignorance_is_never_counted_for_exemption_or_mitigation'],
    (1326, 'p1'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'AggravationContextByCanon1326p1', 'RevisedMustIncreasePenaltyByCanon1326p1', 'AggravatedSelectionCompliesByCanon1326p1', 'canon1326p1_2021_listed_ground_creates_aggravation_duty', 'canon1326p1_2021_unincreased_selection_fails_duty_compliance'],
    (1326, 'p1i1'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'AggravationContextByCanon1326p1', 'RevisedMustIncreasePenaltyByCanon1326p1', 'AggravatedSelectionCompliesByCanon1326p1', 'canon1326p1_2021_listed_ground_creates_aggravation_duty', 'canon1326p1_2021_unincreased_selection_fails_duty_compliance'],
    (1326, 'p1i2'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'AggravationContextByCanon1326p1', 'RevisedMustIncreasePenaltyByCanon1326p1', 'AggravatedSelectionCompliesByCanon1326p1', 'canon1326p1_2021_listed_ground_creates_aggravation_duty', 'canon1326p1_2021_unincreased_selection_fails_duty_compliance'],
    (1326, 'p1i3'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'AggravationContextByCanon1326p1', 'RevisedMustIncreasePenaltyByCanon1326p1', 'AggravatedSelectionCompliesByCanon1326p1', 'canon1326p1_2021_listed_ground_creates_aggravation_duty', 'canon1326p1_2021_unincreased_selection_fails_duty_compliance'],
    (1326, 'p1i4'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'AggravationContextByCanon1326p1', 'RevisedMustIncreasePenaltyByCanon1326p1', 'AggravatedSelectionCompliesByCanon1326p1', 'canon1326p1_2021_listed_ground_creates_aggravation_duty', 'canon1326p1_2021_unincreased_selection_fails_duty_compliance'],
    (1326, 'p2'): ['AggravatedPenaltyByCanon1326', 'RevisedAggravatedCaseByCanon1326',
        'AdditionalPenaltyOrPenancePermittedByCanon1326p2', 'AdditionalMeasureByCanon1326p2',
        'RevisedAdditionalMeasurePermittedByCanon1326p2',
        'canon1326p2_listed_aggravation_allows_additional_penalty_or_penance',
        'canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule',
        'canon1326p2_2021_no_prescribed_penalty_no_addition_rule'],
    (1326, 'p3'): ['AggravatedPenaltyByCanon1326', 'RevisedAggravatedCaseByCanon1326',
        'FacultativePenaltyBecomesMandatoryByCanon1326p3',
        'canon1326p3_listed_aggravation_converts_facultative_penalty_to_mandatory',
        'canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory',
        'canon1326p3_no_prescribed_penalty_no_facultative_conversion',
        'canon1326p3_nonfacultative_penalty_no_conversion_under_this_rule'],
    (1327, 'main'): ['Canon1327CircumstanceEffect', 'Canon1327NormSource', 'CircumstanceRuleByCanon1327',
        'Canon1327LawForm', 'Canon1327Case', 'CircumstanceRuleAuthorizedByCanon1327',
        'canon1327_2021_particular_law_may_add_each_effect_in_either_form',
        'canon1327_2021_precept_own_penalty_route',
        'canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes'],
    (1328, 'p1'): ['AttemptedOffenseByCanon1328', 'ActOrOmissionDirectedToOffenseByCanon1328',
        'FailedAttemptProtectedByCanon1328p1',
        'canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception',
        'canon1328p1_voluntary_failure_does_not_meet_involuntary_attempt_protection',
        'canon1328p1_applicable_contrary_law_or_precept_blocks_this_exclusion'],
    (1328, 'p2'): ['AttemptedOffenseByCanon1328', 'AttemptExecutionGroundByCanon1328p2',
        'PenalRemedyOrPenancePossibleByCanon1328p2', 'AttemptResponseByCanon1328p2',
        'AttemptResponsePermittedByCanon1328p2', 'ResultingHarmGroundByCanon1328p2',
        'LesserPenaltyPossibleOnHarmByCanon1328p2', 'LesserPenaltyChoiceByCanon1328p2',
        'LesserPenaltyChoicePermittedByCanon1328p2',
        'canon1328p2_attempt_permits_either_remedy_or_penance',
        'canon1328p2_completed_offense_is_outside_attempt_response_routes',
        'canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route',
        'canon1328p2_harm_after_desistance_allows_lesser_route_and_blocks_remedy_or_penance',
        'canon1328p2_harm_route_is_available_with_either_desistance_status',
        'canon1328p2_non_lighter_penalty_is_outside_the_harm_route'],
    (1329, 'p1'): ['AccompliceAssessmentByCanon1329', 'FerendaeAccomplicePenaltyRequiredByCanon1329p1',
        'AccomplicePenaltySelectionByCanon1329p1', 'AccomplicePenaltySelectionWithinScopeByCanon1329p1',
        'AccompliceOutcomeByCanon1329p1', 'FerendaeAccompliceSelectionCompliesByCanon1329p1',
        'canon1329p1_2021_established_case_requires_ferendae_penalty',
        'canon1329p1_2021_established_case_and_within_scope_selection_complies',
        'canon1329p1_2021_graver_selection_outside_route',
        'canon1329p1_no_common_plan_no_ferendae_accomplice_duty_ground'],
    (1329, 'p2'): ['AccompliceAssessmentByCanon1329', 'UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2',
        'UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2', 'FerendaeFallbackPermittedByCanon1329p2',
        'canon1329p2_2021_indispensable_suitable_cooperator_has_automatic_incurrence_ground',
        'canon1329p2_2021_nonessential_or_unsuitable_cooperator_has_permissive_fallback',
        'canon1329p2_2021_missing_committed_offense_blocks_both_local_routes',
        'canon1329p2_nonessential_cooperation_excludes_this_automatic_ground'],
    (1330, 'main'): ['ManifestationPerceptionByCanon1330', 'ManifestationOffenseByCanon1330',
        'ListedManifestationOffenseFormByCanon1330', 'MustDeemNonConsummatedByCanon1330',
        'canon1330_unperceived_manifestation_must_be_deemed_not_consummated',
        'canon1330_perceived_or_unreviewed_has_no_classification_under_this_rule'],
    (1331, 'p1'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i1'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1',
        'canon1331p1i1_2021_eucharist_and_other_sacraments_prohibited',
        'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i2'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1',
        'canon1331p1i2_2021_receiving_sacraments_prohibited',
        'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i3'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1',
        'canon1331p1i3_2021_sacramental_administration_and_other_worship_celebration_prohibited',
        'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i4'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1',
        'ActiveParticipationCaseByCanon1331p1i4', 'ActiveParticipationProhibitedByCanon1331p1i4',
        'canon1331p1i4_2021_active_participation_in_listed_celebration_prohibited',
        'canon1331p1i4_2021_nonlisted_or_nonactive_outside_this_prohibition'],
    (1331, 'p1i5'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1',
        'canon1331p1i5_2021_ecclesiastical_offices_duties_ministries_functions_prohibited',
        'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i6'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1',
        'canon1331p1i6_2021_governance_acts_prohibited',
        'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p2'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1',
        'AdditionalEffectsByCanon1331p2', 'canon1331p2_additional_effects_require_imposition_or_declaration',
        'canon1331p2_2021_current_excommunication_and_paired_public_route',
        'canon1331p2_2021_no_current_excommunication_no_public_stage_effect',
        'canon1331_undeclared_automatic_excommunication_has_no_additional_effects'],
    (1331, 'p2i1'): ['ExcommunicationPublicEffectsByCanon1331p2', 'ExcommunicationActUnderFirstFourItemsByCanon1331',
        'MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1', 'ProhibitedActByCanon1331p1',
        'LiturgicalRestraintOrCessationResponseByCanon1331p2i1',
        'LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1',
        'canon1331p2i1_2021_wishes_to_contravene_first_four_items_requires_response',
        'canon1331p2i1_grave_cause_limits_liturgical_restraint_duty',
        'canon1331p2i1_2021_act_outside_first_four_items_no_response_duty',
        'canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative'],
    (1331, 'p2i2'): ['GovernanceActCaseByCanon1331p2i2', 'GovernanceActInvalidByCanon1331p2i2',
        'CensureRestrictionIdentityByCanon1335', 'IdentifiedCensureExceptionByCanon1335',
        'RestrictionSurvivesCanon1335Review', 'RevisedGovernanceInvalidityReviewedByCanon1331p2i2And1335',
        'canon1331p2i2_2021_suspended_prohibition_blocks_reviewed_invalidity_ground',
        'ExcommunicationForbiddenActByCanon1331p1',
        'canon1331p2i2_governance_invalidity_requires_public_stage_and_governance_act',
        'canon1331p2i2_2021_actual_illicit_governance_act_invalid_under_public_stage',
        'canon1331p2i2_2021_missing_actual_illicit_act_blocks_this_invalidity_ground',
        'canon1331p2i2_undeclared_latae_does_not_trigger_invalidity'],
    (1331, 'p2i3'): ['PriorPrivilegeCaseByCanon1331p2i3',
        'PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3',
        'canon1331p2i3_2021_previously_granted_privilege_enjoyment_prohibited',
        'canon1331p2i3_2021_no_prior_grant_no_prohibition_under_this_item'],
    (1331, 'p2i4'): ['EcclesiasticalRemunerationCaseByCanon1331p2i4',
        'RemunerationNotAcquiredByCanon1331p2i4',
        'canon1331p2i4_2021_title_based_remuneration_not_acquired',
        'canon1331p2i4_2021_no_qualifying_title_no_nonacquisition_under_item'],
    (1331, 'p2i5'): ['AcquisitionKindByCanon1331p2i5', 'AcquisitionKindListedByCanon1331p2i5',
        'IneligibleForAcquisitionByCanon1331p2i5',
        'canon1331p2i5_2021_ineligible_for_each_listed_acquisition',
        'canon1331p2i5_2021_unrelated_acquisition_outside_this_incapacity'],
    (1332, 'p1'): ['InterdictProhibitedActByCanon1332p1', 'InterdictScopeByCanon1332',
        'InterdictCaseByCanon1332', 'ExcommunicationActUnderFirstFourItemsByCanon1331',
        'ProhibitedByInterdictByCanon1332p1', 'CensureRestrictionIdentityByCanon1335',
        'IdentifiedCensureExceptionByCanon1335', 'RestrictionSurvivesCanon1335Review',
        'RevisedInterdictActMatchesCanon1335Classification', 'RevisedInterdictDefaultProhibitionReviewedByCanon1332p1And1335',
        'canon1332p1_2021_exception_blocks_reviewed_interdict_prohibition',
        'canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions',
        'canon1332p1_nondefault_scope_no_default_prohibition'],
    (1332, 'p2'): ['InterdictCaseByCanon1332', 'InterdictScopeByCanon1332',
        'LimitedInterdictTargetByCanon1332p2', 'LimitedInterdictTargetWithinSourceScopeByCanon1332p2',
        'LimitedInterdictNormSourceByCanon1332p2', 'LimitedInterdictDefinitionByCanon1332p2',
        'LimitedInterdictScopeWithinSourceByCanon1332p2', 'ProhibitedUnderLimitedInterdictByCanon1332p2',
        'canon1332p2_limited_scope_definition_requires_only_source_targets',
        'canon1332p2_reviewed_limited_scope_prohibits_exact_specified_target',
        'canon1332p2_limited_interdict_requires_this_target_to_be_specified',
        'canon1332p2_no_reviewed_definition_no_limited_prohibition'],
    (1332, 'p3'): ['InterdictLiturgicalActionByCanon1332p3',
        'InterdictActuallyProhibitsReferencedActionByCanon1332p3',
        'RevisedInterdictActMatchesCanon1335Classification', 'CensureRestrictionIdentityByCanon1335',
        'IdentifiedCensureExceptionByCanon1335', 'RestrictionSurvivesCanon1335Review',
        'RevisedInterdictRestraintReviewedByCanon1332p3And1335',
        'canon1332p3_2021_exception_blocks_reviewed_interdict_restraint',
        'InterdictRestraintRequiredByCanon1332p3',
        'LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1',
        'canon1332p3_referenced_action_and_reviewed_context_requires_response',
        'canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint',
        'canon1332p3_unreviewed_reference_context_no_response_duty',
        'canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative'],
    (1333, 'p1'): ['SuspensionScopeByCanon1333p1', 'SuspensionCaseByCanon1333p1',
        'SuspensionEffectByCanon1333p1', 'SuspensionEffectSpecifiedByCanon1333p1',
        'SuspensionProhibitsByCanon1333p1',
        'canon1333p1_2021_currently_suspended_person_prohibited_for_specified_scope',
        'canon1333p1_2021_no_current_suspension_no_local_prohibition',
        'canon1333p1_suspension_prohibits_specified_order_acts',
        'canon1333p1_suspension_prohibits_specified_governance_acts',
        'canon1333p1_suspension_prohibits_specified_office_rights_or_duties'],
    (1333, 'p1i1'): ['SuspensionScopeByCanon1333p1', 'SuspensionActScopeByCanon1333p1',
        'SuspensionActIncludedByCanon1333p1', 'SuspensionCaseByCanon1333p1',
        'SuspensionProhibitsByCanon1333p1', 'canon1333p1_suspension_prohibits_specified_order_acts',
        'canon1333p1i1_2021_unselected_order_act_no_prohibition_under_this_scope'],
    (1333, 'p1i2'): ['SuspensionScopeByCanon1333p1', 'SuspensionActScopeByCanon1333p1',
        'SuspensionActIncludedByCanon1333p1', 'SuspensionCaseByCanon1333p1',
        'SuspensionProhibitsByCanon1333p1', 'canon1333p1_suspension_prohibits_specified_governance_acts',
        'canon1333p1i2_2021_unselected_governance_act_no_prohibition_under_this_scope'],
    (1333, 'p1i3'): ['SuspensionScopeByCanon1333p1', 'SuspensionCaseByCanon1333p1',
        'SuspensionActScopeByCanon1333p1', 'SuspensionActIncludedByCanon1333p1',
        'OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3',
        'SuspensionEffectSpecifiedByCanon1333p1', 'SuspensionProhibitsByCanon1333p1',
        'canon1333p1_suspension_prohibits_specified_office_rights_or_duties',
        'canon1333p1i3_2021_unselected_office_attached_exercise_no_scope_prohibition'],
    (1333, 'p2'): ['SuspensionValidityRuleSourceByCanon1333p2',
        'SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2', 'SuspensionDecisionKindByCanon1333p2',
        'SuspensionGovernanceValidityCaseByCanon1333p2', 'SuspensionValidityRestrictionCaseByCanon1333p2',
        'SuspensionDecisionEffectEventByCanon1333p2', 'SuspensionDecisionEffectEstablishedByCanon1333p2',
        'RevisedSuspensionGovernanceValidityCaseByCanon1333p2', 'RevisedDecisionKindListedByCanon1333p2',
        'RevisedCannotValidlyPlaceGovernanceActByCanon1333p2',
        'canon1333p2_2021_special_rule_after_penalty_sentence_or_decree',
        'canon1333p2_2021_no_special_rule_no_incapacity_under_this_rule',
        'canon1333p2_2021_before_or_at_decision_no_incapacity_under_this_rule',
        'canon1333p2_2021_unrelated_decision_no_incapacity_under_this_rule',
        'canon1333p2_2021_no_effect_event_no_incapacity_under_this_rule'],
    (1333, 'p3'): ['SuspensionExclusionByCanon1333p3', 'SuspensionExclusionKindByCanon1333p3',
        'RevisedSuspensionExclusionAppliesByCanon1333p3', 'RevisedSuspensionRestrictionReviewByCanon1333p3',
        'AnyRevisedSuspensionExclusionByCanon1333p3', 'RevisedSuspensionScopeSurvivesExclusionsByCanon1333p3',
        'canon1333p3_2021_any_established_exclusion_blocks_the_reviewed_scope_ground'],
    (1333, 'p3i1'): ['SuspensionExclusionByCanon1333p3', 'SuspensionRestrictionObjectByCanon1333p3i1',
        'OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1',
        'RevisedSuspensionExclusionAppliesByCanon1333p3',
        'canon1333p3i1_2021_office_or_governance_outside_constituting_superior_unaffected',
        'canon1333p3i1_2021_unrelated_object_no_this_exclusion'],
    (1333, 'p3i2'): ['SuspensionExclusionByCanon1333p3', 'OfficeBasedResidenceRightExcludedByCanon1333p3i2',
        'RevisedSuspensionExclusionAppliesByCanon1333p3',
        'canon1333p3i2_2021_office_based_held_residence_right_unaffected',
        'canon1333p3i2_2021_missing_held_residence_right_or_office_basis_no_this_exclusion'],
    (1333, 'p3i3'): ['SuspensionExclusionByCanon1333p3', 'ExcludedFromSuspensionByCanon1333p3i3',
        'RevisedSuspensionExclusionAppliesByCanon1333p3',
        'canon1333p3i3_2021_automatic_penalty_excludes_office_goods_administration_right',
        'canon1333p3i3_2021_missing_automatic_mode_right_or_office_goods_no_this_exclusion'],
    (1333, 'p4'): ['SuspensionReceiptKindByCanon1333p4', 'SuspensionDispositionByCanon1333',
        'ListedReceiptByCanon1333p4', 'DutyToRestoreByCanon1333p4',
        'canon1333p4_illicit_receipt_triggers_restoration_duty',
        'canon1333p4_bona_fides_does_not_cancel_restoration_duty'],
    (1334, 'p1'): ['SuspensionScopeDeterminationByCanon1334p1', 'SuspensionScopeDeterminedByCanon1334p1', 'canon1334p1_scope_must_be_determined_within_canon1333_limits', 'canon1334p1_scope_may_be_fixed_by_sentence_or_decree',
        'canon1334p1_2021_scope_may_be_fixed_by_law_or_precept'],
    (1334, 'p2'): ['AutomaticSuspensionInstrumentByCanon1334p2', 'AutomaticSuspensionRuleByCanon1334p2',
        'MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2',
        'UndeterminedAutomaticSuspensionByCanon1334p2', 'UndeterminedAutomaticSuspensionFullScopeByCanon1334p2',
        'SuspensionEffectByCanon1333p1', 'SuspensionEffectSpecifiedByCanon1333p1',
        'RevisedUndeterminedSuspensionEffectByCanon1334p2',
        'canon1334p2_2021_law_may_establish_unrestricted_automatic_suspension',
        'canon1334p2_2021_unrestricted_automatic_suspension_has_each_c1333p1_effect',
        'canon1334p2_precept_cannot_establish_undetermined_automatic_suspension'],
    (1335, 'p1'): ['CensureAndExpiatoryPenaltyByCanon1335p1', 'MayAddExpiatoryPenaltyByCanon1335p1', 'canon1335p1_2021_competent_judgment_permits_expiatory_addition'],
    (1335, 'p2'): ['CensureExceptionActByCanon1335', 'CensureEmergencyByCanon1335p2',
        'CensureExceptionActWithinSourceByCanon1335', 'FaithfulRequestPermittedByCanon1335',
        'ReviewedRequestConditionByCanon1335', 'ProhibitionSuspendedByCanon1335p2',
        'canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary',
        'canon1335p2_undeclared_latae_censure_suspends_on_just_request',
        'canon1335p2_2021_faithful_may_request_for_any_just_cause',
        'canon1335p2_2021_unlisted_act_no_this_suspension'],
    (1336, 'p1'): ['ExpiatoryPenaltyDescriptorByCanon1336', 'ExpiatoryPenaltyDurationByCanon1336p1',
        'Canon1336ParagraphOfPenaltyKind', 'RevisedExpiatoryPenaltyCatalogueCaseByCanon1336p1',
        'RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1',
        'canon1336p1_every_penalty_descriptor_has_duration_and_one_listed_paragraph',
        'canon1336p1_2021_listed_or_other_law_constituted_penalty_qualifies_catalogue',
        'canon1336p1_2021_no_listed_or_law_constituted_kind_no_catalogue_ground'],
    (1336, 'p2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p2_all_prescription_penalties_are_the_two_listed_kinds'],
    (1336, 'p2i1'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'ResidencePenaltyKindByCanon1337p1', 'ResidencePenaltyLocationByCanon1336',
        'ResidencePenaltyScopeByCanon1336', 'RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1',
        'canon1336p2i1_2021_prescription_to_specified_location_is_catalogue_entry',
        'canon1336p2i1_2021_unspecified_residence_no_this_catalogue_entry',
        'canon1336p2i1_residence_is_a_prescription_penalty',
        'canon1336p2i1_residence_prescription_still_requires_local_consent_or_designated_house'],
    (1336, 'p2i2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'MonetaryOrderKindByCanon1336p2i2', 'EcclesiasticalMonetaryOrderByCanon1336p2i2',
        'MonetaryOrderCatalogueEntryByCanon1336p2i2',
        'canon1336p2i2_2021_monetary_order_for_church_purposes_follows_conference_guidelines',
        'canon1336p2i2_2021_missing_purposes_or_guidelines_no_this_order',
        'canon1336p2i2_ecclesiastical_fine_is_a_prescription_penalty'],
    (1336, 'p3'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3_all_prohibitions_are_the_seven_listed_kinds', 'canon1336p3_prohibitions_are_distinct_from_deprivations'],
    (1336, 'p3i1'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'ResidencePenaltyKindByCanon1337p1', 'ResidencePenaltyLocationByCanon1336',
        'ResidencePenaltyScopeByCanon1336', 'RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1',
        'canon1336p3i1_2021_prohibition_in_specified_location_is_catalogue_entry',
        'canon1336p3i1_2021_unspecified_residence_no_this_catalogue_entry',
        'canon1336p3i1_residence_prohibition_classification'],
    (1336, 'p3i2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'RevisedExpiatoryExerciseLocationByCanon1336p3i2', 'RevisedOfficeExerciseTargetByCanon1336p3i2',
        'RevisedOfficeExerciseObjectScopeByCanon1336p3i2', 'RevisedNamedOfficeExerciseTargetByCanon1336p3i2',
        'RevisedAttachedTaskTargetByCanon1336p3i2', 'RevisedOfficeExerciseParentByCanon1336p3i2',
        'RevisedOfficeExerciseObjectIncludedByCanon1336p3i2',
        'RevisedOfficeExerciseLocationIncludedByCanon1336p3i2', 'RevisedOfficeExerciseProhibitionByCanon1336p3i2',
        'RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2',
        'canon1336p3i2_2021_covered_object_and_location_establish_scope',
        'canon1336p3i2_2021_missing_object_or_location_no_this_covered_scope',
        'canon1336p3i2_office_or_function_prohibition_classification'],
    (1336, 'p3i3'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'RevisedExpiatoryPowerActKindByCanon1336', 'RevisedExpiatoryPowerActScopeByCanon1336',
        'SuspensionActScopeByCanon1333p1', 'SuspensionActIncludedByCanon1333p1',
        'RevisedOrderActProhibitionCoversByCanon1336p3i3',
        'canon1336p3i3_2021_selected_order_act_within_prohibition_scope',
        'canon1336p3i3_2021_unselected_or_nonorder_act_no_this_scope',
        'canon1336p3i3_order_act_prohibition_classification'],
    (1336, 'p3i4'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'RevisedExpiatoryPowerActKindByCanon1336', 'RevisedExpiatoryPowerActScopeByCanon1336',
        'SuspensionActScopeByCanon1333p1', 'SuspensionActIncludedByCanon1333p1',
        'RevisedGovernanceActProhibitionCoversByCanon1336p3i4',
        'canon1336p3i4_2021_selected_governance_act_within_prohibition_scope',
        'canon1336p3i4_2021_unselected_or_nongovernance_act_no_this_scope',
        'canon1336p3i4_governance_act_prohibition_classification'],
    (1336, 'p3i5'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'RevisedRightOrInsigniaExerciseByCanon1336p3i5', 'RevisedRightOrInsigniaActionListedByCanon1336p3i5',
        'RevisedRightOrInsigniaProhibitionByCanon1336p3i5', 'RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5',
        'canon1336p3i5_2021_exact_listed_exercise_or_use_within_prohibition',
        'canon1336p3i5_2021_unlisted_or_unspecified_action_no_covered_scope',
        'canon1336p3i5_right_privilege_or_title_prohibition_classification'],
    (1336, 'p3i6'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'ElectoralOrCollegialTargetByCanon1336p3i6', 'ElectoralOrCollegialProhibitionByCanon1336p3i6',
        'ElectoralOrCollegialTargetListedByCanon1336p3i6', 'ElectoralOrCollegialProhibitionCoversByCanon1336p3i6',
        'canon1336p3i6_2021_listed_voice_or_voting_participation_in_selected_scope',
        'canon1336p3i6_2021_unlisted_or_unselected_participation_no_scope',
        'canon1336p3i6_electoral_or_collegial_participation_prohibition_classification'],
    (1336, 'p3i7'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'DressKindByCanon1336p3i7', 'DressWearingProhibitionByCanon1336p3i7',
        'DressWearingProhibitionCoversByCanon1336p3i7',
        'canon1336p3i7_2021_specified_ecclesiastical_or_religious_wearing_is_covered',
        'canon1336p3i7_2021_nonwearing_no_this_prohibition_scope',
        'canon1336p3i7_ecclesiastical_or_religious_dress_prohibition_classification'],
    (1336, 'p4'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4_all_deprivations_are_the_five_listed_kinds', 'canon1336p4_deprivations_are_distinct_from_prohibitions'],
    (1336, 'p4i1'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'RevisedOfficeExerciseTargetByCanon1336p3i2', 'RevisedOfficeExerciseObjectScopeByCanon1336p3i2',
        'RevisedOfficeExerciseObjectIncludedByCanon1336p3i2', 'RevisedOfficeObjectDeprivationByCanon1336p4i1',
        'RevisedOfficeObjectDeprivationCoversByCanon1336p4i1',
        'canon1336p4i1_2021_selected_held_object_within_deprivation_scope',
        'canon1336p4i1_2021_unheld_or_unselected_object_no_this_scope',
        'canon1336p4i1_office_or_function_deprivation_classification'],
    (1336, 'p4i2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'FacultyTargetByCanon1336p4i2', 'FacultyDeprivationByCanon1336p4i2',
        'FacultyListedByCanon1336p4i2', 'FacultyDeprivationCoversByCanon1336p4i2',
        'canon1336p4i2_2021_held_specified_confession_or_preaching_faculty_covered',
        'canon1336p4i2_2021_unheld_or_unspecified_faculty_no_this_scope',
        'canon1336p4i2_confession_or_preaching_faculty_deprivation_classification'],
    (1336, 'p4i3'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'PowerDeprivationTargetByCanon1336p4i3', 'DelegatedGovernancePowerDeprivationByCanon1336p4i3',
        'DelegatedGovernancePowerListedByCanon1336p4i3', 'DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3',
        'canon1336p4i3_2021_held_specified_delegated_power_covered',
        'canon1336p4i3_2021_nondelegated_power_no_this_deprivation_scope',
        'canon1336p4i3_delegated_governance_power_deprivation_classification'],
    (1336, 'p4i4'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'OriginalExpiatoryRestrictedObjectByCanon1336p1i2', 'OriginalExpiatoryObjectAtIssueByCanon1336p1i2',
        'RevisedRightOrInsigniaDeprivationByCanon1336p4i4',
        'RevisedRightOrInsigniaDeprivationObjectListedByCanon1336p4i4',
        'RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4',
        'canon1336p4i4_2021_held_specified_listed_object_deprivation',
        'canon1336p4i4_2021_unlisted_unheld_or_unspecified_no_scope',
        'canon1336p4i4_right_privilege_insignia_or_title_deprivation_classification'],
    (1336, 'p4i5'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind',
        'RemunerationDeprivationExtentByCanon1336p4i5', 'RemunerationDeprivationByCanon1336p4i5',
        'ClericalSustenanceCaseByCanon1350p1', 'ClericalSustenanceMustBeProtectedByCanon1350p1',
        'NecessaryMeansForDecentSustenancePreservedByCanon1350p1', 'ClericalSustenanceSafeguardSatisfiedByCanon1350p1',
        'RemunerationSustenanceSafeguardByCanon1336p4i5', 'RemunerationDeprivationCatalogueGateByCanon1336p4i5',
        'canon1336p4i5_2021_held_ecclesiastical_remuneration_guidelines_and_support',
        'canon1336p4i5_2021_cleric_lacking_necessary_sustenance_no_this_gate',
        'canon1336p4i5_ecclesiastical_remuneration_deprivation_classification'],
    (1336, 'p5'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p5_dismissal_is_its_own_penalty_classification'],
    (1337, 'p1'): ['ResidencePenaltyClericalStatusByCanon1337p1', 'ResidencePenaltyTargetByCanon1337p1',
        'ResidencePenaltyKindByCanon1337p1', 'TargetCoveredByResidencePenaltyByCanon1337p1',
        'ResidencePenaltyScopeByCanon1336', 'RevisedResidencePenaltyPersonalAndLocationScopeByCanon1337p1',
        'canon1337p1_2021_specified_residence_and_personal_scope_qualify',
        'canon1337p1_2021_nonsecular_target_prescription_needs_religious_constitution_scope',
        'canon1337p1_residence_penalty_excludes_noncleric_nonreligious'],
    (1337, 'p2'): ['ResidencePenaltyLocationByCanon1336', 'ResidencePrescriptionByCanon1337p2',
        'LocalOrdinaryConsentByCanon1337p2', 'DesignatedHouseExceptionByCanon1337p2',
        'ResidencePrescriptionPermittedByCanon1337p2',
        'canon1337p2_2021_local_consent_or_designated_house_screen',
        'canon1337p2_2021_absent_consent_and_exception_blocks_screen',
        'canon1337p2_no_local_consent_requires_designated_house_exception'],
    (1338, 'p1'): ['ExpiatoryEffectScopeByCanon1338p1', 'ConstitutingSuperiorAuthorityStatusByCanon1338p1',
        'RevisedExpiatoryEffectCaseByCanon1338p1', 'ExpiatoryAuthorityReviewMatchesByCanon1338p1',
        'RevisedExpiatoryEffectWithinReferenceByCanon1338p1', 'RevisedExpiatoryEffectExcludedByCanon1338p1',
        'RevisedExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1',
        'canon1338p1_2021_outside_constituting_superior_excludes_listed_penalty_effect',
        'canon1338p1_2021_listed_penalty_effect_requires_superior_competence',
        'canon1338p1_2021_excluded_effect_cannot_survive_authority_screen'],
    (1338, 'p2'): ['Canon1338PenaltyEffect', 'OrderExerciseProhibitionRecognizedByCanon1338p2', 'DeprivationExcludedByCanon1338p2', 'canon1338p2_order_exercise_whole_or_some_acts_recognized', 'canon1338p2_order_power_and_academic_degree_deprivation_forbidden', 'canon1338p2_recognized_order_prohibition_not_excluded_deprivation'],
    (1338, 'p3'): ['ExpiatoryProhibitionEmergencyByCanon1338p3', 'ExpiatoryRestrictionExceptionReviewedByCanon1338p3', 'Canon1336ParagraphOfPenaltyKind', 'IdentifiedCensureExceptionByCanon1335', 'ProhibitionSuspendedByCanon1335p2', 'ProhibitionSuspendedByCanon1338p3', 'canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions', 'canon1338p3_2021_unlisted_paragraph_no_suspension_under_this_referral', 'canon1338p3_2021_mismatched_restriction_or_unestablished_exception_no_suspension'],
    (1338, 'p4'): ['ExpiatoryPenaltyEstablishingInstrumentByCanon1338p4', 'AutomaticExpiatoryPenaltyByCanon1338p4', 'ListedProhibitionRouteByCanon1338p4', 'AdditionalEstablishmentRouteByCanon1338p4', 'AutomaticExpiatoryCatalogueGateByCanon1338p4', 'ExpressAutomaticExpiatoryModeScreenByCanon1338p4And1314', 'canon1338p4_listed_prohibition_or_additional_establishment_qualifies_catalogue', 'canon1338p4_unlisted_automatic_expiatory_penalty_needs_law_or_precept', 'canon1338p4_neither_route_no_automatic_catalogue_ground', 'canon1338p4_catalogue_alone_does_not_supply_express_automatic_mode'],
    (1338, 'p5'): ['Canon1336ParagraphOfPenaltyKind', 'NullityExcludedFromReferencedProhibitionByCanon1338p5', 'canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity', 'canon1338p5_nonprohibition_outside_this_exclusion'],
    (1339, 'p1'): ['RemedyOrdinaryActorByCanon1339', 'OrdinaryActsPersonallyOrThroughAnotherByCanon1339', 'WarningCaseByCanon1339p1', 'InvestigatedGraveSuspicionByCanon1339p1', 'WarningPermittedByCanon1339p1', 'canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route', 'canon1339p1_warning_permission_requires_ordinary_or_mandated_actor', 'canon1339p1_ordinary_may_warn_on_either_source_ground'],
    (1339, 'p2'): ['CorrectionCaseByCanon1339p2', 'CorrectionGroundByCanon1339p2', 'CorrectionModeAdaptedByCanon1339p2', 'CorrectionPermittedByCanon1339p2', 'canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction', 'canon1339p2_wrong_person_or_fact_no_source_correction_permission'],
    (1339, 'p3'): ['RemedyRecordCaseByCanon1339p3', 'RecordedRemedyKindByCanon1339p3', 'RemedyRecordRequiredByCanon1339p3', 'RemedyHasRequiredRecordByCanon1339p3', 'RemedyRecordDutyUnfulfilledByCanon1339p3', 'canon1339p3_undocumented_warning_or_correction_lacks_required_record', 'canon1339p3_same_document_and_relevant_secret_archive_fulfils_record_requirement', 'canon1339p3_2021_warning_or_correction_must_have_secret_record'],
    (1339, 'p4'): ['PenalPreceptEscalationCaseByCanon1339p4', 'FailedRemedyGroundByCanon1339p4', 'PenalPreceptRequiredByCanon1339p4', 'PenalPreceptResponseSatisfiesByCanon1339p4', 'PenalPreceptDutyUnfulfilledByCanon1339p4', 'canon1339p4_ordinary_must_issue_precise_penal_precept_on_either_ground', 'canon1339p4_no_failed_remedy_and_no_futility_review_no_duty_under_this_clause', 'canon1339p4_unfulfilled_duty_without_precise_issued_precept', 'canon1339p4_response_requires_actual_precise_precept_to_this_subject'],
    (1339, 'p5'): ['VigilanceCaseByCanon1339p5', 'VigilanceRequiredByCanon1339p5', 'VigilanceRelapseEmphasisByCanon1339p5', 'VigilanceResponseSatisfiesByCanon1339p5', 'VigilanceDutyUnfulfilledByCanon1339p5', 'canon1339p5_gravity_requires_vigilance_even_without_relapse_ground', 'canon1339p5_relapse_emphasizes_gravity_based_vigilance', 'canon1339p5_vigilance_required_even_after_penalty', 'canon1339p5_same_person_and_decree_determined_measure_response', 'canon1339p5_gravity_based_duty_persists_without_actual_vigilance_response'],
    (1340, 'p1'): ['PenanceWorkCaseByCanon1340p1', 'PenanceWorkCategoryByCanon1340p1', 'IsExternalPenanceWorkByCanon1340',
                   'canon1340p1_external_penance_is_work_of_religion_piety_or_charity',
                   'canon1340p1_external_penance_requires_specific_work_and_named_category',
                   'canon1340p1_outside_external_forum_no_this_definition'],
    (1340, 'p2'): ['PenanceImpositionByCanon1340', 'TransgressionOccultStatusByCanon1340p2', 'PenancePublicStatusByCanon1340p2', 'PublicPenanceExcludedByCanon1340p2', 'canon1340p2_occult_transgression_never_gets_public_penance', 'canon1340p2_nonpublic_penance_outside_this_exclusion'],
    (1340, 'p3'): ['OrdinaryPenanceAdditionByCanon1340p3', 'PenanceAdditionPowerByCanon1340p3', 'PenanceAdditionPrudentChoiceScreenByCanon1340p3', 'canon1340p3_ordinary_has_discretionary_power_for_listed_penal_remedy', 'canon1340p3_2021_ordinary_may_add_penance_to_warning_or_correction', 'canon1340p3_no_reviewed_prudent_choice_no_this_addition_screen'],
    (1341, 'main'): ['PastoralEndAdequacyByCanon1341', 'PastoralRouteReviewByCanon1341', 'PastoralRouteInsufficientByCanon1341', 'Canon1341VersionedReview', 'RevisedProcedurePromotionConditionByCanon1341', 'RevisedProcedurePromotionDutyByCanon1341', 'ProcedurePromotionResponseByCanon1341', 'canon1341_2021_reviewed_insufficiency_creates_promotion_duty', 'canon1341_2021_warning_without_reviewed_insufficiency_blocks_this_duty'],
    (1342, 'p1'): ['OriginalCanon1342DecreeAct', 'OriginalCanon1342DecreeCase', 'DecreePenaltyPrerequisitesByCanon1342', 'DecreeProcedureReviewByCanon1342p1', 'DecreeNoticeDefenseOrNonappearanceByCanon1342p1', 'DecreeProcedureObservedByCanon1342p1', 'RevisedDecreeSourceRouteByCanon1342p1', 'canon1342p1_2021_penalty_decrees_require_just_cause_and_referred_procedure', 'canon1342p1_2021_missing_procedure_review_blocks_penalty_decree_route', 'canon1342p1_2021_remedy_and_penance_routes_have_no_penalty_just_cause_gate'],
    (1342, 'p2'): ['DecreePenaltyDurationStatusByCanon1342p2', 'ConstitutingInstrumentKindByCanon1342p2', 'ConstitutingDecreeBarStatusByCanon1342p2', 'DecreePenaltyExclusionReviewByCanon1342p2', 'DecreeConstitutingInstrumentMatchesByCanon1342p2', 'DecreePenaltyHasExclusionByCanon1342p2', 'DecreePenaltyActExcludedByCanon1342p2', 'DecreePenaltySurvivesExclusionReviewByCanon1342p2', 'canon1342p2_2021_perpetual_or_forbidden_penalty_cannot_use_decree', 'canon1342p2_established_exclusion_no_survival'],
    (1342, 'p3'): ['Canon1342p3TransferCase', 'JudgeRuleTransferredToSuperiorByCanon1342p3', 'canon1342p3_2021_nonprocedural_judge_rule_transfers_to_decree_superior'],
    (1343, 'main'): ['JudicialPenaltyChoiceGrantByCanon1343', 'JudicialPenaltyChoicePowerByCanon1343', 'JudicialChoiceByCanon1343', 'RevisedJudicialDispositionByCanon1343', 'Canon1326ReviewMatchesJudicialChoiceByCanon1343', 'RevisedOptionalDecisionScreenByCanon1343', 'JudicialDecisionRequiredByCanon1343', 'RevisedDecisionCriteriaByCanon1343', 'RevisedJudicialAdjustmentScreenByCanon1343', 'RevisedDecisionResponseByCanon1343', 'JudicialDecisionDutyUnfulfilledByCanon1343', 'canon1343_2021_optional_penalty_grant_creates_decision_duty', 'canon1343_2021_reviewed_optional_and_case_suitable_adjustment', 'canon1343_mandatory_1326p3_penalty_blocks_discretionary_tempering', 'canon1343_no_authorized_choice_no_tempering_route', 'canon1343_2021_unfulfilled_decision_duty_without_conforming_response'],
    (1344, 'main'): ['JudicialDiscretionByCanon1344'],
    (1344, 'maini1'): ['JudicialDiscretionByCanon1344', 'PenaltyDefermentReviewByCanon1344i1', 'DefermentReviewedGroundByCanon1344i1', 'UrgentScandalRepairStatusByCanon1344', 'MayDeferPenaltyByCanon1344i1', 'RevisedOptionAvailableByCanon1344', 'canon1344i1_urgent_scandal_repair_need_blocks_deferment', 'canon1344i1_2021_reviewed_later_opportunity_and_no_urgent_scandal', 'canon1344i1_2021_no_reviewed_absence_of_urgent_need_no_deferment', 'canon1344i1_2021_same_or_earlier_time_no_deferment'],
    (1344, 'maini2'): ['JudicialDiscretionByCanon1344', 'PenaltyMitigationReviewByCanon1344i2', 'CivilPenaltyStatusByCanon1344i2', 'InflictedHarmRepairStatusByCanon1344i2', 'OffenderReformedAndRepairedScandalByCanon1344i2', 'HarmRepairRequirementByCanon1344i2', 'CivilPunishmentGroundByCanon1344i2', 'MayAbstainOrMitigateByCanon1344i2', 'RevisedOptionAvailableByCanon1344', 'canon1344i2_civil_punishment_is_a_separate_ground_for_mitigation', 'canon1344i2_without_reform_reparation_or_civil_punishment_no_mitigation_route', 'canon1344i2_2021_reviewed_ground_opens_three_options', 'canon1344i2_2021_unrepaired_inflicted_harm_no_first_ground'],
    (1344, 'maini3'): ['JudicialDiscretionByCanon1344', 'ExpiatorySuspensionReviewByCanon1344i3', 'JudgeSetRelapsePeriodByCanon1344i3', 'JudgeSetPeriodReviewMatchesByCanon1344i3', 'ExpiatorySuspensionGroundByCanon1344i3', 'PenalRelapseReviewByCanon1344i3', 'RelapseWithinSameJudgeSetPeriodByCanon1344i3', 'PriorPenalActionPrescriptionStatusByCanon1344i3', 'PriorPenalActionNotPrescribedByCanon1344i3', 'MaySuspendExpiatoryPenaltyByCanon1344i3', 'RevisedOptionAvailableByCanon1344', 'RelapseRequiresPenaltyForBothOffensesByCanon1344i3', 'canon1344i3_2021_first_offense_suspension_with_reviewed_period', 'canon1344i3_relapse_under_actual_suspension_and_unprescribed_prior_action', 'canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty', 'canon1344i3_no_actual_suspension_no_cumulative_relapse_duty'],
    (1345, 'main'): ['RevisedAbstentionCaseByCanon1345', 'RevisedMayAbstainByCanon1345', 'RevisedPunishmentRequiredByCanon1345'],
    (1346, 'p1'): ['OffensePenaltyAggregationCaseByCanon1346', 'OrdinaryOnePenaltyPerOffenseByCanon1346', 'canon1346p1_ordinary_penalty_count_matches_offense_count'],
    (1346, 'p2'): ['RevisedPenaltyAggregationByCanon1346p2', 'OriginalModerationPowerByCanon1346', 'MayModerateExcessivePenaltyAccumulationByCanon1346p2', 'MayPlaceOffenderUnderVigilanceByCanon1346p2', 'canon1346p2_moderation_requires_multiple_offenses_and_excessive_accumulation', 'canon1346p2_2021_judge_may_moderate_within_equitable_limits', 'canon1346p2_2021_judge_may_also_place_same_offender_under_vigilance'],
    (1347, 'p1'): ['CensureWarningCaseByCanon1347', 'CensureValidityRequirementByCanon1347', 'canon1347p1_censure_requires_warning_and_adequate_repentance_time', 'canon1347p1_warning_omission_blocks_validity_requirement'],
    (1347, 'p2'): ['CensureContumacyCaseByCanon1347', 'ContumacyDepartedByCanon1347p2', 'canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise'],
    (1348, 'main'): ['PenalDispositionByCanon1348', 'PastoralMeasureByCanon1348', 'PostDispositionPastoralCareByCanon1348', 'PastoralResponseAvailableByCanon1348', 'canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure', 'canon1348_penal_remedy_requires_warranting_circumstances', 'canon1348_acquittal_does_not_itself_establish_guilt'],
    (1349, 'main'): ['PenaltyDeterminationStatusByCanon1349', 'IndeterminatePenaltyCandidateByCanon1349', 'AbsoluteGravityReviewByCanon1349', 'IndeterminatePenaltySelectionByCanon1349', 'RevisedProportionalityReviewByCanon1349', 'RevisedIndeterminateSelectionScreenByCanon1349', 'canon1349_prohibits_perpetual_penalty_selection', 'canon1349_2021_requires_both_proportionality_parameters', 'canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case', 'canon1349_2021_proportionate_nonperpetual_selection_meets_screen'],
    (1350, 'p1'): ['ClericalPenaltyKindByCanon1350', 'ClericalSustenanceCaseByCanon1350p1', 'ClericalSustenanceMustBeProtectedByCanon1350p1', 'NecessaryMeansForDecentSustenancePreservedByCanon1350p1', 'ClericalSustenanceSafeguardSatisfiedByCanon1350p1', 'canon1350p1_penalty_except_dismissal_protects_necessary_sustenance', 'canon1350p1_dismissal_is_outside_the_general_support_protection', 'canon1350p1_no_required_means_may_be_lost_under_safeguard'],
    (1350, 'p2'): ['DismissalCareCaseByCanon1350p2', 'OrdinaryMustProvideForDismissedClericByCanon1350p2', 'DismissalAssistanceKindByCanon1350p2', 'DismissalAssistanceMethodByCanon1350p2', 'DismissalCareProposalByCanon1350p2', 'RevisedFeasibleCareMethodByCanon1350p2', 'RevisedBestPossibleCareScreenByCanon1350p2', 'canon1350p2_ordinary_provides_for_needy_dismissed_cleric', 'canon1350p2_2021_prohibited_conferral_no_this_care_screen', 'canon1350p2_2021_best_feasible_nonconferral_care_meets_local_screen'],
    (1351, 'main'): ['AuthorityRoleByCanon1351', 'ExpressExceptionReviewByCanon1351', 'ContinuingPenaltyByCanon1351', 'PersonalPenaltyContinuityGroundByCanon1351', 'PenaltyBindsAtLocationByCanon1351', 'PenaltyContinuesByCanon1351', 'RevisedAuthorityRightEndedForPenaltyByCanon1351', 'canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise', 'canon1351_2021_declaring_authority_right_ceasing_does_not_end_penalty', 'canon1351_2021_penalty_binds_at_place_without_applicable_exception', 'canon1351_express_legal_exception_blocks_continuity_rule'],
    (1352, 'p1'): ['SacramentalProhibitionActByCanon1352p1', 'SacramentalReceptionProhibitionCaseByCanon1352p1', 'SuspensionByDangerOfDeathByCanon1352p1', 'canon1352p1_danger_of_death_suspends_sacramental_prohibition', 'canon1352p1_no_current_danger_no_suspension_under_this_clause'],
    (1352, 'p2'): ['DeclarationReviewByCanon1352p2', 'NotorietyReviewByCanon1352p2', 'PenaltyObservanceByCanon1352', 'UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2', 'ObservanceDutySuspendedByCanon1352p2', 'WholeObservanceDutySuspendedByCanon1352p2', 'PartialObservanceDutySuspendedByCanon1352p2', 'canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension', 'canon1352p2_2021_current_local_risk_suspends_affected_observance', 'canon1352p2_2021_partial_suspension_does_not_establish_whole'],
    (1353, 'main'): ['PenalDecisionKindByCanon1353', 'PenalDecisionActionByCanon1353', 'PenalChallengeKindByCanon1353', 'PenalChallengeByCanon1353', 'PenalAppealByCanon1353', 'MatchingPenalChallengeRouteByCanon1353', 'ActivePenalChallengeByCanon1353', 'PenalDecisionSuspensiveEffectByCanon1353', 'ExecutionSuspendedByCanon1353', 'canon1353_filed_appeal_or_recourse_suspends_execution', 'canon1353_no_appeal_means_no_suspensive_effect_under_this_rule'],
    (1354, 'p1'): ['PenalNormByCanon1354', 'DispensationRemissionCaseByCanon1354p1', 'DispensationOrExemptionPowerByCanon1354p1', 'RemissionCompetenceByCanon1354p1', 'canon1354p1_2021_same_norm_dispensation_or_exemption_establishes_competence', 'canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence'],
    (1354, 'p2'): ['PenalNormByCanon1354', 'PenalNormRemissionGrantByCanon1354p2', 'MayGrantRemissionPowerByCanon1354p2', 'RemissionCompetenceByCanon1354p2', 'canon1354p2_2021_constituting_norm_can_grant_remission_power', 'canon1354p2_2021_actual_grant_establishes_additional_competence', 'canon1354p2_without_specific_law_or_precept_empowerment_no_competence'],
    (1354, 'p3'): ['ReservedRemissionRecipientByCanon1354p3', 'ApostolicRemissionReservationByCanon1354p3', 'StrictReservationInterpretationDutyByCanon1354p3', 'ReservationRespectedByCanon1354p3', 'canon1354p3_reservation_must_be_interpreted_strictly', 'canon1354p3_2021_qualified_strict_scope_respects_reservation', 'canon1354p3_no_extra_case_under_respected_strict_interpretation'],
    (1355, 'p1'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p1_promoting_ordinary_remits_unreserved_penalty', 'canon1355p1_decree_imposing_ordinary_has_separate_remission_route'],
    (1355, 'p1i1'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p1_promoting_ordinary_remits_unreserved_penalty', 'canon1355p1_decree_imposing_ordinary_has_separate_remission_route', 'canon1355p1_promoter_route_requires_promoting_ordinary_to_promote'],
    (1355, 'p1i2'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p1i2_local_ordinary_requires_place_and_consultation'],
    (1355, 'p2'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession'],
    (1355, 'p2i1'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p2i1_ordinary_can_remit_undeclared_automatic_penalty_of_subject'],
    (1355, 'p2i2'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense'],
    (1355, 'p2i3'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession'],
    (1356, 'p1'): ['PreceptRemissionRoleByCanon1356', 'PreceptPenaltyRemissionByCanon1356', 'CanRemitPreceptPenaltyByCanon1356p1', 'canon1356p1_apostolic_see_precept_is_outside_these_remission_powers'],
    (1356, 'p1i1'): ['PreceptRemissionRoleByCanon1356', 'PreceptPenaltyRemissionByCanon1356', 'MayRemitPreceptPenaltyByCanon1356p1p2', 'canon1356p1i1_precept_author_may_remit_after_required_consultation'],
    (1356, 'p1i2'): ['PreceptRemissionRoleByCanon1356', 'PreceptPenaltyRemissionByCanon1356', 'MayRemitPreceptPenaltyByCanon1356p1p2', 'canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation'],
    (1356, 'p1i3'): ['PreceptRemissionRoleByCanon1356', 'PreceptPenaltyRemissionByCanon1356', 'MayRemitPreceptPenaltyByCanon1356p1p2', 'canon1356p1i3_local_ordinary_may_remit_after_required_consultation'],
    (1356, 'p2'): ['PreceptPenaltyRemissionByCanon1356', 'ConsultationSatisfiedByCanon1356p2', 'canon1356p2_consultation_or_extraordinary_impossibility_is_required', 'canon1356p2_extraordinary_impossibility_satisfies_consultation_gate'],
    (1357, 'p1'): ['ConfessionalCensureByCanon1357', 'ConfessionalRemissionByCanon1357',
        'RemissionPermittedInConfessionByCanon1357p1',
        'canon1357p1_undeclared_excommunication_with_faculty_and_hardship_permits_remission',
        'canon1357p1_undeclared_interdict_with_faculty_and_hardship_permits_remission',
        'canon1357p1_suspension_has_no_confessional_exception_route',
        'canon1357p1_declared_censure_cannot_use_undeclared_confessional_remission_route'],
    (1357, 'p2'): ['ConfessionalRemissionByCanon1357', 'ReferralBurdenByCanon1357p2', 'canon1357p2_failure_to_refer_within_month_fails_referral_burden'],
    (1357, 'p3'): ['ConfessionalRemissionByCanon1357', 'ReferralRequiredAfterCanon976DangerByCanon1357p3'],
    (1358, 'p1'): ['CensureRemissionCaseByCanon1358', 'CensureRemissionMayBeGrantedByCanon1358p1', 'CensureRemissionNotDeniedByCanon1358p1', 'canon1358p1_censure_not_remitted_while_contumacy_remains', 'canon1358p1_reparation_condition_still_applies_after_contumacy_ends', 'canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation', 'canon1358p1_denial_after_contumacy_and_reparation_fails'],
    (1358, 'p2'): ['CensureRemissionCaseByCanon1358', 'PastoralRemedyMayAccompanyRemissionByCanon1358p2', 'canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission'],
    (1359, 'main'): ['MultiplePenaltyRemissionByCanon1359', 'PenaltyRemittedByCanon1359', 'canon1359_explicit_remission_does_not_remit_unlisted_penalty', 'canon1359_general_remission_excludes_maliciously_omitted_penalties'],
    (1360, 'main'): ['RemissionCoercionByCanon1360', 'RemissionInvalidByCanon1360', 'canon1360_force_extorted_remission_is_invalid', 'canon1360_grave_fear_extorted_remission_is_invalid', 'canon1360_fraud_extorted_remission_is_invalid'],
    (1361, 'p1'): ['RemissionFormByCanon1361', 'RevisedRecipientModePermittedByCanon1361p1', 'canon1361p1_absent_recipient_is_independent_of_conditional_grant'],
    (1361, 'p2'): ['RemissionFormByCanon1361', 'ExternalForumFormCompliesByCanon1361p2', 'canon1361p2_external_forum_remission_requires_writing_without_grave_cause'],
    (1361, 'p3'): ['RemissionFormByCanon1361', 'DisclosureAllowedByCanon1361p3', 'canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden'],
    (1361, 'p4'): ['RemissionFormByCanon1361', 'ReparationConditionForRemissionByCanon1361p4', 'ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4', 'canon1361p4_unrepaired_damage_blocks_remission', 'canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted'],
    (1362, 'p1'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodByCanon1362p1', 'canon1362p1_general_action_period_is_three_years'],
    (1362, 'p1i1'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodByCanon1362p1', 'canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period'],
    (1362, 'p1i2'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodByCanon1362p1', 'canon1362p1_enumerated_action_period_is_seven_years', 'canon1362p1_canon1398p1_action_period_is_twenty_years'],
    (1362, 'p1i3'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodByCanon1362p1', 'canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter'],
    (1362, 'p2'): ['OffensePatternReviewByCanon1362p2', 'StatutoryPrescriptionStartDayByCanon1362p2', 'canon1362p2_permanent_or_habitual_offense_starts_at_cessation', 'canon1362p2_completed_offense_starts_on_commission_day'],
    (1362, 'p3'): ['BookVIIActionPrescriptionGateByCanon1362p3', 'BookVIITriggerForPrescriptionSuspensionByCanon1362p3', 'PrescriptionSuspendedByCanon1362p3', 'PrescriptionClockResumesByCanon1362p3', 'canon1362p3_no_book_vii_trigger_no_suspension', 'canon1362p3_suspension_expires_after_three_years', 'canon1362p3_process_cessation_resumes_prescription_clock'],
    (1363, 'p1'): ['PenaltyExecutionLimitationByCanon1363', 'ExecutionActionExtinguishedByCanon1363', 'canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement', 'canon1363_timely_execution_notice_blocks_extinction_by_this_rule'],
    (1363, 'p2'): ['PenaltyExecutionLimitationByCanon1363', 'ExecutionActionExtinguishedByCanon1363', 'canon1363_extra_judicial_penalty_uses_same_execution_limitation'],
    (1364, 'p1'): ['FaithOffenseKindByCanon1364', 'FaithOffenseAssessmentByCanon1364', 'ExcommunicationIncurredByCanon1364p1', 'canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication'],
    (1364, 'p2'): ['FaithOffenseAssessmentByCanon1364', 'AdditionalPenaltyPermittedByCanon1364p2', 'canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route'],
    (1365, 'main'): ['Canon1365DoctrineCategory', 'TeachingOffenseAssessmentByCanon1365', 'CensureRequiredByCanon1365', 'OfficeDeprivationRequiredByCanon1365', 'canon1365_retraction_after_admonition_blocks_this_censure_route'],
    (1366, 'main'): ['AppealAgainstPontificalActByCanon1366', 'CensureTriggerByCanon1366', 'canon1366_appeal_to_council_or_college_triggers_censure'],
    (1367, 'main'): ['ChildReligiousUpbringingByCanon1367', 'PenalTriggerByCanon1367',
        'Canon1367PenaltyDirectiveFulfilled', 'Canon1367PenaltyDirective',
        'canon1367_parent_or_guardian_transfer_for_noncatholic_upbringing_creates_penalty_directive',
        'canon1367_nonresponsible_actor_has_no_penalty_directive'],
    (1368, 'main'): ['PublicReligiousOffenseByCanon1368', 'PenalTriggerByCanon1368',
        'Canon1368JustPenaltyDirective',
        'canon1368_public_expression_with_listed_offense_creates_just_penalty_directive',
        'canon1368_no_actual_listed_medium_no_public_offense_penalty_directive'],
    (1369, 'main'): ['ProfanationByCanon1369', 'PenalTriggerByCanon1369',
        'Canon1369JustPenaltyDirective',
        'canon1369_profanation_of_sacred_movable_or_immovable_object_creates_just_penalty_directive',
        'canon1369_nonprofane_conduct_has_no_profanation_penalty_directive'],
    (1370, 'p1'): ['ScopedViolenceCaseByCanon1370', 'Canon1370Effect', 'PhysicalViolenceAssessmentByCanon1370', 'Canon1370Effects', 'canon1370p1_force_against_actual_pontiff_with_automatic_conditions_yields_reserved_excommunication'],
    (1370, 'p2'): ['ScopedViolenceCaseByCanon1370', 'Canon1370Effect', 'PhysicalViolenceAssessmentByCanon1370', 'Canon1370Effects', 'canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension'],
    (1370, 'p3'): ['ScopedViolenceCaseByCanon1370', 'Canon1370Effect', 'PhysicalViolenceAssessmentByCanon1370', 'Canon1370Effects', 'canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect'],
    (1371, 'p1'): ['WarnedDisobedienceCaseByCanon1371', 'SameWarnedDisobedienceByCanon1371', 'EcclesialObligationOffensesByCanon1371', 'DisobedienceTriggerByCanon1371p1', 'RevisedDisobediencePenaltyKindByCanon1371p1', 'RevisedDisobediencePenaltyCandidateByCanon1371p1', 'RevisedDisobediencePenaltyKindAvailableByCanon1371p1', 'RevisedDisobediencePenaltyDutyByCanon1371p1', 'RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1', 'RevisedDisobediencePenaltyDutyFulfilledByCanon1371p1', 'canon1371p1_2021_warned_disobedience_requires_gravity_appropriate_listed_penalty', 'canon1371p1_2021_reviewed_listed_gravity_appropriate_candidate_is_available'],
    (1371, 'p2'): ['PenalObligationViolationCaseByCanon1371p2', 'EcclesialObligationOffensesByCanon1371', 'PenalObligationViolationByCanon1371p2', 'RevisedPenalObligationPenaltyCandidateByCanon1371p2', 'RevisedPenalObligationPenaltyDutyByCanon1371p2', 'RevisedPenalObligationPenaltyCandidateAvailableByCanon1371p2', 'RevisedPenalObligationPenaltyDutyFulfilledByCanon1371p2', 'canon1371p2_2021_penal_obligation_violation_requires_listed_penalty'],
    (1371, 'p3'): ['PerjuryActKindByCanon1371p3', 'PerjuryCaseByCanon1371p3', 'EcclesialObligationOffensesByCanon1371', 'PerjuryTriggerByCanon1371p3', 'RevisedPerjuryPenaltyCandidateByCanon1371p3', 'RevisedPerjuryPenaltyDutyByCanon1371p3', 'RevisedPerjuryPenaltyDutyFulfilledByCanon1371p3', 'canon1371p3_2021_perjury_in_assertion_or_promise_requires_just_penalty'],
    (1371, 'p4'): ['PontificalSecretViolationCaseByCanon1371p4', 'ExcludedPontificalSecretBy2019Instruction', 'EcclesialObligationOffensesByCanon1371', 'PontificalSecretViolationByCanon1371p4', 'RevisedPontificalSecretPenaltyCandidateByCanon1371p4', 'RevisedPontificalSecretPenaltyDutyByCanon1371p4', 'RevisedPontificalSecretPenaltyCandidateAvailableByCanon1371p4', 'RevisedPontificalSecretPenaltyDutyFulfilledByCanon1371p4', 'canon1371p4_2021_violation_of_actual_pontifical_secret_requires_listed_penalty', 'canon1371p4_2019_instruction_excluded_information_has_no_source_trigger'],
    (1371, 'p5'): ['ExecutablePenalDecisionKindByCanon1371p5', 'ExecutionDutyViolationCaseByCanon1371p5', 'EcclesialObligationOffensesByCanon1371', 'NonexecutionTriggerByCanon1371p5', 'NonexecutionPenaltyKindByCanon1371p5', 'NonexecutionPenaltyCandidateByCanon1371p5', 'NonexecutionPenaltyDutyByCanon1371p5', 'NonexecutionPenaltyDutyFulfilledByCanon1371p5', 'canon1371p5_2021_breach_of_executable_sentence_or_penal_decree_requires_just_penalty'],
    (1371, 'p6'): ['ReportingFailureCaseByCanon1371p6', 'EcclesialObligationOffensesByCanon1371', 'FailureToReportTriggerByCanon1371p6', 'RevisedReportingFailurePenaltyCaseByCanon1371p6', 'RevisedReportingFailurePenaltyDutyByCanon1371p6', 'RevisedReportingFailurePrimaryPenaltyAvailableByCanon1371p6', 'RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6', 'canon1371p6_no_canonical_reporting_duty_no_reporting_offense', 'canon1371p6_2021_negligent_failure_to_report_requires_listed_penalty', 'canon1371p6_required_additional_penalty_must_be_distinct_and_imposed'],
    (1372, 'main'): ['EcclesialLibertyInterferenceByCanon1372', 'EcclesialLibertyPenaltyByCanon1372', 'MinistryOrSacredUseCaseByCanon1372p1i1', 'ElectionInterferenceCaseByCanon1372p1i2', 'MinistryOrSacredUseInterferenceByCanon1372p1i1', 'ElectionInterferenceByCanon1372p1i2', 'RevisedLibertyInterferencePenaltyDutyByCanon1372', 'PenaltyRouteByCanon1372', 'RevisedLibertyInterferencePenaltyDutyFulfilledByCanon1372', 'canon1372_2021_listed_interference_requires_penalty', 'canon1372_offense_uses_canon1336_expiatory_penalty_range'],
    (1372, 'maini1'): ['EcclesialLibertyInterferenceByCanon1372', 'MinistryOrSacredUseCaseByCanon1372p1i1', 'MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1', 'SubsequentMinistryOrPowerIntimidationByCanon1372p1i1', 'MinistryOrSacredUseInterferenceByCanon1372p1i1', 'RevisedLibertyInterferencePenaltyDutyByCanon1372', 'canon1372p1i1_2021_ministry_or_use_interference_requires_listed_penalty', 'canon1372p1i1_intimidation_requires_subsequent_actual_exercise', 'canon1372p1i1_revised_trigger_is_ministry_impediment_or_intimidation'],
    (1372, 'maini2'): ['ElectionInterferenceCaseByCanon1372p1i2', 'EcclesialLibertyInterferenceByCanon1372', 'ElectionFreedomImpedimentByCanon1372p1i2', 'ElectionParticipantIntimidationByCanon1372p1i2', 'ElectionInterferenceByCanon1372p1i2', 'RevisedLibertyInterferencePenaltyDutyByCanon1372', 'canon1372p1i2_no_interference_or_intimidation_no_election_offense', 'canon1372p1i2_revised_trigger_is_election_impediment_or_intimidation', 'canon1372p1i2_2021_election_interference_requires_listed_penalty'],
    (1372, 'p1i1'): ['EcclesialLibertyInterferenceByCanon1372', 'MinistryOrSacredUseInterferenceByCanon1372p1i1'],
    (1372, 'p1i2'): ['EcclesialLibertyInterferenceByCanon1372', 'ElectionInterferenceByCanon1372p1i2', 'canon1372p1i2_no_interference_or_intimidation_no_election_offense'],
    (1373, 'main'): ['PublicIncitementByCanon1373', 'RevisedTargetByCanon1373', 'RevisedPublicHostilityIncitementByCanon1373', 'RevisedDisobedienceProvocationByCanon1373', 'PenalTriggerByCanon1373', 'RevisedInterdictOrJustPenaltyDutyByCanon1373', 'RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373', 'canon1373_nonpublic_conduct_does_not_meet_public_incitement_trigger', 'canon1373_2021_hostility_or_disobedience_requires_interdict_or_other_just_penalty', 'canon1373_revised_trigger_is_public_hostility_or_disobedience'],
    (1374, 'main'): ['AntiChurchAssociationByCanon1374', 'RevisedAssociationPenaltyKindByCanon1374', 'RevisedAssociationMembershipOffenseByCanon1374', 'RevisedAssociationPromotionOrDirectionOffenseByCanon1374', 'PenalTriggerByCanon1374', 'RevisedAssociationPenaltyByCanon1374', 'RevisedAssociationPenaltyDutiesFulfilledByCanon1374', 'canon1374_no_association_plot_no_membership_or_promotion_offense', 'canon1374_2021_member_just_penalty_route', 'canon1374_2021_promoter_or_director_interdict_route', 'canon1374_revised_trigger_is_joining_or_promotion_or_direction'],
    (1375, 'p1'): ['EcclesiasticalOfficeUsurpationByCanon1375', 'PenalTriggerByCanon1375p1', 'RevisedJustPenaltyDutyByCanon1375p1', 'RevisedJustPenaltyDutyFulfilledByCanon1375p1', 'canon1375p1_2021_actual_usurpation_requires_just_penalty', 'canon1375p1_revised_trigger_is_illegitimate_office_usurpation'],
    (1375, 'p2'): ['ReviewOfOfficeRetentionByCanon1375p2', 'EcclesiasticalOfficeUsurpationByCanon1375', 'EquivalentUsurpationByCanon1375p2', 'RevisedJustPenaltyDutyByCanon1375p2', 'RevisedJustPenaltyDutyFulfilledByCanon1375p2', 'canon1375p2_2021_equivalent_usurpation_requires_same_kind_of_penalty', 'canon1375p2_no_illegal_retention_after_deprivation_no_equivalent_usurpation', 'canon1375p2_no_effective_loss_before_retention_no_equivalence', 'canon1375p2_revised_trigger_is_illegal_retention_after_deprivation_or_cessation'],
    (1376, 'p1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'Canon1376p1ListedPenaltyDuty', 'canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty'],
    (1376, 'p1i1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'GoodsAppropriationOffenseByCanon1376p1i1', 'Canon1376p1ListedPenaltyDuty', 'canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty'],
    (1376, 'p1i2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'UnauthorizedGoodsAdministrationByCanon1376p1i2', 'Canon1376p1ListedPenaltyDuty', 'canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty'],
    (1376, 'p2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'GoodsJustPenaltyResponseByCanon1376p2', 'Canon1376p2JustPenaltyDuty', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty'],
    (1376, 'p2i1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'GoodsJustPenaltyResponseByCanon1376p2', 'GraveFaultGoodsOffenseByCanon1376p2i1', 'Canon1376p2JustPenaltyDuty', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty'],
    (1376, 'p2i2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'GoodsJustPenaltyResponseByCanon1376p2', 'GraveNegligenceGoodsOffenseByCanon1376p2i2', 'Canon1376p2JustPenaltyDuty', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty'],
    (1377, 'p1'): ['EcclesialBriberyByCanon1377', 'BriberyOfferTriggerByCanon1377p1', 'BriberyAcceptanceTriggerByCanon1377p1', 'canon1377p1_no_illicit_intent_no_bribery_offer_trigger'],
    (1377, 'p2'): ['EcclesialExcessChargeByCanon1377p2', 'ExcessChargeTriggerByCanon1377p2'],
    (1378, 'p1'): ['EcclesiasticalAbuseByCanon1378p1', 'AbuseTriggerByCanon1378p1'],
    (1378, 'p2'): ['NegligentEcclesiasticalAbuseByCanon1378p2', 'NegligentAbuseTriggerByCanon1378p2', 'canon1378p2_no_damage_or_scandal_no_negligent_abuse_route'],
    (1379, 'p1'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379'],
    (1379, 'p1i1'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'EucharisticAttemptByCanon1379p1i1', 'canon1379p1i1_no_eucharistic_attempt_by_unordained_person_no_trigger'],
    (1379, 'p1i2'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'AbsolutionOrConfessionAttemptByCanon1379p1i2'],
    (1379, 'p2'): ['RevisedAdditionalSacramentalPenaltyKindByCanon1379p2', 'RevisedAdditionalSacramentalPenaltyClassByCanon1379p2',
        'RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2', 'RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2',
        'RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2', 'Canon1379p2AdditionalPenaltyRoute',
        'RevisedAdditionalSacramentalPenaltyActuallyImposedByCanon1379p2', 'canon1379p2_2021_gravity_allows_reviewed_additional_penalty',
        'canon1379p2_2021_excommunication_included_with_reviewed_censure_conditions'],
    (1379, 'p3'): ['SacredOrderDegreeByCanon1379p3', 'AttemptedOrdinationPartyByCanon1379p3',
        'AttemptedOrdinationCaseByCanon1379p3', 'AttemptedOrdinationPartyIdentityByCanon1379p3', 'ReservedOrderOffenseByCanon1379p3',
        'ReservedLataeExcommunicationRouteByCanon1379p3', 'AttemptedOrdinationDismissalPermittedByCanon1379p3',
        'AttemptedOrdinationDismissalActuallyImposedByCanon1379p3',
        'canon1379p3_2021_each_actual_attempt_has_own_reviewed_excommunication_route',
        'canon1379p3_2021_reviewed_cleric_may_receive_dismissal'],
    (1379, 'p4'): ['ProhibitedRecipientAdministrationByCanon1379p4', 'DeliberateProhibitedRecipientOffenseByCanon1379p4',
        'ProhibitedRecipientSuspensionDutyByCanon1379p4', 'ProhibitedRecipientPenaltyResponseByCanon1379p4',
        'ProhibitedRecipientSuspensionRouteByCanon1379p4', 'ProhibitedRecipientSuspensionDutyFulfilledByCanon1379p4',
        'ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4', 'ProhibitedRecipientAdditionalPenaltyActuallyImposedByCanon1379p4',
        'canon1379p4_2021_deliberate_administration_requires_suspension',
        'canon1379p4_2021_addition_keeps_suspension_and_excludes_c1336p5'],
    (1379, 'p5'): ['RevisedSpecificSacramentalCaseByCanon1379p5', 'RevisedSacramentSimulationByCanon1379p5',
        'SimulatedSacramentOffenseByCanon1379p5', 'RevisedSimulationJustPenaltyDutyByCanon1379p5',
        'RevisedSimulationJustPenaltyFulfilledByCanon1379p5', 'canon1379p5_2021_simulation_outside_specific_cases_requires_just_penalty',
        'canon1379p5_2021_known_specific_same_act_excludes_residual_simulation'],
    (1380, 'main'): ['SacramentalSimonyRole', 'SacramentalSimonyFacts', 'SimoniacalSacramentalConduct', 'SimonyPenaltyChoiceByCanon1380', 'SimonyPenaltyResponseByCanon1380', 'RevisedSimonyPenaltyClassByCanon1380', 'PunishmentRequiredByCanon1380', 'RevisedSimonyPenaltyRouteByCanon1380', 'RevisedSimonyPenaltyDutyFulfilledByCanon1380', 'canon1380_simoniacal_sacramental_act_enters_enumerated_penalty_range', 'canon1380_2021_section_five_excluded_from_simony_penalty_route'],
    (1381, 'main'): ['SacredCommunicationOffenseByCanon1381', 'PenalTriggerByCanon1381', 'SacredCommunicationPenaltyResponseByCanon1381', 'JustPenaltyRequiredByCanon1381', 'JustPenaltyDutyFulfilledByCanon1381', 'canon1381_established_forbidden_sacred_communication_requires_just_penalty', 'canon1381_2021_known_permission_for_same_participation_excludes_offense'],
    (1382, 'p1'): ['ConsecratedSpeciesIdByCanon1367', 'RevisedConsecratedSpeciesCaseByCanon1382p1', 'RevisedAbicereScopeByCanon1382p1', 'ReservedSpeciesOffenseByCanon1382p1', 'RevisedReservedExcommunicationByCanon1382p1', 'SupplementalSpeciesPenaltyKindByCanon1367', 'RevisedSpeciesAdditionalPenaltyByCanon1382p1', 'RevisedClericAdditionalPenaltyPermittedByCanon1382p1', 'RevisedClericAdditionalPenaltyActuallyImposedByCanon1382p1', 'canon1382p1_sacrilegious_disposition_incur_reserved_excommunication', 'canon1382p1_2021_reviewed_distinct_clerical_addition_is_permitted'],
    (1382, 'p2'): ['SacredSpeciesOffenseByCanon1382', 'SacrilegiousConsecrationByCanon1382p2', 'SacredSpeciesPenaltyResponseByCanon1382', 'Canon1382p2PenaltyConsequences', 'canon1382p2_sacrilegious_consecration_penalty_tracks_gravity_and_allows_dismissal'],
    (1383, 'main'): ['MassStipendProfitByCanon1383', 'PenalTriggerByCanon1383',
        'MassStipendPenaltyResponseByCanon1383', 'MassStipendPenaltyChoiceByCanon1383',
        'PunishmentRequiredByCanon1383', 'ConformingPenaltyByCanon1383',
        'canon1383_illicit_mass_stipend_profit_enters_penalty_range',
        'canon1383_no_mass_stipend_source_blocks_this_penal_route',
        'canon1383_exemption_blocks_this_penal_route',
        'canon1383_selected_censure_or_c1336_penalty_requires_competent_ferendae_route',
        'canon1383_unproved_external_violation_blocks_penal_duty',
        'canon1383_mitigation_and_aggravation_require_distinct_adjustments'],
    (1384, 'main'): ['ReservedAbsolutionOffenseByCanon1384', 'PenalTriggerByCanon1384', 'ReservedAbsolutionPenaltyResponseByCanon1384', 'Canon1384ReservedPenaltyConsequences', 'canon1384_reviewed_violation_of_canon977_incurs_reserved_excommunication'],
    (1385, 'main'): ['ConfessionalSolicitationByCanon1385', 'PenalTriggerByCanon1385', 'ConfessionalSolicitationPenaltyResponseByCanon1385', 'Canon1385PenaltyConsequences', 'canon1385_confessional_solicitation_requires_gravity_based_penalties'],
    (1386, 'p1'): ['ConfessionalSealOffenseByCanon1386', 'DirectSealViolationByCanon1386p1', 'IndirectSealViolationByCanon1386p1', 'ConfessionalSealPenaltyResponseByCanon1386', 'Canon1386p1Consequences', 'canon1386p1_direct_and_indirect_seal_violations_have_distinct_penalty_routes'],
    (1386, 'p2'): ['ConfessionalSealOffenseByCanon1386', 'SecretViolationByCanon1386p2', 'ConfessionalSealPenaltyResponseByCanon1386', 'Canon1386p2Consequences', 'canon1386p2_interpreter_or_other_secret_violation_has_just_penalty_route'],
    (1386, 'p3'): ['ConfessionalSealOffenseByCanon1386', 'MaliciousRecordingOrPublicationByCanon1386p3', 'ConfessionalSealPenaltyResponseByCanon1386', 'Canon1386p3Consequences', 'canon1386p3_malicious_confessional_recording_has_gravity_based_penalty_route'],
    (1387, 'main'): ['EpiscopalConsecrationOffenseByCanon1387', 'ReservedPenaltyTriggerByCanon1387', 'EpiscopalConsecrationPenaltyResponseByCanon1387', 'Canon1387PenaltyConsequences', 'canon1387_unmandated_episcopal_consecration_penalizes_both_participants'],
    (1388, 'p1'): ['OrdinationJurisdictionOffenseByCanon1388', 'BishopOrdinationViolationByCanon1388p1', 'OrdinationPenaltyResponseByCanon1388', 'Canon1388p1PenaltyConsequences', 'canon1388p1_irregular_unlicensed_ordination_triggers_bishop_prohibition_and_recipient_suspension'],
    (1388, 'p2'): ['OrdinationJurisdictionOffenseByCanon1388', 'CandidateConcealmentViolationByCanon1388p2', 'OrdinationPenaltyResponseByCanon1388', 'Canon1388p2PenaltyConsequences', 'canon1388p2_voluntarily_concealed_censure_or_irregularity_triggers_suspension'],
    (1389, 'main'): ['UnlawfulSacredMinistryByCanon1389', 'PenalTriggerByCanon1389', 'ResidualSacredMinistryPenaltyResponseByCanon1389', 'Canon1389PenaltyConsequences', 'canon1389_uncovered_illicit_sacred_ministry_has_just_penalty_route'],
    (1390, 'p1'): ['CalumniousReportByCanon1390', 'CalumnyPenaltyResponseByCanon1390', 'ConfessorFalseReportByCanon1390p1', 'Canon1390p1PenaltyConsequences', 'canon1390p1_false_report_against_confessor_incurred_interdict_and_cleric_suspension'],
    (1390, 'p2'): ['CalumniousReportByCanon1390', 'CalumnyPenaltyResponseByCanon1390', 'OtherCalumnyByCanon1390p2', 'Canon1390p2PenaltyConsequences', 'canon1390p2_other_calumny_has_c1336_penalty_and_additional_censure_route'],
    (1390, 'p3'): ['CalumniousReportByCanon1390', 'CalumnyPenaltyResponseByCanon1390', 'Canon1390p3SatisfactionConsequence', 'canon1390p3_calumniator_must_make_congruous_satisfaction'],
    (1391, 'main'): ['EcclesiasticalDocumentOffenseByCanon1391', 'DocumentPenaltyResponseByCanon1391', 'Canon1391PenaltyConsequences', 'canon1391_established_document_offense_requires_gravity_proportionate_c1336_penalty'],
    (1391, 'maini1'): ['EcclesiasticalDocumentOffenseByCanon1391', 'DocumentPenaltyResponseByCanon1391', 'Canon1391PenaltyConsequences', 'canon1391_established_document_offense_requires_gravity_proportionate_c1336_penalty'],
    (1391, 'maini2'): ['EcclesiasticalDocumentOffenseByCanon1391', 'DocumentPenaltyResponseByCanon1391', 'Canon1391PenaltyConsequences', 'canon1391_established_document_offense_requires_gravity_proportionate_c1336_penalty'],
    (1391, 'maini3'): ['EcclesiasticalDocumentOffenseByCanon1391', 'DocumentPenaltyResponseByCanon1391', 'Canon1391PenaltyConsequences', 'canon1391_established_document_offense_requires_gravity_proportionate_c1336_penalty'],
    (1392, 'main'): ['ClericalMinistryAbandonmentByCanon1392', 'MinistryAbandonmentPenaltyResponseByCanon1392', 'Canon1392PenaltyConsequences', 'canon1392_six_month_intentional_abandonment_has_gravity_based_penalty_route'],
    (1393, 'p1'): ['EcclesialEconomicOffenseByCanon1393', 'EconomicPenaltyResponseByCanon1393', 'CommerceOffenseByCanon1393p1', 'Canon1393p1PenaltyConsequences', 'canon1393p1_prohibited_commerce_has_gravity_based_c1336_penalty_route'],
    (1393, 'p2'): ['EcclesialEconomicOffenseByCanon1393', 'EconomicPenaltyResponseByCanon1393', 'EconomicOffenseByCanon1393p2', 'Canon1393p2PenaltyConsequences', 'canon1393p2_economic_offense_requires_penalty_and_repair'],
    (1394, 'p1'): ['AttemptedMarriageByCanon1394', 'ClericalAttemptedMarriageByCanon1394p1', 'AttemptedMarriagePenaltyResponseByCanon1394', 'Canon1394p1PenaltyConsequences', 'canon1394p1_clerical_attempt_incurred_suspension_and_conditional_escalation'],
    (1394, 'p2'): ['AttemptedMarriageByCanon1394', 'NonclericalPerpetualReligiousAttemptByCanon1394p2', 'AttemptedMarriagePenaltyResponseByCanon1394', 'Canon1394p2PenaltyConsequences', 'canon1394p2_nonclerical_perpetual_vow_attempt_incurred_interdict'],
    (1395, 'p1'): ['ClericalSexualOffenseByCanon1395', 'ClericalSexualPenaltyResponseByCanon1395', 'Canon1395p1PenaltyConsequences', 'canon1395p1_established_clerical_conduct_triggers_suspension_and_persistent_escalation'],
    (1395, 'p2'): ['ClericalSexualOffenseByCanon1395', 'ClericalSexualPenaltyResponseByCanon1395', 'Canon1395p2PenaltyConsequences', 'canon1395p2_public_clerical_offense_has_just_penalty_route'],
    (1395, 'p3'): ['ClericalSexualOffenseByCanon1395', 'ClericalSexualPenaltyResponseByCanon1395', 'Canon1395p3PenaltyConsequences', 'canon1395p3_coercion_threat_or_abuse_has_just_penalty_route'],
    (1396, 'main'): ['ResidenceViolationByCanon1396', 'JustPenaltyRequiredByCanon1396', 'OfficeDeprivationWithinCanon1396', 'canon1396_grave_official_residence_violation_requires_just_penalty', 'canon1396_office_deprivation_option_follows_warning'],
    (1397, 'p1'): ['Canon1397ViolentOffenseAssessment', 'Canon1397p1PenaltyRoute', 'canon1397p1_established_violence_requires_gravity_proportionate_penalty_route'],
    (1397, 'p2'): ['AbortionPenaltyAssessmentByCanon1397p2', 'Canon1397p2AutomaticPenaltyRule', 'canon1397p2_procured_abortion_with_effect_secured_incurs_automatic_excommunication', 'canon1397p2_automatic_penalty_requires_effect_secured'],
    (1397, 'p3'): ['Canon1397ViolentOffenseAssessment', 'Canon1397p3DismissalRoute', 'canon1397p3_grave_case_of_guilty_cleric_requires_dismissal_route', 'canon1397p3_dismissal_route_requires_grave_case_and_clerical_status'],
    (1398, 'p1'): ['ProtectedPersonOffenseByCanon1398', 'ProtectedPersonPenaltyResponseByCanon1398', 'PersonProtectedByCanon1398p1', 'Canon1398p1PenaltyRoute', 'Canon1398p1PenaltyConsequences', 'canon1398p1_offense_against_protected_person_requires_office_deprivation_and_just_penalty'],
    (1398, 'p1i1'): ['ProtectedPersonOffenseByCanon1398', 'ProtectedPersonPenaltyResponseByCanon1398', 'PersonProtectedByCanon1398p1', 'Canon1398p1PenaltyRoute', 'canon1398p1i1_sexual_offense_penalty_requires_that_offense_form'],
    (1398, 'p1i2'): ['ProtectedPersonOffenseByCanon1398', 'ProtectedPersonPenaltyResponseByCanon1398', 'PersonProtectedByCanon1398p1', 'Canon1398p1PenaltyRoute', 'canon1398p1i2_inducement_penalty_requires_that_offense_form'],
    (1398, 'p1i3'): ['ProtectedPersonOffenseByCanon1398', 'ProtectedPersonPenaltyResponseByCanon1398', 'PersonProtectedByCanon1398p1', 'Canon1398p1PenaltyRoute', 'canon1398p1i3_image_offense_penalty_requires_that_offense_form'],
    (1398, 'p2'): ['ProtectedPersonOffenseByCanon1398', 'ProtectedPersonPenaltyResponseByCanon1398', 'Canon1398p2ExtendedPenaltyRoute', 'Canon1398p2PenaltyConsequences', 'canon1398p2_protected_member_or_officeholder_penalty_follows_cross_reference_and_gravity'],
    (1399, 'main'): ['GeneralExternalViolationByCanon1399', 'PunishableByCanon1399', 'canon1399_special_gravity_and_scandal_necessity_are_cumulative', 'canon1399_missing_either_special_gravity_or_scandal_necessity_blocks_this_route'],
}
DECLARATIONS.update({
    (1372, 'main'): ['EcclesialLibertyInterferenceByCanon1372', 'EcclesialLibertyPenaltyByCanon1372', 'MinistryOrSacredUseCaseByCanon1372p1i1', 'ElectionInterferenceCaseByCanon1372p1i2', 'MinistryOrSacredUseInterferenceByCanon1372p1i1', 'ElectionInterferenceByCanon1372p1i2', 'RevisedLibertyInterferencePenaltyDutyByCanon1372', 'PenaltyRouteByCanon1372', 'RevisedLibertyInterferencePenaltyDutyFulfilledByCanon1372', 'canon1372_2021_listed_interference_requires_penalty', 'canon1372_offense_uses_canon1336_expiatory_penalty_range', 'canon1372_main_revised_trigger_is_either_interference_route'],
    (1372, 'maini1'): ['EcclesialLibertyInterferenceByCanon1372', 'MinistryOrSacredUseCaseByCanon1372p1i1', 'MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1', 'SubsequentMinistryOrPowerIntimidationByCanon1372p1i1', 'MinistryOrSacredUseInterferenceByCanon1372p1i1', 'RevisedLibertyInterferencePenaltyDutyByCanon1372', 'canon1372p1i1_2021_ministry_or_use_interference_requires_listed_penalty', 'canon1372p1i1_intimidation_requires_subsequent_actual_exercise', 'canon1372p1i1_revised_trigger_is_ministry_impediment_or_intimidation'],
    (1372, 'maini2'): ['ElectionInterferenceCaseByCanon1372p1i2', 'EcclesialLibertyInterferenceByCanon1372', 'ElectionFreedomImpedimentByCanon1372p1i2', 'ElectionParticipantIntimidationByCanon1372p1i2', 'ElectionInterferenceByCanon1372p1i2', 'RevisedLibertyInterferencePenaltyDutyByCanon1372', 'canon1372p1i2_no_interference_or_intimidation_no_election_offense', 'canon1372p1i2_revised_trigger_is_election_impediment_or_intimidation', 'canon1372p1i2_2021_election_interference_requires_listed_penalty'],
    (1373, 'main'): ['PublicIncitementByCanon1373', 'RevisedTargetByCanon1373', 'RevisedPublicHostilityIncitementByCanon1373', 'RevisedDisobedienceProvocationByCanon1373', 'PenalTriggerByCanon1373', 'RevisedInterdictOrJustPenaltyDutyByCanon1373', 'RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373', 'canon1373_nonpublic_conduct_does_not_meet_public_incitement_trigger', 'canon1373_2021_hostility_or_disobedience_requires_interdict_or_other_just_penalty', 'canon1373_revised_trigger_is_public_hostility_or_disobedience'],
    (1374, 'main'): ['AntiChurchAssociationByCanon1374', 'RevisedAssociationPenaltyKindByCanon1374', 'RevisedAssociationMembershipOffenseByCanon1374', 'RevisedAssociationPromotionOrDirectionOffenseByCanon1374', 'PenalTriggerByCanon1374', 'RevisedAssociationPenaltyByCanon1374', 'RevisedAssociationPenaltyDutiesFulfilledByCanon1374', 'canon1374_no_association_plot_no_membership_or_promotion_offense', 'canon1374_2021_member_just_penalty_route', 'canon1374_2021_promoter_or_director_interdict_route', 'canon1374_revised_trigger_is_joining_or_promotion_or_direction'],
    (1375, 'p1'): ['EcclesiasticalOfficeUsurpationByCanon1375', 'PenalTriggerByCanon1375p1', 'RevisedJustPenaltyDutyByCanon1375p1', 'RevisedJustPenaltyDutyFulfilledByCanon1375p1', 'canon1375p1_2021_actual_usurpation_requires_just_penalty', 'canon1375p1_revised_trigger_is_illegitimate_office_usurpation'],
    (1375, 'p2'): ['ReviewOfOfficeRetentionByCanon1375p2', 'EcclesiasticalOfficeUsurpationByCanon1375', 'EquivalentUsurpationByCanon1375p2', 'RevisedJustPenaltyDutyByCanon1375p2', 'RevisedJustPenaltyDutyFulfilledByCanon1375p2', 'canon1375p2_2021_equivalent_usurpation_requires_same_kind_of_penalty', 'canon1375p2_no_illegal_retention_after_deprivation_no_equivalent_usurpation', 'canon1375p2_no_effective_loss_before_retention_no_equivalence', 'canon1375p2_revised_trigger_is_illegal_retention_after_deprivation_or_cessation'],
    (1376, 'p1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'GoodsAppropriationOffenseByCanon1376p1i1', 'UnauthorizedGoodsAdministrationByCanon1376p1i2', 'ExpiatoryPenaltyDescriptorByCanon1336', 'Canon1376p1ListedPenaltyDuty', 'Canon1376p1ListedPenaltyRoute', 'Canon1376p1ListedPenaltyDutyFulfilled', 'RepairObligationByCanon1376', 'OutstandingRepairObligationByCanon1376', 'canon1376p1_revised_trigger_selects_appropriation_or_unauthorized_administration', 'canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty', 'canon1376p1_listed_penalty_excludes_c1336p5', 'canon1376p1_penalty_does_not_discharge_unrepaired_harm'],
    (1376, 'p1i1'): ['GoodsIdByCanon1376', 'GoodsProceedsIdByCanon1376', 'EcclesiasticalGoodsOffenseByCanon1376', 'GoodsSubtractionOffenseByCanon1376p1i1', 'GoodsProceedsReceiptObstructionByCanon1376p1i1', 'GoodsAppropriationOffenseByCanon1376p1i1', 'Canon1376p1ListedPenaltyDuty', 'canon1376p1i1_revised_appropriation_trigger_is_subtraction_or_obstruction', 'canon1376p1i1_2021_actual_subtraction_or_obstruction_requires_listed_penalty'],
    (1376, 'p1i2'): ['GoodsIdByCanon1376', 'GoodsAdministrationRequirementKindByCanon1376p1i2', 'EcclesiasticalGoodsOffenseByCanon1376', 'UnmetGoodsAdministrationRequirementByCanon1376p1i2', 'UnauthorizedGoodsAdministrationByCanon1376p1i2', 'Canon1376p1ListedPenaltyDuty', 'canon1376p1i2_no_missing_legal_requirement_no_unauthorized_administration_trigger', 'canon1376p1i2_revised_administration_trigger_requires_act_and_missing_validity_or_liceity_requirement', 'canon1376p1i2_2021_actual_unauthorized_alienation_or_administration_requires_listed_penalty'],
    (1376, 'p2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'GraveFaultGoodsOffenseByCanon1376p2i1', 'GraveNegligenceGoodsOffenseByCanon1376p2i2', 'GoodsPenaltyScopeReadingByCanon1376p2', 'GoodsJustPenaltyKindByCanon1376p2', 'GoodsJustPenaltyClassByCanon1376p2', 'GoodsCensureReviewByCanon1376p2', 'GoodsJustPenaltyResponseByCanon1376p2', 'IndeterminatePenaltySelectionByCanon1349', 'RevisedIndeterminateSelectionScreenByCanon1349', 'CensureValidityRequirementByCanon1347', 'ContumacyDepartedByCanon1347p2', 'Canon1376p2JustPenaltyDuty', 'GoodsPenaltyDurationAgreementByCanon1376p2', 'GoodsJustPenaltySelectionReviewByCanon1376p2', 'GoodsCensureConditionByCanon1376p2', 'GoodsPenaltyScopeConditionByCanon1376p2', 'Canon1376p2JustPenaltyRoute', 'Canon1376p2JustPenaltyDutyFulfilled', 'RepairObligationByCanon1376', 'OutstandingRepairObligationByCanon1376', 'canon1376p2_revised_trigger_is_grave_fault_or_grave_negligence', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty', 'canon1376p2_guide_scope_excludes_censure_candidate', 'canon1376p2_penalty_does_not_discharge_unrepaired_harm'],
    (1376, 'p2i1'): ['GoodsAdministrationRequirementKindByCanon1376p1i2', 'EcclesiasticalGoodsOffenseByCanon1376', 'UnmetGoodsAdministrationRequirementInstanceByCanon1376p1i2', 'UnauthorizedGoodsAdministrationByCanon1376p1i2', 'GravePersonalCulpaForActualOmissionByCanon1376p2i1', 'GraveFaultGoodsOffenseByCanon1376p2i1', 'Canon1376p2JustPenaltyDuty', 'canon1376p2i1_grave_culpability_is_required_for_the_grave_fault_route', 'canon1376p2i1_revised_grave_fault_requires_unauthorized_act_and_grave_culpability', 'canon1376p2i1_2021_actual_grave_personal_fault_requires_just_penalty'],
    (1376, 'p2i2'): ['GoodsIdByCanon1376', 'EcclesiasticalGoodsOffenseByCanon1376', 'GraveFaultGoodsOffenseByCanon1376p2i1', 'GraveNegligenceGoodsOffenseByCanon1376p2i2', 'Canon1376p2JustPenaltyDuty', 'canon1376p2i2_revised_grave_negligence_is_separate_route', 'canon1376p2i2_2021_actual_other_grave_negligence_requires_just_penalty'],
    (1377, 'p1'): ['BriberyBenefitFormByCanon1377p1', 'BriberyRequestedConductByCanon1377p1', 'BriberyOfficeOrFunctionByCanon1377', 'BriberyPartyByCanon1377p1', 'EcclesialBriberyByCanon1377', 'BriberyOfferTriggerByCanon1377p1', 'BriberyAcceptanceTriggerByCanon1377p1', 'ActiveBriberyPenaltyDutyByCanon1377p1', 'PassiveBriberyPenaltyDutyByCanon1377p1', 'BriberyPartyOffenderByCanon1377p1', 'BriberyPartyDelictByCanon1377p1', 'BriberyRepairObligationByCanon1377p1', 'OutstandingBriberyRepairObligationByCanon1377p1', 'ActiveBriberyPenaltyResponseByCanon1377p1', 'ActiveBriberyPenaltyRouteByCanon1377p1', 'ActiveBriberyPenaltyDutyFulfilledByCanon1377p1', 'PassiveBriberyPenaltyKindByCanon1377p1', 'PassiveBriberyPenaltyClassByCanon1377p1', 'PassiveBriberyCensureReviewByCanon1377p1', 'PassiveBriberyPenaltyResponseByCanon1377p1', 'PassiveBriberyCensureConditionByCanon1377p1', 'PassiveBriberyPenaltyDurationAgreementByCanon1377p1', 'PassiveBriberyPenaltySelectionByCanon1377p1', 'PassiveBriberyPenaltyRouteByCanon1377p1', 'PassiveBriberyPenaltyDutyFulfilledByCanon1377p1', 'canon1377p1_no_illicit_intent_no_bribery_offer_trigger', 'canon1377p1_revised_trigger_requires_office_intent_and_offer_or_acceptance', 'canon1377p1_2021_active_offer_requires_listed_penalty', 'canon1377p1_2021_passive_acceptance_requires_gravity_selected_penalty', 'canon1377p1_active_penalty_excludes_c1336p5', 'canon1377p1_active_penalty_preserves_outstanding_repair', 'canon1377p1_passive_penalty_preserves_outstanding_repair'],
    (1377, 'p2'): ['EcclesialExcessChargeByCanon1377p2', 'ExcessChargeTriggerByCanon1377p2', 'canon1377p2_revised_trigger_is_excess_charge_or_personal_benefit', 'ExcessOfferingDemandByCanon1377p2', 'AdditionalSumDemandByCanon1377p2', 'PersonalBenefitDemandByCanon1377p2', 'ExcessChargePenaltyDutyByCanon1377p2', 'ExcessChargeRepairObligationByCanon1377p2', 'OutstandingExcessChargeRepairObligationByCanon1377p2', 'canon1377p2_no_excess_if_offering_does_not_exceed_established', 'ExcessChargePenaltyKindByCanon1377p2', 'ExcessChargePenaltyClassByCanon1377p2', 'ExcessChargePenaltyResponseByCanon1377p2', 'ExcessChargePenaltyShapeByCanon1377p2', 'ExcessChargeCensureConditionByCanon1377p2', 'ExcessChargePenaltySelectionByCanon1377p2', 'ExcessChargePenaltyRouteByCanon1377p2', 'ExcessChargePenaltyDutyFulfilledByCanon1377p2', 'canon1377p2_2021_actual_excess_charge_requires_appropriate_penalty', 'canon1377p2_penalty_preserves_outstanding_repair'],
    (1378, 'p1'): ['EcclesiasticalAbuseByCanon1378p1', 'AbuseTriggerByCanon1378p1', 'canon1378p1_revised_abuse_trigger_excludes_cases_already_provided_for', 'AbusedEcclesiasticalCapacityByCanon1378p1', 'AbuseConductByCanon1378p1', 'AbusePenaltyDutyByCanon1378p1', 'AbuseRepairObligationByCanon1378p1', 'OutstandingAbuseRepairObligationByCanon1378p1', 'AbusePenaltyKindByCanon1378p1', 'AbusePenaltyClassByCanon1378p1', 'AbusePenaltyResponseByCanon1378p1', 'AbusePenaltyShapeByCanon1378p1', 'AbuseCensureConditionByCanon1378p1', 'AbusePenaltySelectionByCanon1378p1', 'AbusePenaltyRouteByCanon1378p1', 'AbusePenaltyDutyFulfilledByCanon1378p1', 'AbuseDeprivationOfSameCapacityRouteByCanon1378p1', 'canon1378p1_2021_actual_abuse_requires_gravity_selected_penalty', 'canon1378p1_2021_abuse_penalty_preserves_outstanding_repair'],
    (1378, 'p2'): ['NegligentEcclesiasticalAbuseByCanon1378p2', 'NegligentAbuseTriggerByCanon1378p2', 'canon1378p2_revised_negligent_route_requires_culpability_illicitness_and_harm_or_scandal', 'NegligentAbuseHarmToAnotherByCanon1378p2', 'NegligentAbuseScandalByCanon1378p2', 'NegligentAbusePenaltyDutyByCanon1378p2', 'NegligentAbuseRepairObligationByCanon1378p2', 'OutstandingNegligentAbuseRepairObligationByCanon1378p2', 'canon1378p2_no_damage_or_scandal_no_negligent_abuse_route', 'NegligentAbusePenaltyResponseByCanon1378p2', 'NegligentAbusePenaltyRouteByCanon1378p2', 'NegligentAbusePenaltyDutyFulfilledByCanon1378p2', 'canon1378p2_2021_culpably_negligent_abuse_requires_listed_just_penalty', 'canon1378p2_2021_negligent_abuse_penalty_preserves_outstanding_repair'],
    (1379, 'p1'): ['RevisedListedSacramentalConductByCanon1379p1', 'RevisedCensureReadingByCanon1379p1', 'RevisedAutomaticCensureByCanon1379p1', 'RevisedAutomaticCensureCaseByCanon1379p1', 'RevisedCensureStatusGroundByCanon1379p1', 'RevisedAutomaticCensureGroundsByCanon1379p1', 'RevisedAutomaticCensureRouteByCanon1379p1', 'canon1379p1_2021_cumulative_reading_supports_both_reviewed_clerical_censures', 'canon1379p1_2021_status_specific_reading_supports_reviewed_censure', 'canon1379p1_2021_status_specific_reading_excludes_clerical_interdict', 'canon1379p1_2021_no_reviewed_reading_no_automatic_censure_route'],
    (1379, 'p1i1'): ['RevisedNonpriestEucharisticAttemptByCanon1379p1i1', 'RevisedEucharisticAttemptByCanon1379p1i1',
        'RevisedEucharisticAttemptCensureRouteByCanon1379p1i1', 'canon1379p1i1_2021_established_priesthood_excludes_nonpriest_attempt',
        'canon1379p1i1_2021_reviewed_nonpriest_actual_attempt_is_listed'],
    (1379, 'p1i2'): ['RevisedAbsolutionCapacityGroundByCanon1379p1i2', 'RevisedIncapablePenanceFactsByCanon1379p1i2',
        'RevisedIncapablePenanceConductByCanon1379p1i2', 'RevisedIncapablePenanceOffenseByCanon1379p1i2',
        'RevisedIncapablePenanceCensureRouteByCanon1379p1i2', 'canon1379p1i2_2021_known_canon1384_case_excludes_penance_route',
        'canon1379p1i2_2021_same_case_reviewed_capacity_excludes_incapacity_offense',
        'canon1379p1i2_2021_incapacity_outside_c1384_and_actual_conduct_is_listed_offense'],
    (1379, 'p2'): ['RevisedAdditionalSacramentalPenaltyKindByCanon1379p2', 'RevisedAdditionalSacramentalPenaltyClassByCanon1379p2',
        'RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2', 'RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2',
        'RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2', 'Canon1379p2AdditionalPenaltyRoute',
        'RevisedAdditionalSacramentalPenaltyActuallyImposedByCanon1379p2', 'canon1379p2_2021_gravity_allows_reviewed_additional_penalty',
        'canon1379p2_2021_excommunication_included_with_reviewed_censure_conditions'],
    (1379, 'p3'): ['SacredOrderDegreeByCanon1379p3', 'AttemptedOrdinationPartyByCanon1379p3',
        'AttemptedOrdinationCaseByCanon1379p3', 'AttemptedOrdinationPartyIdentityByCanon1379p3', 'ReservedOrderOffenseByCanon1379p3',
        'ReservedLataeExcommunicationRouteByCanon1379p3', 'AttemptedOrdinationDismissalPermittedByCanon1379p3',
        'AttemptedOrdinationDismissalActuallyImposedByCanon1379p3',
        'canon1379p3_2021_each_actual_attempt_has_own_reviewed_excommunication_route',
        'canon1379p3_2021_reviewed_cleric_may_receive_dismissal'],
    (1379, 'p4'): ['ProhibitedRecipientAdministrationByCanon1379p4', 'DeliberateProhibitedRecipientOffenseByCanon1379p4',
        'ProhibitedRecipientSuspensionDutyByCanon1379p4', 'ProhibitedRecipientPenaltyResponseByCanon1379p4',
        'ProhibitedRecipientSuspensionRouteByCanon1379p4', 'ProhibitedRecipientSuspensionDutyFulfilledByCanon1379p4',
        'ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4', 'ProhibitedRecipientAdditionalPenaltyActuallyImposedByCanon1379p4',
        'canon1379p4_2021_deliberate_administration_requires_suspension',
        'canon1379p4_2021_addition_keeps_suspension_and_excludes_c1336p5'],
    (1379, 'p5'): ['RevisedSpecificSacramentalCaseByCanon1379p5', 'RevisedSacramentSimulationByCanon1379p5',
        'SimulatedSacramentOffenseByCanon1379p5', 'RevisedSimulationJustPenaltyDutyByCanon1379p5',
        'RevisedSimulationJustPenaltyFulfilledByCanon1379p5', 'canon1379p5_2021_simulation_outside_specific_cases_requires_just_penalty',
        'canon1379p5_2021_known_specific_same_act_excludes_residual_simulation'],
    (1380, 'main'): ['SacramentalSimonyRole', 'SacramentalSimonyFacts', 'SimoniacalSacramentalConduct', 'SimonyPenaltyChoiceByCanon1380', 'SimonyPenaltyResponseByCanon1380', 'RevisedSimonyPenaltyClassByCanon1380', 'PunishmentRequiredByCanon1380', 'RevisedSimonyPenaltyRouteByCanon1380', 'RevisedSimonyPenaltyDutyFulfilledByCanon1380', 'canon1380_simoniacal_sacramental_act_enters_enumerated_penalty_range', 'canon1380_2021_section_five_excluded_from_simony_penalty_route'],
    (1381, 'main'): ['SacredCommunicationOffenseByCanon1381', 'PenalTriggerByCanon1381', 'SacredCommunicationPenaltyResponseByCanon1381', 'JustPenaltyRequiredByCanon1381', 'JustPenaltyDutyFulfilledByCanon1381', 'canon1381_established_forbidden_sacred_communication_requires_just_penalty', 'canon1381_2021_known_permission_for_same_participation_excludes_offense'],
    (1382, 'p1'): ['ConsecratedSpeciesIdByCanon1367', 'RevisedConsecratedSpeciesCaseByCanon1382p1', 'RevisedAbicereScopeByCanon1382p1', 'ReservedSpeciesOffenseByCanon1382p1', 'RevisedReservedExcommunicationByCanon1382p1', 'SupplementalSpeciesPenaltyKindByCanon1367', 'RevisedSpeciesAdditionalPenaltyByCanon1382p1', 'RevisedClericAdditionalPenaltyPermittedByCanon1382p1', 'RevisedClericAdditionalPenaltyActuallyImposedByCanon1382p1', 'canon1382p1_sacrilegious_disposition_incur_reserved_excommunication', 'canon1382p1_2021_reviewed_distinct_clerical_addition_is_permitted'],
    (1382, 'p2'): ['SacredSpeciesOffenseByCanon1382', 'SacrilegiousConsecrationByCanon1382p2', 'canon1382p2_revised_route_is_sacrilegious_bread_or_wine_consecration'],
})
_REVISED_1324_ITEM_THEOREMS = {
    "p1i1": "canon1324p1i1_2021_imperfect_reason_creates_directive",
    "p1i2": "canon1324p1i2_2021_culpable_disturbance_without_aggravator_creates_directive",
    "p1i3": "canon1324p1i3_2021_grave_unexcited_passion_creates_directive",
    "p1i4": "canon1324p1i4_2021_minor_over_sixteen_creates_directive",
    "p1i5": "canon1324p1i5_2021_grave_pressure_with_excluded_act_creates_directive",
    "p1i6": "canon1324p1i6_2021_excessive_defense_creates_directive",
    "p1i7": "canon1324p1i7_2021_unjust_provocation_creates_directive",
    "p1i8": "canon1324p1i8_2021_culpable_mistake_creates_directive",
    "p1i9": "canon1324p1i9_2021_inculpable_penalty_ignorance_creates_directive",
    "p1i10": "canon1324p1i10_2021_grave_incomplete_imputability_creates_directive",
}
DECLARATIONS[(1324, "p1")] = ["Canon1324TextVersion", "MitigationResponseByCanon1324p1", "ListedMitigationGroundByCanon1324",
    "MitigationDirectiveByCanon1324", "MitigationDirectiveCompliedWithByCanon1324",
    "canon1324p1_2021_listed_ground_creates_mitigation_directive",
    "canon1324p1_untempered_unsubstituted_response_fails_directive",
    "canon1324p1_no_committed_delict_no_mitigation_directive",
    "canon1324p1_no_prescribed_penalty_no_mitigation_directive"]
for _clause, _theorem in _REVISED_1324_ITEM_THEOREMS.items():
    DECLARATIONS[(1324, _clause)] = ["MitigatingFactsByCanon1324p1",
        "MitigationResponseByCanon1324p1", "ListedMitigationGroundByCanon1324",
        "MitigationDirectiveByCanon1324", _theorem,
        "canon1324p1_untempered_unsubstituted_response_fails_directive",
        *(["CulpableReasonLossByCanon1324p1i2", "MitigatesByCanon1324p1i2"]
          if _clause == "p1i2" else []),
        *(["QualifyingPressureByCanon1323i4", "MitigatesByCanon1324p1i5"]
          if _clause == "p1i5" else []),
        *(["LegitimateDefenseByCanon1323i5", "MitigatesByCanon1324p1i6"]
          if _clause == "p1i6" else []),
        *(["MitigatesByCanon1324p1i7"] if _clause == "p1i7" else []),
        *(["MitigatesByCanon1324p1i8"] if _clause == "p1i8" else []),
        *(["canon1324p1i3_voluntarily_excited_passion_is_excluded",
           "canon1324p1i3_voluntarily_nourished_passion_is_excluded"] if _clause == "p1i3" else [])]
DECLARATIONS[(1324, "p2")] = ["OtherMitigationByCanon1324p2",
    "JudgeMayApplyOtherMitigationByCanon1324p2", "OtherMitigationPermissionByCanon1324p2",
    "canon1324p2_2021_other_gravity_reducing_circumstance_permits_judge"]
DECLARATIONS[(1335, "p1")] = ["CensureDecisionByCanon1335p1", "CensureDecisionRouteByCanon1335p1",
    "CensureAndExpiatoryPenaltyByCanon1335p1", "MayAddExpiatoryPenaltyByCanon1335p1",
    "ExpiatoryAdditionPermittedByCanon1335p1",
    "canon1335p1_2021_competent_judgment_permits_expiatory_addition",
    "canon1335p1_2021_no_necessity_judgment_blocks_this_permission",
    "canon1335p1_2021_other_route_no_this_permission"]
for _clause, _specific in {
    "p1": "canon1326p1_2021_listed_ground_creates_aggravation_duty",
    "p1i1": "canon1326p1i1_2021_persistent_bad_will_requires_aggravation",
    "p1i2": "canon1326p1i2_2021_dignity_or_office_abuse_requires_aggravation",
    "p1i3": "canon1326p1i3_2021_foreseen_culpable_result_requires_aggravation",
    "p1i4": "canon1326p1i4_2021_sought_disturbance_or_voluntary_passion_requires_aggravation",
}.items():
    DECLARATIONS[(1326, _clause)] = [
        "AggravatingFactsByCanon1326p1", "AggravatingCircumstanceByCanon1326p1",
        "AggravationContextByCanon1326p1", "RevisedMustIncreasePenaltyByCanon1326p1", "AggravatedPenaltySelectionByCanon1326p1",
        "AggravatedSelectionCompliesByCanon1326p1", _specific,
        "canon1326p1_2021_unincreased_selection_fails_duty_compliance",
        "canon1326p1_2021_no_context_no_aggravation_duty",
        *(["PersistentOffendingGroundByCanon1326p1i1"] if _clause == "p1i1" else []),
        *(["DignityOrAbuseGroundByCanon1326p1i2"] if _clause == "p1i2" else []),
        *(["ForeseenCulpableOffenseGroundByCanon1326p1i3"] if _clause == "p1i3" else []),
        *(["DeliberateDisturbanceOrPassionGroundByCanon1326p1i4",
           "canon1326p1i4_2021_absent_offense_state_or_causal_passion_no_fourth_ground"]
          if _clause == "p1i4" else []),
    ]
DECLARATIONS[(1340, "p3")] = ["OrdinaryPenanceAdditionByCanon1340p3",
    "PenanceAdditionPowerByCanon1340p3", "PenanceAdditionPrudentChoiceScreenByCanon1340p3",
    "canon1340p3_ordinary_has_discretionary_power_for_listed_penal_remedy",
    "canon1340p3_2021_ordinary_may_add_penance_to_warning_or_correction",
    "canon1340p3_no_reviewed_prudent_choice_no_this_addition_screen"]
DECLARATIONS[(1341, "main")] = ["PastoralEndAdequacyByCanon1341", "PastoralRouteReviewByCanon1341",
    "PastoralRouteInsufficientByCanon1341", "ProcedurePromotionResponseByCanon1341", "Canon1341VersionedReview",
    "RevisedProcedurePromotionConditionByCanon1341", "RevisedProcedurePromotionDutyByCanon1341",
    "RevisedProcedurePromotionDutyUnfulfilledByCanon1341",
    "canon1341_2021_reviewed_insufficiency_creates_promotion_duty",
    "canon1341_2021_promotion_duty_without_actual_response_is_unfulfilled",
    "canon1341_2021_warning_without_reviewed_insufficiency_blocks_this_duty"]
DECLARATIONS[(1342, "p3")] = ["JudgeRuleInstrumentKindByCanon1342p3",
    "JudgeRuleContraryStatusByCanon1342p3", "JudgeRuleProcedureStatusByCanon1342p3",
    "Canon1342p3TransferCase", "JudgeRuleTransferredToSuperiorByCanon1342p3",
    "ApplicableTransferredRuleUnobservedByCanon1342p3",
    "canon1342p3_2021_nonprocedural_judge_rule_transfers_to_decree_superior",
    "canon1342p3_procedure_only_rule_does_not_transfer",
    "canon1342p3_contrary_established_rule_does_not_transfer"]
DECLARATIONS[(1344, "main")] = ["JudicialDiscretionByCanon1344", "JudicialDiscretionContextByCanon1344",
    "ReviewedJudicialDiscretionByCanon1344", "RevisedOptionGroundByCanon1344",
    "Canon1344JudicialOption", "RevisedOptionAvailableByCanon1344",
    "canon1344main_2021_mandatory_words_do_not_remove_listed_judicial_options",
    "canon1344main_2021_no_reviewed_judicial_discretion_no_option_screen"]
DECLARATIONS[(1345, "main")] = ["RevisedAbstentionCaseByCanon1345",
    "RevisedIndependentGroundByCanon1345", "RevisedMentalStateGroundByCanon1345",
    "Canon1326n4ReviewMatchesAbstentionByCanon1345", "Canon1326n4AggravationEstablishedByCanon1345",
    "RevisedGroundRespectingCanon1326n4ByCanon1345", "RevisedMayAbstainByCanon1345",
    "RevisedPunishmentRequiredByCanon1345", "canon1345_2021_necessity_of_justice_and_scandal_creates_punishment_duty",
    "canon1345_2021_c1326_intoxication_exception_blocks_abstention",
    "canon1345_2021_required_punishment_blocks_abstention",
    "canon1345_2021_reviewed_ground_and_better_reform_and_other_repair_route_allow_abstention"]
DECLARATIONS[(1346, "p1")] = ["OffensePenaltyAggregationCaseByCanon1346", "PenaltyAssignmentByCanon1346",
    "ActualOffenseScopeByCanon1346", "OrdinaryPenaltyCountDirectiveByCanon1346p1",
    "OrdinaryOnePenaltyPerOffenseByCanon1346", "canon1346p1_2021_ordinary_count_is_per_offense",
    "canon1346p1_2021_identified_one_per_offense_assignment_fulfills_ordinary_rule"]
_revised_1355 = [*_common_1355, "RemissionAuthorityRoleByCanon1355", "CanRemitByCanon1355"]
DECLARATIONS[(1355, "p1")] = [*_revised_1355, "RevisedLawPenaltyScopeByCanon1355p1",
    "canon1355p1_2021_exact_mode_stage_law_and_no_reservation_establish_scope", "canon1355p1_2021_each_listed_route_needs_common_scope",
    "canon1355_reserved_penalty_excludes_remission_under_this_rule"]
DECLARATIONS[(1355, "p1i1")] = [*_revised_1355, "RevisedLawPenaltyScopeByCanon1355p1", *_participation_1355,
    "canon1355p1_promoting_ordinary_remits_unreserved_penalty", "canon1355p1_decree_imposing_ordinary_has_separate_remission_route",
    "canon1355p1_promoter_route_requires_promoting_ordinary_to_promote"]
DECLARATIONS[(1355, "p1i2")] = [*_revised_1355, "RevisedLawPenaltyScopeByCanon1355p1", *_participation_1355, *_consultation_1355,
    "canon1355p1i2_local_ordinary_requires_place_and_consultation"]
DECLARATIONS[(1355, "p2")] = [*_revised_1355, "UndeclaredAutomaticLawPenaltyScopeByCanon1355p2",
    "canon1355p2_2021_undeclared_automatic_law_penalty_unreserved_scope", "canon1355p2_2021_each_listed_route_needs_undeclared_automatic_scope",
    "canon1355_reserved_penalty_excludes_remission_under_this_rule"]
DECLARATIONS[(1355, "p2i1")] = [*_revised_1355, "UndeclaredAutomaticLawPenaltyScopeByCanon1355p2", "UndeclaredRemissionRelationsByCanon1355p2",
    "OrdinaryOfSubjectByCanon1355p2", "canon1355p2i1_ordinary_can_remit_undeclared_automatic_penalty_of_subject"]
DECLARATIONS[(1355, "p2i2")] = [*_revised_1355, "UndeclaredAutomaticLawPenaltyScopeByCanon1355p2", "UndeclaredRemissionRelationsByCanon1355p2",
    "OrdinaryOfTerritoryOrOffenseByCanon1355p2", "canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense"]
DECLARATIONS[(1355, "p2i3")] = [*_revised_1355, "UndeclaredAutomaticLawPenaltyScopeByCanon1355p2", "UndeclaredRemissionRelationsByCanon1355p2",
    "BishopInSacramentalConfessionByCanon1355p2", "canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession"]
DECLARATIONS[(1347, "p1")] = ["CensureWarningCaseByCanon1347",
    "CensureValidityRequirementByCanon1347",
    "canon1347p1_2021_warning_omission_blocks_censure_validity_requirement"]
DECLARATIONS[(1347, "p2")] = ["CensureContumacyCaseByCanon1347",
    "ContumacyDepartedByCanon1347p2",
    "canon1347p2_2021_missing_repentance_blocks_departure_from_contumacy",
    "canon1347p2_2021_repentance_and_repair_or_serious_promise_establish_departure"]
DECLARATIONS[(1356, "p1")] = [*_scope_1356, *_revised_1356,
    "canon1356p1_actual_nonapostolic_precept_penalty_establishes_parent_scope",
    "canon1356p1_apostolic_see_precept_is_outside_these_remission_powers"]
DECLARATIONS[(1356, "p1i1")] = [*_scope_1356, *_revised_1356,
    "canon1356p1i1_precept_author_may_remit_after_required_consultation"]
DECLARATIONS[(1356, "p1i2")] = [*_scope_1356, *_revised_1356, *_participation_1356,
    "canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation"]
DECLARATIONS[(1356, "p1i3")] = [*_scope_1356, *_revised_1356, *_local_1356,
    "canon1356p1i3_local_ordinary_may_remit_after_required_consultation"]
DECLARATIONS[(1356, "p2")] = [*_scope_1356, *_revised_1356, *_consultation_1356, "ConsultationEligibleByCanon1356p2",
    "ConsultationSatisfiedByCanon1356p2", "canon1356p2_actual_eligible_person_consulted_before_remission",
    "canon1356p2_consultation_or_extraordinary_impossibility_is_required",
    "canon1356p2_extraordinary_impossibility_satisfies_consultation_gate"]
DECLARATIONS[(1357, "p1")] = [*_confessional_1357, *_confessional_1357_theorems]
DECLARATIONS[(1357, "p2")] = [*_referral_1357, "canon1357p2_2021_remission_creates_referral_duty",
    *_referral_1357_theorems]
DECLARATIONS[(1357, "p3")] = [*_danger_1357, "RevisedCanon976DangerCessationByCanon1357p3",
    "DangerCeasedAfterRemissionByCanon1357p3", "RevisedReferralDutyByCanon1357p3",
    "ReferralRequiredAfterCanon976DangerByCanon1357p3", "RevisedReferralBurdenAfterDangerByCanon1357p3",
    "RevisedSameRecourseObligationByCanon1357p3", "canon1357p3_2021_danger_ceasing_creates_referral_duty"]
DECLARATIONS[(1358, "p1")] = [*_scope_1358, "CensureRemissionCaseByCanon1358",
    "CensureRemissionReparationByCanon1358", "ReparationConditionForCensureRemissionByCanon1361p4",
    "CensureRemissionMayBeGrantedByCanon1358p1", "GuideReparationReviewByCanon1358",
    "PossibleEarlyRemissionUnderGuideByCanon1358", "CensureRemissionNotDeniedByCanon1358p1",
    "NonDenialDutyCompliedWithByCanon1358p1", "canon1358p1_censure_not_remitted_while_contumacy_remains",
    "canon1358p1_reparation_condition_still_applies_after_contumacy_ends",
    "canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation",
    "canon1358p1_denial_after_contumacy_and_reparation_fails"]
DECLARATIONS[(1365, "main")] = ["TeachingOffenseAssessmentByCanon1365",
    "CensureRequiredByCanon1365", "RevisedDoctrinePenaltyDutyByCanon1365",
    "canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty"]
DECLARATIONS[(1366, "main")] = ["AppealAgainstPontificalActByCanon1366",
    "CensureTriggerByCanon1366", "RevisedAppealCensureDutyByCanon1366",
    "canon1366_2021_appeal_against_pontifical_act_creates_censure_duty"]
_REVISED_BATCH007_MODELS = {
    (1358, "p2"): [*_scope_remission1358p2, "PastoralRemedyMayAccompanyRemissionByCanon1358p2",
        "canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission"],
    (1359, "main"): [*_scope_remission1359, "canon1359_explicit_remission_does_not_remit_unlisted_penalty",
        "canon1359_general_remission_excludes_maliciously_omitted_penalties", "canon1359_general_remission_includes_held_penalty_not_bad_faith_concealed",
        "canon1359_particular_remission_includes_same_held_expressly_named_penalty"],
    (1360, "main"): [*_scope_remission1360, "RemissionCoercionByCanon1360", "RemissionExtortedByForceByCanon1360",
        "RemissionExtortedByFraudByCanon1360", "RemissionInvalidByCanon1360", "canon1360_force_extorted_remission_is_invalid",
        "canon1360_grave_fear_extorted_remission_is_invalid", "canon1360_fraud_extorted_remission_is_invalid"],
    (1361, "p1"): [*_scope_remission1361p1, "RemissionFormByCanon1361", "RevisedRecipientModePermittedByCanon1361p1",
        "canon1361p1_absent_recipient_is_independent_of_conditional_grant", "canon1361p1_conditional_grant_is_independent_of_recipient_absence"],
    (1361, "p2"): [*_scope_remission1361p2, "RemissionFormByCanon1361", "ExternalForumFormCompliesByCanon1361p2",
        "canon1361p2_external_forum_remission_requires_writing_without_grave_cause", "canon1361p2_external_writing_establishes_form_condition",
        "canon1361p2_grave_cause_recommending_other_form_is_exception"],
    (1361, "p3"): [*_scope_remission1361p3, "RemissionFormByCanon1361", "DisclosureAllowedByCanon1361p3",
        "ConfidentialityCompliedWithByCanon1361p3", "canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden",
        "canon1361p3_covered_matter_disclosure_allowed_with_qualified_exception", "canon1361p3_covered_actual_disclosure_without_exception_fails_confidentiality"],
    (1361, "p4"): ["RemissionFormByCanon1361", "RemissionReparationReviewByCanon1361p4",
        "ReparationConditionForIdentifiedRemissionByCanon1361p4", "PenaltyRemissionReparationCaseByCanon1361p4",
        "ReparationConditionForRemissionByCanon1361p4", "ReparationConditionForCensureRemissionByCanon1361p4",
        "GuideEarlyReparationReviewByCanon1361p4", "PossibleEarlyRemissionUnderGuideByCanon1361p4",
        "ReparationCompulsionCaseByCanon1361p4", "ReparationCompulsionCandidateByCanon1361p4",
        "ReparationMayBeCompelledByCanon1361p4", "ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4",
        "canon1361p4_unrepaired_damage_blocks_remission", "canon1361p4_reparation_condition_when_no_harm_or_prudently_judged_repaired",
        "canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted", "canon1361p4_dismissal_not_in_referenced_paragraphs"],
    (1362, "p1"): [*_scope_prescription1362, "RevisedGeneralPrescriptionCaseByCanon1362p1", "RevisedPrescriptionExceptionByCanon1362p1",
        "RevisedGeneralPrescriptionRouteByCanon1362p1", "RevisedPrescriptionTermElapsedByCanon1362", "RevisedGeneralCriminalActionExtinguishedByCanon1362p1",
        "canon1362p1_general_action_period_is_three_years", "canon1362p1_any_applicable_revised_exception_excludes_general_route"],
    (1362, "p1i1"): [*_scope_prescription1362, "RevisedGeneralPrescriptionCaseByCanon1362p1", "RevisedReservedActionByCanon1362p1i1",
        "RevisedSpecialNormsRequiredByCanon1362p1i1", "canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period"],
    (1362, "p1i2"): [*_scope_prescription1362, "RevisedGeneralPrescriptionCaseByCanon1362p1", "RevisedListedOffenseByCanon1362p1i2",
        "RevisedListedActionByCanon1362p1i2", "RevisedListedTermByCanon1362p1i2", "RevisedListedTermRouteByCanon1362p1i2",
        "RevisedListedCriminalActionExtinguishedByCanon1362p1i2", "canon1362p1_enumerated_action_period_is_seven_years",
        "canon1362p1_canon1398p1_action_period_is_twenty_years", "canon1362p1i2_actual_listed_offense_excludes_general_even_if_label_inconsistent"],
    (1362, "p1i3"): [*_scope_prescription1362, "ParticularPrescriptionTermReviewByCanon1362p1i3",
        "QualifyingParticularPrescriptionTermByCanon1362p1i3", "RevisedParticularTermRouteByCanon1362p1i3",
        "RevisedParticularTermCriminalActionExtinguishedByCanon1362p1i3", "canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter",
        "canon1362p1i3_actual_particular_term_excludes_general_even_if_label_inconsistent", "canon1362p1i3_nonreserved_action_extinguished_after_particular_term"],
    (1362, "p2"): [*_scope_prescription1362, *_scope_start1362p2, "RevisedContraryStartRuleReviewByCanon1362p2",
        "ApplicableOtherStartRuleByCanon1362p2", "RevisedAlternativeStartDayEstablishedByCanon1362p2",
        "RevisedDefaultStartRuleAvailableByCanon1362p2", "RevisedPrescriptionStartEstablishedByCanon1362p2",
        "canon1362p2_permanent_or_habitual_offense_starts_at_cessation", "canon1362p2_completed_offense_starts_on_commission_day",
        "canon1362p2_applicable_different_start_rule_displaces_default", "canon1362p2_actual_reviewed_alternative_start_day_controls"],
    (1362, "p3"): ["BookVIIActionPrescriptionGateByCanon1362p3", "BookVIITriggerForPrescriptionSuspensionByCanon1362p3",
        "SuspensionProcessReviewByCanon1362p3", "SuspensionEndEstablishedByCanon1362p3", "PrescriptionSuspendedByCanon1362p3",
        "PrescriptionClockResumesByCanon1362p3", "AccumulatedPrescriptionTimeByCanon1362p3", "RevisedPrescriptionClockReviewByCanon1362p3",
        "KnownSameActionSuspensionByCanon1362p3", "RevisedCountedRunningTimeByCanon1362p3", "RevisedPrescriptionCompletionConsistentWithClockByCanon1362p3",
        "canon1362p3_no_book_vii_trigger_no_suspension", "canon1362p3_suspension_expires_after_three_years",
        "canon1362p3_process_cessation_resumes_prescription_clock", "canon1362p3_prescription_resumption_preserves_previous_elapsed_time"],
    (1363, "p1"): [*_scope_execution1363, *_scope_judicial1363, "PenaltyExecutionLimitationByCanon1363",
        "JudicialExecutionActionExtinguishedByCanon1363p1", "ExecutionActionExtinguishedByCanon1363",
        "canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement", "canon1363_timely_execution_notice_blocks_extinction_by_this_rule"],
    (1363, "p2"): [*_scope_execution1363, *_scope_extra1363, "PenaltyExecutionLimitationByCanon1363",
        "ExtrajudicialExecutionActionExtinguishedByCanon1363p2", "ExecutionActionExtinguishedByCanon1363",
        "canon1363_extra_judicial_penalty_uses_same_execution_limitation", "canon1363p2_timely_adapted_notice_blocks_extrajudicial_extinction"],
    (1364, "p1"): [*_scope_faith1364, "FaithOffenseAssessmentByCanon1364", "ExcommunicationIncurredByCanon1364p1",
        "RevisedSupplementalFaithPenaltyByCanon1364p1", "RevisedSupplementalPenaltyPermittedByCanon1364p1",
        "canon1364p1_named_faith_offense_with_imputability_and_automatic_conditions_incurs_censure",
        "canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication",
        "canon1364p1_2021_supplemental_penalty_within_referenced_paragraphs_is_available"],
    (1364, "p2"): [*_scope_additional1364, "FaithOffenseAssessmentByCanon1364", "AdditionalPenaltyPermittedByCanon1364p2",
        "canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route",
        "canon1364p2_2021_qualified_defiant_or_scandalous_faith_offense_permits_addition"],
    (1365, "main"): ["Canon1365DoctrineCategory", "DoctrineAdmonishingAuthorityByCanon1365", "TeachingOffenseAssessmentByCanon1365",
        "DoctrineConductByCanon1365", "UnretractedAfterAdmonitionByCanon1365", "CensureRequiredByCanon1365", "OfficeDeprivationRequiredByCanon1365",
        "RevisedDoctrinePenaltyDutyByCanon1365", "RevisedSupplementalDoctrinePenaltyByCanon1365", "RevisedSupplementalPenaltyPermittedByCanon1365",
        "canon1365_retraction_after_admonition_blocks_this_censure_route", "canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty"],
    (1366, "main"): ["AppealDestinationByCanon1366", "AppealAgainstPontificalActByCanon1366", "CensureTriggerByCanon1366",
        "RevisedAppealCensureDutyByCanon1366", "RevisedAppealCensureDutyFulfilledByCanon1366",
        "canon1366_appeal_to_council_or_college_triggers_censure", "canon1366_2021_appeal_against_pontifical_act_creates_censure_duty"],
}
_REVISED_BATCH007_MODELS[(1367, "main")] = [
    *_scope_child_handover, "ChildReligiousUpbringingByCanon1367", "PenalTriggerByCanon1367", "Canon1367PenaltyDirective",
    "Canon1367PenaltyDirectiveFulfilled", "canon1367_parent_or_guardian_transfer_for_noncatholic_upbringing_creates_penalty_directive",
    "canon1367_no_parental_or_guardian_role_no_trigger", "canon1367_nonresponsible_actor_has_no_penalty_directive"]
_REVISED_BATCH007_MODELS[(1368, "main")] = [
    *_scope_public_expression, "PublicReligiousOffenseByCanon1368", "PenalTriggerByCanon1368", "Canon1368JustPenaltyDirective",
    "canon1368_public_expression_with_listed_offense_creates_just_penalty_directive",
    "canon1368_no_actual_listed_medium_no_public_offense_penalty_directive"]
_REVISED_BATCH007_MODELS.update({
    (1369, "main"): ["SacredObjectIdByCanon1369", "SacredObjectKindByCanon1369", "ProfanationByCanon1369", "PenalTriggerByCanon1369",
        "Canon1369JustPenaltyDirective", "Canon1369JustPenaltyDirectiveFulfilled",
        "canon1369_profanation_of_sacred_movable_or_immovable_object_creates_just_penalty_directive",
        "canon1369_nonprofane_conduct_does_not_meet_trigger", "canon1369_nonprofane_conduct_has_no_profanation_penalty_directive"],
    (1370, "p1"): [*_scope_pontiff1370p1, "PhysicalViolenceAssessmentByCanon1370", "Canon1370Effects",
        "canon1370p1_force_against_actual_pontiff_with_automatic_conditions_yields_reserved_excommunication",
        "canon1370p1_2021_cleric_additional_penalty_depends_on_delict_gravity"],
    (1370, "p2"): [*_scope_episcopal1370p2, "PhysicalViolenceAssessmentByCanon1370", "Canon1370Effects",
        "canon1370p2_2021_episcopal_character_violence_with_automatic_conditions_triggers_interdict",
        "canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension"],
    (1370, "p3"): [*_scope_contempt1370p3, "PhysicalViolenceAssessmentByCanon1370", "Canon1370Effects",
        "canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect",
        "canon1370p3_2021_protected_victim_violence_from_ecclesial_contempt_requires_just_penalty"],
})
DECLARATIONS.update(_REVISED_BATCH007_MODELS)
_REVISED_DIRECT_1384_1389 = {
    (1384, "main"): ["Canon1384Directive", "canon1384_2021_reviewed_c977_violation_creates_reserved_automatic_route", "canon1384_2021_mitigation_blocks_automatic_route"],
    (1385, "main"): ["Canon1385PenaltyChoice", "Canon1385Directive", "Canon1385GraveDismissalDuty", "canon1385_2021_solicitation_admits_gravity_selected_penalty", "canon1385_2021_dismissal_requires_grave_case", "canon1385_2021_graver_case_requires_dismissal"],
    (1386, "p1"): ["Canon1386p1DirectDirective", "Canon1386p1IndirectDirective", "canon1386p1_2021_direct_breach_has_reserved_automatic_route", "canon1386p1_2021_indirect_breach_has_gravity_based_ferendae_route"],
    (1386, "p2"): ["Canon1386p2Directive", "canon1386p2_2021_secret_breach_has_just_penalty_route", "canon1386p2_2021_excommunication_is_permitted_not_automatic"],
    (1386, "p3"): ["ConfessionalSpeechSpeakerByCanon1386p3", "ConfessionalSpeechDisclosureByCanon1386p3", "Canon1386p3Disclosure", "Canon1386p3Directive", "canon1386p3_2021_capture_or_malicious_publication_creates_penalty_route", "canon1386p3_2021_maliciousness_is_required_for_publication_alone"],
    (1387, "main"): ["Canon1387ParticipantCases", "Canon1387Directive", "canon1387_2021_unmandated_consecration_has_two_independent_automatic_routes", "canon1387_2021_recipient_exemption_blocks_joint_penalty_conclusion"],
    (1388, "p1"): ["Canon1388ParticipantCases", "Canon1388p1Directive", "canon1388p1_2021_unlicensed_ordination_separates_bishop_and_recipient_modes"],
    (1388, "p2"): ["Canon1388ParticipantCases", "Canon1388p2Directive", "canon1388p2_2021_voluntary_concealment_creates_automatic_suspension_route"],
    (1389, "main"): ["Canon1389Directive", "canon1389_2021_uncovered_illicit_ministry_creates_just_penalty_route", "canon1389_2021_censure_option_is_ferendae_and_case_is_residual"],
}
for _key, _declarations in _REVISED_DIRECT_1384_1389.items():
    DECLARATIONS[_key] = ["RevisedPenalCase", "RevisedPunishableCase",
        "RevisedAutomaticPenaltyEligible", "RevisedPenaltyDirective"] + _declarations
_REVISED_DIRECT_1390_1395 = {
    (1390, "p1"): ["RevisedCalumnyFactsByCanon1390", "Canon1390p1FalseReport", "Canon1390p1Directive", "canon1390p1_2021_false_report_creates_interdict_and_conditional_suspension"],
    (1390, "p2"): ["RevisedCalumnyFactsByCanon1390", "Canon1390p2OtherWrong", "Canon1390p2Directive", "Canon1390p2CensureAddition", "canon1390p2_2021_other_calumny_creates_c1336_route", "canon1390p2_2021_censure_may_be_added_to_mandatory_penalty"],
    (1390, "p3"): ["RevisedCalumnyFactsByCanon1390", "Canon1390Calumniator", "Canon1390p3SatisfactionDuty", "canon1390p3_2021_calumny_creates_separate_satisfaction_duty", "canon1390p3_2021_reputational_injury_alone_does_not_prove_calumny"],
    (1391, "main"): ["EcclesiasticalDocumentOffenseByCanon1391", "Canon1391DocumentWrong", "Canon1391Directive", "canon1391_2021_three_document_forms_create_c1336_penalty_route"],
    (1392, "main"): ["ClericalMinistryAbandonmentByCanon1392", "Canon1392PenaltyChoice", "Canon1392Directive", "canon1392_2021_six_month_intentional_abandonment_creates_penalty_route", "canon1392_2021_dismissal_requires_grave_case"],
    (1393, "p1"): ["EcclesialEconomicOffenseByCanon1393", "Canon1393p1Directive", "canon1393p1_2021_prohibited_commerce_creates_c1336_route"],
    (1393, "p2"): ["RevisedEconomicWrongByCanon1393p2", "Canon1393p2EconomicWrong", "Canon1393p2PenaltyDuty", "Canon1393p2RepairDuty", "canon1393p2_2021_economic_wrong_creates_penalty_and_conditional_repair"],
    (1394, "p1"): ["AttemptedMarriageByCanon1394", "Canon1394p1Attempt", "Canon1394p1AutomaticDirective", "Canon1394p1EscalationDuty", "canon1394p1_2021_clerical_attempt_creates_automatic_suspension_and_conditional_escalation"],
    (1394, "p2"): ["AttemptedMarriageByCanon1394", "Canon1394p2Attempt", "Canon1394p2AutomaticDirective", "canon1394p2_2021_nonclerical_religious_attempt_creates_automatic_interdict"],
    (1395, "p2"): ["ClericalSexualOffenseByCanon1395", "Canon1395p2Directive", "canon1395p2_2021_public_clerical_offense_creates_just_penalty_route"],
    (1395, "p3"): ["RevisedCoerciveSexualOffenseByCanon1395p3", "Canon1395p3UnderlyingConduct", "Canon1395p3CoerciveOffense", "Canon1395p3Directive", "canon1395p3_2021_coercive_sexual_offense_creates_just_penalty_route", "canon1395p3_2021_clerical_status_is_required"],
}
for _key, _declarations in _REVISED_DIRECT_1390_1395.items():
    DECLARATIONS[_key] = ["RevisedPenalCase", "RevisedPunishableCase",
        "RevisedAutomaticPenaltyEligible", "RevisedPenaltyDirective"] + _declarations
_REVISED_DIRECT_1397_1398 = {
    (1397, "p1"): ["RevisedViolenceFactsByCanon1397p1", "Canon1397p1ViolentOffense", "Canon1397p1ProtectedHomicide", "Canon1397p1Directive", "Canon1397p1CrossReferencedDuty", "canon1397p1_2021_violence_creates_c1336_penalty_and_protected_homicide_cross_reference", "canon1397p1_2021_nonhomicide_cannot_use_protected_homicide_route"],
    (1397, "p2"): ["RevisedAbortionFactsByCanon1397p2", "Canon1397p2ProcuredAbortion", "Canon1397p2AutomaticDirective", "canon1397p2_2021_effective_abortion_creates_automatic_excommunication_route", "canon1397p2_2021_effect_failure_blocks_automatic_route"],
    (1397, "p3"): ["RevisedGraveCaseByCanon1397p3", "Canon1397p3UnderlyingOffense", "Canon1397p3DismissalDuty", "canon1397p3_2021_grave_guilty_cleric_in_either_offense_route_faces_dismissal", "canon1397p3_2021_noncleric_has_no_dismissal_duty_under_this_rule"],
    (1398, "p1"): ["RevisedProtectedOffenseFactsByCanon1398", "Canon1398p1ListedOffense", "Canon1398p1Directive", "Canon1398p1DismissalOption", "canon1398p1_2021_clerical_listed_offense_creates_office_deprivation_and_just_penalty_duties"],
    (1398, "p1i1"): ["RevisedProtectedOffenseFactsByCanon1398", "Canon1398GenerallyProtected", "Canon1398p1i1Offense", "Canon1398p1Directive", "canon1398p1i1_2021_sexual_delict_with_protected_person_enters_clause"],
    (1398, "p1i2"): ["RevisedProtectedOffenseFactsByCanon1398", "Canon1398GenerallyProtected", "Canon1398p1i2Offense", "Canon1398p1Directive", "canon1398p1i2_2021_inducement_of_protected_person_enters_clause"],
    (1398, "p1i3"): ["RevisedProtectedOffenseFactsByCanon1398", "Canon1398ImageProtected", "Canon1398p1i3Offense", "Canon1398p1Directive", "canon1398p1i3_2021_protected_image_wrong_enters_clause", "canon1398p1i3_2021_equivalent_legal_protection_alone_does_not_meet_image_item"],
    (1398, "p2"): ["RevisedProtectedOffenseFactsByCanon1398", "Canon1398p2Status", "Canon1398p2ReferencedOffense", "Canon1398p2Directive", "Canon1398p2AdditionalPenaltyOption", "canon1398p2_2021_member_or_officeholder_enters_c1336_route", "canon1398p2_2021_clerical_status_alone_does_not_prove_extended_status"],
}
for _key, _declarations in _REVISED_DIRECT_1397_1398.items():
    DECLARATIONS[_key] = ["RevisedPenalCase", "RevisedPunishableCase",
        "RevisedAutomaticPenaltyEligible", "RevisedPenaltyDirective"] + _declarations
_REVISED_EFFECT_THEOREMS = {
    (1387, "main"): ["Canon1387Actor", "Canon1387Effect", "canon1387_2021_each_participant_has_separate_reserved_effect"],
    (1388, "p1"): ["Canon1388p1Effect", "canon1388p1_2021_bishop_and_recipient_have_distinct_effects"],
    (1388, "p2"): ["Canon1388p2Effect", "canon1388p2_2021_concealed_censure_has_automatic_suspension_effect"],
    (1390, "p1"): ["Canon1390p1Effect"],
    (1390, "p3"): ["Canon1390p3Effect", "canon1390p3_2021_satisfaction_is_independent_of_penalty_choice"],
    (1393, "p2"): ["Canon1393p2EffectKind", "Canon1393p2Effect", "canon1393p2_2021_penalty_and_damage_repair_are_separate_effects"],
    (1394, "p1"): ["Canon1394p1EffectKind", "Canon1394p1Effect", "canon1394p1_2021_automatic_penalty_and_postwarning_escalation_are_distinct"],
    (1394, "p2"): ["Canon1394p2Effect", "canon1394p2_2021_attempt_creates_interdict_effect_without_clerical_status"],
    (1397, "p1"): ["Canon1397p1EffectKind", "Canon1397p1Effect"],
    (1397, "p2"): ["Canon1397p2Effect"],
    (1397, "p3"): ["Canon1397p3Effect"],
    (1398, "p1"): ["Canon1398p1Effect"],
    (1398, "p1i1"): ["Canon1398p1Effect"],
    (1398, "p1i2"): ["Canon1398p1Effect"],
    (1398, "p1i3"): ["Canon1398p1Effect"],
    (1398, "p2"): ["Canon1398p2Effect"],
}
for _key, _declarations in _REVISED_EFFECT_THEOREMS.items():
    DECLARATIONS[_key].extend(_declarations)
SUBSTANTIVE_DECLARATIONS: set[str] = {
    'canon1318_1983_ordinary_noncensure_penalty_passes_both_special_filters',
    'canon1318_1983_automatic_penalty_needs_exceptional_intentional_offense',
    'canon1318_1983_censure_needs_moderation_and_graver_offense',
    'canon1317_1983_necessary_nondismissal_penalty_can_be_established',
    'canon1317_1983_unnecessary_penalty_cannot_be_established',
    'canon1317_1983_particular_law_cannot_establish_clerical_dismissal',
    'canon1315p1_revised_penal_legislator_may_reinforce_divine_law',
    'canon1315p1_revised_no_power_blocks_this_penal_legislation',
    'canon1315p1_revised_unsuitable_penalty_is_not_authorized_here',
    'canon1311_1983_church_has_penal_coercion_right_for_faithful_offender',
    'canon1311_1983_no_offense_blocks_this_penal_coercion_right',
    'canon1311_1983_nonfaithful_actor_is_outside_this_right',
    'canon1316_original_requires_planned_penal_legislation',
    'canon1316_original_bishop_with_possible_planned_laws_has_uniformity_duty',
    'canon1316_revised_bishop_with_possible_local_uniformity_has_duty',
    'canon1316_impossibility_blocks_this_uniformity_duty',
    'canon1315p2_1983_law_has_both_specification_choices',
    'canon1315p3_2021_law_has_both_specification_choices',
    'canon1315_fixed_law_penalty_is_already_determined',
    'canon1315_delegation_without_judicial_act_leaves_penalty_undetermined',
    'canon1315_judicial_route_requires_prudent_assessment',
    'canon1315_incompetent_judge_cannot_complete_delegated_determination',
    'canon1315_prudent_judicial_act_completes_delegated_determination',
    'canon1311p2_leader_has_community_individual_and_pastoral_duties',
    'canon1311p2_necessity_adds_penalty_requirement',
    'canon1311p2_no_necessity_gives_no_penalty_requirement',
    'canon1311p2_unlawful_penalty_response_cannot_conform',
    'canon1311p2_outside_charge_incident_no_this_penalty_requirement',
    'canon1311p2_nonleader_has_no_local_requirements',
    'canon1311p1_no_committed_offense_no_penal_coercion_basis',
    'canon1312p1_medicinal_and_expiatory_classes_are_distinct',
    'canon1312p1_penance_and_remedy_are_not_principal_penalty_classes',
    'canon1312p1i1_censures_are_the_medicinal_penalty_class',
    'canon1312p1i2_expiatory_penalties_are_the_other_principal_class',
    'canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility',
    'canon1312p3_emphasized_remedy_purpose_differs_from_emphasized_penance_purposes',
    'canon1313p1_does_not_select_later_law_without_favorability_finding',
    'canon1313p1_selects_earlier_law_when_reviewed_as_more_favorable',
    'canon1313p1_equal_favorability_has_no_strict_choice',
    'canon1313p1_no_change_after_offense_has_no_selection',
    'canon1313p1_selects_later_law_when_reviewed_as_more_favorable',
    'canon1313p2_abolition_of_law_gives_cessation_at_effective_instant',
    'canon1313p2_abolition_of_penalty_gives_cessation_at_effective_instant',
    'canon1313p2_before_effective_instant_no_cessation_ground_from_change',
    'canon1313p2_without_either_abolition_no_cessation_ground_from_change',
    'canon1314_automatic_incurrence_and_later_declaration_are_distinct',
    'canon1314_automatic_mode_requires_express_text',
    'canon1314_ordinary_mode_waits_for_imposition',
    'canon1315p1_penal_competence_can_attach_congruent_penalty_to_divine_law',
    'canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence',
    'canon1315p2i3_no_universal_penalty_blocks_either_alteration',
    'canon1317_inferior_legislator_cannot_establish_clerical_dismissal',
    'canon1318_automatic_penalty_requires_singular_intentional_offense',
    'canon1318_censure_requires_maximum_moderation_and_special_gravity',
    'canon1319p1_lack_of_precept_competence_blocks_penal_precept',
    'canon1319p1_indeterminate_penalty_cannot_be_threatened_by_precept',
    'canon1319p1_perpetual_expiatory_penalty_cannot_be_threatened_by_precept',
    'canon1320_no_subjection_no_local_ordinary_penal_competence',
    'canon1321p1_innocence_remains_presumed_without_contrary_proof',
    'canon1321p1_proof_rebutting_presumption_changes_only_presumption_status',
    'canon1321p2_punishment_requires_actual_external_violation_and_grave_imputability',
    'canon1321p2_external_violation_without_grave_imputability_below_threshold',
    'canon1321p3_due_diligence_omission_without_explicit_exception_is_not_punished',
    'canon1321p4_external_violation_presumption_is_rebuttable',
    'canon1322_habitual_lack_of_reason_establishes_incapacity_ground',
    'canon1322_appearance_of_sanity_does_not_defeat_habitual_incapacity',
    'canon1319p2_absent_canon1317_necessity_blocks_penal_precept',
    'canon1319p2_failed_canon1318_filter_blocks_penal_precept',
    'canon1319p2_2021_mismatched_reference_proposal_blocks_precept',
    'canon1315p3_neither_law_nor_judicial_determination_leaves_penalty_unfixed',
    'canon1340p1_external_penance_is_work_of_religion_piety_or_charity',
    'canon1340p1_external_penance_requires_specific_work_and_named_category',
    'canon1340p1_outside_external_forum_no_this_definition',
    'canon1354p2_without_specific_law_or_precept_empowerment_no_competence',
    'canon1354p2_2021_constituting_norm_can_grant_remission_power',
    'canon1354p2_2021_actual_grant_establishes_additional_competence',
    'canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions',
    'canon1332p1_nondefault_scope_no_default_prohibition',
    'canon1333p1_suspension_prohibits_specified_order_acts',
    'canon1333p1i1_2021_unselected_order_act_no_prohibition_under_this_scope',
    'canon1333p1_2021_currently_suspended_person_prohibited_for_specified_scope',
    'canon1333p1_2021_no_current_suspension_no_local_prohibition',
    'canon1333p1_suspension_prohibits_specified_governance_acts',
    'canon1333p1i2_2021_unselected_governance_act_no_prohibition_under_this_scope',
    'canon1333p1_suspension_prohibits_specified_office_rights_or_duties',
    'canon1333p1i3_2021_unselected_office_attached_exercise_no_scope_prohibition',
    'canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction',
    'canon1339p2_wrong_person_or_fact_no_source_correction_permission',
    'canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission',
    'canon1323_any_established_exemption_excludes_c1321_punishability',
    'canon1323i2_faulty_ignorance_does_not_meet_the_exemption',
    'canon1323i3_foreseeable_event_alone_is_not_the_accident_route',
    'canon1323i4_intrinsic_evil_falls_outside_exception',
    'canon1323i5_excessive_defense_is_outside_this_exemption',
    'canon1323i6_cross_referenced_exceptions_must_be_checked',
    'canon1323i7_culpable_mistake_does_not_meet_exemption',
    'canon1323maini1_sixteen_year_boundary',
    'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance',
    'canon1324p1i10_non_grave_imputability_is_not_this_partial_imputability_ground',
    'canon1324p1i3_voluntarily_nourished_passion_is_excluded',
    'canon1324p1i4_eighteen_is_outside_this_minor_ground',
    'canon1324p1i5_grave_pressure_with_intrinsic_evil_or_soul_harm_mitigates',
    'canon1324p1i5_without_intrinsic_evil_or_soul_harm_is_not_this_ground',
    'canon1324p1i8_faultless_error_does_not_fit_the_culpable_error_ground',
    'canon1324p1i9_faulty_ignorance_does_not_fit_the_unavoidable_ignorance_ground',
    'canon1324p2_other_gravity_reducing_circumstance_permits_mitigation',
    'canon1324p3_2021_listed_mitigation_precludes_automatic_binding',
    'canon1324p3_2021_milder_response_permitted_for_either_purpose',
    'canon1324p3_2021_no_named_purpose_blocks_milder_response_permission',
    'canon1325_affected_ignorance_is_never_counted_for_exemption_or_mitigation',
    'canon1325_gross_ignorance_is_never_counted_for_exemption_or_mitigation',
    'canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule',
    'canon1326p2_2021_no_prescribed_penalty_no_addition_rule',
    'canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory',
    'canon1326p3_no_prescribed_penalty_no_facultative_conversion',
    'canon1326p3_nonfacultative_penalty_no_conversion_under_this_rule',
    'canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes',
    'canon1327_2021_particular_law_may_add_each_effect_in_either_form',
    'canon1327_2021_precept_own_penalty_route',
    'canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception',
    'canon1328p1_voluntary_failure_does_not_meet_involuntary_attempt_protection',
    'canon1328p1_applicable_contrary_law_or_precept_blocks_this_exclusion',
    'canon1328p2_harm_after_desistance_allows_lesser_route_and_blocks_remedy_or_penance',
    'canon1328p2_attempt_permits_either_remedy_or_penance',
    'canon1328p2_completed_offense_is_outside_attempt_response_routes',
    'canon1328p2_harm_route_is_available_with_either_desistance_status',
    'canon1328p2_non_lighter_penalty_is_outside_the_harm_route',
    'canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route',
    'canon1329p1_no_common_plan_no_ferendae_accomplice_duty_ground',
    'canon1329p1_2021_established_case_requires_ferendae_penalty',
    'canon1329p1_2021_established_case_and_within_scope_selection_complies',
    'canon1329p1_2021_graver_selection_outside_route',
    'canon1329p2_nonessential_cooperation_excludes_this_automatic_ground',
    'canon1329p2_2021_indispensable_suitable_cooperator_has_automatic_incurrence_ground',
    'canon1329p2_2021_nonessential_or_unsuitable_cooperator_has_permissive_fallback',
    'canon1329p2_2021_missing_committed_offense_blocks_both_local_routes',
    'canon1330_unperceived_manifestation_must_be_deemed_not_consummated',
    'canon1330_perceived_or_unreviewed_has_no_classification_under_this_rule',
    'canon1331_undeclared_automatic_excommunication_has_no_additional_effects',
    'canon1331p2_2021_current_excommunication_and_paired_public_route',
    'canon1331p2_2021_no_current_excommunication_no_public_stage_effect',
    'canon1331p1_excommunication_prohibits_each_enumerated_act',
    'canon1331p1i1_2021_eucharist_and_other_sacraments_prohibited',
    'canon1331p1i2_2021_receiving_sacraments_prohibited',
    'canon1331p1i3_2021_sacramental_administration_and_other_worship_celebration_prohibited',
    'canon1331p1i4_2021_active_participation_in_listed_celebration_prohibited',
    'canon1331p1i4_2021_nonlisted_or_nonactive_outside_this_prohibition',
    'canon1331p1i5_2021_ecclesiastical_offices_duties_ministries_functions_prohibited',
    'canon1331p1i6_2021_governance_acts_prohibited',
    'canon1331p1_without_current_excommunication_no_enumerated_act_prohibition',
    'canon1331p2i1_grave_cause_limits_liturgical_restraint_duty',
    'canon1331p2i1_2021_wishes_to_contravene_first_four_items_requires_response',
    'canon1331p2i1_2021_act_outside_first_four_items_no_response_duty',
    'canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative',
    'canon1331p2i2_undeclared_latae_does_not_trigger_invalidity',
    'canon1331p2i2_2021_actual_illicit_governance_act_invalid_under_public_stage',
    'canon1331p2i2_2021_missing_actual_illicit_act_blocks_this_invalidity_ground',
    'canon1331p2i2_2021_suspended_prohibition_blocks_reviewed_invalidity_ground',
    'canon1332p1_2021_exception_blocks_reviewed_interdict_prohibition',
    'canon1332p3_2021_exception_blocks_reviewed_interdict_restraint',
    'canon1331p2i5_2021_ineligible_for_each_listed_acquisition',
    'canon1331p2i5_2021_unrelated_acquisition_outside_this_incapacity',
    'canon1331p2i4_2021_title_based_remuneration_not_acquired',
    'canon1331p2i4_2021_no_qualifying_title_no_nonacquisition_under_item',
    'canon1331p2i3_2021_previously_granted_privilege_enjoyment_prohibited',
    'canon1331p2i3_2021_no_prior_grant_no_prohibition_under_this_item',
    'canon1332p2_limited_interdict_requires_this_target_to_be_specified',
    'canon1332p2_limited_scope_definition_requires_only_source_targets',
    'canon1332p2_reviewed_limited_scope_prohibits_exact_specified_target',
    'canon1332p2_no_reviewed_definition_no_limited_prohibition',
    'canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint',
    'canon1332p3_referenced_action_and_reviewed_context_requires_response',
    'canon1332p3_unreviewed_reference_context_no_response_duty',
    'canon1333p1_suspension_prohibits_specified_governance_acts',
    'canon1333p1_suspension_prohibits_specified_office_rights_or_duties',
    'canon1333p1_suspension_prohibits_specified_order_acts',
    'canon1333p2_2021_special_rule_after_penalty_sentence_or_decree',
    'canon1333p2_2021_no_special_rule_no_incapacity_under_this_rule',
    'canon1333p2_2021_before_or_at_decision_no_incapacity_under_this_rule',
    'canon1333p2_2021_unrelated_decision_no_incapacity_under_this_rule',
    'canon1333p2_2021_no_effect_event_no_incapacity_under_this_rule',
    'canon1333p3i1_2021_office_or_governance_outside_constituting_superior_unaffected',
    'canon1333p3i1_2021_unrelated_object_no_this_exclusion',
    'canon1333p3_2021_any_established_exclusion_blocks_the_reviewed_scope_ground',
    'canon1333p3i2_2021_office_based_held_residence_right_unaffected',
    'canon1333p3i2_2021_missing_held_residence_right_or_office_basis_no_this_exclusion',
    'canon1333p3i3_2021_automatic_penalty_excludes_office_goods_administration_right',
    'canon1333p3i3_2021_missing_automatic_mode_right_or_office_goods_no_this_exclusion',
    'canon1333p4_bona_fides_does_not_cancel_restoration_duty',
    'canon1334p1_scope_may_be_fixed_by_sentence_or_decree',
    'canon1334p1_scope_must_be_determined_within_canon1333_limits',
    'canon1334p1_2021_scope_may_be_fixed_by_law_or_precept',
    'canon1334p1_scope_may_be_fixed_by_sentence_or_decree',
    'canon1334p2_precept_cannot_establish_undetermined_automatic_suspension',
    'canon1334p2_2021_law_may_establish_unrestricted_automatic_suspension',
    'canon1334p2_2021_unrestricted_automatic_suspension_has_each_c1333p1_effect',
    'canon1335p1_2021_other_route_no_this_permission',
    'canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary',
    'canon1335p2_undeclared_latae_censure_suspends_on_just_request',
    'canon1335p2_2021_faithful_may_request_for_any_just_cause',
    'canon1335p2_2021_unlisted_act_no_this_suspension',
    'canon1336p1_every_penalty_descriptor_has_duration_and_one_listed_paragraph',
    'canon1336p1_2021_listed_or_other_law_constituted_penalty_qualifies_catalogue',
    'canon1336p1_2021_no_listed_or_law_constituted_kind_no_catalogue_ground',
    'canon1336p2_all_prescription_penalties_are_the_two_listed_kinds',
    'canon1336p2i1_residence_is_a_prescription_penalty',
    'canon1336p2i1_2021_prescription_to_specified_location_is_catalogue_entry',
    'canon1336p2i1_2021_unspecified_residence_no_this_catalogue_entry',
    'canon1336p2i1_residence_prescription_still_requires_local_consent_or_designated_house',
    'canon1336p2i2_ecclesiastical_fine_is_a_prescription_penalty',
    'canon1336p2i2_2021_monetary_order_for_church_purposes_follows_conference_guidelines',
    'canon1336p2i2_2021_missing_purposes_or_guidelines_no_this_order',
    'canon1336p3_all_prohibitions_are_the_seven_listed_kinds',
    'canon1336p3_prohibitions_are_distinct_from_deprivations',
    'canon1336p3i1_residence_prohibition_classification',
    'canon1336p3i1_2021_prohibition_in_specified_location_is_catalogue_entry',
    'canon1336p3i1_2021_unspecified_residence_no_this_catalogue_entry',
    'canon1336p3i2_office_or_function_prohibition_classification',
    'canon1336p3i2_2021_covered_object_and_location_establish_scope',
    'canon1336p3i2_2021_missing_object_or_location_no_this_covered_scope',
    'canon1336p3i3_order_act_prohibition_classification',
    'canon1336p3i3_2021_selected_order_act_within_prohibition_scope',
    'canon1336p3i3_2021_unselected_or_nonorder_act_no_this_scope',
    'canon1336p3i4_governance_act_prohibition_classification',
    'canon1336p3i4_2021_selected_governance_act_within_prohibition_scope',
    'canon1336p3i4_2021_unselected_or_nongovernance_act_no_this_scope',
    'canon1336p3i5_right_privilege_or_title_prohibition_classification',
    'canon1336p3i5_2021_exact_listed_exercise_or_use_within_prohibition',
    'canon1336p3i5_2021_unlisted_or_unspecified_action_no_covered_scope',
    'canon1336p3i6_electoral_or_collegial_participation_prohibition_classification',
    'canon1336p3i6_2021_listed_voice_or_voting_participation_in_selected_scope',
    'canon1336p3i6_2021_unlisted_or_unselected_participation_no_scope',
    'canon1336p3i7_ecclesiastical_or_religious_dress_prohibition_classification',
    'canon1336p3i7_2021_specified_ecclesiastical_or_religious_wearing_is_covered',
    'canon1336p3i7_2021_nonwearing_no_this_prohibition_scope',
    'canon1336p4_all_deprivations_are_the_five_listed_kinds',
    'canon1336p4_deprivations_are_distinct_from_prohibitions',
    'canon1336p4i1_office_or_function_deprivation_classification',
    'canon1336p4i1_2021_selected_held_object_within_deprivation_scope',
    'canon1336p4i1_2021_unheld_or_unselected_object_no_this_scope',
    'canon1336p4i2_confession_or_preaching_faculty_deprivation_classification',
    'canon1336p4i2_2021_held_specified_confession_or_preaching_faculty_covered',
    'canon1336p4i2_2021_unheld_or_unspecified_faculty_no_this_scope',
    'canon1336p4i3_delegated_governance_power_deprivation_classification',
    'canon1336p4i3_2021_held_specified_delegated_power_covered',
    'canon1336p4i3_2021_nondelegated_power_no_this_deprivation_scope',
    'canon1336p4i4_right_privilege_insignia_or_title_deprivation_classification',
    'canon1336p4i4_2021_held_specified_listed_object_deprivation',
    'canon1336p4i4_2021_unlisted_unheld_or_unspecified_no_scope',
    'canon1336p4i5_ecclesiastical_remuneration_deprivation_classification',
    'canon1336p4i5_2021_held_ecclesiastical_remuneration_guidelines_and_support',
    'canon1336p4i5_2021_cleric_lacking_necessary_sustenance_no_this_gate',
    'canon1336p5_dismissal_is_its_own_penalty_classification',
    'canon1337p1_residence_penalty_excludes_noncleric_nonreligious',
    'canon1337p1_2021_specified_residence_and_personal_scope_qualify',
    'canon1337p1_2021_nonsecular_target_prescription_needs_religious_constitution_scope',
    'canon1337p2_no_local_consent_requires_designated_house_exception',
    'canon1337p2_2021_local_consent_or_designated_house_screen',
    'canon1337p2_2021_absent_consent_and_exception_blocks_screen',
    'canon1338p1_2021_outside_constituting_superior_excludes_listed_penalty_effect',
    'canon1338p1_2021_listed_penalty_effect_requires_superior_competence',
    'canon1338p1_2021_excluded_effect_cannot_survive_authority_screen',
    'canon1338p2_order_exercise_whole_or_some_acts_recognized',
    'canon1338p2_order_power_and_academic_degree_deprivation_forbidden',
    'canon1338p2_recognized_order_prohibition_not_excluded_deprivation',
    'canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions',
    'canon1338p3_2021_unlisted_paragraph_no_suspension_under_this_referral',
    'canon1338p3_2021_mismatched_restriction_or_unestablished_exception_no_suspension',
    'canon1338p4_listed_prohibition_or_additional_establishment_qualifies_catalogue',
    'canon1338p4_unlisted_automatic_expiatory_penalty_needs_law_or_precept',
    'canon1338p4_neither_route_no_automatic_catalogue_ground',
    'canon1338p4_catalogue_alone_does_not_supply_express_automatic_mode',
    'canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity',
    'canon1338p5_nonprohibition_outside_this_exclusion',
    'canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route',
    'canon1339p1_warning_permission_requires_ordinary_or_mandated_actor',
    'canon1339p1_ordinary_may_warn_on_either_source_ground',
    'canon1339p3_undocumented_warning_or_correction_lacks_required_record',
    'canon1339p3_same_document_and_relevant_secret_archive_fulfils_record_requirement',
    'canon1339p3_2021_warning_or_correction_must_have_secret_record',
    'canon1339p4_ordinary_must_issue_precise_penal_precept_on_either_ground',
    'canon1339p4_no_failed_remedy_and_no_futility_review_no_duty_under_this_clause',
    'canon1339p4_unfulfilled_duty_without_precise_issued_precept',
    'canon1339p4_response_requires_actual_precise_precept_to_this_subject',
    'canon1339p5_gravity_requires_vigilance_even_without_relapse_ground',
    'canon1339p5_relapse_emphasizes_gravity_based_vigilance',
    'canon1339p5_vigilance_required_even_after_penalty',
    'canon1339p5_same_person_and_decree_determined_measure_response',
    'canon1339p5_gravity_based_duty_persists_without_actual_vigilance_response',
    'canon1371p1_established_warned_disobedience_requires_just_penalty',
    'canon1371p2_established_penal_obligation_violation_requires_just_penalty',
    'canon1371p3_established_perjury_requires_just_penalty',
    'canon1371p4_established_secret_violation_requires_just_penalty',
    'canon1371p5_established_nonexecution_requires_just_penalty',
    'canon1371p6_established_reporting_failure_requires_just_penalty',
    'canon1340p2_occult_transgression_never_gets_public_penance',
    'canon1340p2_nonpublic_penance_outside_this_exclusion',
    'canon1340p3_ordinary_has_discretionary_power_for_listed_penal_remedy',
    'canon1340p3_2021_ordinary_may_add_penance_to_warning_or_correction',
    'canon1340p3_no_reviewed_prudent_choice_no_this_addition_screen',
    'canon1342p1_2021_penalty_decrees_require_just_cause_and_referred_procedure',
    'canon1342p1_2021_missing_procedure_review_blocks_penalty_decree_route',
    'canon1342p1_2021_remedy_and_penance_routes_have_no_penalty_just_cause_gate',
    'canon1342p2_2021_perpetual_or_forbidden_penalty_cannot_use_decree',
    'canon1342p2_established_exclusion_no_survival',
    'canon1344i1_urgent_scandal_repair_need_blocks_deferment',
    'canon1344i1_2021_reviewed_later_opportunity_and_no_urgent_scandal',
    'canon1344i1_2021_no_reviewed_absence_of_urgent_need_no_deferment',
    'canon1344i1_2021_same_or_earlier_time_no_deferment',
    'canon1344i2_without_reform_reparation_or_civil_punishment_no_mitigation_route',
    'canon1344i2_civil_punishment_is_a_separate_ground_for_mitigation',
    'canon1344i2_2021_reviewed_ground_opens_three_options',
    'canon1344i2_2021_unrepaired_inflicted_harm_no_first_ground',
    'canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty',
    'canon1346p1_ordinary_penalty_count_matches_offense_count',
    'canon1346p2_moderation_requires_multiple_offenses_and_excessive_accumulation',
    'canon1346p2_2021_judge_may_moderate_within_equitable_limits',
    'canon1346p2_2021_judge_may_also_place_same_offender_under_vigilance',
    'canon1347p1_warning_omission_blocks_validity_requirement',
    'canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise',
    'canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure',
    'canon1348_penal_remedy_requires_warranting_circumstances',
    'canon1348_acquittal_does_not_itself_establish_guilt',
    'canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case',
    'canon1349_2021_requires_both_proportionality_parameters',
    'canon1349_2021_proportionate_nonperpetual_selection_meets_screen',
    'canon1349_prohibits_perpetual_penalty_selection',
    'canon1350p1_dismissal_is_outside_the_general_support_protection',
    'canon1350p1_penalty_except_dismissal_protects_necessary_sustenance',
    'canon1350p1_no_required_means_may_be_lost_under_safeguard',
    'canon1350p2_ordinary_provides_for_needy_dismissed_cleric',
    'canon1350p2_2021_prohibited_conferral_no_this_care_screen',
    'canon1350p2_2021_best_feasible_nonconferral_care_meets_local_screen',
    'canon1351_express_legal_exception_blocks_continuity_rule',
    'canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise',
    'canon1351_2021_declaring_authority_right_ceasing_does_not_end_penalty',
    'canon1351_2021_penalty_binds_at_place_without_applicable_exception',
    'canon1352p1_danger_of_death_suspends_sacramental_prohibition',
    'canon1352p1_no_current_danger_no_suspension_under_this_clause',
    'canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension',
    'canon1352p2_2021_current_local_risk_suspends_affected_observance',
    'canon1352p2_2021_partial_suspension_does_not_establish_whole',
    'canon1353_filed_appeal_or_recourse_suspends_execution',
    'canon1353_no_appeal_means_no_suspensive_effect_under_this_rule',
    'canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence',
    'canon1354p1_2021_same_norm_dispensation_or_exemption_establishes_competence',
    'canon1354p3_reservation_must_be_interpreted_strictly',
    'canon1354p3_2021_qualified_strict_scope_respects_reservation',
    'canon1354p3_no_extra_case_under_respected_strict_interpretation',
    'canon1355p1_promoting_ordinary_remits_unreserved_penalty',
    'canon1355p1_2021_exact_mode_stage_law_and_no_reservation_establish_scope',
    'canon1355p1_2021_each_listed_route_needs_common_scope',
    'canon1355p2_2021_undeclared_automatic_law_penalty_unreserved_scope',
    'canon1355p2_2021_each_listed_route_needs_undeclared_automatic_scope',
    'canon1355p1_decree_imposing_ordinary_has_separate_remission_route',
    'canon1355p1_promoter_route_requires_promoting_ordinary_to_promote',
    'canon1355p1i2_local_ordinary_requires_place_and_consultation',
    'canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession',
    'canon1355p2i1_ordinary_can_remit_undeclared_automatic_penalty_of_subject',
    'canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense',
    'canon1356p1_apostolic_see_precept_is_outside_these_remission_powers',
    'canon1356p1i1_precept_author_may_remit_after_required_consultation',
    'canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation',
    'canon1356p1i3_local_ordinary_may_remit_after_required_consultation',
    'canon1356p2_consultation_or_extraordinary_impossibility_is_required',
    'canon1356p2_extraordinary_impossibility_satisfies_consultation_gate',
    'canon1358p1_censure_not_remitted_while_contumacy_remains',
    'canon1358p1_reparation_condition_still_applies_after_contumacy_ends',
    'canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation',
    'canon1358p1_denial_after_contumacy_and_reparation_fails',
    'canon1359_explicit_remission_does_not_remit_unlisted_penalty',
    'canon1359_general_remission_excludes_maliciously_omitted_penalties',
    'canon1360_force_extorted_remission_is_invalid',
    'canon1360_fraud_extorted_remission_is_invalid',
    'canon1360_grave_fear_extorted_remission_is_invalid',
    'canon1361p2_external_forum_remission_requires_writing_without_grave_cause',
    'canon1361p1_absent_recipient_is_independent_of_conditional_grant',
    'canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden',
    'canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted',
    'canon1361p4_unrepaired_damage_blocks_remission',
    'canon1362p1_canon1398p1_action_period_is_twenty_years',
    'canon1362p1_enumerated_action_period_is_seven_years',
    'canon1362p1_general_action_period_is_three_years',
    'canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period',
    'canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter',
    'canon1315p2i2_no_universal_penalty_no_lower_added_penalty',
    'canon1343_2021_optional_penalty_grant_creates_decision_duty',
    'canon1343_2021_reviewed_optional_and_case_suitable_adjustment',
    'canon1343_2021_unfulfilled_decision_duty_without_conforming_response',
    'canon1362p2_completed_offense_starts_on_commission_day',
    'canon1362p2_permanent_or_habitual_offense_starts_at_cessation',
    'canon1362p3_no_book_vii_trigger_no_suspension',
    'canon1362p3_process_cessation_resumes_prescription_clock',
    'canon1362p3_suspension_expires_after_three_years',
    'canon1363_extra_judicial_penalty_uses_same_execution_limitation',
    'canon1363_timely_execution_notice_blocks_extinction_by_this_rule',
    'canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication',
    'canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route',
    'canon1370p1_force_against_actual_pontiff_with_automatic_conditions_yields_reserved_excommunication',
    'canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension',
    'canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect',
    'canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty',
    'canon1376p1_listed_penalty_excludes_c1336p5',
    'canon1376p1_penalty_does_not_discharge_unrepaired_harm',
    'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty',
    'canon1376p2_guide_scope_excludes_censure_candidate',
    'canon1376p2_penalty_does_not_discharge_unrepaired_harm',
    'canon1379p2_gravity_allows_additional_penalty_including_excommunication',
    'canon1381_established_forbidden_sacred_communication_requires_just_penalty',
    'canon1381_2021_known_permission_for_same_participation_excludes_offense',
    'canon1382p1_sacrilegious_disposition_incur_reserved_excommunication',
    'canon1382p2_sacrilegious_consecration_penalty_tracks_gravity_and_allows_dismissal',
    'canon1384_reviewed_violation_of_canon977_incurs_reserved_excommunication',
    'canon1385_confessional_solicitation_requires_gravity_based_penalties',
    'canon1386p1_direct_and_indirect_seal_violations_have_distinct_penalty_routes',
    'canon1386p2_interpreter_or_other_secret_violation_has_just_penalty_route',
    'canon1386p3_malicious_confessional_recording_has_gravity_based_penalty_route',
    'canon1387_unmandated_episcopal_consecration_penalizes_both_participants',
    'canon1388p1_irregular_unlicensed_ordination_triggers_bishop_prohibition_and_recipient_suspension',
    'canon1388p2_voluntarily_concealed_censure_or_irregularity_triggers_suspension',
    'canon1389_uncovered_illicit_sacred_ministry_has_just_penalty_route',
    'canon1390p1_false_report_against_confessor_incurred_interdict_and_cleric_suspension',
    'canon1390p2_other_calumny_has_c1336_penalty_and_additional_censure_route',
    'canon1390p3_calumniator_must_make_congruous_satisfaction',
    'canon1391_established_document_offense_requires_gravity_proportionate_c1336_penalty',
    'canon1392_six_month_intentional_abandonment_has_gravity_based_penalty_route',
    'canon1393p1_prohibited_commerce_has_gravity_based_c1336_penalty_route',
    'canon1393p2_economic_offense_requires_penalty_and_repair',
    'canon1394p1_clerical_attempt_incurred_suspension_and_conditional_escalation',
    'canon1394p2_nonclerical_perpetual_vow_attempt_incurred_interdict',
    'canon1395p1_established_clerical_conduct_triggers_suspension_and_persistent_escalation',
    'canon1395p2_public_clerical_offense_has_just_penalty_route',
    'canon1395p3_coercion_threat_or_abuse_has_just_penalty_route',
    'canon1396_grave_official_residence_violation_requires_just_penalty',
    'canon1396_office_deprivation_option_follows_warning',
    'canon1397p1_established_violence_requires_gravity_proportionate_penalty_route',
    'canon1397p2_procured_abortion_with_effect_secured_incurs_automatic_excommunication',
    'canon1397p3_grave_case_of_guilty_cleric_requires_dismissal_route',
    'canon1398p1_offense_against_protected_person_requires_office_deprivation_and_just_penalty',
    'canon1398p1i1_sexual_offense_penalty_requires_that_offense_form',
    'canon1398p1i2_inducement_penalty_requires_that_offense_form',
    'canon1398p1i3_image_offense_penalty_requires_that_offense_form',
    'canon1398p2_protected_member_or_officeholder_penalty_follows_cross_reference_and_gravity',
    'canon1399_missing_either_special_gravity_or_scandal_necessity_blocks_this_route',
    'canon1399_special_gravity_and_scandal_necessity_are_cumulative',
}
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p1_2021_cumulative_reading_supports_both_reviewed_clerical_censures",
    "canon1379p1_2021_status_specific_reading_supports_reviewed_censure",
    "canon1379p1_2021_status_specific_reading_excludes_clerical_interdict",
    "canon1379p1_2021_no_reviewed_reading_no_automatic_censure_route",
})
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p1i1_2021_established_priesthood_excludes_nonpriest_attempt",
    "canon1379p1i1_2021_reviewed_nonpriest_actual_attempt_is_listed",
})
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p1i2_2021_known_canon1384_case_excludes_penance_route",
    "canon1379p1i2_2021_same_case_reviewed_capacity_excludes_incapacity_offense",
    "canon1379p1i2_2021_incapacity_outside_c1384_and_actual_conduct_is_listed_offense",
})
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p2_2021_gravity_allows_reviewed_additional_penalty",
    "canon1379p2_2021_excommunication_included_with_reviewed_censure_conditions",
})
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p3_2021_each_actual_attempt_has_own_reviewed_excommunication_route",
    "canon1379p3_2021_reviewed_cleric_may_receive_dismissal",
})
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p4_2021_deliberate_administration_requires_suspension",
    "canon1379p4_2021_addition_keeps_suspension_and_excludes_c1336p5",
})
SUBSTANTIVE_DECLARATIONS.update({
    "canon1379p5_2021_simulation_outside_specific_cases_requires_just_penalty",
    "canon1379p5_2021_known_specific_same_act_excludes_residual_simulation",
    "canon1380_simoniacal_sacramental_act_enters_enumerated_penalty_range",
    "canon1380_2021_section_five_excluded_from_simony_penalty_route",
    "canon1382p1_2021_reviewed_distinct_clerical_addition_is_permitted",
})
SUBSTANTIVE_DECLARATIONS.add("canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty")
SUBSTANTIVE_DECLARATIONS.update({"canon1372_2021_listed_interference_requires_penalty", "canon1372_offense_uses_canon1336_expiatory_penalty_range"})
SUBSTANTIVE_DECLARATIONS.update({"canon1372p1i1_2021_ministry_or_use_interference_requires_listed_penalty", "canon1372p1i1_intimidation_requires_subsequent_actual_exercise"})
SUBSTANTIVE_DECLARATIONS.add("canon1372p1i2_2021_election_interference_requires_listed_penalty")
SUBSTANTIVE_DECLARATIONS.update({
    "canon1371p1_2021_warned_disobedience_requires_gravity_appropriate_listed_penalty",
    "canon1371p1_2021_reviewed_listed_gravity_appropriate_candidate_is_available",
    "canon1371p2_2021_penal_obligation_violation_requires_listed_penalty",
    "canon1371p3_2021_perjury_in_assertion_or_promise_requires_just_penalty",
    "canon1371p4_2021_violation_of_actual_pontifical_secret_requires_listed_penalty",
    "canon1371p4_2019_instruction_excluded_information_has_no_source_trigger",
    "canon1371p5_2021_breach_of_executable_sentence_or_penal_decree_requires_just_penalty",
    "canon1371p6_2021_negligent_failure_to_report_requires_listed_penalty",
    "canon1371p6_required_additional_penalty_must_be_distinct_and_imposed",
})
SUBSTANTIVE_DECLARATIONS.update(
    name for declarations in _REVISED_BATCH007_MODELS.values()
    for name in declarations if name.startswith("canon") and name[5:6].isdigit())
SUBSTANTIVE_DECLARATIONS.update({
    "canon1356p1_actual_nonapostolic_precept_penalty_establishes_parent_scope",
    "canon1356p2_actual_eligible_person_consulted_before_remission",
    *_confessional_1357_theorems, *_referral_1357_theorems,
})
SUBSTANTIVE_DECLARATIONS.update(
    theorem for _, _, theorems in _HISTORICAL_DIRECT_BATCHES.values()
    for theorem in theorems
)
SUBSTANTIVE_DECLARATIONS.update({
    *[name for declarations in _REVISED_DIRECT_1384_1389.values()
      for name in declarations if name.startswith("canon")],
    *[name for declarations in _REVISED_DIRECT_1390_1395.values()
      for name in declarations if name.startswith("canon")],
    *[name for declarations in _REVISED_DIRECT_1397_1398.values()
      for name in declarations if name.startswith("canon")],
    *[name for declarations in _REVISED_EFFECT_THEOREMS.values()
      for name in declarations if name.startswith("canon")],
    "canon1367_parent_or_guardian_transfer_for_noncatholic_upbringing_creates_penalty_directive",
    "canon1367_nonresponsible_actor_has_no_penalty_directive",
    "canon1368_public_expression_with_listed_offense_creates_just_penalty_directive",
    "canon1368_no_actual_listed_medium_no_public_offense_penalty_directive",
    "canon1369_profanation_of_sacred_movable_or_immovable_object_creates_just_penalty_directive",
    "canon1369_nonprofane_conduct_has_no_profanation_penalty_directive",
    "canon1357p1_undeclared_excommunication_with_faculty_and_hardship_permits_remission",
    "canon1357p1_undeclared_interdict_with_faculty_and_hardship_permits_remission",
    "canon1357p1_suspension_has_no_confessional_exception_route",
    "canon1383_illicit_mass_stipend_profit_enters_penalty_range",
    "canon1383_no_mass_stipend_source_blocks_this_penal_route",
    "canon1383_exemption_blocks_this_penal_route",
    "canon1383_selected_censure_or_c1336_penalty_requires_competent_ferendae_route",
    "canon1383_unproved_external_violation_blocks_penal_duty",
    "canon1383_mitigation_and_aggravation_require_distinct_adjustments",
    "canon1371p1_revised_warned_disobedience_generates_just_penalty_duty",
    "canon1371p2_revised_penal_obligation_violation_generates_just_penalty_duty",
    "canon1371p3_revised_perjury_generates_just_penalty_duty",
    "canon1371p4_revised_pontifical_secret_violation_generates_just_penalty_duty",
    "canon1371p5_revised_nonexecution_generates_just_penalty_duty",
    "canon1371p6_revised_failure_to_report_generates_just_penalty_duty",
    "canon1326p1_2021_listed_ground_creates_aggravation_duty",
    "canon1326p1i1_2021_persistent_bad_will_requires_aggravation",
    "canon1326p1i2_2021_dignity_or_office_abuse_requires_aggravation",
    "canon1326p1i3_2021_foreseen_culpable_result_requires_aggravation",
    "canon1326p1i4_2021_sought_disturbance_or_voluntary_passion_requires_aggravation",
    "canon1326p1i4_2021_absent_offense_state_or_causal_passion_no_fourth_ground",
    "canon1326p1_2021_unincreased_selection_fails_duty_compliance",
})
SUBSTANTIVE_DECLARATIONS.update(
    name for (canon, _clause), names in DECLARATIONS.items()
    if 1372 <= canon <= 1382
    for name in names if name.startswith("canon") and "_revised_" in name
)
SUBSTANTIVE_DECLARATIONS.update(_REVISED_1324_ITEM_THEOREMS.values())
SUBSTANTIVE_DECLARATIONS.update({
    "canon1324p1_2021_listed_ground_creates_mitigation_directive",
    "canon1324p1_untempered_unsubstituted_response_fails_directive",
    "canon1324p2_2021_other_gravity_reducing_circumstance_permits_judge",
    "canon1335p1_2021_competent_judgment_permits_expiatory_addition",
    "canon1335p1_2021_no_necessity_judgment_blocks_this_permission",
    "canon1340p3_2021_ordinary_may_add_penance_to_warning_or_correction",
    "canon1341_2021_reviewed_insufficiency_creates_promotion_duty",
    "canon1341_2021_promotion_duty_without_actual_response_is_unfulfilled",
    "canon1341_2021_warning_without_reviewed_insufficiency_blocks_this_duty",
    "canon1342p3_2021_nonprocedural_judge_rule_transfers_to_decree_superior",
    "canon1342p3_procedure_only_rule_does_not_transfer",
    "canon1342p3_contrary_established_rule_does_not_transfer",
    "canon1344main_2021_mandatory_words_do_not_remove_listed_judicial_options",
    "canon1344main_2021_no_reviewed_judicial_discretion_no_option_screen",
    "canon1345_2021_necessity_of_justice_and_scandal_creates_punishment_duty",
    "canon1345_2021_c1326_intoxication_exception_blocks_abstention",
    "canon1345_2021_required_punishment_blocks_abstention",
    "canon1345_2021_reviewed_ground_and_better_reform_and_other_repair_route_allow_abstention",
    "canon1346p1_2021_ordinary_count_is_per_offense",
    "canon1346p1_ordinary_penalty_count_matches_offense_count",
    "canon1346p1_2021_identified_one_per_offense_assignment_fulfills_ordinary_rule",
    "canon1347p1_2021_warning_omission_blocks_censure_validity_requirement",
    "canon1347p2_2021_missing_repentance_blocks_departure_from_contumacy",
    "canon1347p2_2021_repentance_and_repair_or_serious_promise_establish_departure",
    "canon1357p2_2021_remission_creates_referral_duty",
    "canon1357p3_2021_danger_ceasing_creates_referral_duty",
    "canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty",
    "canon1366_2021_appeal_against_pontifical_act_creates_censure_duty",
})

# These theorem bodies project a consequence already assumed as a duty,
# response route, or structure field. They can document a rule interface but
# cannot establish that the clause's normative consequence follows from facts.
ADDITIONAL_ASSUMED_CONSEQUENCE_PROJECTIONS: set[str] = {
    'canon1346p1_ordinary_penalty_count_matches_offense_count',
    'canon1347p1_censure_requires_warning_and_adequate_repentance_time',
    'canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise',
    'canon1371p1_established_warned_disobedience_requires_just_penalty',
    'canon1371p2_established_penal_obligation_violation_requires_just_penalty',
    'canon1371p3_established_perjury_requires_just_penalty',
    'canon1371p4_established_secret_violation_requires_just_penalty',
    'canon1371p5_established_nonexecution_requires_just_penalty',
    'canon1371p6_established_reporting_failure_requires_just_penalty',
    'canon1372_interference_class_has_only_the_listed_penalty_range',
    'canon1386p1_direct_and_indirect_seal_violations_have_distinct_penalty_routes',
    'canon1397p1_established_violence_requires_gravity_proportionate_penalty_route',
    'canon1397p3_grave_case_of_guilty_cleric_requires_dismissal_route',
}

QUALIFIED_REVIEW_NOTES: dict[tuple[int, str], str] = {
    **{(1390, clause): "Conditional calumny model exists; truth/falsity, report status, defamation, satisfaction, imputability, and sanction require qualified canonical review." for clause in ("p1", "p2", "p3")},
    **{(1391, clause): "Conditional document-offense model exists; public/ecclesiastical-document status, falsity, authorship, use, intent, and penalty require qualified review." for clause in ("main", "maini1", "maini2", "maini3")},
    (1392, "main"): "Conditional abandonment model exists; clerical status, voluntary illicit departure, intent, continuous duration, and sanction require qualified canonical review.",
    (1393, "p1"): "Conditional commerce model exists; clerical/religious status, applicable prohibition, imputability, and sanctions require qualified review.",
    (1393, "p2"): "Conditional economic-offense model exists; offense classification, c.285 §4 cross-reference, restitution, and sanctions require qualified review.",
    (1394, "p1"): "Conditional attempted-marriage model exists; c.194/c.694 effects, clerical status, warning, persistence, and penalty require qualified review.",
    (1394, "p2"): "Conditional religious-status model exists; perpetual-vow status, nonclerical status, c.694 effects, and interdict application require qualified review.",
    (1385, "main"): "Conditional solicitation model exists; priest status, confession context, solicitation, moral classification, and penalty severity require qualified review.",
    (1386, "p1"): "Conditional seal model exists; direct/indirect breach and reserved censure application require qualified review.",
    (1386, "p2"): "Conditional confidentiality model exists; interpreter/participant status and breach classification require qualified review.",
    (1386, "p3"): "Conditional recording/publication model exists; technical capture, malice, and offense gravity require qualified review.",
    (1387, "main"): "Conditional consecration model exists; episcopal character, pontifical mandate, both actors' liability, and reservation require qualified review.",
    (1388, "p1"): "Conditional ordination model exists; ordaining bishop's jurisdiction and dimissorial-letter validity require qualified review.",
    (1388, "p2"): "Conditional candidate model exists; censure/irregularity status, voluntary concealment, and sanction require qualified review.",
    (1389, "main"): "Conditional residual ministry model exists; scope of prior offenses, illicit exercise, and penalty require qualified review.",
    **{(1379, clause): "Conditional sacramental-offense model exists; ordination status, sacramental validity/faculty, prohibited recipients, c.1384 exceptions, imputability, and sanctions require qualified canonical review." for clause in ("p1i1", "p1i2", "p2", "p3", "p4", "p5")},
    **{(canon, "main"): "Conditional sacramental-offense model exists; sacramental classification, prohibited status, imputability, and penalty require qualified canonical review." for canon in (1380, 1381, 1383, 1384)},
    (1382, "p1"): "Conditional species offense model exists; consecrated status, sacrilegious purpose, imputability, reservation, and any clerical penalty require qualified canonical review.",
    (1382, "p2"): "Conditional consecration model exists; sacrilegious purpose, offense gravity, and penalty selection require qualified canonical review.",
    (1377, "p1"): "Conditional bribery model exists; office/function, unlawful intended act or omission, value transfer, imputability, and restitution need qualified review.",
    (1377, "p2"): "Conditional excessive-charge model exists; established offerings/amounts and personal-benefit classification require qualified review.",
    (1379, "p1"): "Conditional censure routes preserve cumulative and status-specific readings of vel ... etiam; relevant Guide language and section differences and strict interpretation need qualified review.",
    (1378, "p1"): "Conditional abuse-of-power model exists; whether the conduct is otherwise provided for and penalty proportionality require qualified review.",
    (1378, "p2"): "Conditional negligent-abuse model exists; culpability, illicitness, harm/scandal, and reparation require qualified review.",
    **{(1376, clause): "Conditional property-offense model exists; ecclesiastical ownership, required consent/licence/validity formalities, culpability, damage, and restitution require qualified canonical and financial review." for clause in ("p1i1", "p1i2", "p2i1", "p2i2")},
    (1372, "p1i1"): "Conditional offense model exists; protected ministry, power, property use, intimidation, imputability, and sanctions need qualified review.",
    (1372, "p1i2"): "Conditional offense model exists; election freedom, intimidation, and the factual/legal status of elector or elected require qualified review.",
    (1373, "main"): "Conditional revised hostility or disobedience model; actual target and conduct, the hostility route publicity and motive, reviewed general penalty conditions and alternative penalty fulfillment remain source-specific supplied facts.",
    (1374, "main"): "Conditional same-association joining or promotion/direction routes; reviewed plotting and actual conduct, general penalty conditions and distinct duty fulfillment. Revised English office term has separately recorded source scope; no title-only classification.",
    (1375, "p1"): "Conditional office-usurpation model exists; office status, legitimacy, imputability, and penalty require qualified canonical review.",
    (1375, "p2"): "Conditional retention model exists; deprivation/cessation, illegality, and equivalence to usurpation require qualified canonical review.",
    **{(1371, f"p{i}"): "Conditional offense model exists; the underlying command, penal obligation, secrecy duty, execution duty, reporting obligation, imputability, and sanction require qualified canonical review." for i in range(1, 7)},
    (1366, "main"): "Conditional offense model exists; the act's legal characterization and application of the censure require qualified canonical review.",
    (1367, "main"): "Conditional offense model exists; parental/guardian status, transfer, religious classification, imputability, and penalty selection require qualified canonical review.",
    (1368, "main"): "Conditional offense model exists; public context, blasphemy, grave moral harm, insult, incitement, and penalty classification require qualified canonical review.",
    (1369, "main"): "Conditional offense model exists; sacred status, profanation, imputability, and penalty determination require qualified canonical review.",
    (1357, "p1"): "Conditional source model preserves independent cc.508/976 faculties and the additional confessor route. Actual faculty, attached censure, grave-sin hardship and sacramental-forum classification require qualified review.",
    (1357, "p2"): "Conditional model exists; the confessionary referral, reincidence, penance, and urgent scandal/damage-repair consequences require qualified canonical review.",
    (1357, "p3"): "Conditional model exists; application after danger ceases under c.976 requires qualified canonical review.",
    (1358, "p1"): "Direct statutory prior-reparation and distinct Guide §80 external-forum possible early-remission readings remain conditional; the controlling legal interpretation of the c.1361 §4 qualification requires qualified canonical review. No actual remission, validity or applicability conclusion.",
    (1361, "p4"): "Direct statutory prior-repair and separately conditional Guide §80 external-forum commitment readings are represented; their controlling legal application requires qualified review. No individual remission conclusion.",
    (1365, "main"): "Conditional source model exists; doctrinal classification under cc.750 and 752, pertinacity, admonition, and the legal effect require qualified theological and canonical review.",
    (1372, "main"): "Penalty range is represented, but each offense fact, applicable imputability, and proportional selection under c.1336 ??2?4 require qualified canonical review.",
    (1397, "p1"): "Conditional violence and penalty-route model exists; factual findings for homicide, abduction, detention, mutilation, grave wounding, victim status under c.1370, gravity, and penalty selection require qualified canonical review.",
    (1397, "p2"): "Conditional automatic-penalty model exists; procurement, effect secured, imputability/exemptions, and operation of latae sententiae penalties require qualified canonical review.",
    (1397, "p3"): "Conditional dismissal model exists; offense gravity, clerical status, guilt, and dismissal procedure under Book VII require qualified canonical review.",
    (1395, "p1"): "Conditional source model exists; classification of external conduct, scandal, warning, imputability, and applicable amendments requires qualified canonical review.",
    (1395, "p2"): "Conditional source model exists; public conduct and the legal offense classification under the sixth commandment require qualified canonical review.",
    (1395, "p3"): "Conditional source model exists; coercion, threats, abuse of authority, offense classification, and imputability require qualified canonical review.",
    (1398, "p1"): "Conditional source model exists; protected-person status, the applicable civil or particular-law equivalence, conduct classification, and legislative applicability require qualified canonical review.",
    (1398, "p1i1"): "Conditional source model exists; protected-person status, conduct classification, and imputability require qualified canonical review.",
    (1398, "p1i2"): "Conditional source model exists; protected-person status, conduct classification, and imputability require qualified canonical review.",
    (1398, "p1i3"): "Conditional source model exists; protected-person status, image classification, conduct, and imputability require qualified canonical review.",
    (1398, "p2"): "Conditional source model exists; member/office-holder status, referenced offenses, penalty selection, and the 2022 c.695 cross-reference require qualified canonical review.",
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


# Both exact clauses have a pypdf internal-space artifact; the alternate
# PyMuPDF extraction is independently pinned to the same PDF bytes and page.
REVISED_SPACING_RECOVERY = {
    ("CIC:1379:whole:pascite_gregem_dei_2021", "p5"): (12, '§§ 1 -4', '§§ 1-4', '03a3be1ea6449399ca87fa90caca14e76c4a2c0312abf679a20f3504556d7598', 'e03d67ac9d6569ecba1d5867b90b425b244606ae687fb0659f447a37ef85eaab'),
    ("CIC:1379:whole:pascite_gregem_dei_2021", "p4"): (
        12, "sacrament um", "sacramentum",
        "318fe1a549f5fb5a323d4bd52bd982bbce7fa9fe1a6b301bdee1ad897c03e08b",
        "ac96b29e775255464da090944eb1814f36b6b96cb0ddc096161898b63c01a323"),

    ("CIC:1379:whole:pascite_gregem_dei_2021", "p1i2"): (11, 'sacramen talem', 'sacramentalem', 'ba33c6c34419b443d448d1ccb47b21a83f6585a0d7e750e2809836a04b7830eb', 'c37edb811242bad02ea3384986cacf4b8c314f30023f735036b966ca1b1bbea1'),
    ("CIC:1377:whole:pascite_gregem_dei_2021", "p1"): (
        11, "2 -4", "2-4",
        "4b056d11a95aeb1c21d8b459aea3b1a9eb3a2c0d3e4e6bdd080e77bcdc466801",
        "c5e33d7f444f906e5354ab0222ef2db125a4e46889716316ae309de5d69f8927"),
    ("CIC:1376:whole:pascite_gregem_dei_2021", "p2"): (
        11, "privatione ,", "privatione,",
        "058ba2fffd65b2294df405859eb90434e176d9eed3149fb65cc629ad99a807ed",
        "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553"),
    ("CIC:1371:whole:pascite_gregem_dei_2021", "p2"): (
        10, "2 -4", "2-4",
        "cf4321ef6b233815be503562b7246202404e46556842da41323e8fa5bf3b2c56",
        "2e86e353e174d4ebbc5ff3a7603c22c04237af695da9fd7b38ad1d4a34ce69b5"),

    ("CIC:1368:whole:pascite_gregem_dei_2021", "main"): (
        10, "conte mptumve", "contemptumve",
        "b6b318b77cec50b9da7ca00eb7c857f696e54643b0605c6818c0ed0ef84062b5",
        "4d1ce4387c05a37ffc09cf89280a5779ad31e1804511a89312e0ba7ce6b8f6a7"),

    ("CIC:1362:whole:pascite_gregem_dei_2021", "p3"): (
        9, "cessati onis", "cessationis",
        "72e0ba2ca9a582e5d5752c95bd2f20816179dc01a9868dbeeddefb213bbd4f2b",
        "069b02b0bb5951ea14892ecfeb62b7f1c4023d38734a2e1268c7a5a6f69a0a3e"),

    ("CIC:1362:whole:pascite_gregem_dei_2021", "p1i1"): (
        9, "reservatis ,", "reservatis,",
        "4b42d2d2831efb024f0238744c05a4bfeab200e07bafd705ad885a275cfde856",
        "71f7fb6951e08c1545bbe8bdd3aa6fa699f321e8634f19569b3d16b59c2b0ea2"),

    ("CIC:1357:whole:pascite_gregem_dei_2021", "p1"): (
        8, "in terno", "interno",
        "82354b12f6220cb00175cb224dc23bf995b575a742fac931ebf61d6a132033c2",
        "69a8e465a079b3de7f03714280283203bd83c223f4005b8646e99805e01acd7f"),

    ("CIC:1356:whole:pascite_gregem_dei_2021", "p2"): (
        8, "circums tantias", "circumstantias",
        "59e191a87c9fa86176869778bf89af1068dfdc5efcbe1f885eb829bcaa937f7f",
        "59ae1dc5cbcea9e9487bcdccb992714c25f89f1c8faa7d59500e3091a4fcc82a"),

    ("CIC:1376:whole:pascite_gregem_dei_2021", "p2"): (
        11, "privatione ,", "privatione,",
        "058ba2fffd65b2294df405859eb90434e176d9eed3149fb65cc629ad99a807ed",
        "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553"),

    ("CIC:1317:whole:pascite_gregem_dei_2021", "main"): (
        1, "constitu antur", "constituantur",
        "2f246d8113815ab41c72512fdfc9340852d727b47c2cd8595edb8d6cba0f7b41",
        "1a5526dbd1cb474e6a4ba8295670c9f6a9bf9874334137084a7d29e4008853f0"),
    ("CIC:1325:whole:pascite_gregem_dei_2021", "main"): (
        2, "a ffectata", "affectata",
        "626362f432d05eb9ef8b0a2d4e07df41da1005057935bb48778bb55ab457d5e5",
        "9359a78787b4b3ea1d004f758b9674d48d15defe976c0311136af9798417a279"),
    ("CIC:1335:whole:pascite_gregem_dei_2021", "p2"): (
        4, "i d", "id",
        "bf78df27092e5402c1af14070c50ea958e600826c6af8fd5b870b8dedf140c7f",
        "d84dccf437d6f238d52a766f9257937d07a9b1cb9c589b9afad158ceda461b3a"),
    ("CIC:1337:whole:pascite_gregem_dei_2021", "p2"): (
        5, "te rritorio", "territorio",
        "5114111d84999a6f68bfd23ca9d44670cd3b5504068bd09c43de92433f54502e",
        "b5ed90a41feed4149ab831abb0852e0f0204561cce671e14248d10313df6cb3f"),
    ("CIC:1338:whole:pascite_gregem_dei_2021", "p1"): (
        5, "expiatoriae ,", "expiatoriae,",
        "3c866881dfecf15253e046be1000240142bdaf2efade30fb920515555026221e",
        "534114155ee9b05af889a34800f4db1ed5d7c9f58d4aee05867e8711c98e7cbb"),
    ("CIC:1343:whole:pascite_gregem_dei_2021", "main"): (
        6, "expostula nt iustitiae restitutio ,", "expostulant iustitiae restitutio,",
        "96853166b82b9632427a9469969b545bf9baf93a08fa0b07bc56d2ff9078a9c4",
        "1559fba3a85728587c66e773458fec362871547ee52ee233ec69820c253110a3"),
    ("CIC:1354:whole:pascite_gregem_dei_2021", "p1"): (
        7, "1355 -1356", "1355-1356",
        "fba8db403eef961a4ed9fd494648f536fed35902c989e111ce0d762fea3788ff",
        "0adc5e92b4a783f13a0f22a590e042752080305c25d1c16f8f20ff4f85edd517"),
    ("CIC:1355:whole:pascite_gregem_dei_2021", "p1i2"): (
        8, "versatur ,", "versatur,",
        "5eb24caa5703006e93acc3f65bbc357c17660571e6304d49f1b73a10a134cafd",
        "4ece8376cea493a1c998935f50cce06ed75a8e49fb6c717e172648a7d9e3bd14"),
}

REVISED_ENGLISH_SPACING_RECOVERY = {
    ("CIC:1379:whole:pascite_gregem_dei_2021", "p5"): (16, 'a part from the cases mentioned in §§ 1 -4', 'apart from the cases mentioned in §§ 1-4', 'ed541429be5112ad5c2b213be1c508009186b15f7541896773c7898d0dc06fdb', '2ee7907f8273cc26d7a4293d369a5218860fe17b048d4cb466fdf2ea4321aa5c'),
    ("CIC:1379:whole:pascite_gregem_dei_2021", "p1i2"): (16, 'ca se', 'case', '8a76c82fb009bd0ed96a2d6060834450c71ed990425c940624bb02b8c86d7988', '0bc2c0373115f4e42d7022ef684204789c0dfa2bb12f076c44b5a6784a8af6dc'),
    ("CIC:1377:whole:pascite_gregem_dei_2021", "p2"): (
        15, "pen alties", "penalties",
        "c2e0248ceff1c66a76b75291173ef388af4fd71c00fa34200b3851d2c771e969",
        "b7868b0f0c42e8f5a9b26ccf7214c31ac2162eba42ec4e8eef86718872d0432e"),
    ("CIC:1371:whole:pascite_gregem_dei_2021", "p6"): (
        14, "2 -4", "2-4",
        "1440e1f2d2dc31496fd3c38428a49465c77aea40f58ed9d2accb91ebba8be652",
        "f3939abce611f7be4ed73e799b9f701acf20696b1cec807ee9236a3e4c3f1833"),

    ("CIC:1367:whole:pascite_gregem_dei_2021", "main"): (
        13, "non -Catholic", "non-Catholic",
        "efe83a7ffcdf3716f6242a72ca40aa50f9062483d98805a97a6a496cc2255fbd",
        "4d00c1a39b663bcefdc7ec21bca79ee08acd608c2c93dd2809e9d070169c345a"),

    ("CIC:1357:whole:pascite_gregem_dei_2021", "p2"): (
        11, "to t he extent", "to the extent",
        "b051f624041a1f4aec6fff08b9a225db04344ed3918ec975d04f0daa88841665",
        "6e28afd23fe9de03ee51b6581a2745ff4c1c9fde0f862f74c39c856effca041a"),

    ("CIC:1335:whole:pascite_gregem_dei_2021", "p2"): (
        6, "reas on", "reason",
        "6c3c5f973818a6afe1364766af25ef663aee748d695ef1a2c2e24e08eff64f69",
        "c3a8bb616297ef428bb29c0f82ba7b6d1511a02a20b174b80caa729845cd0ad5"),
    ("CIC:1337:whole:pascite_gregem_dei_2021", "p2"): (
        7, "qu estion", "question",
        "b1ad85ca645dc016827c2113627ffc0a4ba0359908ecfdede9fcb4b9eaa9ef54",
        "966de1216bded95abd207f2b2ced2003746cf31a49061b1811168cddaea29d2d"),
    ("CIC:1338:whole:pascite_gregem_dei_2021", "p1"): (
        7, "insign ia", "insignia",
        "13cf6e659dcae0ba521f9abbf0ccde7a6418c269803a66565d76d5f9801d1ff9",
        "9c9aade01e669cd9f50b12d61326039292f000a470b6daaf5f0480c5bd2d9223"),
    ("CIC:1342:whole:pascite_gregem_dei_2021", "p1"): (
        8, "a n extra -judicial", "an extra-judicial",
        "7715dc196ea6a8203b02230871dd6052220ec3be8fa602a84f544aca5a7d8bf5",
        "42da6ef23450f67947a01b0281ac3299656366c3b4e4fb22984d855d9c771d3f"),
    ("CIC:1347:whole:pascite_gregem_dei_2021", "p2"): (
        9, "an d", "and",
        "5b9d5b4919e8b01ec396464e8adb14dc59fa7861bf2b61e4cb00abbfc81555e8",
        "462e322ed53edec95ec05a1c0600429018ec66296c866e804619114a3ecfe925"),
    ("CIC:1350:whole:pascite_gregem_dei_2021", "p2"): (
        10, "dis missed", "dismissed",
        "cf8ecc43b06c650987d6a39a7225724a8cfde9048dc0edb8175205dfea9a8fb0",
        "7aa480469bef5ad41a10bb91ed7ccfb7aee1f2d82b14634f12bb7a4146f93ed1"),
}


REVISED_TRANSLATION_SEMANTIC_DISCREPANCIES = {
    ("CIC:1386:whole:pascite_gregem_dei_2021", "p3"): {
        "status": "documented_translation_omission",
        "latin_text_sha256": "77bb78ecf3e6f951414df4e2f97b64a3efce7e7bf58b50d92fc93c3accc0484f",
        "english_text_sha256": "942860ec2d7a40dfa97708fa30f8e4b63f21f889cc6d2358777e88f3ddc2db60",
        "latin_phrase": "in communicationis socialis mediis malitiose evulgat",
        "english_phrase": "divulges it through the means of social communication",
        "latin_pdf_pages_zero_based": [12],
        "english_pdf_pages_zero_based": [17],
        "source_based_reading": "Technical recording and malicious divulgation through social communications are alternative acts. The express malice condition attaches to the divulgation route.",
        "english_reading": "The registered English omits the express malice condition for the social-communication divulgation route.",
        "qualification": "Promulgated AAS 113 p553 preserves malitiose. Keep the exact official English bytes and follow the qualified Latin route. Separate earlier and special-norm instruments do not certify current incurrence, applicability or any case-specific culpability.",
        "source_evidence": "review/audit/comprehensive-semantic/worker-3/c1386p3-2021-english-omission-source-proposal.json",
    },
    ("CIC:1378:whole:pascite_gregem_dei_2021", "p2"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "9dc1415677591cd695547445a479303c99a8e6e49929d57cc56cab34e4e7adbb",
        "english_text_sha256": "d007868f550ee351b894127e302fde7c518453451fe6c1129dc505b2377f4712",
        "latin_phrase": "iusta poena puniatur ad normam can. 1336",
        "english_phrase": "is to be punished according to the provision of can. 1336",
        "latin_pdf_pages_zero_based": [11],
        "english_pdf_pages_zero_based": [16],
        "source_based_reading": "A just penalty according to c.1336 §§2–4 is required.",
        "english_reading": "Punishment according to c.1336 §§2–4 is required; the express just penalty phrase is omitted.",
        "qualification": "Both official witnesses retain the same c.1336 range, and the Guide §115 describes the most just listed expiatory penalty. The model preserves the qualified reviewed just-penalty condition; the exact English translation remains unchanged and independent review pending.",
    },
    ("CIC:1382:whole:pascite_gregem_dei_2021", "p1"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "c3c94e46cb4425bc5de421c68f5ff7442e827a3228e0763f3e1e0a585afba297",
        "english_text_sha256": "1c0e94d2c9a826b3242b95fab7ee85be6649e00b0d37f3e241cbb8d48e98b254",
        "latin_phrase": "species consecratas abicit",
        "english_phrase": "throws away the consecrated species",
        "latin_pdf_pages_zero_based": [12],
        "english_pdf_pages_zero_based": [16],
        "source_based_reading": "Abicit includes physical discarding and can encompass voluntary, grave contempt when the broader scope is applicable.",
        "english_reading": "Throws away on its own suggests physical discarding; it does not express the broader interpretive route explicitly.",
        "qualification": "AAS 91 (1999) p918 directly interprets historical c1367 CIC and c1442 CCEO. The official DLT Guide §125 explains its use for revised c1382 §1. The model conditions broader scope on reviewed applicability in the revised case. Both exact official strings remain distinct and legal applicability is not certified.",
    },
    ("CIC:1381:whole:pascite_gregem_dei_2021", "main"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "e62d69e839d30902207d544f2cd7894127d3816496b4c664a4a317f4558d1daa",
        "english_text_sha256": "c395890001b74a1173391c21089f66e7e8a47189d555fce63f6dce13ea4224cb",
        "latin_phrase": "vetitae communicationis in sacris",
        "english_phrase": "prohibited participation in religious rites",
        "latin_pdf_pages_zero_based": [12],
        "english_pdf_pages_zero_based": [16],
        "source_based_reading": "The act must be prohibited communicatio in sacris, with classification and applicable permission assessed for the same participation.",
        "english_reading": "Read generically, religious rites can include acts outside the technical Latin category. The English handbook uses the translation in the technical sense.",
        "qualification": "The official Dicastery Guide §124 explains the specialized usage through Eucharistic concelebration and sacramental administration and expressly recognizes c844 permissions. Preserve both exact texts and qualify the scope; no independent legal classification or reserved jurisdiction is inferred.",
    },
    ("CIC:1378:whole:pascite_gregem_dei_2021", "p1"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "a867b855c924ebfd23c49f0db6be3289dbaf61b280b32245518fb510ab51c20d",
        "english_text_sha256": "99c9752164354f89cb6eec93a5df2fb7bf42f4fd362dd81b5212d88d5435bce5",
        "latin_phrase": "non exclusa eorundem privatione",
        "english_phrase": "not excluding by deprivation of the power or office",
        "latin_pdf_pages_zero_based": [11],
        "english_pdf_pages_zero_based": [15],
        "source_based_reading": "Deprivation of the abused power, office, or function is not excluded; eorundem refers to the same listed alternatives.",
        "english_reading": "The offense clause lists power, office, or function, but the explicit deprivation clauses list only power or office.",
        "qualification": "The model preserves the Latin antecedent and all three potential same-capacity deprivation targets, conditional on reviewed lawful sanction selection. The English official text is retained exactly. Whether an English use of office also encompasses a particular function requires independent qualified translation review.",
    },
    ("CIC:1377:whole:pascite_gregem_dei_2021", "p1"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "c5e33d7f444f906e5354ab0222ef2db125a4e46889716316ae309de5d69f8927",
        "english_text_sha256": "ab653fde5e9f157b23f3431be2460c241ef90de14f824f8bb1bbe86827f1170e",
        "latin_phrase": "iusta poena puniatur ad normam can. 1336",
        "english_phrase": "is to be punished according to the provision of can. 1336",
        "latin_pdf_pages_zero_based": [11],
        "english_pdf_pages_zero_based": [15],
        "source_based_reading": "The active giver/promisor is to be punished with a just penalty according to c.1336 §§2–4.",
        "english_reading": "The active giver/promisor is to be punished according to c.1336 §§2–4; the explicit just penalty term is omitted.",
        "qualification": "Both official texts retain the same restricted c.1336 range. The source-relative model retains reviewed just/applicable penalty selection. Exact English remains unchanged, independent qualified translation review pending. Registered Latin spacing before the hyphen is separately retained as the previous extraction.",
    },
    ("CIC:1376:whole:pascite_gregem_dei_2021", "p2"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "40d90542e143472c4302777d67b35fe5e4eb6c3456e00100331d709cb31bc553",
        "english_text_sha256": "f612c85d3d83d753d57dc61d3749a5d33ec4f1a498317e8fecba0366c74f04bd",
        "latin_phrase": "Iusta poena puniatur",
        "english_phrase": "The following are to be punished",
        "latin_pdf_pages_zero_based": [11],
        "english_pdf_pages_zero_based": [15],
        "source_based_reading": "A just penalty is required, not excluding deprivation of office, without prejudice to repair obligation.",
        "english_reading": "Punishment is required, not excluding deprivation of office; the express term just penalty is omitted.",
        "qualification": "The model preserves iusta poena and the express office-deprivation possibility from Latin. Exact official English text is retained; independent translation review pending. The original registered extraction of Latin privatione , is separately preserved under the same-byte spacing recovery. Guide section 111 expiatory-only guidance and c1349 selection scope remain a separate qualified interpretation question.",
    },
    ("CIC:1374:whole:pascite_gregem_dei_2021", "main"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "045947c79d8161dc84c18c62e9f7ef9de7dffbc0474f3663ac0c2471251a2609",
        "english_text_sha256": "3dc96fd777fa3da6cffe84f63d996640266db7004f0b9681fcf85b04fb396a55",
        "latin_phrase": "promovet vel moderatur",
        "english_phrase": "promotes or takes office",
        "latin_pdf_pages_zero_based": [11],
        "english_pdf_pages_zero_based": [15],
        "source_based_reading": "Actually promotes or directs/manages the plotting association.",
        "english_reading": "Promotes or takes office in such an association; office could be read more broadly than actual managerial or directing role.",
        "qualification": "The historical comparative English renders promotes or directs; the Dicastery Guide section 108 describes managerial or promotional positions. The model uses supplied actual promotion or direction rather than inferring direction from any title alone. A qualified actual managerial role can meet direction. Official revised English remains unchanged; independent translation review remains pending.",
    },
    ("CIC:1371:whole:pascite_gregem_dei_2021", "p5"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "3cda84875671312bd60110d316e2280009049a4734071b993ea05c4f899348b8",
        "english_text_sha256": "89f7294240b593d64abe25b4e23977f059b9df1b87b8159f079fe46e572ccb77",
        "latin_phrase": "sententiam exsecutivam vel decretum poenale exsecutivum",
        "english_phrase": "an executive sentence",
        "latin_pdf_pages_zero_based": [10],
        "english_pdf_pages_zero_based": [14],
        "source_based_reading": "Duty to execute an executable sentence or executable penal decree.",
        "english_reading": "Duty to execute an executive sentence; the separate executable penal-decree route is omitted.",
        "qualification": "The model retains the two Latin source alternatives. The official English witness remains exact; independent qualified translation review is pending. Executability is a supplied case fact and is not equated to a finality label.",
    },
    ("CIC:1342:whole:pascite_gregem_dei_2021", "p3"): {
        "status": "documented_source_scope_difference",
        "latin_text_sha256": "aa4817d6efefef9e9ee75f3a151867a7e0969894cc3e59d4450536bfc53319a8",
        "english_text_sha256": "fdde40272daf7beb27cffc4ddb8ba2ad4aa542915ebcbdedb26117066a32695b",
        "latin_phrase": "in lege vel praecepto",
        "english_phrase": "the law or decree",
        "latin_pdf_pages_zero_based": [6],
        "english_pdf_pages_zero_based": [8, 9],
        "source_based_reading": "A rule in a law or precept governing the judge's penal decision.",
        "english_reading": "A rule in a law or decree governing the judge's penal decision.",
        "qualification": "Canon 49 classifies a singular precept as a kind of decree. The English word decree may denote additional decree types outside the explicit Latin praecepto. The official English text remains unchanged; the model uses the Latin source's law/precept scope. Independent qualified translation review remains pending.",
    },
}


def verified_translation_semantic_discrepancy(version: dict, clause: dict,
                                               translation: dict | None) -> dict | None:
    key = (version["id"], clause["clause"])
    discrepancy = REVISED_TRANSLATION_SEMANTIC_DISCREPANCIES.get(key)
    if discrepancy is None:
        return None
    if not translation or (
        digest(clause["latin_text"]) != discrepancy["latin_text_sha256"] or
        digest(translation["text"]) != discrepancy["english_text_sha256"] or
        clause["latin_text"].count(discrepancy["latin_phrase"]) != 1 or
        translation["text"].count(discrepancy["english_phrase"]) != 1
    ):
        raise ValueError(f"Documented semantic translation source anchor changed: {key}")
    return discrepancy.copy()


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
        source_witness = {"source_id": witness["source_id"], "source_url": source["url"],
                           "source_sha256": source["sha256"], "coordinate": "normalized_registered_block_text_slices",
                           "clause_text_sha256": digest(clause["text"]), "slices": pieces}
        recovered = None
        spacing_recovery = REVISED_SPACING_RECOVERY.get((version["id"], clause["id"]))
        if spacing_recovery:
            page_index, old_word, new_word, previous_hash, corrected_hash = spacing_recovery
            previous_text = clause["text"]
            if digest(previous_text) != previous_hash or previous_text.count(old_word) != 1:
                raise ValueError(f"Registered spacing-recovery source anchor changed: {version['id']}")
            corrected_latin = previous_text.replace(old_word, new_word)
            with pymupdf.open(ROOT / source["cache_path"]) as pdf:
                page = normalize_fragment(pdf[page_index].get_text())
            if page.count(corrected_latin) != 1 or digest(corrected_latin) != corrected_hash:
                raise ValueError(f"Exact alternate PDF extraction failed: {version['id']}")
            clause_start = page.find(corrected_latin)
            previous = source_witness
            source_witness = {
                "source_id": witness["source_id"], "source_url": source["url"],
                "source_sha256": source["sha256"], "coordinate": "normalized_pymupdf_page_text",
                "page_zero_based": page_index, "page_text_sha256": digest(page),
                "start": clause_start, "end": clause_start + len(corrected_latin),
                "clause_text_sha256": digest(corrected_latin),
            }
            recovered = {
                "classification": "pypdf_text_extractor_inserted_internal_space",
                "previous_extraction_text": previous_text,
                "previous_extraction_witness": previous,
                "raw_observed_extraction": old_word,
                "alternate_visual_reading": new_word,
                "semantic_effect_identified": False,
                "resolution_extractor": "PyMuPDF page text, checked against the rendered official PDF page",
                "agent_visual_collation": {
                    "pdf_page_zero_based": page_index, "printed_page": page_index + 1,
                    "date": "2026-12-20", "normalized_clause_sha256": corrected_hash,
                    "limit": "Agent visual comparison of the official PDF page; independent transcription and canonical review remain pending.",
                },
            }
            clause = {**clause, "text": corrected_latin}
        elif (version["id"] == "CIC:1336:whole:pascite_gregem_dei_2021" and
                clause["id"] == "p3i6"):
            raw = (ROOT / source["cache_path"]).read_bytes()
            if digest(raw) != source["sha256"]:
                raise ValueError("Pascite Latin PDF source hash mismatch during alternate extraction")
            with pymupdf.open(ROOT / source["cache_path"]) as pdf:
                page = normalize_fragment(pdf[4].get_text())
            clause_start = page.find("fruendi voce activa vel passiva in electionibus canonicis vel")
            anchor = page.find("ecclesialibus;", clause_start)
            if clause_start < 0 or anchor < 0:
                raise ValueError("Pascite c.1336 §3 n.6 alternate PDF text span was not recovered")
            corrected_latin = page[clause_start:anchor + len("ecclesialibus;")].strip()
            previous = source_witness
            previous_text = clause["text"]
            source_witness = {
                "source_id": witness["source_id"], "source_url": source["url"],
                "source_sha256": source["sha256"], "coordinate": "normalized_pymupdf_page_text",
                "page_zero_based": 4, "page_text_sha256": digest(page),
                "start": clause_start, "end": clause_start + len(corrected_latin),
                "clause_text_sha256": digest(corrected_latin),
            }
            recovered = {
                "classification": "pypdf_text_extractor_inserted_internal_space_in_partem",
                "previous_extraction_text": previous_text,
                "previous_extraction_witness": previous,
                "resolution_extractor": "PyMuPDF page text, checked against the rendered official PDF page",
                "agent_visual_collation": {
                    "pdf_page_zero_based": 4, "printed_page": 5,
                    "date": "2026-12-19", "normalized_clause_sha256": digest(corrected_latin),
                    "limit": "Agent visual comparison of the official PDF page; independent transcription and canonical review remain pending.",
                },
            }
            clause = {**clause, "text": corrected_latin}
        output.append({"clause": clause["id"], "latin_text": clause["text"],
                       "source_witness": source_witness, "source_anomaly": recovered})
    return output


def registered_translation(version: dict, registry: dict, clause: dict) -> dict | None:
    reconstructed = _registered_text(version, registry, "en")
    if reconstructed is None:
        return None
    text, witness, source, segments = reconstructed
    target = version["target"]
    translations = (
        [{"id": clause["clause"], "text": text}] if target.get("paragraph") is not None
        else split_registered_witness(text, int(target["canon"]), "en")
    )
    cursor = 0
    for candidate in translations:
        start = text.find(candidate["text"], cursor)
        if start < 0:
            raise ValueError(f"Registered English clause not located in source order: {version['id']}")
        end = start + len(candidate["text"])
        cursor = end
        if candidate["id"] == clause["clause"]:
            translation = candidate["text"]
            break
    else:
        return None
    pieces = []
    reconstructed_pieces = []
    segment_start = 0
    for sl, segment in zip(witness["slices"], segments):
        segment_end = segment_start + len(segment)
        overlap_start = max(start, segment_start)
        overlap_end = min(end, segment_end)
        if overlap_start < overlap_end:
            local_start = overlap_start - segment_start
            local_end = overlap_end - segment_start
            piece = segment[local_start:local_end]
            pieces.append({"paragraph_index": sl["paragraph_index"],
                           "start": sl["start"] + local_start, "end": sl["start"] + local_end,
                           "text_sha256": digest(piece), "registered_slice_sha256": sl["sha256"]})
            reconstructed_pieces.append(piece)
        segment_start = segment_end + 1
    if " ".join(reconstructed_pieces) != translation:
        raise ValueError(f"Registered English clause slices do not reconstruct: {version['id']} {clause['clause']}")
    previous = {"text": translation, "source_id": witness["source_id"], "source_url": source["url"],
                "source_sha256": source["sha256"], "text_sha256": digest(translation),
                "coordinate": "normalized_registered_block_text_slices", "slices": pieces,
                "language_status": "language_unverified"}
    spacing_recovery = REVISED_ENGLISH_SPACING_RECOVERY.get((version["id"], clause["clause"]))
    if not spacing_recovery:
        return previous
    page_index, old_word, new_word, previous_hash, corrected_hash = spacing_recovery
    if digest(translation) != previous_hash or translation.count(old_word) != 1:
        raise ValueError(f"Registered English spacing-recovery source anchor changed: {version['id']}")
    corrected = translation.replace(old_word, new_word)
    with pymupdf.open(ROOT / source["cache_path"]) as pdf:
        page = normalize_fragment(pdf[page_index].get_text())
    if page.count(corrected) != 1 or digest(corrected) != corrected_hash:
        raise ValueError(f"Exact alternate English PDF extraction failed: {version['id']}")
    start = page.find(corrected)
    return {
        **{key: value for key, value in previous.items() if key != "slices"},
        "text": corrected, "text_sha256": corrected_hash,
        "coordinate": "normalized_pymupdf_page_text",
        "page_zero_based": page_index, "page_text_sha256": digest(page),
        "start": start, "end": start + len(corrected),
        "source_anomaly": {
            "classification": "pypdf_text_extractor_inserted_internal_space",
            "previous_extraction_text": translation,
            "previous_extraction_witness": previous,
            "raw_observed_extraction": old_word,
            "alternate_visual_reading": new_word,
            "semantic_effect_identified": False,
            "resolution_extractor": "PyMuPDF page text, checked against rendered registered English PDF",
            "agent_visual_collation": {
                "pdf_page_zero_based": page_index,
                "date": "2026-12-20", "normalized_clause_sha256": corrected_hash,
                "limit": "Agent visual comparison; independent transcription and translation review remain pending.",
            },
        },
    }


ORIGINAL_AUTHENTIC_INTERPRETATION_WITNESSES = {
    (1367, "main"): {
        "source_id": "aas_91_1999_c1367_authentic_interpretation",
        "source_role": "promulgated_authentic_interpretation_of_original_c1367_CIC_and_c1442_CCEO",
        "source_url": "https://www.vatican.va/archive/aas/documents/AAS-91-1999-ocr.pdf",
        "source_sha256": "b56c2b25d68d0bc8f19ee76d5f29455d4bc5a694d20e301b42fb842e633315b4",
        "pdf_page_zero_based": 917, "printed_page": 918,
        "coordinate": "pymupdf_page_text",
        "page_text_sha256": "477f9754dd156330c5658bbb3bdb1d1a8373cd6860495b452bd853f8340782d8",
        "start": 1144, "end": 1782,
        "fragment_sha256": "671a7c03b34c2c8291d2671f3e5de5e0f1ea6a25cc7dd104188dc1208b70c158",
        "decision_date": "1999-06-04", "papal_confirmation_and_order_to_promulgate_date": "1999-07-03",
        "canonical_scope": "abicere includes an act voluntarily and gravely despising the Sacred Species; the removal and retention routes independently require sacrilegious purpose",
        "qualification": "Separate later authoritative witness. Its legal and temporal applicability to a particular case is explicitly supplied. The original AAS text and stable identity remain distinct.",
        "law_in_force_certified": False, "independent_review_pending": True,
        "lean_model": "OriginalAbicereScopeByCanon1367",
    },
}

def verified_original_authentic_interpretation_witness(key: tuple[int, str], path: Path | None = None) -> dict | None:
    witness = ORIGINAL_AUTHENTIC_INTERPRETATION_WITNESSES.get(key)
    if witness is None:
        return None
    pdf = path if path is not None else ROOT / "data/raw/instruments/aas_91_1999.pdf"
    if not pdf.exists():
        return {**witness, "source_snapshot_verified": False}
    if digest(pdf.read_bytes()) != witness["source_sha256"]:
        raise ValueError("Original c1367 authentic-interpretation source file hash differs")
    with pymupdf.open(pdf) as document:
        text = document[witness["pdf_page_zero_based"]].get_text()
    if digest(text) != witness["page_text_sha256"] or digest(text[witness["start"]:witness["end"]]) != witness["fragment_sha256"]:
        raise ValueError("Original c1367 authentic-interpretation source page or span differs")
    return {**witness, "source_snapshot_verified": True}

HISTORICAL_DIRECT_REVIEW_NOTES: dict[tuple[int, str], str] = {
    (1371, "maini1"): "This original 1983 witness is modeled with c.752 rejection and condemned teaching. The 1998 Ad tuendam fidem added c.750 §2; the intermediate version source-inventory proposal remains pending separate central registration. No current law or historical version completeness is certified.",
    (1367, "main"): "Original offense includes an independently qualified later authentic-interpretation route for abicere. Actual consecrated species, offense classification, general automatic-penalty conditions and temporal applicability remain supplied by qualified canonical review.",
    (1386, "main"): "Original 1983 text concerns gifts or promises intended to induce illicit action or omission by an ecclesiastical office-holder, and acceptance of such offers; source transcription, offense classification, and penal interpretation need independent and qualified review.",
    (1387, "main"): "Original 1983 text concerns solicitation in the context of confession; gravity-based penalty selection and the graver-case dismissal condition need qualified canonical review.",
    (1388, "p1"): "Original 1983 text concerns direct or indirect violation of the sacramental seal; offense classification, reservation, gravity, and penal application need qualified canonical review.",
    (1388, "p2"): "Original 1983 text concerns secrecy violations by interpreters and persons in c.983 §2; role, breach, and penalty classification need qualified canonical review.",
    (1392, "main"): "Original 1983 text concerns clerics or religious engaged in commerce contrary to canonical prescriptions; the applicable prohibitions, gravity assessment, and penal interpretation need qualified canonical review.",
}

HISTORICAL_EXTERNAL_JUDGMENT_PREMISES: dict[tuple[int, str], dict[str, list[str]]] = {
    (1387, "main"): {
        "canon1387_1983_solicitation_has_gravity_selected_penalty_route": [
            "assessment.selectedPenalty", "assessment.selectionFollowsDelictGravity = true"],
        "canon1387_1983_graver_solicitation_case_requires_clerical_dismissal": [
            "graveCase = true"],
    },
    (1388, "p1"): {
        "canon1388p1_1983_indirect_seal_violation_has_gravity_based_penalty_route": [
            "gravityAssessment = true"],
    },
    (1392, "main"): {
        "canon1392_1983_prohibited_clerical_commerce_has_gravity_based_penalty_route": [
            "gravityAssessment = true"],
    },
}


def _decl_kinds() -> dict[str, str]:
    text = MODULE.read_text(encoding="utf-8") if MODULE.exists() else ""
    return {name: kind for kind, name in re.findall(
        r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)", text, re.M
    )}


def _assumed_rule_theorems() -> set[str]:
    """A theorem with a supplied `rule` premise cannot credit that rule as derived."""
    text = MODULE.read_text(encoding="utf-8") if MODULE.exists() else ""
    declarations = re.finditer(
        r"^[ \t]*(?:theorem|lemma)[ \t\n]+([\w'!?]+)(.*?)"
        r"(?=^[ \t]*(?:theorem|lemma|def|abbrev|structure|inductive|namespace|end)[ \t\n]+|\Z)",
        text, re.M | re.S,
    )
    return {match.group(1) for match in declarations
            if re.search(r"\(rule\s*:", match.group(2).split(":=", 1)[0])}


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


INTERMEDIATE_1998_C1371_VERSION_ID = "CIC:1371:whole:ad_tuendam_fidem_1998"
INTERMEDIATE_1998_C1371_N1_LATIN_SHA256 = "7e2058a6b14d4a2899dc95b14b5ce17de1b7df94d3540bb103d7368bfa6bc269"
INTERMEDIATE_1998_C1371_N1_ENGLISH_SHA256 = "bd9fafb42bd4faa8ccb731601e406baa46bbe6403c2100771365b867394ba6a6"
INTERMEDIATE_1998_C1371_AAS_SHA256 = "c38af29b5277c399d9e824d4e72647e78f670ef6422a56513d48401f36859415"
INTERMEDIATE_1998_C1371_PAGE_SHA256 = "a9fa365de6ba6c73c8908a008be5f79a00689385ede1d94deeace629885814b9"

def build_intermediate_1998_c1371(version: dict, registry: dict, originals: dict[str, dict],
                                    kinds: dict, assumed_consequences: set) -> tuple[dict, dict]:
    """Only the changed n.1 is a candidate new primary identity. The
    complete registered full-canon text is retained with separately aligned
    unchanged heading and n.2. No current-law selection or audit claim."""
    instrument = registry["instruments"][version["instrument_id"]]
    if version["id"] != INTERMEDIATE_1998_C1371_VERSION_ID or instrument["effective_date"] is not None:
        raise ValueError("Unexpected intermediate c1371 version or uncertified effective date")
    clauses = {c["clause"]: c for c in registered_clauses(version, registry)}
    if set(clauses) != {"main", "maini1", "maini2"}:
        raise ValueError("1998 c1371 witness does not reconstruct exactly three clauses")
    translations = {key: registered_translation(version, registry, clause) for key, clause in clauses.items()}
    if not all(translations.values()):
        raise ValueError("1998 c1371 lacks registered English alignment")
    n1 = clauses["maini1"]
    translation = translations["maini1"]
    if (n1["source_witness"]["clause_text_sha256"] != INTERMEDIATE_1998_C1371_N1_LATIN_SHA256 or
            translation["text_sha256"] != INTERMEDIATE_1998_C1371_N1_ENGLISH_SHA256):
        raise ValueError("1998 c1371 n1 textual source hash changed")
    source = instrument["date_review"]
    pdf = ROOT / source["cache_path"]
    if source["source_sha256"] != INTERMEDIATE_1998_C1371_AAS_SHA256 or digest(pdf.read_bytes()) != INTERMEDIATE_1998_C1371_AAS_SHA256:
        raise ValueError("1998 c1371 AAS source hash changed")
    with pymupdf.open(pdf) as document:
        page = document[459].get_text()
    start, end = 370, 627
    fragment = page[start:end]
    if (digest(page) != INTERMEDIATE_1998_C1371_PAGE_SHA256 or
            digest(fragment) != "e838737897731eb5395bfaf90a7c7c783f7ed29503c2c55d1c345604029d0147" or
            normalize_fragment(fragment) != n1["latin_text"]):
        raise ValueError("1998 c1371 n1 AAS page or clause differs")
    aas = {"source_url": source["url"], "source_sha256": INTERMEDIATE_1998_C1371_AAS_SHA256,
           "pdf_page_zero_based": 459, "printed_page": 460, "coordinate": "pymupdf_page_text",
           "page_text_sha256": INTERMEDIATE_1998_C1371_PAGE_SHA256,
           "start": start, "end": end, "fragment_sha256": digest(fragment),
           "clause_text_sha256": digest(n1["latin_text"]), "agent_visual_collation_complete": True,
           "independent_review_pending": True}
    unchanged = []
    for key in ("main", "maini2"):
        original, candidate = originals[key], clauses[key]
        if original["latin_text"].replace(" :", ":") != candidate["latin_text"]:
            raise ValueError("1998 c1371 unamended heading or n2 no longer matches 1983 wording")
        unchanged.append({"original_stable_id": original["stable_id"],
            "original_latin_text": original["latin_text"], "original_source_witness": original["source_witness"],
            "intermediate_latin_text": candidate["latin_text"], "intermediate_source_witness": candidate["source_witness"],
            "intermediate_translation_witness": translations[key],
            "comparison": "Unchanged substantive Latin wording; heading punctuation spacing normalized only for comparison.",
            "new_primary_candidate": False, "legislative_applicability": "not_certified"})
    mapped = ["AdTuendamFidemDisobedienceCaseByCanon1371", "OriginalDisobedienceOffenseByCanon1371",
              "TeachingOffenseAssessmentByCanon1365", "DoctrineConductByCanon1365", "UnretractedAfterAdmonitionByCanon1365",
              "AmendedDoctrineOffenseByCanon1371i1", "AmendedJustPenaltyDutyByCanon1371",
              "AmendedJustPenaltyDutyFulfilledByCanon1371", "canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty"]
    theorem_names = [name for name in mapped if kinds.get(name) in {"theorem", "lemma"}]
    linked = all(name in kinds for name in mapped)
    substantive = [name for name in theorem_names if name in SUBSTANTIVE_DECLARATIONS and name not in assumed_consequences]
    if not linked or substantive != ["canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty"]:
        raise ValueError("Intermediate 1998 c1371 n1 source mapping is incomplete")
    candidate = {"stable_id": f"CIC:1371:maini1@{version['id']}", "canon": 1371, "clause": "maini1",
         "version_track": "registered_1998_intermediate_witness", "candidate_primary_pending_manifest_review": True,
         "primary_assessment_status": "not_assessed_pending_coordinator_assignment",
         "latin_text": n1["latin_text"], "english_text": translation["text"],
         "source_witness": n1["source_witness"], "translation_witness": translation,
         "promulgated_aas_witness": aas, "alignment_status": "registered_bilingual_agent_collated_independent_review_pending",
         "source_transcription_status": "registered_slice_and_clause_hash_verified_AAS_visually_collated",
         "source_version": {"id": version["id"], "instrument_id": version["instrument_id"], "operation": version["operation"],
                            "promulgation_date": instrument["promulgation_date"], "effective_date": None,
                            "earlier_history_complete": False, "law_in_force_certified": False},
         "legislative_applicability": "not_certified", "mathematical_formalization": "complete",
         "source_linked_clause_model": True, "lean_module": "CanonLaw/Stage4/PenalLaw.lean",
         "lean_declarations": mapped, "proved_theorem_declarations": theorem_names,
         "substantive_theorem_declarations": substantive, "assumed_rule_theorem_declarations": [],
         "assumed_consequence_theorem_declarations": [], "blocker": None,
         "interpretive_review_note": "Distinct amended n1 adds c750 §2; just penalty duty preserved, not revised 2021 c1365 mandatory censure and office deprivation. Qualified legal and temporal applicability remains supplied.",
         "case_facts_required": True, "external_legal_certification": "pending_individual_amendment_and_effective_date_review",
         "source_anomaly": None, "agent_visual_collation": {"pdf_page_zero_based": 459, "printed_page": 460,
             "normalized_clause_sha256": INTERMEDIATE_1998_C1371_N1_LATIN_SHA256, "date": "2026-12-20",
             "limit": "Agent collation of AAS p460 with registered Latin instrument; independent review pending."}}
    concordance = {"version_id": version["id"], "changed_clause_candidate_id": candidate["stable_id"],
                   "unchanged_heading_and_item2": unchanged, "candidate_primary_count": 1,
                   "previous_frozen_primary_scope_count": 462, "primary_scope_change_certified": False,
                   "qualification": "Whole-canon republished text retained. Only the amended n1 is proposed for the additional primary assessment; unchanged heading and n2 are source-concordance witnesses. No candidate primary receipt counted."}
    return candidate, concordance


def build() -> dict:
    corpus = read("data/processed/corpus.json")
    sources = {s["url"]: s for s in read("data/processed/sources.json")}
    registry = read("data/editions/registry.json")
    book_versions = [v for v in read("data/processed/provision_versions.json")
                if 1311 <= int(v["target"]["canon"]) <= 1399]
    versions = [v for v in book_versions if v["instrument_id"] == "pascite_gregem_dei_2021"]
    intermediate = [v for v in book_versions if v["instrument_id"] != "pascite_gregem_dei_2021"]
    if [v["id"] for v in intermediate] != [INTERMEDIATE_1998_C1371_VERSION_ID]:
        raise ValueError("Unexpected intermediate Book VI registered versions")
    all_canons = {int(c["id"]): c for c in corpus["canons"]}
    kinds = _decl_kinds()
    assumed_rule_theorems = _assumed_rule_theorems()
    assumed_consequence_theorems = assumed_rule_theorems | ADDITIONAL_ASSUMED_CONSEQUENCE_PROJECTIONS
    missing_projection_names = ADDITIONAL_ASSUMED_CONSEQUENCE_PROJECTIONS - kinds.keys()
    if missing_projection_names:
        raise ValueError(f"Supplied-consequence projection declarations disappeared: {sorted(missing_projection_names)}")
    rows: list[dict] = []
    page_cache: dict[str, str] = {}
    historical = build_1983_witnesses()
    for clause in historical["clauses"]:
        agent_collated = clause.get("agent_visual_collation") is not None
        editorial = clause["source_witness"].get("editorial_correction")
        translation = historical_translation_for(clause)
        rows.append({
            **clause,
            "version_track": "pinned_1983_archive_witness",
            "alignment_status": ("original_1983_Latin_agent_visually_collated;_verified_historical_English_witness_scope_review_pending"
                                 if translation and translation["witness"].get("semantic_scope_review") and agent_collated else
                                 "original_1983_Latin_and_official_historical_English_witness_verified;_scope_review_pending"
                                 if translation and translation["witness"].get("semantic_scope_review") else
                                 "original_1983_Latin_and_historical_English_witness_verified;_translation_differences_documented"
                                 if translation and translation["witness"].get("translation_difference") else
                                 "original_1983_Latin_and_official_historical_English_witness_verified"
                                 if translation else
                                 "original_1983_Latin_agent_visually_collated;_no_English_translation"
                                 if agent_collated else (
                                     "original_1983_Latin_editorially_normalized_distinct_printed_edition_collated_original_AAS_print_pending;_no_English_translation"
                                     if editorial else "original_1983_Latin_OCR;_no_English_translation")),
            "english_text": translation["text"] if translation else None,
            "translation_witness": translation["witness"] if translation else None,
            "english_language_status": (translation["witness"]["language_status"]
                                        if translation else "translation_unavailable"),
            "source_inventory_snapshot_verified": False,
            "legislative_applicability": "original_1983_version;_individual_applicability_not_certified",
            "mathematical_formalization": "partial",
            "source_linked_clause_model": False,
            "lean_module": "CanonLaw/Stage4/PenalLaw.lean",
            "lean_declarations": [], "proved_theorem_declarations": [],
            "substantive_theorem_declarations": [],
            "blocker": ("Original 1983 AAS clause requires version-specific mathematical formalization and independent source review."
                        if agent_collated else
                        "Original 1983 AAS clause requires visual OCR collation and version-specific mathematical formalization."),
        })

    replacement_rows = []
    for version in versions:
        canon_number = int(version["target"]["canon"])
        for clause in registered_clauses(version, registry):
            key = (canon_number, clause["clause"])
            guarded_hash = REVISED_DIRECT_SOURCE_GUARDS.get(key)
            if guarded_hash and clause["source_witness"]["clause_text_sha256"] != guarded_hash:
                raise ValueError(f"Version-specific revised clause text changed: {key}")
            mapped = DECLARATIONS.get(key, [])
            theorem_names = [x for x in mapped if kinds.get(x) in {"theorem", "lemma"}]
            missing = [x for x in mapped if x not in kinds]
            substantive = [x for x in theorem_names
                           if x in SUBSTANTIVE_DECLARATIONS and x not in assumed_consequence_theorems]
            supplied_rule = [x for x in theorem_names if x in assumed_rule_theorems]
            supplied_consequence = [x for x in theorem_names if x in assumed_consequence_theorems]
            translation = registered_translation(version, registry, clause)
            discrepancy = verified_translation_semantic_discrepancy(version, clause, translation)
            instrument = registry["instruments"][version["instrument_id"]]
            linked = bool(mapped and not missing)
            complete = bool(linked and substantive and not supplied_consequence)
            blocker = None if complete else (
                f"No clause-specific rule mapping for revised canon {canon_number}:{clause['clause']}."
                if not linked else
                "A mapped theorem projects a supplied normative consequence; the remaining boundary proofs do not establish the full clause."
                if supplied_consequence else
                "A source-linked definition/type is present, but no substantive theorem establishes this clause's consequences."
                if not theorem_names else
                "Mapped theorem does not establish the full clause's consequences."
            )
            row = {
                "stable_id": f"CIC:{canon_number}:{clause['clause']}@{version['id']}",
                "canon": canon_number, "clause": clause["clause"],
                "version_track": "registered_2021_replacement_witness",
                "latin_text": clause["latin_text"],
                "english_text": translation.get("text") if translation else None,
                "source_witness": clause["source_witness"],
                "translation_witness": translation,
                **({"translation_semantic_discrepancy": discrepancy} if discrepancy else {}),
                "alignment_status": "registered_bilingual_unreviewed" if translation else "registered_latin_only",
                "source_transcription_status": (
                    "registered_PyMuPDF_pdf_page_span_hash_verified_agent_visually_collated_independent_review_pending"
                    if clause.get("source_anomaly") else "registered_slice_and_clause_hash_verified"),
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
                "assumed_rule_theorem_declarations": supplied_rule,
                "assumed_consequence_theorem_declarations": supplied_consequence,
                "blocker": blocker,
                "interpretive_review_note": QUALIFIED_REVIEW_NOTES.get(key),
                "case_facts_required": bool(key in QUALIFIED_REVIEW_NOTES),
                "external_legal_certification": "pending_individual_amendment_and_effective_date_review",
                "source_anomaly": clause.get("source_anomaly"),
                "agent_visual_collation": (clause.get("source_anomaly") or {}).get("agent_visual_collation"),
            }
            replacement_rows.append(row)
    archived_by_canon: dict[int, dict[str, dict]] = {}
    revised_by_canon: dict[int, dict[str, dict]] = {}
    for row in rows:
        archived_by_canon.setdefault(row["canon"], {})[row["clause"]] = row
    for row in replacement_rows:
        revised_by_canon.setdefault(row["canon"], {})[row["clause"]] = row
    for (canon, clause), approved_theorems in HISTORICAL_REUSE_THEOREMS.items():
        archive = archived_by_canon[canon]
        revision = revised_by_canon[canon]
        if set(archive) != set(revision) or any(
                archive[key]["latin_text"] != revision[key]["latin_text"] for key in archive):
            raise ValueError(f"Historical theorem reuse lost whole-canon Latin equality: {canon}")
        if any(re.search(r"\bcann?\.", archive[key]["latin_text"], re.I) for key in archive):
            raise ValueError(f"Historical theorem reuse has explicit cross-canon reference: {canon}")
        original = archive[clause]
        revised = revision[clause]
        if revised["mathematical_formalization"] != "complete" or not set(approved_theorems) <= set(
                revised["substantive_theorem_declarations"]):
            raise ValueError(f"Historical theorem reuse lost substantive revised proof: {canon}:{clause}")
        original["lean_declarations"] = [name for name in revised["lean_declarations"]
            if kinds.get(name) not in {"theorem", "lemma"} or name in approved_theorems]
        original["proved_theorem_declarations"] = approved_theorems
        original["substantive_theorem_declarations"] = approved_theorems
        original["source_linked_clause_model"] = True
        original["mathematical_formalization"] = "complete"
        original["blocker"] = None
        original["historical_proof_reuse"] = {
            "basis": "whole_canon_Latin_exactly_equal_to_registered_2021_witness",
            "original_source": ("1983_AAS_OCR_hash_verified_agent_visually_collated_independent_review_pending"
                                if original.get("agent_visual_collation") else
                                "1983_AAS_OCR_hash_verified_visual_collation_pending"),
            "contextual_legal_review_complete": False,
            "law_in_force_certified": False,
            "selected_substantive_theorems": approved_theorems,
        }
    for key, proof in HISTORICAL_DIRECT_PROOFS.items():
        canon, clause = key
        original = archived_by_canon[canon][clause]
        if original["source_witness"]["clause_text_sha256"] != proof["clause_sha256"]:
            raise ValueError(f"Version-specific historical clause text changed: {key}")
        agent_collated = original.get("agent_visual_collation") is not None
        editorial = original["source_witness"].get("editorial_correction")
        editorial_witness = (
            EDITORIALLY_NORMALIZED_HASHES.get(key) == proof["clause_sha256"] and
            editorial is not None and editorial["original_print_verified"] is False and
            isinstance(editorial.get("independent_review_pending"), bool)
        )
        if not (agent_collated or editorial_witness):
            raise ValueError(f"Historical direct proof lacks agent source collation or qualified editorial witness: {key}")
        mapped = proof["declarations"]
        missing = [name for name in mapped if name not in kinds]
        theorem_names = [name for name in mapped if kinds.get(name) in {"theorem", "lemma"}]
        substantive = proof["substantive"]
        if missing or not set(substantive) <= set(theorem_names) or not set(substantive) <= SUBSTANTIVE_DECLARATIONS:
            raise ValueError(f"Historical direct proof lacks substantive declarations: {key}: {missing}")
        if set(theorem_names) & assumed_consequence_theorems:
            raise ValueError(f"Historical direct proof projects a supplied consequence: {key}")
        original["lean_declarations"] = mapped
        original["proved_theorem_declarations"] = theorem_names
        original["substantive_theorem_declarations"] = substantive
        original["source_linked_clause_model"] = True
        original["mathematical_formalization"] = "complete"
        original["blocker"] = None
        if key in HISTORICAL_DIRECT_REVIEW_NOTES:
            original["interpretive_review_note"] = HISTORICAL_DIRECT_REVIEW_NOTES[key]
            original["case_facts_required"] = True
        if key in HISTORICAL_EXTERNAL_JUDGMENT_PREMISES:
            original["external_judgment_premises"] = [
                {"theorem": theorem, "inputs": inputs,
                 "epistemic_status": "explicit premise; not derived or certified by Lean"}
                for theorem, inputs in HISTORICAL_EXTERNAL_JUDGMENT_PREMISES[key].items()]
        authentic_witness = verified_original_authentic_interpretation_witness(key)
        if authentic_witness is not None:
            original["authentic_interpretation_witness"] = authentic_witness
        original["historical_direct_proof"] = {
            "basis": "version_specific_original_1983_clause_model",
            "original_clause_sha256": proof["clause_sha256"],
            "agent_visual_collation_complete": agent_collated,
            **({"editorially_normalized_witness": True,
                "source_qualification": editorial["qualification"]} if editorial_witness else {}),
            "contextual_legal_review_complete": False,
            "law_in_force_certified": False,
            "selected_substantive_theorems": substantive,
        }
    for (canon, clause), selected in HISTORICAL_CLAUSE_REUSE_THEOREMS.items():
        original = archived_by_canon[canon][clause]
        revised = revised_by_canon[canon][clause]
        original_hash = original["source_witness"]["clause_text_sha256"]
        revised_hash = revised["source_witness"]["clause_text_sha256"]
        if (original["latin_text"] != revised["latin_text"] or
                original_hash != revised_hash or
                not original.get("agent_visual_collation") or
                original["mathematical_formalization"] != "complete" or
                not set(selected) <= set(original["substantive_theorem_declarations"])):
            raise ValueError(f"Clause-level historical proof reuse guard failed: {canon}:{clause}")
        revised["lean_declarations"] = original["lean_declarations"]
        revised["proved_theorem_declarations"] = selected
        revised["substantive_theorem_declarations"] = selected
        revised["assumed_rule_theorem_declarations"] = []
        revised["assumed_consequence_theorem_declarations"] = []
        revised["source_linked_clause_model"] = True
        revised["mathematical_formalization"] = "complete"
        revised["blocker"] = None
        revised["historical_clause_proof_reuse"] = {
            "basis": "exact_clause_Latin_text_and_clause_hash_match",
            "original_clause_sha256": original_hash,
            "registered_clause_sha256": revised_hash,
            "agent_visual_collation_complete": True,
            "contextual_legal_review_complete": False,
            "law_in_force_certified": False,
            "selected_substantive_theorems": selected,
        }
    rows.extend(replacement_rows)
    intermediate_candidate, intermediate_concordance = build_intermediate_1998_c1371(intermediate[0], registry, archived_by_canon[1371], kinds, assumed_consequence_theorems)
    rows.append(intermediate_candidate)

    external = build_c695_dependency(versions, registry, all_canons, sources, page_cache)
    complete_count = sum(r["mathematical_formalization"] == "complete" for r in rows)
    return {
        "scope": "Book VI canons 1311-1399; original 1983 AAS and registered 2021 replacement witnesses distinct; 1998 c1371 n1 intermediate candidate pending primary assignment",
        "structural_reconciliation": {
            "archive_canon_count": historical["canon_count"],
            "archive_clause_witness_count": historical["clause_count"],
            "registered_1998_intermediate_changed_clause_count": 1,
            "registered_1998_unchanged_concordance_count": 2,
            "frozen_primary_witness_count": historical["clause_count"] + len(replacement_rows),
            "candidate_primary_assignment_pending_count": 1,
            "registered_2021_replacement_canon_count": len(versions),
            "registered_2021_replacement_clause_count": len(replacement_rows),
            "versioned_witness_count": len(rows),
            "pinned_source_hashes_verified": True,
            "inventory_snapshot_verified": False,
            "historical_OCR_visual_collation_complete": False,
        },
        "intermediate_1998_concordance": intermediate_concordance,
        "legislative_versions": {
            "1983_code": {"status": "original_AAS_OCR_witness;_transcription_review_pending", "applicability_certified": False},
            "1998_ad_tuendam_fidem": {
                "instrument_id": "ad_tuendam_fidem_1998", "effective_date": None,
                "witnesses_kept_separate": True, "applicability_certified": False, "candidate_primary_pending_manifest_review": True,
            },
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
            "historical_exact_text_proof_reuse_witnesses": len(HISTORICAL_REUSE_THEOREMS),
            "historical_clause_exact_text_proof_reuse_witnesses": len(HISTORICAL_CLAUSE_REUSE_THEOREMS),
            "historical_direct_version_specific_witnesses": len(HISTORICAL_DIRECT_PROOFS),
            "historical_agent_visually_collated_witnesses": sum(
                bool(r.get("agent_visual_collation")) for r in rows
                if r["version_track"] == "pinned_1983_archive_witness"),
            "revised_agent_visually_collated_witnesses": sum(
                bool(r.get("agent_visual_collation")) for r in rows
                if r["version_track"] == "registered_2021_replacement_witness"),
            "historical_editorially_normalized_unverified_original_witnesses": sum(
                bool(r["source_witness"].get("editorial_correction")) for r in rows),
            "historical_editorially_normalized_source_reviews_pending": sum(
                bool((r["source_witness"].get("editorial_correction") or {}).get(
                    "independent_review_pending")) for r in rows),
            "source_linked_clause_models": sum(bool(r["source_linked_clause_model"]) for r in rows),
            "substantive_mapped_theorems": len({n for r in rows for n in r["substantive_theorem_declarations"]}),
            "assumed_rule_mapped_theorems": len({n for r in rows for n in r.get("assumed_rule_theorem_declarations", [])}),
            "assumed_consequence_mapped_theorems": len({n for r in rows for n in r.get("assumed_consequence_theorem_declarations", [])}),
            "external_judgment_premise_theorems": len({
                item["theorem"] for r in rows for item in r.get("external_judgment_premises", [])}),
            "coverage_rate": complete_count / len(rows),
            "penal_law_theorem_declarations": sum(k in {"theorem", "lemma"} for k in kinds.values()),
        },
        "source_certification": {
            "pinned_hashes_and_available_spans_verified": True,
            "original_1983_AAS_OCR_visually_collated": False,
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
    (out / "book6-blockers.json").write_text(json.dumps({
        "scope": result["scope"], "mathematical_blockers": blockers,
        "external_dependencies": [
            {"stable_id": "CIC:BOOKVII:penal-procedure", "canon": None, "clause": None,
             "version_track": "cross_book_dependency", "note": "Procedural conclusions require explicit Book VII due-process predicates and must not be inferred from a Book VI penal norm alone."},
            {"stable_id": "CIC:BOOKII:695:p1@recognitum_2022", "canon": 695, "clause": "p1",
             "version_track": "external_cross_book_amendment", "note": "The amendment is source-registered separately; applying it to a particular religious-dismissal case requires independent review."},
        ],
        "source_and_legal_certification_limitations": [
            "The local pinned archive caches have exact hashes but unknown original retrieval times.",
            "The 2021 revised text is registered with an 8 December 2021 effective date; legislative history and case-specific law-in-force status are not certified.",
            "The 2022 c.695 §1 amendment is a separate Book II cross-reference dependency, not silently merged into Book VI.",
            "English alignment, offense fact-finding, imputability determinations, and Book VII procedural validity require independent review.",
            "Penal-law application and interpretation require Astra and qualified canonical review; conditional Lean results do not establish offense facts, culpability, or a binding legal outcome.",
        ],
    }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c, s = result["mathematical_coverage"], result["structural_reconciliation"]
    revised = [r for r in result["provisions"] if r["version_track"] == "registered_2021_replacement_witness"]
    revised_complete = sum(r["mathematical_formalization"] == "complete" for r in revised)
    (out / "book6-progress.md").write_text(f"""# Stage 4G Book VI progress

Updated: 2026-12-19

## Scope and source versions

- Canons 1311-1399: 89 canons.
- Original 1983 AAS OCR clause witnesses: {s['archive_clause_witness_count']}; {c['historical_agent_visually_collated_witnesses']} agent visually collated against the pinned PDF, {c['historical_editorially_normalized_unverified_original_witnesses']} editorially normalized with original print unverified, and {c['historical_editorially_normalized_source_reviews_pending']} independent source reviews still pending.
- Registered 2021 replacement clauses: {s['registered_2021_replacement_clause_count']}; {c['revised_agent_visually_collated_witnesses']} have agent-verified alternate PDF extraction, independent review pending.
- Versioned source witnesses: {s['versioned_witness_count']}, including one 1998 c1371 n1 intermediate candidate pending primary assignment. The frozen primary scope remains {s['frozen_primary_witness_count']}; the full 1998 registered witness preserves concordance of unchanged heading and n2. The 1983 and 2021 witnesses remain separate.
- The registered 2021 replacement has an effective-date witness for 8 December 2021; individual law-in-force applicability is not certified. The local registry also records the 2022 amendment to Book II c.695 §1 as an external cross-reference dependency for cc.1395, 1397, and 1398.
- A live consolidated Vatican Code page had previously been mislabeled as the 1983 archive, producing 261 false historical identities. They were removed and replaced with clause identities extracted from the original 1983 Acta Apostolicae Sedis PDF. The OCR source and each derived clause retain hashes and page coordinates; independent review of the transcription remains open.
- No later Book VI-specific amendment appears in the local version inventory; that inventory is not a complete certification of current law.

## Formalization and coverage

- Source-linked clause models: {c['source_linked_clause_models']}.
- Complete under the substantive-proof gate: {c['complete_clause_witnesses']}/{s['versioned_witness_count']} ({c['coverage_rate']:.1%}); partial: {c['partial_clause_witnesses']}.
- Revised 2021 clauses mathematically complete: {revised_complete}/{len(revised)} ({revised_complete / len(revised):.1%}); remaining revised clauses partial: {len(revised) - revised_complete}. Archive witnesses remain distinct and are not counted as revised-law implementations.
- Original 1983 clauses with a reused local theorem: {c['historical_exact_text_proof_reuse_witnesses']}/{s['archive_clause_witness_count']}. Each reused model is guarded by exact whole-canon Latin equality with the registered 2021 witness and by an explicit theorem allowlist; independent source and contextual canonical review remain pending.
- Revised clauses with an exact clause-level reuse: {c['historical_clause_exact_text_proof_reuse_witnesses']}. These are guarded by equality of the exact Latin clause and its hash, plus the visually collated original clause and a theorem allowlist; neighboring text and legal applicability are not inferred.
- Original 1983 clauses with a direct version-specific theorem mapping: {c['historical_direct_version_specific_witnesses']}/{s['archive_clause_witness_count']}. This route requires the pinned witness clause hash, agent visual collation or an explicitly qualified editorial normalization, and an explicit substantive theorem list. Direct models for editorially normalized witnesses are complete only relative to the normalized text; original print and independent review remain pending.
- Substantive mapped theorem declarations: {c['substantive_mapped_theorems']}.
- Mapped theorem declarations with a supplied rule hypothesis, excluded from substantive credit: {c['assumed_rule_mapped_theorems']}.
- Mapped theorem declarations that depend on a supplied norm or response, excluded from completion credit: {c['assumed_consequence_mapped_theorems']}.
- Historical theorem routes with explicit but externally unverified gravity/severity judgments: {c['external_judgment_premise_theorems']}. These inputs are theorem premises; Lean does not establish the canonical classification or case facts.
- Wrappers that merely restate an assumed norm are tracked as source-linked, not complete.
- Penal procedure is kept dependent on explicit Book VII predicates; no procedural validity is assumed.

## Verification

The Book VI source-to-declaration validator regenerated {s['versioned_witness_count']} versioned witness rows and verified all registered revised clause mappings. The original 1983 PDF hash and 89 canon headers were checked. The repository build, proof audit, and regression tests are separate verification gates. See `book6-blockers.json` for any unfinished mathematical rows and separately recorded external dependencies and legal-certification limitations. Stage 8 is outside this Book VI completion run.

These checks establish kernel-checked consequences relative to the identified local witnesses. They do not certify the historical OCR transcription, English translation, offense facts, culpability, applicable law in an individual case, or Book VII procedural validity.
""", encoding="utf-8")
    print(json.dumps({"witnesses": s["versioned_witness_count"], **c}, ensure_ascii=False))


if __name__ == "__main__":
    write_reports(build())
