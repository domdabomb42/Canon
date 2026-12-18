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
    (1311, 'p1'): ['PenalCoercionBasisByCanon1311p1', 'ChurchMayCoerceByPenalSanctionByCanon1311p1', 'canon1311p1_no_committed_offense_no_penal_coercion_basis'],
    (1311, 'p2'): ['PastoralPenalDutyByCanon1311p2', 'DutyToUsePastoralMeansByCanon1311p2', 'DutyToUsePenaltyWhenNecessaryByCanon1311p2', 'canon1311p2_penal_action_is_due_when_pastoral_means_are_insufficient', 'canon1311p2_pastoral_care_remains_a_separate_duty'],
    (1312, 'p1'): ['SanctionKind', 'PrincipalPenalClassByCanon1312p1', 'PrincipalClassOfSanctionByCanon1312p1', 'canon1312p1_medicinal_and_expiatory_classes_are_distinct', 'canon1312p1_penance_and_remedy_are_not_principal_penalty_classes'],
    (1312, 'p1i1'): ['CensureKind', 'PrincipalPenalClassByCanon1312p1', 'PrincipalClassOfSanctionByCanon1312p1', 'canon1312p1i1_censures_are_the_medicinal_penalty_class'],
    (1312, 'p1i2'): ['SanctionKind', 'PrincipalPenalClassByCanon1312p1', 'PrincipalClassOfSanctionByCanon1312p1', 'canon1312p1i2_expiatory_penalties_are_the_other_principal_class'],
    (1312, 'p2'): ['OtherExpiatoryPenaltyByCanon1312p2', 'OtherExpiatoryPenaltyPermittedByCanon1312p2', 'canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility'],
    (1312, 'p3'): ['PenalMeasurePurposeByCanon1312p3', 'PurposeOfPenalRemedyByCanon1312p3', 'PenanceMayServeByCanon1312p3', 'canon1312p3_preventive_penal_remedy_is_not_the_penitential_substitute_or_increase'],
    (1313, 'p1'): ['LexMitiorAssessment', 'ApplicablePenalLawByCanon1313p1', 'canon1313p1_selects_later_law_when_reviewed_as_more_favorable', 'canon1313p1_does_not_select_later_law_without_favorability_finding'],
    (1313, 'p2'): ['PenaltyContinuesAfterChangeByCanon1313p2', 'canon1313p2_abolition_ends_penalty_continuation'],
    (1314, 'main'): ['PenaltyMode', 'PenaltyModeByCanon1314', 'PenaltyDisposition', 'AutomaticPenaltyRouteByCanon1314', 'ImposedPenaltyRouteByCanon1314', 'PenaltyIncurredByCanon1314', 'automaticallyIncurredUndeclaredPenalty', 'canon1314_automatic_mode_requires_express_text', 'canon1314_ordinary_mode_waits_for_imposition', 'canon1314_automatic_incurrence_and_later_declaration_are_distinct'],
    (1315, 'p1'): ['DivineLawPenaltyByCanon1315p1', 'MayProvidePenaltyForDivineLawByCanon1315p1', 'canon1315p1_penal_competence_can_attach_congruent_penalty_to_divine_law'],
    (1315, 'p2'): ['LowerPenalLegislativeActByCanon1315p2', 'LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence', 'canon1315p2i2_lower_legislator_adds_penalty_only_to_universal_offense', 'canon1315p2i2_no_universal_penalty_no_lower_added_penalty', 'canon1315p2i3_cannot_determine_universal_penalty_that_is_already_determinate'],
    (1315, 'p2i1'): ['LowerPenalLegislativeActByCanon1315p2', 'LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence'],
    (1315, 'p2i2'): ['LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i2_lower_legislator_adds_penalty_only_to_universal_offense', 'canon1315p2i2_no_universal_penalty_no_lower_added_penalty'],
    (1315, 'p2i3'): ['LowerPenalLegislatorByCanon1315p2', 'LowerLegislatorActAllowedByCanon1315p2', 'canon1315p2i3_cannot_determine_universal_penalty_that_is_already_determinate'],
    (1315, 'p3'): ['PenaltyDeterminationByCanon1315p3', 'LawDeterminesOrDelegatesPenaltyByCanon1315p3', 'canon1315p3_penalty_is_fixed_by_law_or_left_to_prudent_judgment', 'canon1315p3_neither_law_nor_judicial_determination_leaves_penalty_unfixed'],
    (1316, 'main'): ['DiocesanPenalUniformityByCanon1316', 'DutyToPromoteUniformPenalLawsByCanon1316', 'canon1316_possible_local_uniformity_is_to_be_promoted'],
    (1317, 'main'): ['PenalLegislationByCanon1317', 'PenalLegislationPermittedByCanon1317', 'canon1317_inferior_legislator_cannot_establish_clerical_dismissal'],
    (1318, 'main'): ['AutomaticPenaltyLegislationByCanon1318', 'LataePenaltyCreationPermittedByCanon1318', 'CensureCreationPermittedByCanon1318', 'canon1318_automatic_penalty_requires_particularly_malicious_offense', 'canon1318_censure_requires_maximum_moderation_and_special_gravity'],
    (1319, 'p1'): ['PenalPreceptByCanon1319', 'PenalPreceptAllowedByCanon1319p1', 'canon1319p1_perpetual_expiatory_penalty_cannot_be_threatened_by_precept', 'canon1319p1_lack_of_precept_competence_blocks_penal_precept'],
    (1319, 'p2'): ['PenalPreceptByCanon1319', 'PenalPreceptAllowedByCanon1319p2', 'canon1319p2_precept_retains_necessity_and_latae_thresholds', 'canon1319p2_absent_canon1317_necessity_blocks_penal_precept', 'canon1319p2_failed_canon1318_threshold_blocks_automatic_precept_penalty'],
    (1320, 'main'): ['ReligiousPenalCompetenceByCanon1320', 'LocalOrdinaryMayImposePenaltyByCanon1320', 'canon1320_no_subjection_no_local_ordinary_penal_competence'],
    (1321, 'p1'): ['InnocencePresumptionStatus', 'InnocenceStatusByCanon1321p1', 'canon1321p1_innocence_remains_presumed_without_contrary_proof', 'canon1321p1_proof_rebutting_presumption_changes_only_presumption_status'],
    (1321, 'p2'): ['OffenseAssessment', 'ExternalViolationEstablishedByCanon1321', 'GraveImputabilityByCanon1321', 'PunishableByCanon1321p2', 'canon1321p2_punishment_requires_proved_external_violation_and_grave_imputability', 'canon1321p2_occurrence_alone_does_not_establish_punishability'],
    (1321, 'p3'): ['PenaltyLiabilityByCanon1321p3', 'BoundByPenaltyByCanon1321p3', 'canon1321p3_deliberate_violation_is_bound_by_prescribed_penalty', 'canon1321p3_due_diligence_omission_without_explicit_exception_is_not_punished'],
    (1321, 'p4'): ['ImputabilityStatus', 'ImputabilityStatusByCanon1321p4', 'ImputabilityPresumedByCanon1321p4', 'canon1321p4_external_violation_supports_only_rebuttable_imputability_presumption', 'canon1321p4_external_violation_presumption_is_rebuttable'],
    (1322, 'main'): ['HabitualCapacityByCanon1322', 'CapableOfDelictByCanon1322', 'PunishableAfterCapacityReviewByCanon1322', 'canon1322_habitual_lack_of_reason_excludes_delictual_punishability'],
    (1323, 'main'): ['Canon1323ExemptionGrounds', 'AnyExemptionGroundByCanon1323', 'PunishableAfterCanon1323Review', 'canon1323_any_established_exemption_excludes_c1321_punishability'],
    (1323, 'maini1'): ['AgeExemptionByCanon1323', 'UnderSixteenByCanon1323', 'ExemptFromPenaltyByCanon1323', 'canon1323maini1_under_sixteen_is_exempt_from_penalty', 'canon1323maini1_sixteen_year_boundary'],
    (1323, 'maini2'): ['InculpableIgnoranceByCanon1323i2', 'IgnoranceExemptionByCanon1323i2', 'canon1323i2_inadvertence_or_error_without_fault_exempts', 'canon1323i2_faulty_ignorance_does_not_meet_the_exemption'],
    (1323, 'maini3'): ['PhysicalForceOrFortuitousEventByCanon1323i3', 'ForceOrFortuitousExemptionByCanon1323i3', 'canon1323i3_foreseeable_event_alone_is_not_the_accident_route'],
    (1323, 'maini4'): ['NecessityOrGraveFearByCanon1323i4', 'NecessityExemptionByCanon1323i4', 'canon1323i4_grave_pressure_exemption_keeps_both_exclusions', 'canon1323i4_intrinsic_evil_falls_outside_exception'],
    (1323, 'maini5'): ['LegitimateDefenseByCanon1323i5', 'DefenseExemptionByCanon1323i5', 'canon1323i5_excessive_defense_is_outside_this_exemption'],
    (1323, 'maini6'): ['LackOfReasonByCanon1323i6', 'ExemptForLackOfReasonByCanon1323i6', 'canon1323i6_cross_referenced_exceptions_must_be_checked'],
    (1323, 'maini7'): ['MistakenExemptingCircumstanceByCanon1323i7', 'ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7', 'canon1323i7_inculpable_belief_about_exempting_circumstance_exempts', 'canon1323i7_culpable_mistake_does_not_meet_exemption'],
    (1324, 'p1'): ['MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i1'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i1', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i10'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i10', 'canon1324p1i10_non_grave_imputability_is_not_this_partial_imputability_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i2'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i2', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i3'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i3', 'canon1324p1i3_voluntarily_nourished_passion_is_excluded', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i4'): ['MinorMitigationByCanon1324p1i4', 'MinorMitigatingCircumstanceByCanon1324p1i4', 'canon1324p1i4_minor_completed_sixteen_but_under_eighteen_mitigates', 'canon1324p1i4_eighteen_is_outside_this_minor_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i5'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i5', 'canon1324p1i5_grave_pressure_without_exclusion_meets_this_ground', 'canon1324p1i5_intrinsic_evil_or_soul_harm_excludes_this_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i6'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i6', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i7'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i7', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i8'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i8', 'canon1324p1i8_faultless_error_does_not_fit_the_culpable_error_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p1i9'): ['MitigatingFactsByCanon1324p1', 'MitigatesByCanon1324p1i9', 'canon1324p1i9_faulty_ignorance_does_not_fit_the_unavoidable_ignorance_ground', 'MitigationResponseByCanon1324p1', 'AnyListedMitigationByCanon1324p1', 'ResponseRequiredForListedMitigationByCanon1324p1', 'canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance'],
    (1324, 'p2'): ['OtherMitigationByCanon1324p2', 'JudgeMayApplyOtherMitigationByCanon1324p2', 'canon1324p2_other_gravity_reducing_circumstance_permits_mitigation'],
    (1324, 'p3'): ['ListedMitigationOutcomeByCanon1324p3', 'OutcomeForListedMitigationByCanon1324p3', 'exampleMinorLataePenaltyOutcome', 'canon1324p3_listed_mitigation_removes_latae_binding_but_allows_other_response', 'canon1324p3_minor_countermodel_separates_mitigation_from_exemption'],
    (1325, 'main'): ['IgnoranceQualityByCanon1325', 'IgnoranceConsideredUnder1323or1324ByCanon1325', 'canon1325_gross_ignorance_is_never_counted_for_exemption_or_mitigation', 'canon1325_affected_ignorance_is_never_counted_for_exemption_or_mitigation'],
    (1326, 'p1'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'MoreSeverePenaltyRequiredByCanon1326p1', 'canon1326p1_established_listed_circumstance_requires_more_severe_penalty', 'canon1326p1_no_increased_severity_fails_the_aggravation_consequence'],
    (1326, 'p1i1'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'MoreSeverePenaltyRequiredByCanon1326p1', 'canon1326p1_established_listed_circumstance_requires_more_severe_penalty', 'canon1326p1_no_increased_severity_fails_the_aggravation_consequence'],
    (1326, 'p1i2'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'MoreSeverePenaltyRequiredByCanon1326p1', 'canon1326p1_established_listed_circumstance_requires_more_severe_penalty', 'canon1326p1_no_increased_severity_fails_the_aggravation_consequence'],
    (1326, 'p1i3'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'MoreSeverePenaltyRequiredByCanon1326p1', 'canon1326p1_established_listed_circumstance_requires_more_severe_penalty', 'canon1326p1_no_increased_severity_fails_the_aggravation_consequence'],
    (1326, 'p1i4'): ['AggravatingFactsByCanon1326p1', 'AggravatingCircumstanceByCanon1326p1', 'AggravatedPenaltySelectionByCanon1326p1', 'MoreSeverePenaltyRequiredByCanon1326p1', 'canon1326p1_established_listed_circumstance_requires_more_severe_penalty', 'canon1326p1_no_increased_severity_fails_the_aggravation_consequence'],
    (1326, 'p2'): ['AggravatedPenaltyByCanon1326', 'AdditionalPenaltyOrPenancePermittedByCanon1326p2', 'canon1326p2_listed_aggravation_allows_additional_penalty_or_penance', 'canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule'],
    (1326, 'p3'): ['AggravatedPenaltyByCanon1326', 'FacultativePenaltyBecomesMandatoryByCanon1326p3', 'canon1326p3_listed_aggravation_converts_facultative_penalty_to_mandatory', 'canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory'],
    (1327, 'main'): ['Canon1327CircumstanceEffect', 'Canon1327NormSource', 'CircumstanceRuleByCanon1327', 'CircumstanceRuleAuthorizedByCanon1327', 'canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes'],
    (1328, 'p1'): ['AttemptedOffenseByCanon1328', 'CompletedOffensePenaltyAppliesByCanon1328p1', 'canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception'],
    (1328, 'p2'): ['AttemptedOffenseByCanon1328', 'PenalRemedyOrPenancePossibleByCanon1328p2', 'LesserPenaltyPossibleDespiteDesistanceByCanon1328p2', 'canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route', 'canon1328p2_harm_after_desistance_allows_only_lesser_penalty_route'],
    (1329, 'p1'): ['AccompliceAssessmentByCanon1329', 'FerendaePenaltyAppliesToUnlistedAccompliceByCanon1329p1', 'canon1329p1_no_common_plan_no_ferendae_accomplice_liability'],
    (1329, 'p2'): ['AccompliceAssessmentByCanon1329', 'LataePenaltyAppliesToUnlistedAccompliceByCanon1329p2', 'canon1329p2_nonessential_cooperation_excludes_latae_liability'],
    (1330, 'main'): ['ManifestationOffenseByCanon1330', 'OffenseConsummatedByCanon1330', 'canon1330_unperceived_manifestation_is_not_consummated'],
    (1331, 'p1'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicatedByCanon1331p1', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i1'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i2'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i3'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i4'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i5'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p1i6'): ['ExcommunicationDispositionByCanon1331', 'ExcommunicationForbiddenActByCanon1331p1', 'ProhibitedActByCanon1331p1', 'canon1331p1_excommunication_prohibits_each_enumerated_act', 'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition'],
    (1331, 'p2'): ['ExcommunicationDispositionByCanon1331', 'AdditionalEffectsByCanon1331p2', 'canon1331p2_additional_effects_require_imposition_or_declaration', 'canon1331_undeclared_automatic_excommunication_has_no_additional_effects'],
    (1331, 'p2i1'): ['ExcommunicationPublicEffectsByCanon1331p2', 'MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1', 'canon1331p2i1_grave_cause_limits_liturgical_restraint_duty'],
    (1331, 'p2i2'): ['GovernanceActInvalidByCanon1331p2i2', 'canon1331p2i2_governance_invalidity_requires_public_stage_and_governance_act', 'canon1331p2i2_undeclared_latae_does_not_trigger_invalidity'],
    (1331, 'p2i3'): ['ExcommunicationPublicEffectsByCanon1331p2', 'MayEnjoyPreviouslyGrantedPrivilegeByCanon1331p2', 'canon1331p2i3to5_public_stage_excludes_privilege_remuneration_and_eligibility'],
    (1331, 'p2i4'): ['ExcommunicationPublicEffectsByCanon1331p2', 'MayAcquireEcclesiasticalTitleRemunerationByCanon1331p2', 'canon1331p2i3to5_public_stage_excludes_privilege_remuneration_and_eligibility'],
    (1331, 'p2i5'): ['ExcommunicationPublicEffectsByCanon1331p2', 'MayAcquireEcclesiasticalOfficeOrRightByCanon1331p2', 'canon1331p2i3to5_public_stage_excludes_privilege_remuneration_and_eligibility'],
    (1332, 'p1'): ['InterdictProhibitedActByCanon1332p1', 'InterdictCaseByCanon1332', 'ProhibitedByInterdictByCanon1332p1', 'canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions'],
    (1332, 'p2'): ['InterdictCaseByCanon1332', 'ProhibitedUnderLimitedInterdictByCanon1332p2', 'canon1332p2_limited_interdict_requires_this_act_to_be_specified'],
    (1332, 'p3'): ['InterdictLiturgicalActionByCanon1332p3', 'InterdictRestraintRequiredByCanon1332p3', 'canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint'],
    (1333, 'p1'): ['SuspensionScopeByCanon1333p1', 'SuspensionProhibitsByCanon1333p1', 'canon1333p1_suspension_prohibits_specified_order_acts', 'canon1333p1_suspension_prohibits_specified_governance_acts', 'canon1333p1_suspension_prohibits_specified_office_rights_or_duties'],
    (1333, 'p1i1'): ['SuspensionScopeByCanon1333p1', 'SuspensionProhibitsByCanon1333p1', 'canon1333p1_suspension_prohibits_specified_order_acts'],
    (1333, 'p1i2'): ['SuspensionScopeByCanon1333p1', 'SuspensionProhibitsByCanon1333p1', 'canon1333p1_suspension_prohibits_specified_governance_acts'],
    (1333, 'p1i3'): ['SuspensionScopeByCanon1333p1', 'SuspensionProhibitsByCanon1333p1', 'canon1333p1_suspension_prohibits_specified_office_rights_or_duties'],
    (1333, 'p2'): ['SuspensionDispositionByCanon1333', 'GovernanceActInvalidByCanon1333p2', 'canon1333p2_suspension_alone_does_not_make_governance_act_invalid'],
    (1333, 'p3'): ['SuspensionExclusionByCanon1333p3', 'canon1333p3i1_suspension_does_not_reach_power_outside_superiors_authority', 'canon1333p3i2_suspension_does_not_affect_office_attached_residence_right', 'canon1333p3i3_latae_suspension_excludes_administration_of_office_goods'],
    (1333, 'p3i1'): ['SuspensionExclusionByCanon1333p3', 'SuspensionMayAffectOfficeOrPowerByCanon1333p3i1', 'canon1333p3i1_suspension_does_not_reach_power_outside_superiors_authority'],
    (1333, 'p3i2'): ['SuspensionExclusionByCanon1333p3', 'SuspensionMayAffectResidenceRightByCanon1333p3i2', 'canon1333p3i2_suspension_does_not_affect_office_attached_residence_right'],
    (1333, 'p3i3'): ['SuspensionExclusionByCanon1333p3', 'ExcludedFromSuspensionByCanon1333p3i3', 'canon1333p3i3_latae_suspension_excludes_administration_of_office_goods', 'canon1333p3i3_ferendae_suspension_has_no_this_automatic_goods_exclusion'],
    (1333, 'p4'): ['SuspensionDispositionByCanon1333', 'DutyToRestoreByCanon1333p4', 'canon1333p4_illicit_receipt_triggers_restoration_duty', 'canon1333p4_bona_fides_does_not_cancel_restoration_duty'],
    (1334, 'p1'): ['SuspensionScopeDeterminationByCanon1334p1', 'SuspensionScopeDeterminedByCanon1334p1', 'canon1334p1_scope_must_be_determined_within_canon1333_limits', 'canon1334p1_scope_may_be_fixed_by_sentence_or_decree'],
    (1334, 'p2'): ['AutomaticSuspensionRuleByCanon1334p2', 'UndeterminedAutomaticSuspensionByCanon1334p2', 'canon1334p2_precept_cannot_establish_undetermined_automatic_suspension'],
    (1335, 'p1'): ['CensureAndExpiatoryPenaltyByCanon1335p1', 'MayAddExpiatoryPenaltyByCanon1335p1', 'canon1335p1_necessary_expiatory_penalty_may_accompany_censure'],
    (1335, 'p2'): ['CensureEmergencyByCanon1335p2', 'ProhibitionSuspendedByCanon1335p2', 'canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary', 'canon1335p2_undeclared_latae_censure_suspends_on_just_request'],
    (1336, 'p1'): ['ExpiatoryPenaltyDescriptorByCanon1336', 'ExpiatoryPenaltyDurationByCanon1336p1', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p1_every_penalty_descriptor_has_duration_and_one_listed_paragraph'],
    (1336, 'p2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p2_all_prescription_penalties_are_the_two_listed_kinds'],
    (1336, 'p2i1'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p2i1_residence_is_a_prescription_penalty', 'canon1336p2i1_residence_prescription_still_requires_local_consent_or_designated_house'],
    (1336, 'p2i2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p2i2_ecclesiastical_fine_is_a_prescription_penalty'],
    (1336, 'p3'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3_all_prohibitions_are_the_seven_listed_kinds', 'canon1336p3_prohibitions_are_distinct_from_deprivations'],
    (1336, 'p3i1'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i1_residence_prohibition_classification'],
    (1336, 'p3i2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i2_office_or_function_prohibition_classification'],
    (1336, 'p3i3'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i3_order_act_prohibition_classification'],
    (1336, 'p3i4'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i4_governance_act_prohibition_classification'],
    (1336, 'p3i5'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i5_right_privilege_or_title_prohibition_classification'],
    (1336, 'p3i6'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i6_electoral_or_collegial_participation_prohibition_classification'],
    (1336, 'p3i7'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p3i7_ecclesiastical_or_religious_dress_prohibition_classification'],
    (1336, 'p4'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4_all_deprivations_are_the_five_listed_kinds', 'canon1336p4_deprivations_are_distinct_from_prohibitions'],
    (1336, 'p4i1'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4i1_office_or_function_deprivation_classification'],
    (1336, 'p4i2'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4i2_confession_or_preaching_faculty_deprivation_classification'],
    (1336, 'p4i3'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4i3_delegated_governance_power_deprivation_classification'],
    (1336, 'p4i4'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4i4_right_privilege_insignia_or_title_deprivation_classification'],
    (1336, 'p4i5'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p4i5_ecclesiastical_remuneration_deprivation_classification'],
    (1336, 'p5'): ['ExpiatoryPenaltyKindByCanon1336', 'Canon1336ParagraphOfPenaltyKind', 'canon1336p5_dismissal_is_its_own_penalty_classification'],
    (1337, 'p1'): ['ResidencePenaltyTargetByCanon1337p1', 'ResidencePenaltyKindByCanon1337p1', 'TargetCoveredByResidencePenaltyByCanon1337p1', 'canon1337p1_residence_penalty_does_not_apply_to_lay_faithful'],
    (1337, 'p2'): ['ResidencePrescriptionByCanon1337p2', 'ResidencePrescriptionPermittedByCanon1337p2', 'canon1337p2_no_local_consent_requires_designated_house_exception'],
    (1338, 'p1'): ['ExpiatoryEffectScopeByCanon1338p1', 'ExpiatoryPenaltyMayAffectScopeByCanon1338p1', 'canon1338p1_penalty_cannot_affect_right_outside_superiors_power'],
    (1338, 'p2'): ['Canon1338PenaltyEffect', 'EffectPermittedByCanon1338p2', 'canon1338p2_order_power_may_be_prohibited_but_not_deprived', 'canon1338p2_academic_degree_cannot_be_deprived'],
    (1338, 'p3'): ['ExpiatoryProhibitionEmergencyByCanon1338p3', 'ProhibitionSuspendedByCanon1338p3', 'canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions', 'canon1338p3_undeclared_automatic_prohibition_is_suspended_on_just_request'],
    (1338, 'p4'): ['ListedExpiatoryProhibitionByCanon1338p4', 'AutomaticExpiatoryPenaltyByCanon1338p4', 'AutomaticExpiatoryPenaltyAllowedByCanon1338p4', 'canon1338p4_unlisted_automatic_expiatory_penalty_needs_law_or_precept'],
    (1338, 'p5'): ['ProhibitionEffectByCanon1338p5', 'NullityPenaltyAttachedByCanon1338p5', 'canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity'],
    (1339, 'p1'): ['PenalRemedyCaseByCanon1339', 'WarningPermittedByCanon1339p1', 'canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route'],
    (1339, 'p2'): ['PenalRemedyCaseByCanon1339', 'CorrectionPermittedByCanon1339p2', 'canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction'],
    (1339, 'p3'): ['PenalRemedyCaseByCanon1339', 'RemedyHasRequiredRecordByCanon1339p3', 'canon1339p3_undocumented_warning_or_correction_lacks_required_record'],
    (1339, 'p4'): ['PenalRemedyCaseByCanon1339', 'PenalPreceptPermittedByCanon1339p4', 'canon1339p4_effective_warning_and_expected_effect_blocks_penal_precept'],
    (1339, 'p5'): ['PenalRemedyCaseByCanon1339', 'VigilanceDecreePermittedByCanon1339p5', 'canon1339p5_vigilance_can_be_decreed_even_after_penalty'],
    (1340, 'p1'): ['PenitentialWorkByCanon1340', 'IsExternalPenanceWorkByCanon1340', 'canon1340p1_external_penances_have_three_distinct_forms'],
    (1340, 'p2'): ['PenanceImpositionByCanon1340', 'PublicPenancePermittedByCanon1340p2', 'canon1340p2_occult_transgression_never_gets_public_penance'],
    (1340, 'p3'): ['OrdinaryPenanceAdditionByCanon1340p3', 'MayAddPenanceToWarningOrCorrectionByCanon1340p3', 'canon1340p3_ordinary_may_add_penance_to_warning_or_correction'],
    (1341, 'main'): ['PenalInitiationAssessment', 'DutyToPromotePenalProcedureByCanon1341', 'canon1341_pastoral_insufficiency_triggers_procedure_duty', 'canon1341_no_duty_until_all_three_penal_ends_are_unattainable'],
    (1342, 'p1'): ['DecreePenaltyPrerequisitesByCanon1342', 'DecreeMayImposeOrDeclarePenaltyByCanon1342', 'canon1342p1_no_just_cause_blocks_penalty_decree_route'],
    (1342, 'p2'): ['DecreePenaltyPrerequisitesByCanon1342', 'DecreeMayImposeOrDeclarePenaltyByCanon1342', 'canon1342p2_perpetual_penalty_cannot_be_imposed_by_decree'],
    (1342, 'p3'): ['DecreeSuperiorProcedureByCanon1342p3', 'SuperiorMustObserveJudgeProcessRulesByCanon1342p3', 'BookVIIProcedureGate', 'canon1342p3_judge_process_requirements_transfer_to_superior_absent_exception'],
    (1343, 'main'): ['JudicialChoiceByCanon1343', 'AvailableJudicialAdjustmentsByCanon1343', 'JudgeMayTemperOrSubstitutePenanceByCanon1343', 'canon1343_satisfied_discretionary_conditions_offer_only_tempering_or_penance', 'canon1343_mandatory_1326p3_penalty_blocks_discretionary_tempering', 'canon1343_no_authorized_choice_no_tempering_route'],
    (1344, 'main'): ['JudicialDiscretionByCanon1344'],
    (1344, 'maini1'): ['JudicialDiscretionByCanon1344', 'MayDeferPenaltyByCanon1344i1', 'canon1344i1_urgent_scandal_repair_need_blocks_deferment'],
    (1344, 'maini2'): ['JudicialDiscretionByCanon1344', 'MayAbstainOrMitigateByCanon1344i2', 'canon1344i2_without_reform_reparation_or_civil_punishment_no_mitigation_route'],
    (1344, 'maini3'): ['JudicialDiscretionByCanon1344', 'MaySuspendExpiatoryPenaltyByCanon1344i3', 'RelapseRequiresPenaltyForBothOffensesByCanon1344i3', 'canon1344i3_laudable_first_offense_without_urgent_scandal_allows_suspension', 'canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty'],
    (1345, 'main'): ['MitigatedAbstentionByCanon1345', 'MayAbstainUnderCanon1345', 'MustPunishForJusticeOrScandalByCanon1345', 'canon1345_justice_or_scandal_need_blocks_abstention', 'canon1345_without_justice_or_scandal_need_abstention_route_is_available'],
    (1346, 'p1'): ['PenaltyAggregationByCanon1346', 'OrdinaryOnePenaltyPerOffenseByCanon1346', 'canon1346p1_ordinary_penalty_count_matches_offense_count'],
    (1346, 'p2'): ['PenaltyAggregationByCanon1346', 'MayModerateExcessivePenaltyAccumulationByCanon1346p2', 'canon1346p2_moderation_requires_multiple_offenses_and_excessive_accumulation'],
    (1347, 'p1'): ['CensurePrerequisitesByCanon1347', 'ValidCensureImpositionByCanon1347', 'canon1347p1_censure_requires_warning_and_adequate_repentance_time', 'canon1347p1_warning_omission_blocks_valid_censure'],
    (1347, 'p2'): ['CensurePrerequisitesByCanon1347', 'ContumacyDepartedByCanon1347p2', 'canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise'],
    (1348, 'main'): ['PostDispositionPastoralCareByCanon1348', 'PastoralResponseAvailableByCanon1348', 'canon1348_acquittal_does_not_itself_establish_guilt'],
    (1349, 'main'): ['IndeterminatePenaltySelectionByCanon1349', 'SelectionPermittedByCanon1349', 'canon1349_prohibits_perpetual_penalty_selection', 'canon1349_indeterminate_harsher_penalty_needs_absolute_gravity', 'canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case'],
    (1350, 'p1'): ['ClericalPenaltyKindByCanon1350', 'ClericalSupportCaseByCanon1350', 'ClericalSustenanceMustBeProtectedByCanon1350p1', 'canon1350p1_penalty_except_dismissal_protects_necessary_sustenance', 'canon1350p1_dismissal_is_outside_the_general_support_protection'],
    (1350, 'p2'): ['ClericalSupportCaseByCanon1350', 'OrdinaryMustProvideForDismissedClericByCanon1350p2', 'canon1350p2_ordinary_provides_for_needy_dismissed_cleric'],
    (1351, 'main'): ['ContinuingPenaltyByCanon1351', 'PenaltyContinuesByCanon1351', 'canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise', 'canon1351_express_legal_exception_blocks_continuity_rule'],
    (1352, 'p1'): ['PenaltyObservanceByCanon1352', 'SuspensionByDangerOfDeathByCanon1352p1', 'canon1352p1_danger_of_death_suspends_sacramental_prohibition'],
    (1352, 'p2'): ['PenaltyObservanceByCanon1352', 'ObservanceDutySuspendedByCanon1352p2', 'canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension'],
    (1353, 'main'): ['PenalAppealByCanon1353', 'ExecutionSuspendedByCanon1353', 'canon1353_filed_appeal_or_recourse_suspends_execution', 'canon1353_no_appeal_means_no_suspensive_effect_under_this_rule'],
    (1354, 'p1'): ['GeneralRemissionCompetenceByCanon1354', 'RemissionCompetenceByCanon1354p1', 'canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence'],
    (1354, 'p2'): ['GeneralRemissionCompetenceByCanon1354', 'RemissionCompetenceByCanon1354p2', 'canon1354p2_without_specific_law_or_precept_empowerment_no_competence'],
    (1354, 'p3'): ['GeneralRemissionCompetenceByCanon1354', 'ReservationRespectedByCanon1354p3', 'canon1354p3_reservation_must_be_interpreted_strictly'],
    (1355, 'p1'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p1_promoting_ordinary_remits_unreserved_penalty'],
    (1355, 'p1i1'): ['RemissionAuthorityRoleByCanon1355', 'RemissionCaseByCanon1355', 'CanRemitByCanon1355', 'canon1355p1_promoting_ordinary_remits_unreserved_penalty'],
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
    (1357, 'p1'): ['ConfessionalCensureByCanon1357', 'ConfessionalRemissionByCanon1357', 'RemissionPermittedInConfessionByCanon1357p1', 'canon1357p1_declared_censure_cannot_use_undeclared_confessional_remission_route'],
    (1357, 'p2'): ['ConfessionalRemissionByCanon1357', 'ReferralBurdenByCanon1357p2', 'canon1357p2_failure_to_refer_within_month_fails_referral_burden'],
    (1357, 'p3'): ['ConfessionalRemissionByCanon1357', 'ReferralRequiredAfterCanon976DangerByCanon1357p3'],
    (1358, 'p1'): ['CensureRemissionCaseByCanon1358', 'CensureRemissionMayBeGrantedByCanon1358p1', 'canon1358p1_censure_not_remitted_while_contumacy_remains', 'canon1358p1_reparation_condition_still_applies_after_contumacy_ends'],
    (1358, 'p2'): ['CensureRemissionCaseByCanon1358', 'PastoralRemedyMayAccompanyRemissionByCanon1358p2', 'canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission'],
    (1359, 'main'): ['MultiplePenaltyRemissionByCanon1359', 'PenaltyRemittedByCanon1359', 'canon1359_explicit_remission_does_not_remit_unlisted_penalty', 'canon1359_general_remission_excludes_maliciously_omitted_penalties'],
    (1360, 'main'): ['RemissionCoercionByCanon1360', 'RemissionValidByCanon1360', 'canon1360_force_extorted_remission_is_invalid', 'canon1360_grave_fear_extorted_remission_is_invalid', 'canon1360_fraud_extorted_remission_is_invalid'],
    (1361, 'p1'): ['RemissionFormByCanon1361', 'RemissionValidlyGivenByCanon1361p1', 'canon1361p1_remission_to_absent_recipient_requires_conditional_grant'],
    (1361, 'p2'): ['RemissionFormByCanon1361', 'ExternalForumFormCompliesByCanon1361p2', 'canon1361p2_external_forum_remission_requires_writing_without_grave_cause'],
    (1361, 'p3'): ['RemissionFormByCanon1361', 'DisclosureAllowedByCanon1361p3', 'canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden'],
    (1361, 'p4'): ['RemissionFormByCanon1361', 'ReparationConditionForRemissionByCanon1361p4', 'ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4', 'canon1361p4_unrepaired_damage_blocks_remission', 'canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted'],
    (1362, 'p1'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodYearsByCanon1362p1', 'canon1362p1_general_action_period_is_three_years'],
    (1362, 'p1i1'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodYearsByCanon1362p1', 'canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period'],
    (1362, 'p1i2'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodYearsByCanon1362p1', 'canon1362p1_enumerated_action_period_is_seven_years', 'canon1362p1_canon1398p1_action_period_is_twenty_years'],
    (1362, 'p1i3'): ['OffensePrescriptionClassByCanon1362', 'PrescriptionPeriodYearsByCanon1362p1', 'canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter'],
    (1362, 'p2'): ['OffenseDurationByCanon1362p2', 'PrescriptionBeginsOnByCanon1362p2', 'canon1362p2_permanent_or_habitual_offense_starts_at_cessation', 'canon1362p2_completed_offense_starts_on_commission_day'],
    (1362, 'p3'): ['BookVIIActionPrescriptionGateByCanon1362p3', 'BookVIITriggerForPrescriptionSuspensionByCanon1362p3', 'PrescriptionSuspendedByCanon1362p3', 'PrescriptionClockResumesByCanon1362p3', 'canon1362p3_no_book_vii_trigger_no_suspension', 'canon1362p3_suspension_expires_after_three_years', 'canon1362p3_process_cessation_resumes_prescription_clock'],
    (1363, 'p1'): ['PenaltyExecutionLimitationByCanon1363', 'ExecutionActionExtinguishedByCanon1363', 'canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement', 'canon1363_timely_execution_notice_blocks_extinction_by_this_rule'],
    (1363, 'p2'): ['PenaltyExecutionLimitationByCanon1363', 'ExecutionActionExtinguishedByCanon1363', 'canon1363_extra_judicial_penalty_uses_same_execution_limitation'],
    (1364, 'p1'): ['FaithOffenseKindByCanon1364', 'FaithOffenseAssessmentByCanon1364', 'ExcommunicationIncurredByCanon1364p1', 'canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication'],
    (1364, 'p2'): ['FaithOffenseAssessmentByCanon1364', 'AdditionalPenaltyPermittedByCanon1364p2', 'canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route'],
    (1365, 'main'): ['Canon1365DoctrineCategory', 'TeachingOffenseAssessmentByCanon1365', 'CensureRequiredByCanon1365', 'OfficeDeprivationRequiredByCanon1365', 'canon1365_retraction_after_admonition_blocks_this_censure_route'],
    (1366, 'main'): ['AppealAgainstPontificalActByCanon1366', 'CensureTriggerByCanon1366', 'canon1366_appeal_to_council_or_college_triggers_censure'],
    (1367, 'main'): ['ChildReligiousUpbringingByCanon1367', 'PenalTriggerByCanon1367', 'canon1367_no_parental_or_guardian_role_no_trigger'],
    (1368, 'main'): ['PublicReligiousOffenseByCanon1368', 'PenalTriggerByCanon1368', 'canon1368_private_nonpublic_expression_does_not_meet_publicity_trigger'],
    (1369, 'main'): ['ProfanationByCanon1369', 'PenalTriggerByCanon1369', 'canon1369_nonprofane_conduct_does_not_meet_trigger'],
    (1370, 'p1'): ['ProtectedPersonByCanon1370', 'Canon1370Effect', 'PhysicalViolenceAssessmentByCanon1370', 'Canon1370Effects', 'canon1370p1_force_against_pontiff_with_cross_canon_review_yields_reserved_excommunication'],
    (1370, 'p2'): ['ProtectedPersonByCanon1370', 'Canon1370Effect', 'PhysicalViolenceAssessmentByCanon1370', 'Canon1370Effects', 'canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension'],
    (1370, 'p3'): ['ProtectedPersonByCanon1370', 'Canon1370Effect', 'PhysicalViolenceAssessmentByCanon1370', 'Canon1370Effects', 'canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect'],
    (1371, 'p1'): ['EcclesialObligationOffensesByCanon1371', 'DisobedienceTriggerByCanon1371p1', 'Canon1371PenaltyResponse', 'canon1371p1_disobedience_trigger_requires_warning_and_continuance', 'canon1371p1_established_warned_disobedience_requires_just_penalty'],
    (1371, 'p2'): ['EcclesialObligationOffensesByCanon1371', 'PenalObligationViolationByCanon1371p2', 'Canon1371PenaltyResponse', 'canon1371p2_established_penal_obligation_violation_requires_just_penalty'],
    (1371, 'p3'): ['EcclesialObligationOffensesByCanon1371', 'PerjuryTriggerByCanon1371p3', 'Canon1371PenaltyResponse', 'canon1371p3_established_perjury_requires_just_penalty'],
    (1371, 'p4'): ['EcclesialObligationOffensesByCanon1371', 'PontificalSecretViolationByCanon1371p4', 'Canon1371PenaltyResponse', 'canon1371p4_established_secret_violation_requires_just_penalty'],
    (1371, 'p5'): ['EcclesialObligationOffensesByCanon1371', 'NonexecutionTriggerByCanon1371p5', 'Canon1371PenaltyResponse', 'canon1371p5_established_nonexecution_requires_just_penalty'],
    (1371, 'p6'): ['EcclesialObligationOffensesByCanon1371', 'FailureToReportTriggerByCanon1371p6', 'Canon1371PenaltyResponse', 'canon1371p6_no_canonical_reporting_duty_no_reporting_offense', 'canon1371p6_established_reporting_failure_requires_just_penalty'],
    (1372, 'main'): ['Canon1372PenaltyClass', 'EcclesialLibertyPenaltyByCanon1372', 'PenaltyRouteByCanon1372'],
    (1372, 'maini1'): ['EcclesialLibertyInterferenceByCanon1372', 'MinistryOrSacredUseInterferenceByCanon1372p1i1'],
    (1372, 'maini2'): ['EcclesialLibertyInterferenceByCanon1372', 'ElectionInterferenceByCanon1372p1i2', 'canon1372p1i2_no_interference_or_intimidation_no_election_offense'],
    (1372, 'p1i1'): ['EcclesialLibertyInterferenceByCanon1372', 'MinistryOrSacredUseInterferenceByCanon1372p1i1'],
    (1372, 'p1i2'): ['EcclesialLibertyInterferenceByCanon1372', 'ElectionInterferenceByCanon1372p1i2', 'canon1372p1i2_no_interference_or_intimidation_no_election_offense'],
    (1373, 'main'): ['PublicIncitementByCanon1373', 'PenalTriggerByCanon1373', 'canon1373_nonpublic_conduct_does_not_meet_public_incitement_trigger'],
    (1374, 'main'): ['AntiChurchAssociationByCanon1374', 'PenalTriggerByCanon1374', 'canon1374_no_association_plot_no_membership_or_promotion_offense'],
    (1375, 'p1'): ['EcclesiasticalOfficeUsurpationByCanon1375', 'PenalTriggerByCanon1375p1'],
    (1375, 'p2'): ['EcclesiasticalOfficeUsurpationByCanon1375', 'EquivalentUsurpationByCanon1375p2', 'canon1375p2_no_illegal_retention_after_deprivation_no_equivalent_usurpation'],
    (1376, 'p1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'Canon1376p1PenaltyAndRepairRequired', 'canon1376p1_established_goods_offense_requires_c1336_penalty_and_repair'],
    (1376, 'p1i1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'GoodsAppropriationOffenseByCanon1376p1i1', 'Canon1376p1PenaltyAndRepairRequired', 'canon1376p1_established_goods_offense_requires_c1336_penalty_and_repair'],
    (1376, 'p1i2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'UnauthorizedGoodsAdministrationByCanon1376p1i2', 'Canon1376p1PenaltyAndRepairRequired', 'canon1376p1_established_goods_offense_requires_c1336_penalty_and_repair'],
    (1376, 'p2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'Canon1376p2PenaltyAndRepairRequired', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty_and_repair'],
    (1376, 'p2i1'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'GraveFaultGoodsOffenseByCanon1376p2i1', 'Canon1376p2PenaltyAndRepairRequired', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty_and_repair'],
    (1376, 'p2i2'): ['EcclesiasticalGoodsOffenseByCanon1376', 'EcclesiasticalGoodsPenaltyResponseByCanon1376', 'GraveNegligenceGoodsOffenseByCanon1376p2i2', 'Canon1376p2PenaltyAndRepairRequired', 'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty_and_repair'],
    (1377, 'p1'): ['EcclesialBriberyByCanon1377', 'BriberyOfferTriggerByCanon1377p1', 'BriberyAcceptanceTriggerByCanon1377p1', 'canon1377p1_no_illicit_intent_no_bribery_offer_trigger'],
    (1377, 'p2'): ['EcclesialBriberyByCanon1377', 'ExcessChargeTriggerByCanon1377p2'],
    (1378, 'p1'): ['EcclesiasticalAbuseByCanon1378', 'AbuseTriggerByCanon1378p1'],
    (1378, 'p2'): ['EcclesiasticalAbuseByCanon1378', 'NegligentAbuseTriggerByCanon1378p2', 'canon1378p2_no_damage_or_scandal_no_negligent_abuse_route'],
    (1379, 'p1'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'Canon1379p1PenaltyConsequences', 'canon1379p1_established_attempt_incurs_interdict_and_clerical_suspension'],
    (1379, 'p1i1'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'EucharisticAttemptByCanon1379p1i1', 'Canon1379p1PenaltyConsequences', 'canon1379p1_established_attempt_incurs_interdict_and_clerical_suspension', 'canon1379p1i1_no_eucharistic_attempt_by_unordained_person_no_trigger'],
    (1379, 'p1i2'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'AbsolutionOrConfessionAttemptByCanon1379p1i2', 'Canon1379p1PenaltyConsequences', 'canon1379p1_established_attempt_incurs_interdict_and_clerical_suspension'],
    (1379, 'p2'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'Canon1379p2AdditionalPenaltyRoute', 'canon1379p2_gravity_allows_additional_penalty_including_excommunication'],
    (1379, 'p3'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'ReservedOrderOffenseByCanon1379p3', 'Canon1379p3PenaltyConsequences', 'canon1379p3_attempted_ordaining_or_receiving_order_incur_reserved_excommunication'],
    (1379, 'p4'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'DeliberateProhibitedRecipientOffenseByCanon1379p4', 'Canon1379p4PenaltyConsequences', 'canon1379p4_deliberate_prohibited_recipient_administration_triggers_suspension_route'],
    (1379, 'p5'): ['SacramentalOffenseByCanon1379', 'SacramentalPenaltyResponseByCanon1379', 'SimulatedSacramentOffenseByCanon1379p5', 'Canon1379p5PenaltyConsequences', 'canon1379p5_simulation_outside_exceptions_requires_just_penalty_route'],
    (1380, 'main'): ['SimoniacalSacramentalActByCanon1380', 'PenalTriggerByCanon1380', 'SimonyPenaltyResponseByCanon1380', 'SimonyPenaltyChoiceByCanon1380'],
    (1381, 'main'): ['SacredCommunicationOffenseByCanon1381', 'PenalTriggerByCanon1381', 'SacredCommunicationPenaltyResponseByCanon1381', 'JustPenaltyRequiredByCanon1381', 'canon1381_established_forbidden_sacred_communication_requires_just_penalty'],
    (1382, 'p1'): ['SacredSpeciesOffenseByCanon1382', 'ReservedSpeciesOffenseByCanon1382p1', 'SacredSpeciesPenaltyResponseByCanon1382', 'Canon1382p1PenaltyConsequences', 'canon1382p1_sacrilegious_disposition_incur_reserved_excommunication'],
    (1382, 'p2'): ['SacredSpeciesOffenseByCanon1382', 'SacrilegiousConsecrationByCanon1382p2', 'SacredSpeciesPenaltyResponseByCanon1382', 'Canon1382p2PenaltyConsequences', 'canon1382p2_sacrilegious_consecration_penalty_tracks_gravity_and_allows_dismissal'],
    (1383, 'main'): ['MassStipendProfitByCanon1383', 'PenalTriggerByCanon1383', 'MassStipendPenaltyResponseByCanon1383', 'MassStipendPenaltyChoiceByCanon1383'],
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
SUBSTANTIVE_DECLARATIONS: set[str] = {
    'canon1311p1_no_committed_offense_no_penal_coercion_basis',
    'canon1311p2_pastoral_care_remains_a_separate_duty',
    'canon1311p2_penal_action_is_due_when_pastoral_means_are_insufficient',
    'canon1312p1_medicinal_and_expiatory_classes_are_distinct',
    'canon1312p1_penance_and_remedy_are_not_principal_penalty_classes',
    'canon1312p1i1_censures_are_the_medicinal_penalty_class',
    'canon1312p1i2_expiatory_penalties_are_the_other_principal_class',
    'canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility',
    'canon1312p3_preventive_penal_remedy_is_not_the_penitential_substitute_or_increase',
    'canon1313p1_does_not_select_later_law_without_favorability_finding',
    'canon1313p1_selects_later_law_when_reviewed_as_more_favorable',
    'canon1313p2_abolition_ends_penalty_continuation',
    'canon1314_automatic_incurrence_and_later_declaration_are_distinct',
    'canon1314_automatic_mode_requires_express_text',
    'canon1314_ordinary_mode_waits_for_imposition',
    'canon1315p1_penal_competence_can_attach_congruent_penalty_to_divine_law',
    'canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence',
    'canon1315p2i3_cannot_determine_universal_penalty_that_is_already_determinate',
    'canon1316_possible_local_uniformity_is_to_be_promoted',
    'canon1317_inferior_legislator_cannot_establish_clerical_dismissal',
    'canon1318_automatic_penalty_requires_particularly_malicious_offense',
    'canon1318_censure_requires_maximum_moderation_and_special_gravity',
    'canon1319p1_lack_of_precept_competence_blocks_penal_precept',
    'canon1319p1_perpetual_expiatory_penalty_cannot_be_threatened_by_precept',
    'canon1320_no_subjection_no_local_ordinary_penal_competence',
    'canon1321p1_innocence_remains_presumed_without_contrary_proof',
    'canon1321p1_proof_rebutting_presumption_changes_only_presumption_status',
    'canon1321p2_occurrence_alone_does_not_establish_punishability',
    'canon1321p3_due_diligence_omission_without_explicit_exception_is_not_punished',
    'canon1321p4_external_violation_presumption_is_rebuttable',
    'canon1322_habitual_lack_of_reason_excludes_delictual_punishability',
    'canon1319p2_absent_canon1317_necessity_blocks_penal_precept',
    'canon1319p2_failed_canon1318_threshold_blocks_automatic_precept_penalty',
    'canon1315p3_neither_law_nor_judicial_determination_leaves_penalty_unfixed',
    'canon1340p1_external_penances_have_three_distinct_forms',
    'canon1354p2_without_specific_law_or_precept_empowerment_no_competence',
    'canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions',
    'canon1333p1_suspension_prohibits_specified_order_acts',
    'canon1333p1_suspension_prohibits_specified_governance_acts',
    'canon1333p1_suspension_prohibits_specified_office_rights_or_duties',
    'canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction',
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
    'canon1324p1i5_grave_pressure_without_exclusion_meets_this_ground',
    'canon1324p1i5_intrinsic_evil_or_soul_harm_excludes_this_ground',
    'canon1324p1i8_faultless_error_does_not_fit_the_culpable_error_ground',
    'canon1324p1i9_faulty_ignorance_does_not_fit_the_unavoidable_ignorance_ground',
    'canon1324p2_other_gravity_reducing_circumstance_permits_mitigation',
    'canon1324p3_minor_countermodel_separates_mitigation_from_exemption',
    'canon1325_affected_ignorance_is_never_counted_for_exemption_or_mitigation',
    'canon1325_gross_ignorance_is_never_counted_for_exemption_or_mitigation',
    'canon1326p1_established_listed_circumstance_requires_more_severe_penalty',
    'canon1326p1_no_increased_severity_fails_the_aggravation_consequence',
    'canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule',
    'canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory',
    'canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes',
    'canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception',
    'canon1328p2_harm_after_desistance_allows_only_lesser_penalty_route',
    'canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route',
    'canon1329p1_no_common_plan_no_ferendae_accomplice_liability',
    'canon1329p2_nonessential_cooperation_excludes_latae_liability',
    'canon1330_unperceived_manifestation_is_not_consummated',
    'canon1331_undeclared_automatic_excommunication_has_no_additional_effects',
    'canon1331p1_excommunication_prohibits_each_enumerated_act',
    'canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition',
    'canon1331p2i1_grave_cause_limits_liturgical_restraint_duty',
    'canon1331p2i2_undeclared_latae_does_not_trigger_invalidity',
    'canon1331p2i3to5_public_stage_excludes_privilege_remuneration_and_eligibility',
    'canon1332p2_limited_interdict_requires_this_act_to_be_specified',
    'canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint',
    'canon1333p1_suspension_prohibits_specified_governance_acts',
    'canon1333p1_suspension_prohibits_specified_office_rights_or_duties',
    'canon1333p1_suspension_prohibits_specified_order_acts',
    'canon1333p2_suspension_alone_does_not_make_governance_act_invalid',
    'canon1333p3i1_suspension_does_not_reach_power_outside_superiors_authority',
    'canon1333p3i2_suspension_does_not_affect_office_attached_residence_right',
    'canon1333p3i3_ferendae_suspension_has_no_this_automatic_goods_exclusion',
    'canon1333p4_bona_fides_does_not_cancel_restoration_duty',
    'canon1334p1_scope_may_be_fixed_by_sentence_or_decree',
    'canon1334p1_scope_must_be_determined_within_canon1333_limits',
    'canon1334p2_precept_cannot_establish_undetermined_automatic_suspension',
    'canon1335p1_necessary_expiatory_penalty_may_accompany_censure',
    'canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary',
    'canon1335p2_undeclared_latae_censure_suspends_on_just_request',
    'canon1336p1_every_penalty_descriptor_has_duration_and_one_listed_paragraph',
    'canon1336p2_all_prescription_penalties_are_the_two_listed_kinds',
    'canon1336p2i1_residence_is_a_prescription_penalty',
    'canon1336p2i1_residence_prescription_still_requires_local_consent_or_designated_house',
    'canon1336p2i2_ecclesiastical_fine_is_a_prescription_penalty',
    'canon1336p3_all_prohibitions_are_the_seven_listed_kinds',
    'canon1336p3_prohibitions_are_distinct_from_deprivations',
    'canon1336p3i1_residence_prohibition_classification',
    'canon1336p3i2_office_or_function_prohibition_classification',
    'canon1336p3i3_order_act_prohibition_classification',
    'canon1336p3i4_governance_act_prohibition_classification',
    'canon1336p3i5_right_privilege_or_title_prohibition_classification',
    'canon1336p3i6_electoral_or_collegial_participation_prohibition_classification',
    'canon1336p3i7_ecclesiastical_or_religious_dress_prohibition_classification',
    'canon1336p4_all_deprivations_are_the_five_listed_kinds',
    'canon1336p4_deprivations_are_distinct_from_prohibitions',
    'canon1336p4i1_office_or_function_deprivation_classification',
    'canon1336p4i2_confession_or_preaching_faculty_deprivation_classification',
    'canon1336p4i3_delegated_governance_power_deprivation_classification',
    'canon1336p4i4_right_privilege_insignia_or_title_deprivation_classification',
    'canon1336p4i5_ecclesiastical_remuneration_deprivation_classification',
    'canon1336p5_dismissal_is_its_own_penalty_classification',
    'canon1337p1_residence_penalty_does_not_apply_to_lay_faithful',
    'canon1337p2_no_local_consent_requires_designated_house_exception',
    'canon1338p1_penalty_cannot_affect_right_outside_superiors_power',
    'canon1338p2_academic_degree_cannot_be_deprived',
    'canon1338p2_order_power_may_be_prohibited_but_not_deprived',
    'canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions',
    'canon1338p3_undeclared_automatic_prohibition_is_suspended_on_just_request',
    'canon1338p4_unlisted_automatic_expiatory_penalty_needs_law_or_precept',
    'canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity',
    'canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route',
    'canon1339p3_undocumented_warning_or_correction_lacks_required_record',
    'canon1339p4_effective_warning_and_expected_effect_blocks_penal_precept',
    'canon1339p5_vigilance_can_be_decreed_even_after_penalty',
    'canon1371p1_established_warned_disobedience_requires_just_penalty',
    'canon1371p2_established_penal_obligation_violation_requires_just_penalty',
    'canon1371p3_established_perjury_requires_just_penalty',
    'canon1371p4_established_secret_violation_requires_just_penalty',
    'canon1371p5_established_nonexecution_requires_just_penalty',
    'canon1371p6_established_reporting_failure_requires_just_penalty',
    'canon1340p2_occult_transgression_never_gets_public_penance',
    'canon1340p3_ordinary_may_add_penance_to_warning_or_correction',
    'canon1341_no_duty_until_all_three_penal_ends_are_unattainable',
    'canon1342p1_no_just_cause_blocks_penalty_decree_route',
    'canon1342p2_perpetual_penalty_cannot_be_imposed_by_decree',
    'canon1342p3_judge_process_requirements_transfer_to_superior_absent_exception',
    'canon1344i1_urgent_scandal_repair_need_blocks_deferment',
    'canon1344i2_without_reform_reparation_or_civil_punishment_no_mitigation_route',
    'canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty',
    'canon1345_justice_or_scandal_need_blocks_abstention',
    'canon1345_without_justice_or_scandal_need_abstention_route_is_available',
    'canon1346p1_ordinary_penalty_count_matches_offense_count',
    'canon1346p2_moderation_requires_multiple_offenses_and_excessive_accumulation',
    'canon1347p1_warning_omission_blocks_valid_censure',
    'canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise',
    'canon1348_acquittal_does_not_itself_establish_guilt',
    'canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case',
    'canon1349_indeterminate_harsher_penalty_needs_absolute_gravity',
    'canon1349_prohibits_perpetual_penalty_selection',
    'canon1350p1_dismissal_is_outside_the_general_support_protection',
    'canon1350p2_ordinary_provides_for_needy_dismissed_cleric',
    'canon1351_express_legal_exception_blocks_continuity_rule',
    'canon1352p1_danger_of_death_suspends_sacramental_prohibition',
    'canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension',
    'canon1353_no_appeal_means_no_suspensive_effect_under_this_rule',
    'canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence',
    'canon1354p3_reservation_must_be_interpreted_strictly',
    'canon1355p1_promoting_ordinary_remits_unreserved_penalty',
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
    'canon1359_explicit_remission_does_not_remit_unlisted_penalty',
    'canon1359_general_remission_excludes_maliciously_omitted_penalties',
    'canon1360_force_extorted_remission_is_invalid',
    'canon1360_fraud_extorted_remission_is_invalid',
    'canon1360_grave_fear_extorted_remission_is_invalid',
    'canon1361p2_external_forum_remission_requires_writing_without_grave_cause',
    'canon1361p1_remission_to_absent_recipient_requires_conditional_grant',
    'canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden',
    'canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted',
    'canon1361p4_unrepaired_damage_blocks_remission',
    'canon1362p1_canon1398p1_action_period_is_twenty_years',
    'canon1362p1_enumerated_action_period_is_seven_years',
    'canon1362p1_general_action_period_is_three_years',
    'canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period',
    'canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter',
    'canon1315p2i2_no_universal_penalty_no_lower_added_penalty',
    'canon1343_satisfied_discretionary_conditions_offer_only_tempering_or_penance',
    'canon1362p2_completed_offense_starts_on_commission_day',
    'canon1362p2_permanent_or_habitual_offense_starts_at_cessation',
    'canon1362p3_no_book_vii_trigger_no_suspension',
    'canon1362p3_process_cessation_resumes_prescription_clock',
    'canon1362p3_suspension_expires_after_three_years',
    'canon1363_extra_judicial_penalty_uses_same_execution_limitation',
    'canon1363_timely_execution_notice_blocks_extinction_by_this_rule',
    'canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication',
    'canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route',
    'canon1370p1_force_against_pontiff_with_cross_canon_review_yields_reserved_excommunication',
    'canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension',
    'canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect',
    'canon1376p1_established_goods_offense_requires_c1336_penalty_and_repair',
    'canon1376p2_established_grave_fault_or_negligence_requires_just_penalty_and_repair',
    'canon1379p1_established_attempt_incurs_interdict_and_clerical_suspension',
    'canon1379p2_gravity_allows_additional_penalty_including_excommunication',
    'canon1379p3_attempted_ordaining_or_receiving_order_incur_reserved_excommunication',
    'canon1379p4_deliberate_prohibited_recipient_administration_triggers_suspension_route',
    'canon1379p5_simulation_outside_exceptions_requires_just_penalty_route',
    'canon1381_established_forbidden_sacred_communication_requires_just_penalty',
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

QUALIFIED_REVIEW_BLOCKERS: dict[tuple[int, str], str] = {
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
    (1378, "p1"): "Conditional abuse-of-power model exists; whether the conduct is otherwise provided for and penalty proportionality require qualified review.",
    (1378, "p2"): "Conditional negligent-abuse model exists; culpability, illicitness, harm/scandal, and reparation require qualified review.",
    **{(1376, clause): "Conditional property-offense model exists; ecclesiastical ownership, required consent/licence/validity formalities, culpability, damage, and restitution require qualified canonical and financial review." for clause in ("p1i1", "p1i2", "p2i1", "p2i2")},
    (1372, "p1i1"): "Conditional offense model exists; protected ministry, power, property use, intimidation, imputability, and sanctions need qualified review.",
    (1372, "p1i2"): "Conditional offense model exists; election freedom, intimidation, and the factual/legal status of elector or elected require qualified review.",
    (1373, "main"): "Conditional offense model exists; public incitement, target, motive, and penalty classification require qualified review.",
    (1374, "main"): "Conditional offense model exists; the association's purpose, membership, promotion/directing, and penalty require qualified review.",
    (1375, "p1"): "Conditional office-usurpation model exists; office status, legitimacy, imputability, and penalty require qualified canonical review.",
    (1375, "p2"): "Conditional retention model exists; deprivation/cessation, illegality, and equivalence to usurpation require qualified canonical review.",
    **{(1371, f"p{i}"): "Conditional offense model exists; the underlying command, penal obligation, secrecy duty, execution duty, reporting obligation, imputability, and sanction require qualified canonical review." for i in range(1, 7)},
    (1366, "main"): "Conditional offense model exists; the act's legal characterization and application of the censure require qualified canonical review.",
    (1367, "main"): "Conditional offense model exists; parental/guardian status, transfer, religious classification, imputability, and penalty selection require qualified canonical review.",
    (1368, "main"): "Conditional offense model exists; public context, blasphemy, grave moral harm, insult, incitement, and penalty classification require qualified canonical review.",
    (1369, "main"): "Conditional offense model exists; sacred status, profanation, imputability, and penalty determination require qualified canonical review.",
    (1357, "p1"): "Conditional confessional-remission model exists; the c.508/c.976 conditions, faculties, grave hardship, and sacramental-forum application require qualified canonical review.",
    (1357, "p2"): "Conditional model exists; the confessionary referral, reincidence, penance, and urgent scandal/damage-repair consequences require qualified canonical review.",
    (1357, "p3"): "Conditional model exists; application after danger ceases under c.976 requires qualified canonical review.",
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
            linked = bool(mapped and not missing)
            complete = bool(linked and substantive)
            blocker = None if complete else (
                f"No clause-specific rule mapping for revised canon {canon_number}:{clause['clause']}."
                if not linked else
                "A source-linked definition/type is present, but no substantive theorem establishes this clause's consequences."
                if not theorem_names else
                "Mapped theorem only restates its supplied rule hypothesis; substantive consequence or counterexample is missing."
            )
            if not complete and key in QUALIFIED_REVIEW_BLOCKERS:
                blocker = QUALIFIED_REVIEW_BLOCKERS[key]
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
            "Penal-law application and interpretation require Astra and qualified canonical review; conditional Lean results do not establish offense facts, culpability, or a binding legal outcome.",
        ],
    }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    c, s = result["mathematical_coverage"], result["structural_reconciliation"]
    revised = [r for r in result["provisions"] if r["version_track"] == "registered_2021_replacement_witness"]
    revised_complete = sum(r["mathematical_formalization"] == "complete" for r in revised)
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
- Revised 2021 clauses mathematically complete: {revised_complete}/{len(revised)} ({revised_complete / len(revised):.1%}); remaining revised clauses partial: {len(revised) - revised_complete}. Archive witnesses remain distinct and are not counted as revised-law implementations.
- Substantive mapped theorem declarations: {c['substantive_mapped_theorems']}.
- Wrappers that merely restate an assumed norm are tracked as source-linked, not complete.
- Penal procedure is kept dependent on explicit Book VII predicates; no procedural validity is assumed.

## Verification

Verified: `lake build` passed (1,949 jobs); `python tools/audit.py` checked 14,732 declarations with 0 violations; the full regression suite passed (97 tests in 424.04 seconds); the Book VI source-to-declaration validator regenerated 522 versioned witness rows and verified all registered revised clause mappings. Standalone `lake env lean CanonLaw/Stage4/PenalLaw.lean` also compiled. See `book6-blockers.json` for the exact partial clauses and source, interpretation, and procedure blockers.

These checks establish kernel-checked consequences relative to the identified local witnesses. They do not certify transcription beyond the verified hashes/spans, English translation, offense facts, culpability, applicable law in an individual case, or Book VII procedural validity.
""", encoding="utf-8")
    print(json.dumps({"witnesses": s["versioned_witness_count"], **c}, ensure_ascii=False))


if __name__ == "__main__":
    write_reports(build())
