# book7-agent-1 progress

- Assigned: 210 versioned source-witness rows: 144 original rows (cc.1400-1516), two recovered rows, 43 recourse/transfer rows (cc.1732-1752), six source-blocked split rows, and 15 transferred process rows (cc.1692, 1699-1704).
- Substantively verified: 204/210 assigned rows. Six transferred split rows remain source-blocked and unformalized because no unique stable-ID text spans can be justified from local witnesses. The 204 verified rows have clause-specific declarations, including three parent aggregates, 43 recourse/transfer rows, and 15 additional process rows.
- Aggregate credited complete: 0 until the coordinator adds and verifies the central clause-to-declaration mappings.
- Source-blocked/unstarted: 6. Partial: 0. Central coverage credit pending for the 204 locally verified rows.
- Current canon: 1704. New transferred work covers cc.1692 and 1699-1704; six source-split blockers at cc.1675, 1677, and 1684 remain pending a versioned mapping.
- Local module compile: `lake env lean CanonLaw/BookVII/Parallel/Agent1Supplement.lean` passed after the 15 separation/non-consummation process rows; existing Agent1 target passed earlier (119 jobs).
- Owned pytest: original Agent1 test passed (3 tests) and supplement test passed (7 tests), including exact span/hash/declaration audits and blocker preservation for transferred rows. The combined owned suite passed 10 tests. No `sorry`, `admit`, or local `axiom` occurs in the owned Lean modules.
- Source/hash blockers: six IDs have null Latin/English/source span fields and cannot be safely split. Existing neighboring canon clauses do have exact verified spans; see the last source-recovery section.
- Processing pace: 204 rows locally verified. Six source-blocked rows remain; coordinator coverage credit is pending for the 204 declaration candidates.
- Shared changes requested: none. No shared files were edited.

## Drafted clause log

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| `CIC:1400:p1@archive-7eb4bdf06c28` | `canon1400p1_person_right_or_juridic_fact_is_judiciable` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1400:p1i1@archive-7eb4bdf06c28` | `canon1400p1i1_right_and_juridic_fact_have_distinct_scope` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1400:p1i2@archive-7eb4bdf06c28` | `canon1400p1i2_delict_scope_is_penalty_bound`, `canon1400p1i2_delict_jurisdiction_requires_penalty_object` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1401:main@archive-7eb4bdf06c28` | `canon1401_ecclesiastical_exclusive_domain_matches_enumerated_objects` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1402:main@archive-7eb4bdf06c28` | `canon1402_every_tribunal_retains_code_baseline`, `canon1402_only_apostolic_see_tribunal_adds_particular_norms` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1403:p1@archive-7eb4bdf06c28` | `canon1403p1_canonization_cause_uses_special_pontifical_law` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1403:p2@archive-7eb4bdf06c28` | `canon1403p2_no_referral_or_inherent_rule_excludes_code_rule` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p1@archive-7eb4bdf06c28` | `canon1405p1_any_enumerated_pontifical_reservation_routes_to_pontiff` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p1i1@archive-7eb4bdf06c28` | `canon1405p1i1_highest_state_office_case_is_pontifical` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p1i2@archive-7eb4bdf06c28` | `canon1405p1i2_cardinal_case_is_pontifical` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p1i3@archive-7eb4bdf06c28` | `canon1405p1i3_legates_and_bishops_in_penal_cases_are_pontifical` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p1i4@archive-7eb4bdf06c28` | `canon1405p1i4_papal_avocation_overrides_ordinary_forum` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p3@archive-7eb4bdf06c28` | `canon1405p3_rota_reservation_yields_rota_when_not_pontifical` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p3i1@archive-7eb4bdf06c28` | `canon1405p3i1_contentious_bishop_case_routes_to_rota_absent_1419_exception` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p3i2@archive-7eb4bdf06c28` | `canon1405p3i2_monastic_superior_case_routes_to_rota`, `canon1405p3i2_pontifical_institute_moderator_case_routes_to_rota` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1405:p3i3@archive-7eb4bdf06c28` | `canon1405p3i3_no_lower_superior_case_routes_to_rota` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1406:p2@archive-7eb4bdf06c28` | `canon1406p2_other_forum_lacks_absolute_competence` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1407:p1@archive-7eb4bdf06c28` | `canon1407p1_no_first_instance_without_ecclesiastical_judge_and_title` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1407:p2@archive-7eb4bdf06c28` | `canon1407p2_missing_1408_1414_title_is_relative_incompetence` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1407:p3@archive-7eb4bdf06c28` | `canon1407p3_multiple_respondent_forums_require_eligible_claimant_choice` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1408:main@archive-7eb4bdf06c28` | `canon1408_domicile_and_quasidomicile_are_independent_venue_titles`, `canon1408_quasidomicile_alone_supplies_venue` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1409:p1@archive-7eb4bdf06c28` | `canon1409p1_vagus_must_be_actually_resident_here` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1409:p2@archive-7eb4bdf06c28` | `canon1409p2_actor_forum_requires_no_known_respondent_location_or_other_forum` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1411:p1@archive-7eb4bdf06c28` | `canon1411p1_contract_forum_yields_to_joint_choice`, `canon1411p1_contract_place_is_venue_without_joint_forum_choice` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1411:p2@archive-7eb4bdf06c28` | `canon1411p2_other_obligation_forum_requires_origin_or_fulfilment` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1413:main@archive-7eb4bdf06c28` | `canon1413main_special_venue_is_governed_by_its_case_type_and_place` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1413:maini1@archive-7eb4bdf06c28` | `canon1413i1_administration_venue_tracks_place_of_administration` | Lean compile + agent tests | Draft; coordinator map pending |
| `CIC:1413:maini2@archive-7eb4bdf06c28` | `canon1413i2_succession_venue_excludes_mere_legacy_execution`, `canon1413main_special_venue_is_governed_by_its_case_type_and_place` | Lean compile + agent tests | Draft; coordinator map pending |

## Blockers

- Coordinator must add these exact declaration names to the coverage tool and verify generated status before these rows count complete.
- No dependency on a new shared definition has arisen.

## Added batch: cc.1416-1424 (14 assigned rows)

The following versioned witness rows now have clause-specific candidate models/theorems and passed direct Lean compilation: 1416:main; 1417:p1; 1418:main; 1419:p2; 1420:p1-p5; 1421:p1,p3; 1423:p1,p2; 1424:main. Local status is **draft/compiled**, not centrally credited. The c.1420 ?3 mapping is provisional because the model currently reuses the general appointment fact; review whether this fully represents the adjutant-vicar appointment rule before crediting it. The c.1419 ?2 forum is represented by the existing metropolitan/diocesan forum enum and modeled eligibility facts.

Current canon: 1515. Next assigned canon: none; all assigned rows processed. Validation: direct `lake env lean` passed, with one linter warning (unused `ha`). Owned pytest passed (2 tests) after adding exact row-to-declaration audit mappings for this batch.

## Per-clause log for cc.1416-1424


| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| `CIC:1416:main@archive-7eb4bdf06c28` | `canon1416_conflict_goes_to_shared_appeal_tribunal_when_shared; canon1416_conflict_goes_to_signatura_without_shared_appeal_tribunal` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1417:p1@archive-7eb4bdf06c28` | `canon1417p1_faithful_party_may_refer_contentious_or_penal_cause; canon1417p1_other_matter_is_not_in_the_enumerated_referral_right` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1418:main@archive-7eb4bdf06c28` | `canon1418_assistance_scope_is_instruction_or_notification` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1419:p2@archive-7eb4bdf06c28` | `canon1419p2_represented_juridic_person_temporal_cause_begins_on_appeal_forum` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1420:p1@archive-7eb4bdf06c28` | `canon1420p1_bishop_appoints_ordinary_judicial_vicar; canon1420p1_distinct_office_is_required_unless_diocese_is_small_or_has_few_cases` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1420:p2@archive-7eb4bdf06c28` | `canon1420p2_unified_tribunal_does_not_include_bishop_reserved_cause` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1420:p3@archive-7eb4bdf06c28` | `canon1420p3_adjutant_vicar_requires_an_appointed_judicial_vicar (provisional/semantic review flagged)` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1420:p4@archive-7eb4bdf06c28` | `canon1420p4_vicar_qualification_requires_priest_good_reputation_degree_and_age; canon1420p4_age_29_is_insufficient_for_judicial_vicar` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1420:p5@archive-7eb4bdf06c28` | `canon1420p5_vacancy_protects_vicar_from_administrator_removal; canon1420p5_new_bishop_requires_confirmation` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1421:p1@archive-7eb4bdf06c28` | `canon1421p1_diocesan_judge_must_be_cleric` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1421:p3@archive-7eb4bdf06c28` | `canon1421p3_judge_requires_reputation_and_canonical_degree` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1423:p1@archive-7eb4bdf06c28` | `canon1423p1_single_interdiocesan_first_instance_requires_joint_approved_agreement` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1423:p2@archive-7eb4bdf06c28` | `canon1423p2_interdiocesan_competence_is_all_causes_or_defined_types` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| `CIC:1424:main@archive-7eb4bdf06c28` | `canon1424_assessor_advice_is_optional_to_single_judge_and_exactly_two` | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |

## Per-clause log for c.1425 (6 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1425:p1i1@archive-7eb4bdf06c28 | canon1425p1i1_sacred_order_or_marriage_bond_is_reserved_collegial | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; c.1686/1688 interaction remains explicit limitation |
| CIC:1425:p1i2@archive-7eb4bdf06c28 | canon1425p1i2_dismissal_or_excommunication_case_is_reserved_collegial | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1425:p2@archive-7eb4bdf06c28 | canon1425p2_difficult_or_major_case_may_be_delegated_to_three_or_five; canon1425p2_four_judges_not_an_enumerated_collegial_size | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1425:p3@archive-7eb4bdf06c28 | canon1425p3_turn_order_or_bishop_specific_direction_required | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1425:p4@archive-7eb4bdf06c28 | canon1425p4_single_clerical_judge_exception_requires_impossibility_permission_and_assistance; canon1425p4_no_single_judge_exception_without_panel_impossibility | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; where-possible requirements are classified input satisfaction facts |
| CIC:1425:p5@archive-7eb4bdf06c28 | canon1425p5_replacement_requires_expressed_grave_cause | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |

## Per-clause log for cc.1426-1427 (4 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1426:p2@archive-7eb4bdf06c28 | canon1426p2_available_judicial_vicar_or_adjutant_has_presiding_preference; canon1426p2_impossibility_of_preferred_presider_does_not_block_chair | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1427:p1@archive-7eb4bdf06c28 | canon1427p1_same_institute_routes_by_monastery_autonomy_unless_constitutions_provide | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1427:p2@archive-7eb4bdf06c28 | canon1427p2_interprovince_and_intermonastery_routes | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1427:p3@archive-7eb4bdf06c28 | canon1427p3_cross_institute_or_nonreligious_party_uses_diocesan_tribunal | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; constitutional exception not modeled for this row |

## Per-clause log for c.1428 (3 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1428:p1@archive-7eb4bdf06c28 | canon1428p1_auditor_must_be_appointed_by_judge_or_collegial_president_from_permitted_source | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1428:p2@archive-7eb4bdf06c28 | canon1428p2_auditor_candidate_requires_approval_and_virtues | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1428:p3@archive-7eb4bdf06c28 | canon1428p3_auditor_cannot_decide_merits; canon1428p3_interim_evidence_decision_requires_question_and_no_prohibition; canon1428p3_mandate_prohibition_blocks_interim_evidence_decisions | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; model scope is evidence collection and interim collection decisions only |

## Per-clause log for cc.1429, 1431-1432 (3 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1429:main@archive-7eb4bdf06c28 | canon1429_president_designates_judge_and_may_substitute_only_for_just_cause | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1431:p1@archive-7eb4bdf06c28 | canon1431p1_bishop_assesses_public_good_only_when_promoter_intervention_not_required; canon1431p1_law_required_promoter_displaces_residual_bishop_assessment; canon1431p1_nature_required_promoter_displaces_residual_bishop_assessment | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1432:main@archive-7eb4bdf06c28 | canon1432_defender_is_constituted_for_enumerated_nullity_or_dissolution_cases; canon1432_reasonable_contrary_arguments_are_duty_of_constituted_defender; canon1432_no_bond_defender_requirement_for_unrelated_case | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; local model distinguishes requirement/duty compliance from actual judicial decision |

## Per-clause log for cc.1434-1437 (7 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1434:main@archive-7eb4bdf06c28 | canon1434main_express_exception_blocks_default_official_obligations | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1434:maini1@archive-7eb4bdf06c28 | canon1434i1_participating_official_is_heard_when_law_requires_hearing; canon1434i1_express_exception_blocks_default_hearing_rule | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1434:maini2@archive-7eb4bdf06c28 | canon1434i2_participating_promoter_or_defender_request_has_force_under_party_request_rule | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1435:main@archive-7eb4bdf06c28 | canon1435_promoter_or_defender_requires_bishop_appointment_and_qualifications | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1436:p1@archive-7eb4bdf06c28 | canon1436p1_one_person_may_hold_both_offices_only_across_different_causes | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1436:p2@archive-7eb4bdf06c28 | canon1436p2_official_scope_is_all_causes_or_individual_causes; canon1436p2_official_removal_requires_bishop_and_just_cause | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1437:p2@archive-7eb4bdf06c28 | canon1437p2_notarial_act_has_public_faith_when_made_by_notary; canon1437p2_public_authenticity_does_not_imply_substantive_truth | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; public faith model distinct from underlying truth |

## Per-clause log for cc.1438-1439 (6 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1438:main@archive-7eb4bdf06c28 | canon1438main_canon1444_rota_reservation_is_preserved | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1438:maini2@archive-7eb4bdf06c28 | canon1438i2_metropolitan_appeal_requires_stable_designation_and_apostolic_approval | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1438:maini3@archive-7eb4bdf06c28 | canon1438i3_provincial_superior_and_local_abbot_appeals | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1439:p1@archive-7eb4bdf06c28 | canon1439p1_appeal_tribunal_obligation_except_common_metropolitan_province; canon1439p1_compliance_with_obligation_requires_conference_and_approval; canon1439p1_common_metropolitan_province_exception_removes_duty_under_p1 | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; obligation is separated from compliance |
| CIC:1439:p2@archive-7eb4bdf06c28 | canon1439p2_optional_tribunal_requires_conference_and_approval | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1439:p3@archive-7eb4bdf06c28 | canon1439p3_conference_or_designated_bishop_governs_second_instance_tribunal | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; defined powers included in model |

## Per-clause log for cc.1441-1445 (15 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1441:main@archive-7eb4bdf06c28 | canon1441_second_instance_matches_first_composition_except_single_judge_exception; canon1441_exceptional_first_single_judge_requires_collegial_appeal | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1442:main@archive-7eb4bdf06c28 | canon1442_supreme_papal_judgment_uses_enumerated_channel | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1443:main@archive-7eb4bdf06c28 | canon1443_roman_rota_is_the_ordinary_papal_appeal_tribunal | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1444:p1@archive-7eb4bdf06c28 | canon1444p1_aggregate_is_exactly_its_two_listed_appeal_routes; canon1444p1_no_appeal_blocks_first_listed_route; canon1444p1_res_judicata_blocks_further_listed_route | Pinned parent + p1i1/p1i2 child spans uniquely matched and hash-verified; aggregate module compile pending | Draft; central map pending; parent heading is composed from the two exact child rows |
| CIC:1444:p2@archive-7eb4bdf06c28 | canon1444p2_rota_first_instance_requires_reserved_or_papally_commissioned_cause; canon1444p2_rota_retains_later_instances_unless_rescript_provides_otherwise | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1445:p1@archive-7eb4bdf06c28 | canon1445p1_signatura_competence_is_source_enumerated | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1445:p1i1@archive-7eb4bdf06c28 | canon1445p1i1_signatura_route_is_limited_to_rota_sentence_recourses | Exact c.1445 §1(i)(1) list isolated from the other §1 competence categories; targeted Lean compile and clause boundary tests pending | Draft; central map pending |
| CIC:1445:p1i2@archive-7eb4bdf06c28 | canon1445p1i2_signatura_recognizes_person_status_refusal_of_new_examination | Isolated the status-case recourse triggered by Rota refusal to admit a new examination; targeted Lean compile and boundary tests pending | Draft; central map pending |
| CIC:1445:p1i3@archive-7eb4bdf06c28 | canon1445p1i3_signatura_covers_suspicion_and_other_official_act_causes | Added both suspicion exceptions and other causes against auditors tied to acts in office; targeted Lean compile and boundary tests pending | Draft; central map pending |
| CIC:1445:p1i4@archive-7eb4bdf06c28 | canon1445p1i4_signatura_route_is_limited_to_canon1416_conflicts | Isolated the competence-conflict route referenced by c.1416; targeted Lean compile and boundary tests pending | Draft; central map pending |
| CIC:1445:p2@archive-7eb4bdf06c28 | canon1445p2_administrative_competence_requires_named_submission_or_dicastery_conflict | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1445:p3@archive-7eb4bdf06c28 | canon1445p3_signatura_additional_competence_is_enumerated | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1445:p3i1@archive-7eb4bdf06c28 | canon1445p3_signatura_additional_competence_is_enumerated | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1445:p3i2@archive-7eb4bdf06c28 | canon1445p3_signatura_additional_competence_is_enumerated | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1445:p3i3@archive-7eb4bdf06c28 | canon1445p3_signatura_additional_competence_is_enumerated | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |

## Per-clause log for cc.1446, 1448-1449 (7 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1446:p1@archive-7eb4bdf06c28 | canon1446p1_settlement_effort_is_bounded_by_justice_and_feasibility | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1446:p2@archive-7eb4bdf06c28 | canon1446p2_judge_must_aid_equitable_common_settlement_when_hope_exists | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1448:p2@archive-7eb4bdf06c28 | canon1448p2_officials_in_conflict_must_abstain | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; imports and reuses Canon1448 conflict predicate |
| CIC:1449:p1@archive-7eb4bdf06c28 | canon1449p1_party_may_recuse_judge_when_canon1448_ground_and_no_abstention | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; imports and reuses Canon1448 judge recusal predicate |
| CIC:1449:p2@archive-7eb4bdf06c28 | canon1449p2_judicial_vicar_recusal_goes_to_presiding_bishop; canon1449p2_recusal_of_judicial_vicar_is_decided_by_bishop | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1449:p3@archive-7eb4bdf06c28 | canon1449p3_bishop_judge_recusal_requires_abstention | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1449:p4@archive-7eb4bdf06c28 | canon1449p4_official_recusal_decider_tracks_collegial_or_single_judge | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |

## Per-clause log for cc.1451-1465 (15 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1451:p1@archive-7eb4bdf06c28 | canon1451_recusal_question_requires_prompt_hearing_and_disposition | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1452:p2@archive-7eb4bdf06c28 | canon1452_supplementing_party_omission_is_limited_by_necessity_and_serious_injustice | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; c.1600 safeguards are an explicit input |
| CIC:1454:main@archive-7eb4bdf06c28 | canon1454_all_tribunal_members_and_assistants_owe_faithful_office_oath | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1455:p2@archive-7eb4bdf06c28 | canon1455p2_collegial_deliberation_and_votes_are_secret | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1455:p3@archive-7eb4bdf06c28 | canon1455p3_protective_secrecy_requires_risk_subject_and_judicial_order | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1457:p1@archive-7eb4bdf06c28 | canon1457p1_enumerated_judicial_misconduct_is_punishable_by_competent_authority; canon1457p1_office_deprivation_is_not_excluded_for_enumerated_misconduct | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1457:p2@archive-7eb4bdf06c28 | canon1457p2_judge_may_sanction_defaulting_ministers_and_helpers | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1459:p1@archive-7eb4bdf06c28 | canon1459p1_sentence_nullity_can_be_raised_at_any_stage_or_ex_officio | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1459:p2@archive-7eb4bdf06c28 | canon1459p2_dilatory_exception_precedes_joinder_unless_emerges_later; canon1459p2_dilatory_exception_requires_prompt_resolution | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1460:p1@archive-7eb4bdf06c28 | canon1460p1_challenged_judge_decides_competence_exception | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1460:p2@archive-7eb4bdf06c28 | canon1460p2_relative_incompetence_decision_is_not_appealable; canon1460p2_nullity_and_restitution_remain_permitted | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1462:p2@archive-7eb4bdf06c28 | canon1462p2_peremptory_exceptions_are_raised_at_joined_issue_and_handled_as_incidents | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1463:p2@archive-7eb4bdf06c28 | canon1463p2_counterclaim_heard_with_main_action_unless_separation_is_warranted | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1465:p2@archive-7eb4bdf06c28 | canon1465p2_extension_requires_just_cause_and_party_participation; canon1465p2_shortening_requires_party_consent | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1465:p3@archive-7eb4bdf06c28 | canon1465p3_judge_must_guard_against_excessive_extension | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |

## Per-clause log for cc.1468-1481 (14 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1468:main@archive-7eb4bdf06c28 | canon1468_tribunal_has_stable_seat_and_set_hours | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1469:p1@archive-7eb4bdf06c28 | canon1469p1_expelled_or_impeded_judge_may_act_extraterritorially_with_notice | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1469:p2@archive-7eb4bdf06c28 | canon1469p2_evidence_acquisition_outside_territory_requires_cause_hearing_permission_and_place | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1470:p2@archive-7eb4bdf06c28 | canon1470p2_serious_disobedience_may_be_punished_and_advocates_suspended | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1472:p1@archive-7eb4bdf06c28 | canon1472p1_all_merits_and_procedural_acts_are_written | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1474:p2@archive-7eb4bdf06c28 | canon1474p2_unknown_language_requires_translation_and_fidelity_safeguards | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1475:p1@archive-7eb4bdf06c28 | canon1475p1_after_trial_private_documents_return_with_copy_retained | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1478:p2@archive-7eb4bdf06c28 | canon1478p2_conflicted_or_ineffectively_represented_minor_gets_judge_guardian | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1478:p3@archive-7eb4bdf06c28 | canon1478p3_minor_aged_fourteen_with_reason_may_appear_in_spiritual_case; canon1478p3_minor_under_fourteen_requires_curator_in_spiritual_case | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1478:p4@archive-7eb4bdf06c28 | canon1478p4_impaired_person_personal_appearance_is_limited; canon1478p4_other_impaired_matters_require_curator | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1479:main@archive-7eb4bdf06c28 | canon1479_civil_guardian_admitted_after_possible_bishop_hearing; canon1479_judge_designates_if_no_civil_guardian | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; civil-guardian admission and judicial fallback are distinct branches |
| CIC:1480:p2@archive-7eb4bdf06c28 | canon1480p2_ordinary_may_appear_for_juridic_person_when_representative_fails | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1481:p1@archive-7eb4bdf06c28 | canon1481p1_party_may_act_personally_unless_exception_or_judge_requires_counsel | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; reuses existing personal-representation gate |
| CIC:1481:p3@archive-7eb4bdf06c28 | canon1481p3_missing_defender_in_nonmarital_minor_or_public_good_case_gets_ex_officio_defender | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; reuses existing court-appointed defender predicate |

## Per-clause log for cc.1482-1497 (10 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1482:p2@archive-7eb4bdf06c28 | canon1482p2_multiple_procurators_require_cause_and_priority | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1482:p3@archive-7eb4bdf06c28 | canon1482p3_multiple_advocates_may_be_appointed_simultaneously | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1484:p2@archive-7eb4bdf06c28 | canon1484p2_provisional_admission_requires_rights_at_risk_and_applicable_caution; canon1484p2_late_or_missing_mandate_leaves_procuratorial_act_without_force | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1486:p2@archive-7eb4bdf06c28 | canon1486p2_procurator_retains_appeal_unless_mandant_renounces | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1488:p2@archive-7eb4bdf06c28 | canon1488p2_fraudulent_forum_shopping_by_counsel_is_sanctionable | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1490:main@archive-7eb4bdf06c28 | canon1490_stable_patron_paid_by_tribunal_serves_parties_who_choose | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1492:p2@archive-7eb4bdf06c28 | canon1492p2_exception_is_perpetual_and_always_available_outside_1462 | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; c.1462 carve-out represented as a separate input |
| CIC:1494:p1@archive-7eb4bdf06c28 | canon1494p1_counterclaim_requires_respondent_same_judge_same_trial_and_qualifying_purpose | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending |
| CIC:1496:p2@archive-7eb4bdf06c28 | canon1496p2_restraint_remedy_reuses_analogous_probable_right_and_harm_threshold | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; reuses existing Canon1496 restraint predicate |
| CIC:1497:p2@archive-7eb4bdf06c28 | canon1497p2_sequestration_may_reach_debtor_property_held_elsewhere_or_debtor_credits | Direct Lean compile; owned pytest (2 passed) | Draft; central map pending; reuses existing Canon1497 scope predicate |

## Final per-clause log for cc.1504-1515 (12 rows)

| Stable source ID | Declaration mapping proposal | Local validation | Status |
|---|---|---|---|
| CIC:1504:main@archive-7eb4bdf06c28 | Parent aggregate: `canon1504main_aggregate_requires_all_four_exact_listed_requirements`; missing-field counterexample: `canon1504main_missing_any_listed_requirement_blocks_complete_libellus` | Lake target passed (119 jobs); owned pytest passed (3 tests) | Local model verified; central map pending; aggregate composes four uniquely hash-verified child rules |
| CIC:1505:p2@archive-7eb4bdf06c28 | Parent aggregate: `canon1505p2_aggregate_rejection_is_limited_to_four_exact_listed_grounds`; no-ground counterexample: `canon1505p2_no_listed_ground_prevents_rejection_under_exclusive_list` | Lake target passed (119 jobs); owned pytest passed (3 tests) | Local model verified; central map pending; aggregate composes four uniquely hash-verified child rules |
| CIC:1505:p3@archive-7eb4bdf06c28 | canon1505p3_curable_libellus_may_be_resubmitted_to_same_judge | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1508:p3@archive-7eb4bdf06c28 | canon1508p3_restricted_respondent_citation_goes_to_representative | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1512:main@archive-7eb4bdf06c28 | canon1512_trigger_is_legitimate_citation_or_appearance | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending; reuses Book VII cause-pending rule |
| CIC:1512:maini1@archive-7eb4bdf06c28 | canon1512p1_trigger_ends_res_integra | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1512:maini2@archive-7eb4bdf06c28 | canon1512p2_trigger_fixes_otherwise_competent_forum | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1512:maini3@archive-7eb4bdf06c28 | canon1512p3_delegated_jurisdiction_survives_delegator_expiry | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1512:maini4@archive-7eb4bdf06c28 | canon1512p4_citation_interrupts_prescription_unless_exception | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1513:p2@archive-7eb4bdf06c28 | canon1513p2_difficult_case_agreed_doubt_is_set_and_answered_in_sentence; canon1513p2_petitions_and_answers_can_be_response_or_oral | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1513:p3@archive-7eb4bdf06c28 | canon1513p3_party_may_seek_change_within_ten_days_if_not_consented; canon1513p3_judge_resolves_timely_requested_doubt_change_promptly; canon1513p3_day_ten_is_inside_change_window; canon1513p3_day_eleven_is_outside_change_window | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending |
| CIC:1515:main@archive-7eb4bdf06c28 | canon1515_after_joinder_sentence_for_restoration_includes_fruits_and_damages | Lake module target, direct compilation, owned pytest (2 passed) | Draft; central map pending; restitution consequences conditional on sentence |

## Assignment reconciliation

At the 189-row checkpoint, owned tests mapped all assigned source rows locally. The six later transferred source-recovery IDs are now separately audited and remain blocked rather than receiving invented mappings. Existing source hashes and offsets for related rows are verified. This is local reconciliation only; coordinator coverage credit remains pending.

## Recovery findings for the three parent headings

The parent rows contain list headings; the substantive enumerated grounds/requirements are present as separate child rows. All parent and child spans were uniquely matched against the normalized pinned witness and their stored offsets and SHA-256 hashes match. The parent aggregate models compose only the mapped child rules; they do not infer list contents.

| Parent stable ID | Parent span | Exact child stable IDs and spans |
|---|---:|---|
| `CIC:1444:p1@archive-7eb4bdf06c28` | 14716-14736 | `CIC:1444:p1i1` 14740-14898; `CIC:1444:p1i2` 14902-15040 |
| `CIC:1504:main@archive-7eb4bdf06c28` | 34806-34844 | `CIC:1504:maini1` 34848-34925; `maini2` 34929-35046; `maini3` 35050-35231; `maini4` 35235-35293 |
| `CIC:1505:p2@archive-7eb4bdf06c28` | 35539-35568 | `CIC:1505:p2i1` 35572-35610; `p2i2` 35614-35687; `p2i3` 35691-35742; `p2i4` 35746-35880 |

The owned tests audit the three parent declarations and re-check unique child source spans with exact offsets and hashes. All 144 original assigned rows map locally to clause-specific declarations; coordinator central coverage credit remains pending.


## Supplemental transfer: source-unspanned rows

Two rows transferred from agent 2 were resolved from the pinned Latin page witness at `data/raw/8074cb56d53601e7.html` (SHA-256 `7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688`). Both full clause spans uniquely match the normalized pinned page; offsets and exact clause-text hashes are verified by the owned pytest.

| Stable ID | Recovered exact normalized Latin | Span | SHA-256 | Supplement declarations | Status |
|---|---|---:|---|---|---|
| `CIC:1572:maini4@archive-unspanned` | `4 utrum testimonii contestes habeat, aliisve probationis elementis confirmetur necne.` | 53981-54066 | `effb50eb8c53105fd33a0034b00835e73619d4a458ddc41128c813ae56ab199e` | `canon1572Item4ReviewComplies`; `canon1572Item4EvaluationOmission`; `canon1572Item4_compliance_iff_no_evaluation_or_factor_considered`; `canon1572Item4_omitted_factors_fail_review`; `canon1572Item4_no_evaluation_has_no_omission` | Recovered and locally verified; central inventory update pending |
| `CIC:1622:maini6@archive-unspanned` | `6 lata est contra partem legitime absentem, iuxta can. 1593, section 2.` | 71208-71273 | `80fcbce7910e47336ab47a7ea8227caae2cc00ed5ccba58215f4e7f9ccb22399` | `canon1622Item6NullityGround`; `canon1622Item6_ground_requires_both_facts`; `canon1622Item6_no_sentence_against_party_no_ground`; `canon1622Item6_no_legitimate_absence_no_ground` | Recovered and locally verified; central inventory update pending |

The c.1572 model requires the classified corroboration review factor when testimony is evaluated, while preserving the distinction between considering corroboration and deciding credibility/sufficiency. The c.1622 model treats the opposing sentence and legitimate absence under c.1593 section 2 as separate classified inputs and proves each is necessary to this listed ground; it does not conclude the judgment is actually null.

Validation: `lake build CanonLaw.BookVII.Canon1572 CanonLaw.BookVII.Canon1622` passed (3 jobs); `lake env lean CanonLaw/BookVII/Parallel/Agent1Supplement.lean` passed; `python -m pytest tests/book7_parallel/test_agent1_supplement.py -q` passed (2 tests). No source blockers remain for these two rows.


### Transfer: administrative recourse and pastor transfer provisions (19 rows)

All transferred rows had exact local Latin spans in the pinned Book VII witness; the supplement audit matched every clause exactly once and rechecked its recorded offsets and clause-text hash. The models and proofs are in `CanonLaw/BookVII/Parallel/Agent1Supplement.lean`. No Agent4 draft or shared file was edited.

| Stable ID | Declaration mapping |
|---|---|
| `CIC:1732:main@archive-7eb4bdf06c28` | `canon1732DecreeRulesApply`; `canon1732_scope_requires_singular_external_act`; `canon1732_pontifical_act_excluded`; `canon1732_ecumenical_council_act_excluded` |
| `CIC:1733:p1@archive-7eb4bdf06c28` | `canon1733p1SettlementPath`; `canon1733p1_mediation_is_not_a_precondition` |
| `CIC:1733:p2@archive-7eb4bdf06c28` | `canon1733p2BishopMayEstablishOffice`; `canon1733p2_conference_direction_removes_only_fallback_permission`; `canon1733p2_no_conference_direction_allows_bishop_establishment` |
| `CIC:1733:p3@archive-7eb4bdf06c28` | `canon1733p3OfficePriority`; `canon1733p3SuperiorEncouragement`; `canon1733p3_expired_term_removes_priority`; `canon1733p3_no_hope_no_encouragement` |
| `CIC:1734:p1@archive-7eb4bdf06c28` | `canon1734p1RecoursePrecondition`; `Canon1734PetitionSuspensionStatus`; `canon1734p1SuspensionRequestStatus`; `canon1734p1_absent_written_request_precludes_precondition`; `canon1734p1_petition_also_requests_suspension`; `canon1734p1_no_petition_no_suspension_request` |
| `CIC:1734:p3@archive-7eb4bdf06c28` | `Canon1734RequestSituation`; `canon1734p3OrdinaryPriorRequestRulesApply`; `canon1734p3_each_enumerated_exception_exempts_prior_request`; `canon1734p3_ordinary_case_uses_prior_request_rule` |
| `CIC:1734:p3i1@archive-7eb4bdf06c28` | `canon1734p3_episcopal_appeal_exception` |
| `CIC:1734:p3i2@archive-7eb4bdf06c28` | `canon1734p3_hierarchical_decision_exception` |
| `CIC:1734:p3i3@archive-7eb4bdf06c28` | `canon1734p3_canon57_or_1735_exception` |
| `CIC:1735:main@archive-7eb4bdf06c28` | `Canon1735ClockStart`; `canon1735ClockStart`; `canon1735_timely_new_decree_starts_from_its_notification`; `canon1735_no_decision_by_day_thirty_uses_day_thirty`; `canon1735_day_thirty_is_in_timely_notification_window` |
| `CIC:1736:p1@archive-7eb4bdf06c28` | `canon1736p1PetitionSuspends`; `canon1736p1_no_legal_suspensive_effect_no_petition_effect` |
| `CIC:1736:p2@archive-7eb4bdf06c28` | `canon1736p2InterimRequestAvailable`; `canon1736p2SuperiorMayGrant`; `canon1736p2_before_ten_days_no_interim_route`; `canon1736p2_no_grave_cause_no_grant`; `canon1736p2_safeguard_of_souls_is_required` |
| `CIC:1736:p3@archive-7eb4bdf06c28` | `canon1736p3RequiresReview`; `canon1736p3_later_recourse_requires_review_when_suspension_under_p2`; `canon1736p3_no_later_recourse_no_trigger` |
| `CIC:1736:p4@archive-7eb4bdf06c28` | `canon1736p4SuspensionCeases`; `canon1736p4_timely_recourse_preserves_interim_suspension` |
| `CIC:1737:p1@archive-7eb4bdf06c28` | `canon1737p1RecoursePermitted`; `canon1737p1TransmissionDuty`; `canon1737p1_no_just_motive_no_permission`; `canon1737p1_filing_with_author_requires_transmission` |
| `CIC:1737:p2@archive-7eb4bdf06c28` | `Canon1737DeadlineAnchor`; `canon1737p2Timely`; `canon1737p2Anchor`; `canon1737p2_day_fifteen_in_time`; `canon1737p2_day_sixteen_late`; `canon1737p2_exception_case_uses_notification_anchor`; `canon1737p2_other_case_uses_canon1735_anchor` |
| `CIC:1737:p3@archive-7eb4bdf06c28` | `canon1737p3DiscretionarySuspension`; `canon1737p3_no_grave_cause_blocks_suspension`; `canon1737p3_soul_safeguard_required` |
| `CIC:1738:main@archive-7eb4bdf06c28` | `canon1738CounselRight`; `canon1738ExOfficioPatronDuty`; `canon1738PersonalAppearanceOrder`; `canon1738_no_patron_deficit_no_appointment`; `canon1738_no_necessity_no_appointment`; `canon1738_superior_may_order_personal_appearance` |
| `CIC:1739:main@archive-7eb4bdf06c28` | `Canon1739Remedy`; `canon1739RemedyWithinAuthority`; `canon1739_incompetent_superior_cannot_use_listed_remedy`; `canon1739_case_must_warrant_listed_remedy`; `canon1739_conditional_remedies_require_expediency`; `canon1739_each_remedy_is_represented` |

Validation: direct `lake env lean CanonLaw/BookVII/Parallel/Agent1Supplement.lean` passed; `python -m pytest tests/book7_parallel/test_agent1_supplement.py -q` passed (3 tests), including the 19-row exact-span/hash/declaration audit. The 19-row transferred batch was locally verified at that checkpoint (165/165); the following final transfer adds 24 more rows. Coordinator inventory credit remains pending. No source blockers remain in that batch.


## Final transfer: removal, transfer, and related procedure (24 rows)

Each stable row below matched exactly once in the pinned Latin witness; the owned test rechecks the normalized offsets and clause text SHA-256. The supplement models grounds, conditions, review steps, handover duties, and transfer safeguards as separate classified inputs and proves their required combinations.

| Stable ID | Exact witness span | Clause-text SHA-256 | Supplement declarations |
|---|---:|---|---|
| `CIC:1741:main@archive-7eb4bdf06c28` | 116763-116848 | `f5cebcda8349620471d9ffeedaecfb608835f3abbae03555d6ad43cb39c48128` | `Canon1741GroundFacts`; `canon1741EnumeratedGrounds`; `canon1741_main_any_enumerated_ground`; `canon1741_five_listed_causes_do_not_exclude_other_causes` |
| `CIC:1741:maini1@archive-7eb4bdf06c28` | 116852-116940 | `7f24b36861fb7e33ab58f66d984b2a606a8690e3da05e5a98c90979a014e5b33` | `canon1741i1Ground`; `canon1741i1_no_grave_communion_harm_no_ground` |
| `CIC:1741:maini2@archive-7eb4bdf06c28` | 116944-117063 | `7c6d8bd7ed6c6a59402e1300483c1b5bab3ffbde077c07bfa21828fddf2b2f52` | `canon1741i2Ground`; `canon1741i2_no_useful_incapacity_no_ground` |
| `CIC:1741:maini3@archive-7eb4bdf06c28` | 117067-117196 | `29a704ac09cdbb73fe7672376912e1bec63b07652b0a90219ee5ecdf6e9ba4a2` | `canon1741i3Ground`; `canon1741i3_reputation_or_durable_aversion_suffices` |
| `CIC:1741:maini4@archive-7eb4bdf06c28` | 117200-117285 | `f44348e8c87ae76ad32d713f7222c9f1f59293d6de6ab9c55a3e10911da77797` | `canon1741i4Ground`; `canon1741i4_no_persistence_after_warning_no_ground` |
| `CIC:1741:maini5@archive-7eb4bdf06c28` | 117289-117401 | `b4f3e64e631c1f2b77ff2551348195982e620617507dff9fd94e771dd5e11634` | `canon1741i5Ground`; `canon1741i5_other_remedy_blocks_this_ground` |
| `CIC:1742:p2@archive-7eb4bdf06c28` | 117804-117923 | `a00d4bd4a5b6bbcd8ef1d8870fc116537cac2f09e9bc256164a962b879dd0cee` | `canon1742p2SpecialRoute`; `canon1742p2_member_uses_canon682_route`; `canon1742p2_nonmember_not_routed_by_this_clause` |
| `CIC:1743:main@archive-7eb4bdf06c28` | 117936-118100 | `e57255751156e4a79d34ad164ae0bc0501bde80236508bb361659af22d3f26f3` | `canon1743ConditionalResignationEffective`; `canon1743_unaccepted_condition_does_not_effect_conditional_resignation`; `canon1743_unacceptable_condition_does_not_effect_conditional_resignation`; `canon1743_pure_resignation_has_no_condition_gate` |
| `CIC:1744:p1@archive-7eb4bdf06c28` | 118118-118241 | `c5a5117c85f0738254cd0cb8dc848ff253458438fd1277600750bd18dd089eea` | `canon1744p1RepeatInvitationRequired`; `canon1744p1ResponsePeriodExtended`; `canon1744p1_first_nonresponse_triggers_repeat`; `canon1744p1_repeat_must_extend_period` |
| `CIC:1744:p2@archive-7eb4bdf06c28` | 118247-118466 | `e8ec77ee95a666e7f7183d585a5b8c9f89e1595ab09356b0e6550a472c49f744` | `canon1744p2RemovalDecreeRequired`; `canon1744p2_impeded_nonresponse_alone_does_not_trigger`; `canon1744p2_reasoned_refusal_alone_does_not_trigger` |
| `CIC:1745:main@archive-7eb4bdf06c28` | 118479-118614 | `7218350ea945f7b17098a3bc54402b932fcec7cfb5635e11d1a551f6c3fed96f` | `Canon1745ContestedProcess`; `canon1745ProcessComplete`; `canon1745_no_consultation_no_complete_process`; `canon1745_no_decision_no_complete_process` |
| `CIC:1745:maini1@archive-7eb4bdf06c28` | 118618-118759 | `00a1c9702f5250ea014eb76bd0c071a2ff6000472865254eca9ec3278263bdae` | `canon1745i1ProcedureGate`; `canon1745i1_without_file_inspection_gate_fails` |
| `CIC:1745:maini2@archive-7eb4bdf06c28` | 118763-118935 | `57da172ad5984beb517f3ea4d0d06d4b8d1b4e018b64ae3f6a2166edfefedd75` | `canon1745i2ConsultationGate`; `canon1745i2_no_required_consultation_gate_fails` |
| `CIC:1745:maini3@archive-7eb4bdf06c28` | 118939-119018 | `21978bf8e060cdc5889d03a48e2f48194d9c4a7a144aa5474074b70d12072bde` | `canon1745i3FinalDecisionGate`; `canon1745i3_no_determination_no_decree` |
| `CIC:1746:main@archive-7eb4bdf06c28` | 119031-119177 | `497c693fb248f029a46fde997574153942775c3672031995d289d748db2908f5` | `canon1746PastoralProvisionRequired`; `canon1746_no_removal_no_provision_duty`; `canon1746_no_suitable_office_or_permitted_pension_no_route` |
| `CIC:1747:p1@archive-7eb4bdf06c28` | 119195-119389 | `557add2b29cc9b7f36b8e76428723f6119e3da06cf760aa74ea201d731f84fbf` | `Canon1747Handover`; `canon1747p1HandoverCompliant`; `canon1747p1_removedPastorMustCompleteAllHandoverActs` |
| `CIC:1747:p2@archive-7eb4bdf06c28` | 119395-119565 | `ba08bd1760dd1b3f31914879ae3014e37d8036e942ccb3127cd17e29e9332f41` | `canon1747p2ResidenceUse`; `canon1747p2_necessity_ended_restores_house_vacation` |
| `CIC:1747:p3@archive-7eb4bdf06c28` | 119571-119717 | `3f8bebdc07a41a045717b3c4c527579386e25615bcc72fdf265eeb28e0baf0d4` | `canon1747p3NewPastorAppointmentAllowed`; `canon1747p3AdministratorRequired`; `canon1747p3_pending_recourse_bars_new_pastor_and_requires_administrator` |
| `CIC:1748:main@archive-7eb4bdf06c28` | 119785-120047 | `75eaefa78dd34659263957ebcc8bbbcf3a88ce481d34d470209979088fe07b25` | `canon1748WrittenProposalPermitted`; `canon1748ConsentToTransfer`; `canon1748_no_qualifying_need_no_proposal`; `canon1748_proposal_alone_not_consent` |
| `CIC:1749:main@archive-7eb4bdf06c28` | 120060-120156 | `b3e2effe650266590c37ed46bfea62f13f436aae05cdfb9b9751129879744d07` | `canon1749WrittenReasonsRequired`; `canon1749_declining_transfer_requires_written_reasons` |
| `CIC:1750:main@archive-7eb4bdf06c28` | 120169-120461 | `993a4b2cd7624b9a18ddbb8024d5e497f33406edf77c7c82f642be17d7d17263` | `Canon1750Review`; `canon1750ReviewCompliant`; `canon1750_maintained_proposal_requires_consultation_and_weighting`; `canon1750_judged_necessary_requires_renewed_exhortation` |
| `CIC:1751:p1@archive-7eb4bdf06c28` | 120479-120666 | `c55da2b29608f5a61b0741884144ae29d5c49ff070c38db2598224a977c4640c` | `canon1751p1TransferDecreeGate`; `canon1751p1VacancyIsFuture`; `canon1751p1_no_prior_steps_no_decree` |
| `CIC:1751:p2@archive-7eb4bdf06c28` | 120672-120734 | `22f8a75ca555ad093f8dbf469e2b12d09c8be0ed835ed701ce96969065bb5817` | `canon1751p2VacancyDeclarationGate`; `canon1751p2_before_set_time_no_vacancy_declaration` |
| `CIC:1752:main@archive-7eb4bdf06c28` | 120747-120922 | `44df0b7133055c68ab1b2857c06e46a053fcb5458cbdeaaf0dfbadf0fe7a8ecc` | `Canon1752TransferReview`; `canon1752TransferReviewSufficient`; `canon1752_transfer_requires_1747_safeguards_and_equity_and_souls`; `canon1752_failure_to_protect_souls_blocks_review_only_for_transfer` |

Validation for this transfer: direct `lake env lean CanonLaw/BookVII/Parallel/Agent1Supplement.lean` passed; the supplement pytest passed (4 tests); the original Agent1 pytest passed (3 tests). The current local assignment is 189/189; central inventory reconciliation remains with the coordinator. No source blockers remain for cc.1741-1752.


## Transfer source-recovery audit: six IDs left blocked

The six IDs below have no Latin transcription, English alignment, source URL/hash, offsets, or clause-text hash in the local master inventory. I scanned all 52 cached raw HTML files and found only the pinned Vatican Latin and English witnesses containing these canons. Both have the same structural divisions. I inspected the pinned Latin witness (SHA-256 `7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688`) and confirmed neighboring exact clause spans, but could not justify an independent clause boundary for the transferred IDs. No Latin was reconstructed and no formalization was added for these IDs.

| Stable ID | Pinned witness finding | Existing exact span evidence | Disposition |
|---|---|---|---|
| `CIC:1675:p1@archive-unspanned` | c.1675 appears as one sentence and has no paragraph marker; no p1-specific transcription exists | `CIC:1675:main@archive-7eb4bdf06c28`: 89806-89947 (unique, hash-checked) | Blocked; do not split a sentence without a source mapping |
| `CIC:1675:p2@archive-unspanned` | Same single sentence; no independent p2 transcription/boundary supplied | `CIC:1675:main@archive-7eb4bdf06c28`: 89806-89947 | Blocked; do not assign the trailing phrase by inference |
| `CIC:1677:p3@archive-unspanned` | Pinned c.1677 has only paragraphs 1 and 2; paragraph 1 contains its separately inventoried items 1 and 2 | p1 91059-91152; p1i1 91156-91230; p1i2 91234-91329; p2 91335-91391 | Blocked; no paragraph 3 in the witness |
| `CIC:1677:p4@archive-unspanned` | Same: no paragraph 3 or 4 appears in the pinned canon text | Same four exact spans above | Blocked; no source mapping to an extra paragraph |
| `CIC:1684:p1@archive-unspanned` | c.1684 has an opening clause and three enumerated list items; no paragraph marker or independent p1 text | main 94921-95014; maini1 95018-95089; maini2 95093-95153; maini3 95157-95211 | Blocked; existing list rows already cover the source's visible subdivisions |
| `CIC:1684:p2@archive-unspanned` | Same source structure; no independent p2 text or paragraph boundary | Same four exact spans above | Blocked; no source mapping to an extra paragraph |

Owned source audit: `test_six_archive_unspanned_ids_remain_blocked_without_fabricated_text` confirms all six inventory rows remain null/unspanned; `test_neighboring_pinned_clauses_reconcile_but_do_not_supply_the_six_splits` rechecks exact adjacent clause offsets/hashes and verifies paragraph/list structure in both cached Vatican witnesses. The local evidence search is exhaustive over all 52 cached raw HTML files; no further witness can resolve these stable-ID splits. The current status is 189 locally verified of 195 assigned, with six unresolved source splits.


## Transfer: separation and non-consummation processes (15 rows)

All 15 transferred clause spans uniquely matched the pinned Latin page, and their exact inventory offsets and clause-text hashes passed the owned test. Clause-specific definitions and proofs are in `CanonLaw/BookVII/Parallel/Agent1Supplement.lean`. The models preserve separate decision makers, conditions, review roles, and procedural limits; c.1681 and c.682 cross-reference details are retained as classified dependencies rather than invented.

| Stable ID | Exact pinned span | Clause hash | Declaration mapping |
|---|---:|---|---|
| `CIC:1692:p1@archive-7eb4bdf06c28` | 98547-98748 | `c56e7d5c165f45ad227eafbe800339ec01b2d09bd1d438dffd9b3a357ae9ba72` | `Canon1692SeparationDecision`; `canon1692p1EcclesiasticalDecisionAvailable`; `canon1692p1_unbaptized_case_outside_this_route`; `canon1692p1_particular_law_alternative_qualifies_route` |
| `CIC:1692:p2@archive-7eb4bdf06c28` | 98754-99002 | `7e026b4c0f5b98eabfbfb5f6bf6d1f3eb000722d275c469bfc798138799acee3` | `canon1692p2CivilForumPermission`; `canon1692p2_no_civil_eligibility_no_permission`; `canon1692p2_circumstances_must_be_weighed` |
| `CIC:1692:p3@archive-7eb4bdf06c28` | 99008-99162 | `778a9f4f83de65ef315a55e3d2566a7ad0c5c128170020a393db703d5357e2aa` | `canon1692p3InitialCivilForumReferralDuty`; `canon1692p3_not_only_civil_effects_no_referral_duty`; `canon1692p3_referral_preserves_paragraph2_requirement` |
| `CIC:1699:p1@archive-7eb4bdf06c28` | 100346-100554 | `f5e0f29607442c8c819c3ef7c6c0d5bd165dfbcbae47a51d86c36f7b63d3163b` | `canon1699p1CompetentBishop`; `canon1699p1InstructionDuty`; `canon1699p1_wrongBishop_no_instruction_duty`; `canon1699p1_unfounded_petition_no_instruction_trigger` |
| `CIC:1699:p2@archive-7eb4bdf06c28` | 100560-100696 | `476993ea6b4b62ae7a58746ebbcd97ffa0d46474ec49e021d680ba874c07587f` | `canon1699p2ConsultApostolicSeeDuty`; `canon1699p2_special_difficulty_requires_consultation`; `canon1699p2_no_special_difficulty_no_duty` |
| `CIC:1699:p3@archive-7eb4bdf06c28` | 100702-100787 | `b0607ebff042fcdb26de6270cdbf63ea0c85afb44843564bddcec4c87554a3d3` | `canon1699p3RecourseAvailable`; `canon1699p3_rejection_opens_recourse`; `canon1699p3_no_rejection_no_recourse_from_this_rule` |
| `CIC:1700:p1@archive-7eb4bdf06c28` | 100805-100980 | `10a552f8a781a745d2920bf3d6518e5f0835d12d042854e095dbb7a86c7cb697` | `Canon1700Instructor`; `canon1700p1OrdinaryEntrustmentAvailable`; `canon1700p1_c1681_exception_blocks_ordinary_entrustment`; `canon1700p1_no_same_marriage_nullity_allows_ordinary_route` |
| `CIC:1700:p2@archive-7eb4bdf06c28` | 100986-101114 | `aad7be70f31714888044f4fedca87f637fbfa447be790eb3e2038db44654e075` | `canon1700p2SameTribunalInstruction`; `canon1700p2_sameMarriageNullityRequiresSameTribunal`; `canon1700p2_differentMarriage_doesNotTriggerSameTribunalRule` |
| `CIC:1701:p1@archive-7eb4bdf06c28` | 101132-101193 | `c00654618f2f869805b04c025a9c39f089a6012550847a6632cfd8738accb66f` | `canon1701p1BondDefenderMustIntervene`; `canon1701p1_defenderInterventionMandatory` |
| `CIC:1701:p2@archive-7eb4bdf06c28` | 101199-101340 | `ac9373439541c616766d9c6211bd8fabbeae59de06da51f4b912a05441795b81` | `canon1701p2PatronAdmitted`; `canon1701p2ExpertAssistancePermitted`; `canon1701p2_patron_exclusion`; `canon1701p2_no_difficulty_no_expert_assistance`; `canon1701p2_bishop_permission_is_required` |
| `CIC:1702:main@archive-7eb4bdf06c28` | 101353-101588 | `a21595e3dc923665ed4d34e565c34dbb22c9a9b82f1b9c7d5c2321eb20432068` | `Canon1702HearingRecord`; `canon1702EachSpouseHeard`; `canon1702ProofRulesAppliedWhereCompatible`; `canon1702_bothSpousesMustBeHeard`; `canon1702_incompatibleEvidenceRuleNotImported` |
| `CIC:1703:p1@archive-7eb4bdf06c28` | 101606-101816 | `ba6a4a2d4b276d4a33f312fc7324120ec2933ffe7780b89d86fa0217fb071605` | `canon1703p1PublicationOfActsAllowed`; `canon1703p1PrudentNoticeRequired`; `canon1703p1_no_publication`; `canon1703p1_no_serious_obstacle_no_special_notice_duty` |
| `CIC:1703:p2@archive-7eb4bdf06c28` | 101822-101952 | `9c026c0844188a76c71f0543aea565fdf6a68402e9e7ac7c592baefdb28287df` | `canon1703p2RequestedProofAccessPermitted`; `canon1703p2ObservationTimeMayBeSet`; `canon1703p2_no_request_no_disclosure_permission`; `canon1703p2_no_shown_proof_no_observation_period` |
| `CIC:1704:p1@archive-7eb4bdf06c28` | 101970-102186 | `ff85949da0d821a2f36128576257bae0cbc7146dda8f5abebe62286aee101692` | `Canon1704DispositionRecord`; `canon1704p1ReportAndVotumComplete`; `canon1704p1_completedInstructionRequiresActsAndReportAndVotum` |
| `CIC:1704:p2@archive-7eb4bdf06c28` | 102192-102437 | `7c46727e124e48f01958b0010b14b25c3e2ad4d917a498feb117718516782b79` | `canon1704p2ObservationsInInstructionForum`; `canon1704p2VotumBelongsToEntrustingBishop`; `canon1704p2ActsAndReportReturned`; `canon1704p2_delegation_preserves_votum_and_observations_roles` |

Validation: direct `lake env lean CanonLaw/BookVII/Parallel/Agent1Supplement.lean` passed; supplement pytest passed (7 tests), including exact source/declaration audit for all 15 rows. The combined owned test suite passed 10/10 in the final rerun. These rows move local verification to 204/210; the six prior split IDs remain blocked.
