# book7-agent-2 progress

- Original assignment: 146 versioned witness rows; 144 source-backed rows were locally verified and the two missing-source rows were transferred to Agent 1. Follow-ups add 21 penal-procedure, 27 oral-procedure, and 13 additional penal-procedure source-backed witnesses. Current assignment: 205 rows (144 prior + 21 + 27 + 13).
- Clause-specific mappings compiling and named by the owned tests across the retained assignment: 205 (144 original source-backed clauses + 61 source-backed transfers).
- Locally verified clauses in the retained assignment: 144/144 (each has a clause-specific mapping, passes the owned test, and compiles in the module). This is source-relative local verification, not a certification of transcription or canonical interpretation beyond the witness references.
- Transferred penal-procedure clauses: 21/21 + 13/13 formally modeled in the supplement, directly compiled, and source/test validated. Transferred oral-procedure clauses: 27/27 formally modeled in the supplement, directly compiled, and source/test validated. Remaining in current assignment: 0.
- Current canon: c.1723; the supplement covers the assigned transfer ranges cc.1654–1669, cc.1716–1731, in addition to the original implementation through c.1653.
- Initial elapsed work estimate: about 20 minutes; provisional mapping throughput about 7.2 rows/minute. This is not a validated completion rate and is not an ETA.
- Verification: direct module compile passed; `tests/book7_parallel/test_agent2.py` passed 4 tests. The full Lake build was interrupted at 1,559/1,948 successful jobs, with no failure observed; it did not complete.
- Historical source blockers (no clause text/unique span in Agent 2's original assignment): `CIC:1572:maini4@archive-unspanned`, `CIC:1622:maini6@archive-unspanned`. They were retained unmapped and are now transferred to Agent 1 for source recovery/supplement; no text or offsets were fabricated.

## Clause mapping log

Rows below have compiled theorem mappings and passed the owned source/declaration mapping test. The 144 source-backed rows are locally verified for this assignment. The two historical source blockers are transferred and excluded from Agent 2's retained workload.

| Stable ID | Theorem mappings | Current status |
|---|---|---|
| `CIC:1517:main@archive-7eb4bdf06c28` | `canon1517_main_citation_begins_instance`, `canon1517_main_only_definitive_sentence_or_lawful_mode_ends_instance` | compiled/tested; semantic audit pending |
| `CIC:1518:main@archive-7eb4bdf06c28` | `canon1518_before_conclusion_suspends_until_interested_successor_resumes` | compiled/tested; semantic audit pending |
| `CIC:1518:maini1@archive-7eb4bdf06c28` | `canon1518i1_death_or_status_change_before_conclusion_stays_suspended` | compiled/tested; semantic audit pending |
| `CIC:1518:maini2@archive-7eb4bdf06c28` | `canon1518i2_after_conclusion_proceeds_with_required_citation` | compiled/tested; semantic audit pending |
| `CIC:1519:p1@archive-7eb4bdf06c28` | `canon1519p1_necessary_tutor_curator_or_procurator_ceasing_suspends_instance` | compiled/tested; semantic audit pending |
| `CIC:1519:p2@archive-7eb4bdf06c28` | `canon1519p2_judge_can_appoint_replacement_tutor_or_curator` | compiled/tested; semantic audit pending |
| `CIC:1520:main@archive-7eb4bdf06c28` | `canon1520_six_months_unexcused_inactivity_perempts_by_default`, `canon1520_procedural_impediment_prevents_peremption`, `canon1520_particular_law_may_set_its_own_peremption_period` | compiled/tested; semantic audit pending |
| `CIC:1521:main@archive-7eb4bdf06c28` | `canon1521_peremption_applies_against_all_and_is_declared_ex_officio`, `canon1521_representative_avoids_indemnity_by_proving_absence_of_fault` | compiled/tested; semantic audit pending |
| `CIC:1522:main@archive-7eb4bdf06c28` | `canon1522_processActs_end_but_caseActs_may_be_reused_for_same_parties_and_matter`, `canon1522_extraneous_persons_receive_only_documentary_effect` | compiled/tested; semantic audit pending |
| `CIC:1523:main@archive-7eb4bdf06c28` | `canon1523_each_litigant_bears_own_peremption_expenses` | compiled/tested; semantic audit pending |
| `CIC:1524:p1@archive-7eb4bdf06c28` | `canon1524p1_plaintiff_may_renounce_instance_at_any_stage`, `canon1524p1_either_party_may_renounce_all_or_selected_process_acts` | compiled/tested; semantic audit pending |
| `CIC:1524:p2@archive-7eb4bdf06c28` | `canon1524p2_extraordinary_administration_renunciation_needs_required_concurrence` | compiled/tested; semantic audit pending |
| `CIC:1524:p3@archive-7eb4bdf06c28` | `canon1524p3_renunciation_requires_each_formality`, `canon1524p3_no_special_mandate_means_procurator_signature_is_insufficient` | compiled/tested; semantic audit pending |
| `CIC:1525:main@archive-7eb4bdf06c28` | `canon1525_judicially_admitted_renunciation_has_peremption_effect_and_cost_consequence` | compiled/tested; semantic audit pending |
| `CIC:1526:p2@archive-7eb4bdf06c28` | `canon1526p2_heading_exempts_only_the_two_enumerated_proof_routes` | compiled/tested; semantic audit pending |
| `CIC:1527:p2@archive-7eb4bdf06c28` | `canon1527p2_insistence_on_rejected_proof_requires_prompt_resolution` | compiled/tested; semantic audit pending |
| `CIC:1528:main@archive-7eb4bdf06c28` | `canon1528_refusal_permits_alternative_lawful_examination` | compiled/tested; semantic audit pending |
| `CIC:1531:p2@archive-7eb4bdf06c28` | `canon1531p2_refusal_inference_is_for_judge_to_assess` | compiled/tested; semantic audit pending |
| `CIC:1532:main@archive-7eb4bdf06c28` | `canon1532_public_good_triggers_oath_unless_grave_reason` | compiled/tested; semantic audit pending |
| `CIC:1533:main@archive-7eb4bdf06c28` | `canon1533_parties_promoter_and_defender_may_submit_interrogation_articles` | compiled/tested; semantic audit pending |
| `CIC:1534:main@archive-7eb4bdf06c28` | `canon1534_party_interrogation_inherits_listed_witness_safeguards` | compiled/tested; semantic audit pending |
| `CIC:1536:p2@archive-7eb4bdf06c28` | `canon1536p2_public_good_declaration_needs_corroboration_for_full_proof`, `canon1536p2_corrobating_element_can_raise_weight_but_declaration_alone_cannot` | compiled/tested; semantic audit pending |
| `CIC:1537:main@archive-7eb4bdf06c28` | `canon1537_extrajudicial_confession_weight_depends_on_all_circumstances` | compiled/tested; semantic audit pending |
| `CIC:1540:p2@archive-7eb4bdf06c28` | `canon1540p2_civil_document_publicity_depends_on_local_law` | compiled/tested; semantic audit pending |
| `CIC:1540:p3@archive-7eb4bdf06c28` | `canon1540p3_document_outside_both_public_classes_is_private` | compiled/tested; semantic audit pending |
| `CIC:1543:main@archive-7eb4bdf06c28` | `canon1543_proven_document_defect_is_for_judge_to_weigh` | compiled/tested; semantic audit pending |
| `CIC:1545:main@archive-7eb4bdf06c28` | `canon1545_common_document_production_requires_commonality_and_judicial_order` | compiled/tested; semantic audit pending |
| `CIC:1548:p2@archive-7eb4bdf06c28` | `canon1548p2_heading_recognizes_qualified_answer_exemptions` | compiled/tested; semantic audit pending |
| `CIC:1548:p2i1@archive-7eb4bdf06c28` | `canon1548p2i1_protected_professional_secret_exempts_answer` | compiled/tested; semantic audit pending |
| `CIC:1548:p2i2@archive-7eb4bdf06c28` | `canon1548p2i2_serious_self_or_family_harm_exempts_answer` | compiled/tested; semantic audit pending |
| `CIC:1550:p2@archive-7eb4bdf06c28` | `canon1550p2_heading_excludes_legally_incapable_witnesses` | compiled/tested; semantic audit pending |
| `CIC:1550:p2i1@archive-7eb4bdf06c28` | `canon1550p2i1_party_judge_and_case_advocate_are_incapable` | compiled/tested; semantic audit pending |
| `CIC:1550:p2i2@archive-7eb4bdf06c28` | `canon1550p2i2_confessional_information_is_never_received_as_testimony` | compiled/tested; semantic audit pending |
| `CIC:1551:main@archive-7eb4bdf06c28` | `canon1551_opponent_can_preserve_examination_after_witness_is_withdrawn` | compiled/tested; semantic audit pending |
| `CIC:1552:p2@archive-7eb4bdf06c28` | `canon1552p2_witness_articles_must_be_submitted_within_judge_set_period` | compiled/tested; semantic audit pending |
| `CIC:1554:main@archive-7eb4bdf06c28` | `canon1554_witness_names_disclosed_before_examination_or_at_latest_publication` | compiled/tested; semantic audit pending |
| `CIC:1555:main@archive-7eb4bdf06c28` | `canon1555_exclusion_requires_just_cause_shown_before_examination` | compiled/tested; semantic audit pending |
| `CIC:1558:p1@archive-7eb4bdf06c28` | `canon1558p1_default_witness_place_is_tribunal_seat` | compiled/tested; semantic audit pending |
| `CIC:1558:p2@archive-7eb4bdf06c28` | `canon1558p2_privileged_witness_selects_hearing_place` | compiled/tested; semantic audit pending |
| `CIC:1558:p3@archive-7eb4bdf06c28` | `canon1558p3_judge_selects_place_for_impossible_or_difficult_travel` | compiled/tested; semantic audit pending |
| `CIC:1560:p2@archive-7eb4bdf06c28` | `canon1560p2_serious_witness_disagreement_can_be_confronted` | compiled/tested; semantic audit pending |
| `CIC:1563:main@archive-7eb4bdf06c28` | `canon1563_judge_tests_identity_relation_source_and_time_of_knowledge` | compiled/tested; semantic audit pending |
| `CIC:1565:p2@archive-7eb4bdf06c28` | `canon1565p2_memory_prompt_requires_fading_memory_and_no_risk` | compiled/tested; semantic audit pending |
| `CIC:1566:main@archive-7eb4bdf06c28` | `canon1566_witness_gives_oral_testimony_without_reading_except_accounts` | compiled/tested; semantic audit pending |
| `CIC:1567:p2@archive-7eb4bdf06c28` | `canon1567p2_recording_requires_written_transcription_and_signature_when_possible` | compiled/tested; semantic audit pending |
| `CIC:1568:main@archive-7eb4bdf06c28` | `canon1568_notary_records_oath_attendance_added_questions_and_events` | compiled/tested; semantic audit pending |
| `CIC:1570:main@archive-7eb4bdf06c28` | `canon1570_reexamination_requires_prepublication_usefulness_and_no_risk` | compiled/tested; semantic audit pending |
| `CIC:1571:main@archive-7eb4bdf06c28` | `canon1571_witness_reimbursement_includes_expense_and_lost_profit` | compiled/tested; semantic audit pending |
| `CIC:1572:main@archive-7eb4bdf06c28` | `canon1572main_credibility_review_separates_coherence_knowledge_condition_and_relation` | compiled/tested; semantic audit pending |
| `CIC:1572:maini4@archive-unspanned` | none credited; source text absent | historical blocker; transferred to Agent 1; no mapping credited |
| `CIC:1576:main@archive-7eb4bdf06c28` | `canon1576_expert_exclusion_uses_witness_exclusion_grounds` | compiled/tested; semantic audit pending |
| `CIC:1578:p3@archive-7eb4bdf06c28` | `canon1578p3_expert_may_be_recalled_for_needed_explanation` | compiled/tested; semantic audit pending |
| `CIC:1580:main@archive-7eb4bdf06c28` | `canon1580_expert_fees_require_equitable_judicial_determination_and_respect_for_law` | compiled/tested; semantic audit pending |
| `CIC:1581:p2@archive-7eb4bdf06c28` | `canon1581p2_private_expert_inspection_requires_admission_and_necessity`, `canon1581p2_private_expert_may_submit_report` | compiled/tested; semantic audit pending |
| `CIC:1582:main@archive-7eb4bdf06c28` | `canon1582_judicial_inspection_requires_decree_prior_hearing_and_description` | compiled/tested; semantic audit pending |
| `CIC:1583:main@archive-7eb4bdf06c28` | `canon1583_completed_recognition_is_recorded` | compiled/tested; semantic audit pending |
| `CIC:1584:main@archive-7eb4bdf06c28` | `canon1584_presumption_distinguishes_law_from_judicial_inference` | compiled/tested; semantic audit pending |
| `CIC:1589:p2@archive-7eb4bdf06c28` | `canon1589p2_unneeded_incidental_issue_is_reserved_for_final_cause_decision` | compiled/tested; semantic audit pending |
| `CIC:1590:p2@archive-7eb4bdf06c28` | `canon1590p2_incidental_decree_may_be_committed_to_auditor_or_president` | compiled/tested; semantic audit pending |
| `CIC:1592:p2@archive-7eb4bdf06c28` | `canon1592p2_absence_decree_requires_proof_of_timely_legal_service` | compiled/tested; semantic audit pending |
| `CIC:1593:p2@archive-7eb4bdf06c28` | `canon1593p2_nullity_remedy_requires_proved_impediment_and_prior_inability_without_fault` | compiled/tested; semantic audit pending |
| `CIC:1594:main@archive-7eb4bdf06c28` | `canon1594main_unexcused_plaintiff_absence_at_litis_contestatio_triggers_waiver` | compiled/tested; semantic audit pending |
| `CIC:1594:maini3@archive-7eb4bdf06c28` | `canon1594maini3_later_entry_uses_canon1593_rule` | compiled/tested; semantic audit pending |
| `CIC:1595:p2@archive-7eb4bdf06c28` | `canon1595p2_when_both_parties_are_absent_they_are_solidarily_bound_for_costs` | compiled/tested; semantic audit pending |
| `CIC:1596:p3@archive-7eb4bdf06c28` | `canon1596p3_intervenor_enters_current_state_and_gets_short_peremptory_proof_period` | compiled/tested; semantic audit pending |
| `CIC:1598:p2@archive-7eb4bdf06c28` | `canon1598p2_additional_proof_reopens_completion_decree_only_when_necessary` | compiled/tested; semantic audit pending |
| `CIC:1599:p3@archive-7eb4bdf06c28` | `canon1599p3_judge_decrees_conclusion_regardless_of_how_it_occurred` | compiled/tested; semantic audit pending |
| `CIC:1600:p1@archive-7eb4bdf06c28` | `canon1600p1_postconclusion_proof_is_limited_to_enumerated_reasons` | compiled/tested; semantic audit pending |
| `CIC:1600:p2@archive-7eb4bdf06c28` | `canon1600p2_previously_unobtainable_document_may_be_ordered_or_admitted` | compiled/tested; semantic audit pending |
| `CIC:1600:p3@archive-7eb4bdf06c28` | `canon1600p3_new_proof_is_published_subject_to_party_access` | compiled/tested; semantic audit pending |
| `CIC:1602:p1@archive-7eb4bdf06c28` | `canon1602p1_defenses_are_written_unless_consented_oral_discussion_suffices` | compiled/tested; semantic audit pending |
| `CIC:1602:p2@archive-7eb4bdf06c28` | `canon1602p2_printing_requires_judicial_permission_and_observes_secrecy` | compiled/tested; semantic audit pending |
| `CIC:1602:p3@archive-7eb4bdf06c28` | `canon1602p3_tribunal_order_governs_length_copies_and_related_details` | compiled/tested; semantic audit pending |
| `CIC:1603:p1@archive-7eb4bdf06c28` | `canon1603p1_each_party_may_reply_within_short_judicial_period` | compiled/tested; semantic audit pending |
| `CIC:1603:p2@archive-7eb4bdf06c28` | `canon1603p2_second_reply_needs_grave_cause_and_is_equal_for_both_parties` | compiled/tested; semantic audit pending |
| `CIC:1603:p3@archive-7eb4bdf06c28` | `canon1603p3_promoter_and_defender_may_reply_again` | compiled/tested; semantic audit pending |
| `CIC:1604:p2@archive-7eb4bdf06c28` | `canon1604p2_oral_argument_may_be_ordered_to_clarify_questions` | compiled/tested; semantic audit pending |
| `CIC:1605:main@archive-7eb4bdf06c28` | `canon1605_notary_attends_oral_argument_to_record_when_ordered_or_requested_with_consent` | compiled/tested; semantic audit pending |
| `CIC:1608:p3@archive-7eb4bdf06c28` | `canon1608p3_judge_assesses_proof_in_conscience_subject_to_statutory_force` | compiled/tested; semantic audit pending |
| `CIC:1608:p4@archive-7eb4bdf06c28` | `canon1608p4_uncertain_ordinary_case_does_not_establish_actor_right`, `canon1608p4_uncertain_favored_right_case_resolves_for_favored_right` | compiled/tested; semantic audit pending |
| `CIC:1614:main@archive-7eb4bdf06c28` | `canon1614_sentence_has_no_force_before_publication` | compiled/tested; semantic audit pending |
| `CIC:1615:main@archive-7eb4bdf06c28` | `canon1615_publication_requires_direct_copy_or_canon1509_transmission` | compiled/tested; semantic audit pending |
| `CIC:1616:p1@archive-7eb4bdf06c28` | `canon1616p1_material_error_or_required_omission_requires_hearing_parties_before_correction` | compiled/tested; semantic audit pending |
| `CIC:1616:p2@archive-7eb4bdf06c28` | `canon1616p2_objection_to_correction_is_resolved_by_incidental_decree` | compiled/tested; semantic audit pending |
| `CIC:1617:main@archive-7eb4bdf06c28` | `canon1617_nonordinatory_decree_needs_expressed_or_incorporated_motives` | compiled/tested; semantic audit pending |
| `CIC:1618:main@archive-7eb4bdf06c28` | `canon1618_interlocutory_or_decree_is_final_in_effect_if_it_ends_trial_or_grade` | compiled/tested; semantic audit pending |
| `CIC:1619:main@archive-7eb4bdf06c28` | `canon1619_private_good_case_cures_known_unreported_positive_law_nullity_except_reserved_cases` | compiled/tested; semantic audit pending |
| `CIC:1620:main@archive-7eb4bdf06c28` | `canon1620_sentence_has_irremediable_nullity_on_any_enumerated_ground`, `canon1620_no_enumerated_nullity_ground_means_this_rule_does_not_invalidate` | compiled/tested; semantic audit pending |
| `CIC:1620:maini1@archive-7eb4bdf06c28` | `canon1620i1_absolute_incompetence_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini2@archive-7eb4bdf06c28` | `canon1620i2_lack_of_judicial_power_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini3@archive-7eb4bdf06c28` | `canon1620i3_force_or_grave_fear_on_judge_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini4@archive-7eb4bdf06c28` | `canon1620i4_no_petition_or_no_respondent_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini5@archive-7eb4bdf06c28` | `canon1620i5_lack_of_standing_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini6@archive-7eb4bdf06c28` | `canon1620i6_unauthorized_representation_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini7@archive-7eb4bdf06c28` | `canon1620i7_denial_of_defense_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1620:maini8@archive-7eb4bdf06c28` | `canon1620i8_failure_to_decide_any_part_invalidates_sentence` | compiled/tested; semantic audit pending |
| `CIC:1621:main@archive-7eb4bdf06c28` | `canon1621_action_for_irremediable_nullity_is_timely_through_year_ten`, `canon1621_action_for_irremediable_nullity_is_late_after_ten_years`, `canon1621_exception_for_irremediable_nullity_has_no_time_limit` | compiled/tested; semantic audit pending |
| `CIC:1622:main@archive-7eb4bdf06c28` | `canon1622_sentence_has_only_enumerated_remediable_nullity_grounds` | compiled/tested; semantic audit pending |
| `CIC:1622:maini1@archive-7eb4bdf06c28` | `canon1622i1_improper_judge_number_is_remediable_ground` | compiled/tested; semantic audit pending |
| `CIC:1622:maini2@archive-7eb4bdf06c28` | `canon1622i2_missing_decision_reasons_is_remediable_ground` | compiled/tested; semantic audit pending |
| `CIC:1622:maini3@archive-7eb4bdf06c28` | `canon1622i3_missing_required_signatures_is_remediable_ground` | compiled/tested; semantic audit pending |
| `CIC:1622:maini4@archive-7eb4bdf06c28` | `canon1622i4_missing_date_or_place_is_remediable_ground` | compiled/tested; semantic audit pending |
| `CIC:1622:maini5@archive-7eb4bdf06c28` | `canon1622i5_uncured_null_act_basis_is_remediable_ground` | compiled/tested; semantic audit pending |
| `CIC:1622:maini6@archive-unspanned` | none credited; tentative declaration is unverified against source | historical blocker; transferred to Agent 1; no mapping credited |
| `CIC:1623:main@archive-7eb4bdf06c28` | `canon1623_remediable_nullity_complaint_timely_through_month_three`, `canon1623_remediable_nullity_complaint_late_after_month_three` | compiled/tested; semantic audit pending |
| `CIC:1624:main@archive-7eb4bdf06c28` | `canon1624_substitution_requires_party_fear_of_prejudgment` | compiled/tested; semantic audit pending |
| `CIC:1625:main@archive-7eb4bdf06c28` | `canon1625_nullity_complaint_may_be_joined_with_appeal_within_appeal_term` | compiled/tested; semantic audit pending |
| `CIC:1626:p1@archive-7eb4bdf06c28` | `canon1626p1_aggrieved_party_or_intervening_official_has_nullity_standing` | compiled/tested; semantic audit pending |
| `CIC:1626:p2@archive-7eb4bdf06c28` | `canon1626p2_ex_officio_retraction_requires_open_term_no_joined_appeal_and_uncured_nullity` | compiled/tested; semantic audit pending |
| `CIC:1627:main@archive-7eb4bdf06c28` | `canon1627_nullity_complaint_uses_oral_contentious_rules` | compiled/tested; semantic audit pending |
| `CIC:1629:main@archive-7eb4bdf06c28` | `canon1629_appeal_is_barred_by_each_enumerated_category` | compiled/tested; semantic audit pending |
| `CIC:1629:maini1@archive-7eb4bdf06c28` | `canon1629i1_no_appeal_from_pontiff_or_apostolic_signatura_sentence` | compiled/tested; semantic audit pending |
| `CIC:1629:maini2@archive-7eb4bdf06c28` | `canon1629i2_null_sentence_appeal_requires_joined_nullity_complaint` | compiled/tested; semantic audit pending |
| `CIC:1629:maini3@archive-7eb4bdf06c28` | `canon1629i3_res_judicata_sentence_cannot_be_appealed` | compiled/tested; semantic audit pending |
| `CIC:1629:maini4@archive-7eb4bdf06c28` | `canon1629i4_nondefinitive_interlocutory_decision_needs_joined_final_appeal` | compiled/tested; semantic audit pending |
| `CIC:1629:maini5@archive-7eb4bdf06c28` | `canon1629i5_expeditissime_case_has_no_appeal` | compiled/tested; semantic audit pending |
| `CIC:1630:p2@archive-7eb4bdf06c28` | `canon1630p2_oral_appeal_requires_notarial_writing_in_appellants_presence` | compiled/tested; semantic audit pending |
| `CIC:1631:main@archive-7eb4bdf06c28` | `canon1631_appeal_right_dispute_is_resolved_promptly_by_appellate_tribunal` | compiled/tested; semantic audit pending |
| `CIC:1632:p1@archive-7eb4bdf06c28` | `canon1632p1_unspecified_appeal_defaults_to_canons_1438_1439_route` | compiled/tested; semantic audit pending |
| `CIC:1632:p2@archive-7eb4bdf06c28` | `canon1632p2_different_destinations_go_to_higher_grade_subject_to_1415` | compiled/tested; semantic audit pending |
| `CIC:1633:main@archive-7eb4bdf06c28` | `canon1633_appeal_pursuit_default_one_month_or_valid_judicial_extension` | compiled/tested; semantic audit pending |
| `CIC:1634:p1@archive-7eb4bdf06c28` | `canon1634p1_appeal_prosecution_requires_invocation_copy_and_grounds` | compiled/tested; semantic audit pending |
| `CIC:1634:p2@archive-7eb4bdf06c28` | `canon1634p2_unobtainable_sentence_copy_suspends_running_appeal_term` | compiled/tested; semantic audit pending |
| `CIC:1634:p3@archive-7eb4bdf06c28` | `canon1634p3_originating_judge_transmits_acts_to_appellate_judge` | compiled/tested; semantic audit pending |
| `CIC:1635:main@archive-7eb4bdf06c28` | `canon1635_missed_peremptory_step_makes_appeal_abandoned` | compiled/tested; semantic audit pending |
| `CIC:1646:p1@archive-7eb4bdf06c28` | `canon1646p1_restitution_for_first_three_grounds_timely_within_three_months_of_discovery` | compiled/tested; semantic audit pending |
| `CIC:1646:p2@archive-7eb4bdf06c28` | `canon1646p2_restitution_for_later_grounds_timely_within_three_months_of_publication` | compiled/tested; semantic audit pending |
| `CIC:1646:p3@archive-7eb4bdf06c28` | `canon1646p3_restitution_term_does_not_run_during_minority` | compiled/tested; semantic audit pending |
| `CIC:1647:p1@archive-7eb4bdf06c28` | `canon1647p1_restitution_petition_suspends_execution_not_yet_begun` | compiled/tested; semantic audit pending |
| `CIC:1647:p2@archive-7eb4bdf06c28` | `canon1647p2_probable_delay_abuse_allows_execution_only_with_security` | compiled/tested; semantic audit pending |
| `CIC:1648:main@archive-7eb4bdf06c28` | `canon1648_granted_restitution_requires_merits_decision` | compiled/tested; semantic audit pending |
| `CIC:1649:p1@archive-7eb4bdf06c28` | `canon1649p1_bishop_sets_norms_for_costs_fees_aid_damages_and_security` | compiled/tested; semantic audit pending |
| `CIC:1649:p1i1@archive-7eb4bdf06c28` | `canon1649p1i1_episcopal_norm_covers_judicial_cost_allocation` | compiled/tested; semantic audit pending |
| `CIC:1649:p1i2@archive-7eb4bdf06c28` | `canon1649p1i2_episcopal_norm_covers_professional_fees_and_witness_indemnity` | compiled/tested; semantic audit pending |
| `CIC:1649:p1i3@archive-7eb4bdf06c28` | `canon1649p1i3_episcopal_norm_covers_free_patronage_or_cost_reduction` | compiled/tested; semantic audit pending |
| `CIC:1649:p1i4@archive-7eb4bdf06c28` | `canon1649p1i4_episcopal_norm_covers_damages_for_reckless_litigation` | compiled/tested; semantic audit pending |
| `CIC:1649:p1i5@archive-7eb4bdf06c28` | `canon1649p1i5_episcopal_norm_covers_deposits_or_cost_security` | compiled/tested; semantic audit pending |
| `CIC:1649:p2@archive-7eb4bdf06c28` | `canon1649p2_expenses_review_timely_through_fifteenth_useful_day` | compiled/tested; semantic audit pending |
| `CIC:1650:p1@archive-7eb4bdf06c28` | `canon1650p1_res_judicata_sentence_may_be_executed` | compiled/tested; semantic audit pending |
| `CIC:1650:p2@archive-7eb4bdf06c28` | `canon1650p2_provisional_execution_requires_statutory_need_or_just_cause_and_security_if_needed` | compiled/tested; semantic audit pending |
| `CIC:1650:p3@archive-7eb4bdf06c28` | `canon1650p3_suspension_of_provisional_execution_requires_probable_appeal_and_irreparable_harm` | compiled/tested; semantic audit pending |
| `CIC:1651:main@archive-7eb4bdf06c28` | `canon1651_no_execution_without_executory_decree` | compiled/tested; semantic audit pending |
| `CIC:1652:main@archive-7eb4bdf06c28` | `canon1652_preexecution_accounting_issue_is_incidental_and_decided_by_issuing_judge` | compiled/tested; semantic audit pending |
| `CIC:1653:p1@archive-7eb4bdf06c28` | `canon1653p1_first_grade_sentence_executor_is_diocesan_bishop_unless_particular_law` | compiled/tested; semantic audit pending |
| `CIC:1653:p2@archive-7eb4bdf06c28` | `canon1653p2_bishop_default_moves_execution_to_appellate_superior_on_refusal_or_neglect` | compiled/tested; semantic audit pending |
| `CIC:1653:p3@archive-7eb4bdf06c28` | `canon1653p3_religious_sentence_is_executed_by_superior_who_issued_or_delegated` | compiled/tested; semantic audit pending |


## Semantic audit and disposition

- Rechecked all clause-specific mappings against the exact assigned witness text. The c.1572 maini4 row has no mapping; any tentative c.1622 maini6 declaration is not credited because its Latin span is unavailable. Both historical blockers are transferred to Agent 1 for source recovery/supplement.
- Rechecked the stricter state/deadline/evidence/standing models and added explicit counterexample or boundary behavior for key gates. The owned test confirms exact assignment/source references, absence of forbidden proof holes, and module compilation. This review does not certify legal interpretation or source transcription beyond local witness hashes.
- Validation: owned pytest suite 4 passed (15.64 s); direct Lean compile exit 0. Full Lake build was interrupted on coordinator direction at 1,559/1,948 successful jobs; no failure was observed, but the build is incomplete.
- Follow-up disposition: Agent 1 owns the two historical source blockers. Agent 2's retained assignment is 144/144 locally verified; transferred rows remain uncredited until exact source text and spans are recovered.

## Follow-up penal-procedure transfer from Agent 4

- Exact assignment source: Agent 4's pinned archive-witness assignment; the transferred subset contains the 21 IDs below. The local copy of Agent 2's original assignment JSON is stale and was not edited.
- Implementation: `CanonLaw/BookVII/Parallel/Agent2Supplement.lean`, separate from Agent 4's draft canon modules and shared definitions.
- Validation: `lake env lean CanonLaw/BookVII/Parallel/Agent2Supplement.lean` succeeded; `python -m pytest tests/book7_parallel/test_agent2_supplement.py -q` passed 3 tests. Tests check all 21 assigned IDs against the assignment inventory, clause-specific theorem names, pinned source witness hashes/offsets, and forbidden proof holes.
- Per-ID progress:

| Stable ID | Clause-specific supplement declarations | Status |
|---|---|---|
| `CIC:1717:p2@archive-7eb4bdf06c28` | `canon1717p2_investigation_with_unprotected_disclosure_is_barred`, `canon1717p2_active_investigation_requires_reputation_protection` | compiled/tested |
| `CIC:1717:p3@archive-7eb4bdf06c28` | `canon1717p3_same_investigator_cannot_judge_later_same_case`, `canon1717p3_unrelated_or_nonjudicial_matter_not_barred`, `canon1717p3_investigator_evidence_collection_remains_within_auditor_mandate` | compiled/tested; uses c.1428 auditor mandate |
| `CIC:1718:p2@archive-7eb4bdf06c28` | `canon1718p2_new_elements_call_for_revoke_or_change`, `canon1718p2_no_different_decision_indicated_retains_decree` | compiled/tested |
| `CIC:1718:p3@archive-7eb4bdf06c28` | `canon1718p3_prudent_decree_requires_two_qualified_consultees`, `canon1718p3_one_consultee_is_insufficient` | compiled/tested |
| `CIC:1718:p4@archive-7eb4bdf06c28` | `canon1718p4_equitable_settlement_requires_prior_timing_and_consent`, `canon1718p4_no_consent_blocks_equitable_settlement` | compiled/tested |
| `CIC:1721:p2@archive-7eb4bdf06c28` | `canon1721p2_higher_tribunal_requires_its_own_promoter`, `canon1721p2_lower_promoter_cannot_petition_at_higher_tribunal` | compiled/tested |
| `CIC:1723:p1@archive-7eb4bdf06c28` | `canon1723p1_invitation_requires_citation_invitation_and_fixed_deadline`, `canon1723p1_no_judge_set_period_invalidates_invitation` | compiled/tested |
| `CIC:1724:p1@archive-7eb4bdf06c28` | `canon1724p1_promoter_renunciation_requires_ordinary_authority`, `canon1724p1_renunciation_available_at_each_trial_grade` | compiled/tested |
| `CIC:1724:p2@archive-7eb4bdf06c28` | `canon1724p2_renunciation_requires_acceptance_unless_accused_absent`, `canon1724p2_silent_accused_cannot_be_treated_as_accepting` | compiled/tested |
| `CIC:1725:main@archive-7eb4bdf06c28` | `canon1725_accused_or_defense_counsel_may_submit_last`, `canon1725_promoter_last_word_violates_defense_right`, `canon1725_written_and_oral_discussion_preserve_same_last_word_right` | compiled/tested |
| `CIC:1726:main@archive-7eb4bdf06c28` | `canon1726_evident_nonperpetration_requires_acquittal_even_if_action_expired`, `canon1726_extinction_without_innocence_does_not_assert_nonperpetration` | compiled/tested |
| `CIC:1727:p1@archive-7eb4bdf06c28` | `canon1727p1_facultative_or_mitigated_penalty_dismissal_remains_appealable`, `canon1727p1_appeal_right_not_limited_to_convictions` | compiled/tested |
| `CIC:1727:p2@archive-7eb4bdf06c28` | `canon1727p2_either_unsatisfied_public_interest_ground_allows_appeal`, `canon1727p2_sufficient_repair_and_restoration_do_not_trigger_this_ground` | compiled/tested |
| `CIC:1728:p1@archive-7eb4bdf06c28` | `canon1728p1_nature_obstruction_blocks_residual_general_norm`, `canon1728p1_special_norms_are_retained_alongside_residual_rules`, `canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards` | compiled/tested; cross-book c.1342 integration |
| `CIC:1728:p2@archive-7eb4bdf06c28` | `canon1728p2_compulsion_or_oath_invalidates_accused_examination`, `canon1728p2_voluntary_unsworn_response_is_not_barred` | compiled/tested |
| `CIC:1729:p1@archive-7eb4bdf06c28` | `canon1729p1_joining_damages_requires_personal_injury_and_proper_intervention`, `canon1729p1_no_personal_injury_no_joined_damages_action` | compiled/tested; uses c.1596 intervention rule |
| `CIC:1729:p2@archive-7eb4bdf06c28` | `canon1729p2_damages_intervention_expires_after_first_grade`, `canon1729p2_appeal_grade_intervention_is_too_late` | compiled/tested |
| `CIC:1729:p3@archive-7eb4bdf06c28` | `canon1729p3_damage_appeal_survives_penal_appeal_bar`, `canon1729p3_both_appeals_use_one_appellate_cause` | compiled/tested |
| `CIC:1730:p1@archive-7eb4bdf06c28` | `canon1730p1_deferral_requires_excessive_delay_avoidance_and_definitive_sentence`, `canon1730p1_no_excessive_delay_basis_no_deferral` | compiled/tested |
| `CIC:1730:p2@archive-7eb4bdf06c28` | `canon1730p2_pending_penal_challenge_does_not_stay_deferred_damages`, `canon1730p2_nonexculpatory_acquittal_does_not_end_damages_duty` | compiled/tested |
| `CIC:1731:main@archive-7eb4bdf06c28` | `canon1731_res_judicata_without_injured_party_intervention_creates_no_right`, `canon1731_final_penal_judgment_alone_is_not_a_damages_award` | compiled/tested |

## Follow-up oral-procedure transfer from Agent 4

- Exact transfer: 27 source-backed IDs in cc.1654–1669, pinned to the archive witnesses below. The Agent 2 manifest in this worktree remains the original checkpoint copy and was not edited; transfer IDs were confirmed against Agent 4's pinned manifest and the coordinator's message.
- Implementation remains in `CanonLaw/BookVII/Parallel/Agent2Supplement.lean`; tests remain in `tests/book7_parallel/test_agent2_supplement.py`.
- Validation after oral-procedure additions: direct Lean module compile succeeded; supplement pytest passed 4 tests. The test checks all 48 transferred penal and oral IDs for exact source witness mapping and clause-specific theorem names, cross-book integration references, and forbidden proof holes.
- Per-ID progress:

| Stable ID | Clause-specific supplement declarations | Status |
|---|---|---|
| `CIC:1654:p1@archive-7eb4bdf06c28` | `canon1654p1_no_delegation_requires_ordinary_verbal_execution`, `canon1654p1_express_delegation_changes_executor_reading` | compiled/tested |
| `CIC:1654:p2@archive-7eb4bdf06c28` | `canon1654p2_executor_cannot_decide_merits_exception`, `canon1654p2_discovered_nullity_requires_referral_not_execution` | compiled/tested |
| `CIC:1655:p1@archive-7eb4bdf06c28` | `canon1655p1_transfer_requires_award_and_res_judicata`, `canon1655p1_no_res_judicata_no_immediate_transfer` | compiled/tested |
| `CIC:1655:p2@archive-7eb4bdf06c28` | `canon1655p2_personal_execution_term_respects_both_statutory_bounds`, `canon1655p2_fourteen_day_term_is_below_statutory_minimum`, `canon1655p2_seven_month_term_exceeds_statutory_maximum` | compiled/tested |
| `CIC:1656:p1@archive-7eb4bdf06c28` | `canon1656p1_legal_permission_and_no_ordinary_request_are_both_required` | compiled/tested |
| `CIC:1656:p2@archive-7eb4bdf06c28` | `canon1656p2_excluded_or_requested_case_makes_oral_acts_null`, `canon1656p2_party_request_for_ordinary_process_makes_oral_acts_null` | compiled/tested |
| `CIC:1657:main@archive-7eb4bdf06c28` | `canon1657_first_grade_oral_process_has_exactly_one_judge`, `canon1657_first_grade_oral_process_with_collegial_panel_fails` | compiled/tested |
| `CIC:1658:p1@archive-7eb4bdf06c28` | `canon1658p1_oral_libellus_retains_canon1504_requirements` | compiled/tested |
| `CIC:1658:p1i1@archive-7eb4bdf06c28` | `canon1658p1i1_facts_must_be_brief_complete_and_clear` | compiled/tested |
| `CIC:1658:p1i2@archive-7eb4bdf06c28` | `canon1658p1i2_unavailable_proof_must_be_identified`, `canon1658p1i2_presentable_proof_needs_no_special_identification` | compiled/tested |
| `CIC:1658:p2@archive-7eb4bdf06c28` | `canon1658p2_existing_support_document_requires_authentic_copy`, `canon1658p2_no_supporting_document_creates_no_attachment_duty` | compiled/tested |
| `CIC:1659:p1@archive-7eb4bdf06c28` | `canon1659p1_deadline_validity_requires_three_and_fifteen_day_limits`, `canon1659p1_order_on_fourth_day_misses_deadline` | compiled/tested |
| `CIC:1659:p2@archive-7eb4bdf06c28` | `canon1659p2_valid_notice_has_judicial_citation_effect`, `canon1659p2_invalid_notice_does_not_trigger_citation_effect` | compiled/tested |
| `CIC:1660:main@archive-7eb4bdf06c28` | `canon1660_no_reply_order_without_material_respondent_exception`, `canon1660_required_reply_has_judicially_fixed_term` | compiled/tested |
| `CIC:1661:p1@archive-7eb4bdf06c28` | `canon1661p1_hearing_setup_requires_completed_terms_doubt_and_timely_citation`, `canon1661p1_thirty_one_day_hearing_is_late` | compiled/tested |
| `CIC:1661:p2@archive-7eb4bdf06c28` | `canon1661p2_three_days_is_the_boundary_for_written_brief` | compiled/tested |
| `CIC:1662:main@archive-7eb4bdf06c28` | `canon1662_preliminary_questions_are_first`, `canon1662_evidence_waits_for_preliminary_questions` | compiled/tested |
| `CIC:1663:p1@archive-7eb4bdf06c28` | `canon1663p1_evidence_outside_hearing_needs_canon1418_exception`, `canon1663p1_hearing_collection_needs_no_exception` | compiled/tested |
| `CIC:1663:p2@archive-7eb4bdf06c28` | `canon1663p2_party_or_advocate_may_attend_witness_examination`, `canon1663p2_unrepresented_person_has_no_attendance_right` | compiled/tested |
| `CIC:1664:main@archive-7eb4bdf06c28` | `canon1664_minutes_require_notarial_summary_substance_and_signature`, `canon1664_unsigned_deponent_record_is_invalid` | compiled/tested |
| `CIC:1665:main@archive-7eb4bdf06c28` | `canon1665_before_witness_new_proof_requires_canon1452`, `canon1665_after_first_witness_new_proof_requires_canon1600` | compiled/tested |
| `CIC:1666:main@archive-7eb4bdf06c28` | `canon1666_incomplete_evidence_requires_second_hearing`, `canon1666_complete_evidence_does_not_trigger_second_hearing` | compiled/tested |
| `CIC:1667:main@archive-7eb4bdf06c28` | `canon1667_completed_proof_collection_requires_same_hearing_discussion`, `canon1667_no_completed_proofs_no_discussion_duty_under_this_clause` | compiled/tested |
| `CIC:1668:p1@archive-7eb4bdf06c28` | `canon1668p1_immediate_decision_requires_no_instruction_gap_or_other_obstacle`, `canon1668p1_instruction_gap_blocks_immediate_decision` | compiled/tested |
| `CIC:1668:p2@archive-7eb4bdf06c28` | `canon1668p2_five_useful_days_is_permitted_boundary`, `canon1668p2_six_useful_days_exceeds_maximum` | compiled/tested |
| `CIC:1668:p3@archive-7eb4bdf06c28` | `canon1668p3_ordinary_communication_observes_fifteen_day_period`, `canon1668p3_ordinary_sixteenth_day_is_outside_period` | compiled/tested |
| `CIC:1669:main@archive-7eb4bdf06c28` | `canon1669_improper_excluded_case_requires_nullity_and_remand`, `canon1669_no_excluded_case_no_nullity_on_this_ground` | compiled/tested |

## Additional penal-procedure transfer from Agent 4

- Exact transfer: 13 archive-pinned source witnesses in cc.1716–1723, confirmed from the coordinator's message and Agent 4's assignment copy. The stale Agent 2 manifest was not edited.
- Implementation remains in `CanonLaw/BookVII/Parallel/Agent2Supplement.lean`; test remains `tests/book7_parallel/test_agent2_supplement.py`.
- Validation after these additions: direct supplement module compile succeeded; supplement pytest passed 4 tests; the complete `tests/book7_parallel` suite passed 8 tests. The supplement suite checks all 61 transferred IDs against the pinned witness inventory, requires a theorem name per exact clause, checks witness references and cross-book API references, and rejects proof holes.
- Per-ID progress:

| Stable ID | Clause-specific supplement declarations | Status |
|---|---|---|
| `CIC:1716:p1@archive-7eb4bdf06c28` | `canon1716p1_confirmation_is_required_when_civil_law_requires_it`, `canon1716p1_no_civil_confirmation_rule_leaves_this_gate_open` | compiled/tested |
| `CIC:1716:p2@archive-7eb4bdf06c28` | `canon1716p2_civil_challenge_permission_routes_to_competent_first_grade_judge`, `canon1716p2_no_civil_challenge_right_creates_no_canonical_route_here` | compiled/tested |
| `CIC:1718:p1@archive-7eb4bdf06c28` | `canon1718p1_insufficient_inquiry_does_not_authorize_route_decision`, `canon1718p1_sufficient_elements_enable_but_do_not_determine_decision` | compiled/tested |
| `CIC:1718:p1i1@archive-7eb4bdf06c28` | `canon1718p1i1_absent_legal_conditions_process_is_not_possible`, `canon1718p1i1_feasibility_does_not_itself_assert_expediency` | compiled/tested |
| `CIC:1718:p1i2@archive-7eb4bdf06c28` | `canon1718p1i2_sufficient_pastoral_alternative_makes_process_unnecessary`, `canon1718p1i2_expedient_process_can_be_considered_when_no_alternative_suffices` | compiled/tested; c.1341 integration |
| `CIC:1718:p1i3@archive-7eb4bdf06c28` | `canon1718p1i3_legal_prohibition_blocks_extrajudicial_route`, `canon1718p1i3_judicial_route_remains_available_despite_decree_bar` | compiled/tested |
| `CIC:1719:main@archive-7eb4bdf06c28` | `canon1719_unneeded_investigative_records_are_secret_archived`, `canon1719_process_needed_records_not_routed_to_secret_archive_by_this_rule` | compiled/tested |
| `CIC:1720:main@archive-7eb4bdf06c28` | `canon1720_only_selected_decree_route_triggers_extrajudicial_procedure` | compiled/tested |
| `CIC:1720:maini1@archive-7eb4bdf06c28` | `canon1720i1_no_defense_without_properly_summoned_nonappearance_blocks_decree`, `canon1720i1_properly_summoned_neglect_is_the_explicit_exception` | compiled/tested |
| `CIC:1720:maini2@archive-7eb4bdf06c28` | `canon1720i2_two_assessors_and_complete_careful_review_are_required`, `canon1720i2_single_assessor_is_insufficient` | compiled/tested |
| `CIC:1720:maini3@archive-7eb4bdf06c28` | `canon1720i3_decree_requires_certain_unexpired_delict_and_reasoned_book_vi_safeguards`, `canon1720i3_extinguished_action_blocks_penal_decree` | compiled/tested; c.1342–1350 integration gate |
| `CIC:1722:main@archive-7eb4bdf06c28` | `canon1722_protective_measure_requires_hearing_citation_purpose_and_pending_process`, `canon1722_uncited_accused_blocks_protective_measure`, `canon1722_process_cessation_automatically_ends_precautionary_measure` | compiled/tested |
| `CIC:1723:p2@archive-7eb4bdf06c28` | `canon1723p2_no_advocate_requires_court_appointment_before_joinder`, `canon1723p2_court_appointment_ends_when_accused_selects_counsel` | compiled/tested |
