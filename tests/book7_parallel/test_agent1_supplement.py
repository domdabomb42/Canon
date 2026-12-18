import json
import re
from pathlib import Path

import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from stage4_book4_coverage import exact_span, pinned_page

WITNESS_SHA = "7eb4bdf06c284705ffcb26470d50b059b64bc6bce420224b5ee665a1cf4ec688"
CLAUSE_TEXTS = {
    "CIC:1572:maini4@archive-unspanned": (
        "4 utrum testimonii contestes habeat, aliisve probationis elementis confirmetur necne.",
        53981, 54066, "effb50eb8c53105fd33a0034b00835e73619d4a458ddc41128c813ae56ab199e",
    ),
    "CIC:1622:maini6@archive-unspanned": (
        "6 lata est contra partem legitime absentem, iuxta can. 1593, " + chr(0xA7) + " 2.",
        71208, 71273, "80fcbce7910e47336ab47a7ea8227caae2cc00ed5ccba58215f4e7f9ccb22399",
    ),
}
DECLARATIONS = {
    "CIC:1572:maini4@archive-unspanned": [
        "canon1572Item4ReviewComplies", "canon1572Item4EvaluationOmission",
        "canon1572Item4_compliance_iff_no_evaluation_or_factor_considered",
        "canon1572Item4_omitted_factors_fail_review",
        "canon1572Item4_no_evaluation_has_no_omission",
    ],
    "CIC:1622:maini6@archive-unspanned": [
        "canon1622Item6NullityGround", "canon1622Item6_ground_requires_both_facts",
        "canon1622Item6_no_sentence_against_party_no_ground",
        "canon1622Item6_no_legitimate_absence_no_ground",
    ],
}


def test_unspanned_rows_recover_unique_exact_hash_checked_source_spans():
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    for text, start, end, clause_hash in CLAUSE_TEXTS.values():
        assert page.count(text) == 1
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (start, end, clause_hash)


def test_each_recovered_id_maps_to_substantive_supplement_declarations():
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    for declarations in DECLARATIONS.values():
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem)\s+{re.escape(declaration)}\b", module)
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", module)


TRANSFERRED = {
    "CIC:1732:main@archive-7eb4bdf06c28": ["canon1732DecreeRulesApply", "canon1732_scope_requires_singular_external_act", "canon1732_pontifical_act_excluded", "canon1732_ecumenical_council_act_excluded"],
    "CIC:1733:p1@archive-7eb4bdf06c28": ["canon1733p1SettlementPath", "canon1733p1_mediation_is_not_a_precondition"],
    "CIC:1733:p2@archive-7eb4bdf06c28": ["canon1733p2BishopMayEstablishOffice", "canon1733p2_conference_direction_removes_only_fallback_permission", "canon1733p2_no_conference_direction_allows_bishop_establishment"],
    "CIC:1733:p3@archive-7eb4bdf06c28": ["canon1733p3OfficePriority", "canon1733p3SuperiorEncouragement", "canon1733p3_expired_term_removes_priority", "canon1733p3_no_hope_no_encouragement"],
    "CIC:1734:p1@archive-7eb4bdf06c28": ["canon1734p1RecoursePrecondition", "Canon1734PetitionSuspensionStatus", "canon1734p1SuspensionRequestStatus", "canon1734p1_absent_written_request_precludes_precondition", "canon1734p1_petition_also_requests_suspension", "canon1734p1_no_petition_no_suspension_request"],
    "CIC:1734:p3@archive-7eb4bdf06c28": ["Canon1734RequestSituation", "canon1734p3OrdinaryPriorRequestRulesApply", "canon1734p3_each_enumerated_exception_exempts_prior_request", "canon1734p3_ordinary_case_uses_prior_request_rule"],
    "CIC:1734:p3i1@archive-7eb4bdf06c28": ["canon1734p3_episcopal_appeal_exception"],
    "CIC:1734:p3i2@archive-7eb4bdf06c28": ["canon1734p3_hierarchical_decision_exception"],
    "CIC:1734:p3i3@archive-7eb4bdf06c28": ["canon1734p3_canon57_or_1735_exception"],
    "CIC:1735:main@archive-7eb4bdf06c28": ["Canon1735ClockStart", "canon1735ClockStart", "canon1735_timely_new_decree_starts_from_its_notification", "canon1735_no_decision_by_day_thirty_uses_day_thirty", "canon1735_day_thirty_is_in_timely_notification_window"],
    "CIC:1736:p1@archive-7eb4bdf06c28": ["canon1736p1PetitionSuspends", "canon1736p1_no_legal_suspensive_effect_no_petition_effect"],
    "CIC:1736:p2@archive-7eb4bdf06c28": ["canon1736p2InterimRequestAvailable", "canon1736p2SuperiorMayGrant", "canon1736p2_before_ten_days_no_interim_route", "canon1736p2_no_grave_cause_no_grant", "canon1736p2_safeguard_of_souls_is_required"],
    "CIC:1736:p3@archive-7eb4bdf06c28": ["canon1736p3RequiresReview", "canon1736p3_later_recourse_requires_review_when_suspension_under_p2", "canon1736p3_no_later_recourse_no_trigger"],
    "CIC:1736:p4@archive-7eb4bdf06c28": ["canon1736p4SuspensionCeases", "canon1736p4_timely_recourse_preserves_interim_suspension"],
    "CIC:1737:p1@archive-7eb4bdf06c28": ["canon1737p1RecoursePermitted", "canon1737p1TransmissionDuty", "canon1737p1_no_just_motive_no_permission", "canon1737p1_filing_with_author_requires_transmission"],
    "CIC:1737:p2@archive-7eb4bdf06c28": ["Canon1737DeadlineAnchor", "canon1737p2Timely", "canon1737p2Anchor", "canon1737p2_day_fifteen_in_time", "canon1737p2_day_sixteen_late", "canon1737p2_exception_case_uses_notification_anchor", "canon1737p2_other_case_uses_canon1735_anchor"],
    "CIC:1737:p3@archive-7eb4bdf06c28": ["canon1737p3DiscretionarySuspension", "canon1737p3_no_grave_cause_blocks_suspension", "canon1737p3_soul_safeguard_required"],
    "CIC:1738:main@archive-7eb4bdf06c28": ["canon1738CounselRight", "canon1738ExOfficioPatronDuty", "canon1738PersonalAppearanceOrder", "canon1738_no_patron_deficit_no_appointment", "canon1738_no_necessity_no_appointment", "canon1738_superior_may_order_personal_appearance"],
    "CIC:1739:main@archive-7eb4bdf06c28": ["Canon1739Remedy", "canon1739RemedyWithinAuthority", "canon1739_incompetent_superior_cannot_use_listed_remedy", "canon1739_case_must_warrant_listed_remedy", "canon1739_conditional_remedies_require_expediency", "canon1739_each_remedy_is_represented"],
}


def test_all_nineteen_transferred_rows_match_pinned_latin_and_hash():
    inventory = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in inventory["clauses"]}
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    assert len(TRANSFERRED) == 19
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    for stable_id, declarations in TRANSFERRED.items():
        row = rows[stable_id]
        text = row["latin_text"]
        source_ref = row["source_reference"]
        assert row["source_reference"]["sha256"] == WITNESS_SHA
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None and page.count(text) == 1
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (
            source_ref["start"], source_ref["end"], source_ref["clause_text_sha256"]
        )
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem|inductive)\s+{re.escape(declaration)}\b", module)


FINAL_TRANSFERRED = {
    "CIC:1741:main@archive-7eb4bdf06c28": ["Canon1741GroundFacts", "canon1741EnumeratedGrounds", "canon1741_main_any_enumerated_ground", "canon1741_five_listed_causes_do_not_exclude_other_causes"],
    "CIC:1741:maini1@archive-7eb4bdf06c28": ["canon1741i1Ground", "canon1741i1_no_grave_communion_harm_no_ground"],
    "CIC:1741:maini2@archive-7eb4bdf06c28": ["canon1741i2Ground", "canon1741i2_no_useful_incapacity_no_ground"],
    "CIC:1741:maini3@archive-7eb4bdf06c28": ["canon1741i3Ground", "canon1741i3_reputation_or_durable_aversion_suffices"],
    "CIC:1741:maini4@archive-7eb4bdf06c28": ["canon1741i4Ground", "canon1741i4_no_persistence_after_warning_no_ground"],
    "CIC:1741:maini5@archive-7eb4bdf06c28": ["canon1741i5Ground", "canon1741i5_other_remedy_blocks_this_ground"],
    "CIC:1742:p2@archive-7eb4bdf06c28": ["canon1742p2SpecialRoute", "canon1742p2_member_uses_canon682_route", "canon1742p2_nonmember_not_routed_by_this_clause"],
    "CIC:1743:main@archive-7eb4bdf06c28": ["canon1743ConditionalResignationEffective", "canon1743_unaccepted_condition_does_not_effect_conditional_resignation", "canon1743_unacceptable_condition_does_not_effect_conditional_resignation", "canon1743_pure_resignation_has_no_condition_gate"],
    "CIC:1744:p1@archive-7eb4bdf06c28": ["canon1744p1RepeatInvitationRequired", "canon1744p1ResponsePeriodExtended", "canon1744p1_first_nonresponse_triggers_repeat", "canon1744p1_repeat_must_extend_period"],
    "CIC:1744:p2@archive-7eb4bdf06c28": ["canon1744p2RemovalDecreeRequired", "canon1744p2_impeded_nonresponse_alone_does_not_trigger", "canon1744p2_reasoned_refusal_alone_does_not_trigger"],
    "CIC:1745:main@archive-7eb4bdf06c28": ["Canon1745ContestedProcess", "canon1745ProcessComplete", "canon1745_no_consultation_no_complete_process", "canon1745_no_decision_no_complete_process"],
    "CIC:1745:maini1@archive-7eb4bdf06c28": ["canon1745i1ProcedureGate", "canon1745i1_without_file_inspection_gate_fails"],
    "CIC:1745:maini2@archive-7eb4bdf06c28": ["canon1745i2ConsultationGate", "canon1745i2_no_required_consultation_gate_fails"],
    "CIC:1745:maini3@archive-7eb4bdf06c28": ["canon1745i3FinalDecisionGate", "canon1745i3_no_determination_no_decree"],
    "CIC:1746:main@archive-7eb4bdf06c28": ["canon1746PastoralProvisionRequired", "canon1746_no_removal_no_provision_duty", "canon1746_no_suitable_office_or_permitted_pension_no_route"],
    "CIC:1747:p1@archive-7eb4bdf06c28": ["Canon1747Handover", "canon1747p1HandoverCompliant", "canon1747p1_removedPastorMustCompleteAllHandoverActs"],
    "CIC:1747:p2@archive-7eb4bdf06c28": ["canon1747p2ResidenceUse", "canon1747p2_necessity_ended_restores_house_vacation"],
    "CIC:1747:p3@archive-7eb4bdf06c28": ["canon1747p3NewPastorAppointmentAllowed", "canon1747p3AdministratorRequired", "canon1747p3_pending_recourse_bars_new_pastor_and_requires_administrator"],
    "CIC:1748:main@archive-7eb4bdf06c28": ["canon1748WrittenProposalPermitted", "canon1748ConsentToTransfer", "canon1748_no_qualifying_need_no_proposal", "canon1748_proposal_alone_not_consent"],
    "CIC:1749:main@archive-7eb4bdf06c28": ["canon1749WrittenReasonsRequired", "canon1749_declining_transfer_requires_written_reasons"],
    "CIC:1750:main@archive-7eb4bdf06c28": ["Canon1750Review", "canon1750ReviewCompliant", "canon1750_maintained_proposal_requires_consultation_and_weighting", "canon1750_judged_necessary_requires_renewed_exhortation"],
    "CIC:1751:p1@archive-7eb4bdf06c28": ["canon1751p1TransferDecreeGate", "canon1751p1VacancyIsFuture", "canon1751p1_no_prior_steps_no_decree"],
    "CIC:1751:p2@archive-7eb4bdf06c28": ["canon1751p2VacancyDeclarationGate", "canon1751p2_before_set_time_no_vacancy_declaration"],
    "CIC:1752:main@archive-7eb4bdf06c28": ["Canon1752TransferReview", "canon1752TransferReviewSufficient", "canon1752_transfer_requires_1747_safeguards_and_equity_and_souls", "canon1752_failure_to_protect_souls_blocks_review_only_for_transfer"],
}


def test_all_final_twenty_four_rows_match_pinned_latin_hashes_and_declarations():
    inventory = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in inventory["clauses"]}
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    assert len(FINAL_TRANSFERRED) == 24
    for stable_id, declarations in FINAL_TRANSFERRED.items():
        row = rows[stable_id]
        text = row["latin_text"]
        src = row["source_reference"]
        assert src["sha256"] == WITNESS_SHA
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None and page.count(text) == 1
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (
            src["start"], src["end"], src["clause_text_sha256"]
        )
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem|inductive|structure)\s+{re.escape(declaration)}\b", module)


UNRESOLVED_SPLIT_IDS = [
    "CIC:1675:p1@archive-unspanned", "CIC:1675:p2@archive-unspanned",
    "CIC:1677:p3@archive-unspanned", "CIC:1677:p4@archive-unspanned",
    "CIC:1684:p1@archive-unspanned", "CIC:1684:p2@archive-unspanned",
]
EXISTING_SOURCE_ROWS_FOR_SPLITS = [
    "CIC:1675:main@archive-7eb4bdf06c28",
    "CIC:1677:p1@archive-7eb4bdf06c28", "CIC:1677:p1i1@archive-7eb4bdf06c28",
    "CIC:1677:p1i2@archive-7eb4bdf06c28", "CIC:1677:p2@archive-7eb4bdf06c28",
    "CIC:1684:main@archive-7eb4bdf06c28", "CIC:1684:maini1@archive-7eb4bdf06c28",
    "CIC:1684:maini2@archive-7eb4bdf06c28", "CIC:1684:maini3@archive-7eb4bdf06c28",
]


def test_six_archive_unspanned_ids_remain_blocked_without_fabricated_text():
    inventory = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in inventory["clauses"]}
    assert len(UNRESOLVED_SPLIT_IDS) == 6
    for stable_id in UNRESOLVED_SPLIT_IDS:
        row = rows[stable_id]
        assert row["latin_text"] is None
        assert row["english_text"] is None
        assert row["source_reference"]["source_transcription_status"] == "no_unique_exact_clause_span"
        assert row["source_reference"]["start"] is None
        assert row["source_reference"]["end"] is None
        assert "No unique exact Latin clause span" in row["source_or_mapping_blocker"]


def test_neighboring_pinned_clauses_reconcile_but_do_not_supply_the_six_splits():
    inventory = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in inventory["clauses"]}
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    for stable_id in EXISTING_SOURCE_ROWS_FOR_SPLITS:
        row = rows[stable_id]
        text = row["latin_text"]
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None and page.count(text) == 1
        ref = row["source_reference"]
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (
            ref["start"], ref["end"], ref["clause_text_sha256"]
        )
    # Both cached Vatican witnesses have the same subdivisions: c.1677 has
    # paragraphs 1 and 2; cc.1675 and 1684 have no paragraph marker supporting
    # these additional split IDs.
    english_sha = "a0731fe9d5d0500ecb5d38fb008bd41c4f130bd5b7f1b267d47bbebd80a1fd64"
    for witness_sha in (WITNESS_SHA, english_sha):
        witness = next(s for s in sources if s["sha256"] == witness_sha)
        witness_page = pinned_page(witness)
        def canon_text(canon, next_canon):
            start = witness_page.index(f"Can. {canon}")
            end = witness_page.index(f"Can. {next_canon}", start + 1)
            return witness_page[start:end]
        assert canon_text(1675, 1676).count(chr(0xA7)) == 0
        assert len(re.findall(chr(0xA7) + r" [12]\.", canon_text(1677, 1678))) == 2
        assert canon_text(1684, 1685).count(chr(0xA7)) == 0


MARRIAGE_PROCESS_TRANSFERRED = {
    "CIC:1692:p1@archive-7eb4bdf06c28": ["Canon1692SeparationDecision", "canon1692p1EcclesiasticalDecisionAvailable", "canon1692p1_unbaptized_case_outside_this_route", "canon1692p1_particular_law_alternative_qualifies_route"],
    "CIC:1692:p2@archive-7eb4bdf06c28": ["canon1692p2CivilForumPermission", "canon1692p2_no_civil_eligibility_no_permission", "canon1692p2_circumstances_must_be_weighed"],
    "CIC:1692:p3@archive-7eb4bdf06c28": ["canon1692p3InitialCivilForumReferralDuty", "canon1692p3_not_only_civil_effects_no_referral_duty", "canon1692p3_referral_preserves_paragraph2_requirement"],
    "CIC:1699:p1@archive-7eb4bdf06c28": ["canon1699p1CompetentBishop", "canon1699p1InstructionDuty", "canon1699p1_wrongBishop_no_instruction_duty", "canon1699p1_unfounded_petition_no_instruction_trigger"],
    "CIC:1699:p2@archive-7eb4bdf06c28": ["canon1699p2ConsultApostolicSeeDuty", "canon1699p2_special_difficulty_requires_consultation", "canon1699p2_no_special_difficulty_no_duty"],
    "CIC:1699:p3@archive-7eb4bdf06c28": ["canon1699p3RecourseAvailable", "canon1699p3_rejection_opens_recourse", "canon1699p3_no_rejection_no_recourse_from_this_rule"],
    "CIC:1700:p1@archive-7eb4bdf06c28": ["Canon1700Instructor", "canon1700p1OrdinaryEntrustmentAvailable", "canon1700p1_c1681_exception_blocks_ordinary_entrustment", "canon1700p1_no_same_marriage_nullity_allows_ordinary_route"],
    "CIC:1700:p2@archive-7eb4bdf06c28": ["canon1700p2SameTribunalInstruction", "canon1700p2_sameMarriageNullityRequiresSameTribunal", "canon1700p2_differentMarriage_doesNotTriggerSameTribunalRule"],
    "CIC:1701:p1@archive-7eb4bdf06c28": ["canon1701p1BondDefenderMustIntervene", "canon1701p1_defenderInterventionMandatory"],
    "CIC:1701:p2@archive-7eb4bdf06c28": ["canon1701p2PatronAdmitted", "canon1701p2ExpertAssistancePermitted", "canon1701p2_patron_exclusion", "canon1701p2_no_difficulty_no_expert_assistance", "canon1701p2_bishop_permission_is_required"],
    "CIC:1702:main@archive-7eb4bdf06c28": ["Canon1702HearingRecord", "canon1702EachSpouseHeard", "canon1702ProofRulesAppliedWhereCompatible", "canon1702_bothSpousesMustBeHeard", "canon1702_incompatibleEvidenceRuleNotImported"],
    "CIC:1703:p1@archive-7eb4bdf06c28": ["canon1703p1PublicationOfActsAllowed", "canon1703p1PrudentNoticeRequired", "canon1703p1_no_publication", "canon1703p1_no_serious_obstacle_no_special_notice_duty"],
    "CIC:1703:p2@archive-7eb4bdf06c28": ["canon1703p2RequestedProofAccessPermitted", "canon1703p2ObservationTimeMayBeSet", "canon1703p2_no_request_no_disclosure_permission", "canon1703p2_no_shown_proof_no_observation_period"],
    "CIC:1704:p1@archive-7eb4bdf06c28": ["Canon1704DispositionRecord", "canon1704p1ReportAndVotumComplete", "canon1704p1_completedInstructionRequiresActsAndReportAndVotum"],
    "CIC:1704:p2@archive-7eb4bdf06c28": ["canon1704p2ObservationsInInstructionForum", "canon1704p2VotumBelongsToEntrustingBishop", "canon1704p2ActsAndReportReturned", "canon1704p2_delegation_preserves_votum_and_observations_roles"],
}


def test_fifteen_marriage_process_rows_match_exact_pinned_source_and_declarations():
    inventory = json.loads((ROOT / "review/stage4/book7-parallel/master-inventory.json").read_text(encoding="utf-8"))
    rows = {row["stable_id"]: row for row in inventory["clauses"]}
    sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
    source = next(s for s in sources if s["sha256"] == WITNESS_SHA)
    page = pinned_page(source)
    module = (ROOT / "CanonLaw/BookVII/Parallel/Agent1Supplement.lean").read_text(encoding="utf-8")
    assert len(MARRIAGE_PROCESS_TRANSFERRED) == 15
    for stable_id, declarations in MARRIAGE_PROCESS_TRANSFERRED.items():
        row = rows[stable_id]
        ref = row["source_reference"]
        text = row["latin_text"]
        assert ref["sha256"] == WITNESS_SHA
        span = exact_span(text, {"start": 0, "end": len(page)}, page, source)
        assert span is not None and page.count(text) == 1
        assert (span["start"], span["end"], span["clause_text_sha256"]) == (
            ref["start"], ref["end"], ref["clause_text_sha256"]
        )
        for declaration in declarations:
            assert re.search(rf"\b(?:def|theorem|inductive|structure)\s+{re.escape(declaration)}\b", module)
