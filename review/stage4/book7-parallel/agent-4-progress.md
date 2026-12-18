# book7-agent-4 progress

- Assigned: 144 source-witness stable IDs, all pinned to archive witness `archive-7eb4bdf06c28`.
- Compiled and source-mapping-tested draft: 144/144 (cc.1654â€“1669 and 1692â€“1752). Mathematical adequacy audit remains; do not yet count these as complete. Remaining source rows without a draft: 0/144.
- Draft tranche exact IDs (27):
  `CIC:1654:p1@archive-7eb4bdf06c28`, `CIC:1654:p2@archive-7eb4bdf06c28`,
  `CIC:1655:p1@archive-7eb4bdf06c28`, `CIC:1655:p2@archive-7eb4bdf06c28`,
  `CIC:1656:p1@archive-7eb4bdf06c28`, `CIC:1656:p2@archive-7eb4bdf06c28`,
  `CIC:1657:main@archive-7eb4bdf06c28`, `CIC:1658:p1@archive-7eb4bdf06c28`,
  `CIC:1658:p1i1@archive-7eb4bdf06c28`, `CIC:1658:p1i2@archive-7eb4bdf06c28`,
  `CIC:1658:p2@archive-7eb4bdf06c28`, `CIC:1659:p1@archive-7eb4bdf06c28`,
  `CIC:1659:p2@archive-7eb4bdf06c28`, `CIC:1660:main@archive-7eb4bdf06c28`,
  `CIC:1661:p1@archive-7eb4bdf06c28`, `CIC:1661:p2@archive-7eb4bdf06c28`,
  `CIC:1662:main@archive-7eb4bdf06c28`, `CIC:1663:p1@archive-7eb4bdf06c28`,
  `CIC:1663:p2@archive-7eb4bdf06c28`, `CIC:1664:main@archive-7eb4bdf06c28`,
  `CIC:1665:main@archive-7eb4bdf06c28`, `CIC:1666:main@archive-7eb4bdf06c28`,
  `CIC:1667:main@archive-7eb4bdf06c28`, `CIC:1668:p1@archive-7eb4bdf06c28`,
  `CIC:1668:p2@archive-7eb4bdf06c28`, `CIC:1668:p3@archive-7eb4bdf06c28`,
  `CIC:1669:main@archive-7eb4bdf06c28`.
- Current canon: c.1669 drafted; next c.1692. All 144 assignment rows have exact Latin/source clause spans in the local coverage inventory; no source gaps reported.
- Validation: `python tools/generate_lean.py` passed; `lake build CanonLaw.BookVII.ProceduralRules CanonLaw.BookVII.SentenceProcedure` passed; direct `lake env lean CanonLaw/BookVII/Parallel/Agent4.lean` passed (unused-variable warnings); current owned pytest suite passes (4 tests). Source-row checks cover all 144 exact witness IDs, and every ID maps to a declaration whose canon-and-clause prefix is checked. Models still require clause-by-clause mathematical adequacy review before completion.
- Pace/ETA: all 144 draft rows are now present; substantive review is still pending, so no reliable completion pace or ETA is available.
- Blockers/shared API requests: none so far. Procedure does not infer penal guilt or actual judicial decisions.

## Declaration draft mapping

| Stable ID | Current declaration | State |
|---|---|---|
| `CIC:1654:p1@archive-7eb4bdf06c28` | `canon1654p1_executor_without_discretion_follows_obvious_text` | draft, module compiles |
| `CIC:1654:p2@archive-7eb4bdf06c28` | `canon1654p2_executor_can_review_execution_exception_not_merits`; `canon1654p2_known_null_or_manifestly_unjust_sentence_stops_execution` | draft, module compiles |
| `CIC:1655:p1@archive-7eb4bdf06c28` | `canon1655p1_real_award_transfer_requires_res_judicata` | draft, module compiles |
| `CIC:1655:p2@archive-7eb4bdf06c28` | `canon1655p2_personal_performance_deadline_has_statutory_bounds`; `canon1655p2_fourteen_days_is_too_short`; `canon1655p2_six_months_is_allowed`; `canon1655p2_more_than_six_months_is_too_long` | draft, module compiles |
| `CIC:1656:p1@archive-7eb4bdf06c28` | `canon1656p1_ordinary_process_request_displaces_oral_route`; `canon1656p1_oral_route_requires_legal_permission` | draft, module compiles |
| `CIC:1656:p2@archive-7eb4bdf06c28` | `canon1656p2_oral_process_in_excluded_case_invalidates_acts` | draft, module compiles |
| `CIC:1657:main@archive-7eb4bdf06c28` | `canon1657_first_instance_oral_process_uses_one_judge` | draft, module compiles |
| `CIC:1658:p1@archive-7eb4bdf06c28` | `canon1658p1_libellus_contains_every_additional_statutory_requirement` | draft, module compiles |
| `CIC:1658:p1i1@archive-7eb4bdf06c28` | `canon1658p1i1_libellus_facts_are_brief_complete_and_clear` | draft, module compiles |
| `CIC:1658:p1i2@archive-7eb4bdf06c28` | `canon1658p1i2_unavailable_proof_is_identified_for_prompt_collection` | draft, module compiles |
| `CIC:1658:p2@archive-7eb4bdf06c28` | `canon1658p2_grounding_documents_are_attached_authentically` | draft, module compiles |
| `CIC:1659:p1@archive-7eb4bdf06c28` | `canon1659p1_order_issues_within_three_days_after_conditions`; `canon1659p1_fourth_day_is_late`; `canon1659p1_respondent_has_up_to_fifteen_days`; `canon1659p1_fifteen_days_allowed` | draft, module compiles |
| `CIC:1659:p2@archive-7eb4bdf06c28` | `canon1659p2_proper_notification_carries_citation_effect` | draft, module compiles |
| `CIC:1660:main@archive-7eb4bdf06c28` | `canon1660_material_exception_requires_actor_response_period` | draft, module compiles |
| `CIC:1661:p1@archive-7eb4bdf06c28` | `canon1661p1_hearing_is_set_within_thirty_days_after_response_periods`; `canon1661p1_thirty_day_hearing_limit_includes_boundary` | draft, module compiles |
| `CIC:1661:p2@archive-7eb4bdf06c28` | `canon1661p2_written_statement_must_precede_hearing_by_three_days`; `canon1661p2_two_days_is_insufficient` | draft, module compiles |
| `CIC:1662:main@archive-7eb4bdf06c28` | `canon1662_preliminary_questions_precede_evidence_and_merits` | draft, module compiles |
| `CIC:1663:p1@archive-7eb4bdf06c28` | `canon1663p1_proof_is_collected_at_hearing` | draft, module compiles |
| `CIC:1663:p2@archive-7eb4bdf06c28` | `canon1663p2_party_or_advocate_can_attend_examination` | draft, module compiles |
| `CIC:1664:main@archive-7eb4bdf06c28` | `canon1664_minutes_are_notarial_substantive_summary_signed_by_deponent` | draft, module compiles |
| `CIC:1665:main@archive-7eb4bdf06c28` | `canon1665_after_first_witness_new_proof_requires_canon1600`; `canon1665_before_witness_uses_canon1452` | draft, module compiles |
| `CIC:1666:main@archive-7eb4bdf06c28` | `canon1666_incomplete_evidence_requires_another_hearing` | draft, module compiles |
| `CIC:1667:main@archive-7eb4bdf06c28` | `canon1667_oral_discussion_occurs_in_hearing_after_proof_collection` | draft, module compiles |
| `CIC:1668:p1@archive-7eb4bdf06c28` | `canon1668p1_immediate_decision_requires_complete_unimpeded_instruction` | draft, module compiles |
| `CIC:1668:p2@archive-7eb4bdf06c28` | `canon1668p2_deferral_requires_just_cause_and_at_most_five_useful_days`; `canon1668p2_fifth_useful_day_is_within_limit` | draft, module compiles |
| `CIC:1668:p3@archive-7eb4bdf06c28` | `canon1668p3_fifteen_day_ordinary_notification_target` | draft, module compiles |
| `CIC:1669:main@archive-7eb4bdf06c28` | `canon1669_appeal_review_finds_excluded_oral_process_requires_nullity_and_remand` | draft, module compiles |

## Subsequent draft tranche (cc.1692-1752): compiled drafts, adequacy still pending

The module now has canon-and-subclause draft declarations through c.1752. Direct `lake env lean CanonLaw/BookVII/Parallel/Agent4.lean` passes after proof fixes. All rows remain drafts until adequacy is audited. The initial 27 rows c.1654-1669 have a hand-authored source mapping table and direct compile; the rest have canon-and-clause-name-derived mapping checks, but declarations for subdivisions still require human review for semantic alignment.

Draft stable IDs added after the first tranche:

- `CIC:1692:p1@archive-7eb4bdf06c28`, `CIC:1692:p2@archive-7eb4bdf06c28`, `CIC:1692:p3@archive-7eb4bdf06c28`, `CIC:1693:p1@archive-7eb4bdf06c28`, `CIC:1693:p2@archive-7eb4bdf06c28`, `CIC:1694:main@archive-7eb4bdf06c28`, `CIC:1695:main@archive-7eb4bdf06c28`, `CIC:1696:main@archive-7eb4bdf06c28`, `CIC:1697:main@archive-7eb4bdf06c28`.
- `CIC:1698:p1@archive-7eb4bdf06c28`, `CIC:1698:p2@archive-7eb4bdf06c28`, `CIC:1699:p1@archive-7eb4bdf06c28`, `CIC:1699:p2@archive-7eb4bdf06c28`, `CIC:1699:p3@archive-7eb4bdf06c28`, `CIC:1700:p1@archive-7eb4bdf06c28`, `CIC:1700:p2@archive-7eb4bdf06c28`, `CIC:1701:p1@archive-7eb4bdf06c28`, `CIC:1701:p2@archive-7eb4bdf06c28`, `CIC:1702:main@archive-7eb4bdf06c28`, `CIC:1703:p1@archive-7eb4bdf06c28`, `CIC:1703:p2@archive-7eb4bdf06c28`, `CIC:1704:p1@archive-7eb4bdf06c28`, `CIC:1704:p2@archive-7eb4bdf06c28`, `CIC:1705:p1@archive-7eb4bdf06c28`, `CIC:1705:p2@archive-7eb4bdf06c28`, `CIC:1705:p3@archive-7eb4bdf06c28`, `CIC:1706:main@archive-7eb4bdf06c28`, `CIC:1707:p1@archive-7eb4bdf06c28`, `CIC:1707:p2@archive-7eb4bdf06c28`, `CIC:1707:p3@archive-7eb4bdf06c28`.
- `CIC:1708:main@archive-7eb4bdf06c28`, `CIC:1709:p1@archive-7eb4bdf06c28`, `CIC:1709:p2@archive-7eb4bdf06c28`, `CIC:1710:main@archive-7eb4bdf06c28`, `CIC:1711:main@archive-7eb4bdf06c28`, `CIC:1712:main@archive-7eb4bdf06c28`, `CIC:1713:main@archive-7eb4bdf06c28`, `CIC:1714:main@archive-7eb4bdf06c28`, `CIC:1715:p1@archive-7eb4bdf06c28`, `CIC:1715:p2@archive-7eb4bdf06c28`, `CIC:1716:p1@archive-7eb4bdf06c28`, `CIC:1716:p2@archive-7eb4bdf06c28`.
- `CIC:1717:p2@archive-7eb4bdf06c28`, `CIC:1717:p3@archive-7eb4bdf06c28`, `CIC:1718:p1@archive-7eb4bdf06c28`, `CIC:1718:p1i1@archive-7eb4bdf06c28`, `CIC:1718:p1i2@archive-7eb4bdf06c28`, `CIC:1718:p1i3@archive-7eb4bdf06c28`, `CIC:1718:p2@archive-7eb4bdf06c28`, `CIC:1718:p3@archive-7eb4bdf06c28`, `CIC:1718:p4@archive-7eb4bdf06c28`, `CIC:1719:main@archive-7eb4bdf06c28`, `CIC:1720:main@archive-7eb4bdf06c28`, `CIC:1720:maini1@archive-7eb4bdf06c28`, `CIC:1720:maini2@archive-7eb4bdf06c28`, `CIC:1720:maini3@archive-7eb4bdf06c28`, `CIC:1721:p2@archive-7eb4bdf06c28`, `CIC:1722:main@archive-7eb4bdf06c28`, `CIC:1723:p1@archive-7eb4bdf06c28`, `CIC:1723:p2@archive-7eb4bdf06c28`, `CIC:1724:p1@archive-7eb4bdf06c28`, `CIC:1724:p2@archive-7eb4bdf06c28`, `CIC:1725:main@archive-7eb4bdf06c28`, `CIC:1726:main@archive-7eb4bdf06c28`, `CIC:1727:p1@archive-7eb4bdf06c28`, `CIC:1727:p2@archive-7eb4bdf06c28`, `CIC:1728:p1@archive-7eb4bdf06c28`, `CIC:1728:p2@archive-7eb4bdf06c28`, `CIC:1729:p1@archive-7eb4bdf06c28`, `CIC:1729:p2@archive-7eb4bdf06c28`, `CIC:1729:p3@archive-7eb4bdf06c28`, `CIC:1730:p1@archive-7eb4bdf06c28`, `CIC:1730:p2@archive-7eb4bdf06c28`, `CIC:1731:main@archive-7eb4bdf06c28`.

Current canon: c.1752. All 144 assignment IDs have source-backed draft declarations; all have automated source-ID-to-clause-name-derived theorem-prefix checks. The first 27 rows additionally have an explicit stable-ID-to-theorem-name table. Direct module compilation through c.1752 passes. All 144 still need mathematical adequacy review. Source blockers: none recorded.

## Latest validation and adequacy status

- Current canon: c.1752; source rows assigned/drafted: 144/144; rows with source-IDâ†’clause-specific declaration-prefix checks: 144/144; mathematically complete after clause-specific adequacy review: 0/144.
- The first tranche was strengthened with explicit executor disposition, proper-notice citation effect, response opportunity on exceptions, hearing-exclusion conditions, same-hearing discussion, and appeal nullity/remand outcomes. It still needs formalized countermodels and a full clause-by-clause adequacy audit before promotion.
- All 144 source IDs now have tests of exact pinned-witness identity, source hash, source coordinate/span, exact transcription status, local Latin availability, and declaration prefix derived from the source clause ID. The first 27 additionally have an explicit hand-authored theorem-name table. `python -m pytest tests/book7_parallel/test_agent4.py -q`: 4 passed.
- Direct `lake env lean CanonLaw/BookVII/Parallel/Agent4.lean`: passed through c.1752, with unused-variable warnings only.
- A full `lake build` was started and interrupted at 223/1948 after multiple unrelated toolchain errors loading missing standard-library `.olean` files in Book V (including `Std/Data/ExtHashMap/Lemmas.olean` and `Std/Data/DTreeMap/Lemmas.olean.private`). It did not finish. Coordinator requested no rerun before integrated build.
- Adequacy review corrections: c.1692 Â§2 now models the source's disjunction (no civil effects from an ecclesial decision OR a predicted civil decision compatible with divine law) plus diocesan permission; c.1692 Â§3 carries forward the Â§2 permission. c.1707 Â§2 now permits moral certainty from testimony OR public reputation, rather than incorrectly requiring both. c.1663 Â§2 now grants examination access specifically to parties and advocates and gives no such derived right to an unrelated observer. These substantive changes compile and pass all four owned tests.
- Remaining adequacy audit: still 0/144 mathematically complete. Numerous declarations take legal facts as explicit inputs; they do not certify that source predicates are satisfied in real proceedings. Continue reviewing the full text against each mapped declaration, refine state transitions and boundary/negative cases, and do not promote a row based only on a matching declaration prefix.
- Source-to-model review covers all 124 retained Agent4 rows. A further 10 rows from the original audit set are reserved for Agent3 independent review, completing the 20 transferred IDs. No retained rows are mathematically complete yet; the declarations remain draft/partial pending adequacy remediation.
- Added explicit transition systems for administrative recourse and pastor removal, covering guarded phase changes, c.1734's ten-useful-day petition, c.1735's 30-day decision/silence branch, c.1737's 15-useful-day appeal boundary, mandatory priest consultation, renewed invitation after silence, and a defense stage before a contested removal decision. Boundary and rejected-transition theorems compile.
- Added c.1748-1751 transfer stages from written proposal through reasoned refusal, two-consultor review, repeated exhortation, decree, and vacancy only after the fixed period. Also refined c.1721 p2's upper-tribunal promoter role, c.1729 p3's independent vs unified damages appeals, and c.1734 Â§3's three typed prior-petition exceptions.
- Added explicit report, submission, and notification structures for cc.1701 and 1704-1706: mandatory defender participation, instructor delivery of completed acts and report, episcopal opinions on non-consummation/just cause/grace, remote-forum defender observations, complete submission to the Apostolic See, and notice to parties plus both parish registers.
- Reviewed all oral-process rows cc.1654-1669 against their exact Latin. Added referral+notice fields for c.1654 Â§2, the general c.1504 libellus gate, 15-day lower and 180-day upper performance boundaries, third-day citation and three-day prehearing boundaries, and c.1418's exception to hearing-based proof collection. These remain drafts: several declarations are still close to extracted predicates or assumed fact inputs and need richer negative/countermodel evidence.
- Reviewed separation and presumed-death rules in cc.1693-1698 and 1707: ordinary process may be requested by either a party or promoter; exclusive decision/grant authority is distinguished with an authority type; a long absence without an episcopal declaration does not itself release the spouse. This batch was already in progress before coordinator reassigned the first 20 unaudited IDs for independent review; do not perform further work on those IDs pending coordinator confirmation.
- Reviewed cc.1716-1718 and 1723 p2: arbitration confirmation/challenge routes, investigator good-name/auditor safeguards, all penal disposition routes and consultation constraints, and court-appointed defense counsel's continuing tenure until replacement. The c.1718 Â§4 rule models consideration for damages resolution when party consent is present, without forcing settlement.
- Reviewed cc.1720-1731: nonjudicial penal decree prerequisites, precautionary measure grounds/revocation, defense counsel invitation and tenure, prosecutorial renunciation limits, final-word rights, acquittal precedence, appeal grounds, no compelled confession/oath, damaged-party participation deadlines, separate/unified damages appeals, delayed damages adjudication, and the lack of a civil right from a penal sentence absent intervention. New typed notice/claim/appeal predicates and negative cases compile.
- Reviewed the remaining assigned recourse/transfer rows cc.1732-1739, 1742 p2, 1743, 1746-1747, and 1752. Recourse coverage now distinguishes external singular decrees from excluded Papal/Council acts, models mediation windows, stay lapse/appeal initiation and available superior remedies. Transfer safeguards include legally accepted conditional resignation, post-removal alternatives, rectory exception, interim administration during appeal, and canonical equity/salvation constraints. These remain drafts pending independent proof adequacy review.
- Latest checks: direct module compile passes through c.1752; `python -m pytest tests/book7_parallel/test_agent4.py -q`: 4 passed. No full build rerun per coordinator request.
- Transfer-owned IDs (do not modify until coordinator redirects): `CIC:1693:p1@archive-7eb4bdf06c28`, `CIC:1693:p2@archive-7eb4bdf06c28`, `CIC:1694:main@archive-7eb4bdf06c28`, `CIC:1695:main@archive-7eb4bdf06c28`, `CIC:1696:main@archive-7eb4bdf06c28`, `CIC:1697:main@archive-7eb4bdf06c28`, `CIC:1698:p1@archive-7eb4bdf06c28`, `CIC:1698:p2@archive-7eb4bdf06c28`, `CIC:1707:p1@archive-7eb4bdf06c28`, `CIC:1707:p3@archive-7eb4bdf06c28`, `CIC:1708:main@archive-7eb4bdf06c28`, `CIC:1709:p1@archive-7eb4bdf06c28`, `CIC:1709:p2@archive-7eb4bdf06c28`, `CIC:1710:main@archive-7eb4bdf06c28`, `CIC:1711:main@archive-7eb4bdf06c28`, `CIC:1712:main@archive-7eb4bdf06c28`, `CIC:1713:main@archive-7eb4bdf06c28`, `CIC:1714:main@archive-7eb4bdf06c28`, `CIC:1715:p1@archive-7eb4bdf06c28`, `CIC:1715:p2@archive-7eb4bdf06c28`. All 20 remain draft pending independent Agent3 review; 124 retained rows have been reviewed, with 0 adequate/complete.

## c.1732-1752 declaration candidates by exact ID (compile-checked, not adequacy-checked)

| Stable ID | Clause-specific declaration candidates | Status |
|---|---|---|
| `CIC:1732:main@archive-7eb4bdf06c28` | `canon1732_rules_cover_external_singular_administrative_acts` | draft; needs semantic audit |
| `CIC:1733:p1@archive-7eb4bdf06c28` | `canon1733p1_amicable_resolution_preferred` | draft; needs semantic audit |
| `CIC:1733:p2@archive-7eb4bdf06c28` | `canon1733p2_mediation_office_may_be_established_by_conference_or_bishop` | draft; needs semantic audit |
| `CIC:1733:p3@archive-7eb4bdf06c28` | `canon1733p3_mediation_operates_while_recourse_deadline_open` | draft; needs semantic audit |
| `CIC:1734:p1@archive-7eb4bdf06c28` | `canon1734p1_prior_written_revocation_request_required_unless_exception`, `canon1734p1_revocation_request_implies_suspension_requested` | draft; needs semantic audit |
| `CIC:1734:p3@archive-7eb4bdf06c28` | `canon1734p3_exceptions_bypass_prior_petition` | draft; needs semantic audit |
| `CIC:1734:p3i1@archive-7eb4bdf06c28` | `canon1734p3i1_episcopal_appeal_from_subordinate_decree_is_exception` | draft; needs semantic audit |
| `CIC:1734:p3i2@archive-7eb4bdf06c28` | `canon1734p3i2_appeal_from_hierarchical_decision_is_exception_unless_bishop` | draft; needs semantic audit |
| `CIC:1734:p3i3@archive-7eb4bdf06c28` | `canon1734p3i3_canons_57_and_1735_recourses_are_exceptions` | draft; needs semantic audit |
| `CIC:1735:main@archive-7eb4bdf06c28` | `canon1735_new_decision_within_thirty_days_resets_appeal_clock`, `canon1735_thirty_days_silence_starts_appeal_time` | draft; needs semantic audit |
| `CIC:1736:p1@archive-7eb4bdf06c28` | `canon1736p1_suspensive_matter_petition_has_same_suspensive_effect` | draft; needs semantic audit |
| `CIC:1736:p2@archive-7eb4bdf06c28` | `canon1736p2_interim_suspension_needs_ten_days_and_grave_reason` | draft; needs semantic audit |
| `CIC:1736:p3@archive-7eb4bdf06c28` | `canon1736p3_reviewer_confirms_or_revokes_interim_suspension` | draft; needs semantic audit |
| `CIC:1736:p4@archive-7eb4bdf06c28` | `canon1736p4_suspension_ends_if_no_recourse_timely` | draft; needs semantic audit |
| `CIC:1737:p1@archive-7eb4bdf06c28` | `canon1737p1_any_just_motive_allows_hierarchical_recursus`, `canon1737p1_author_must_transmit_appeal` | draft; needs semantic audit |
| `CIC:1737:p2@archive-7eb4bdf06c28` | `canon1737p2_fifteen_useful_day_hierarchical_appeal_limit`, `canon1737p2_fifteen_days_allowed`, `canon1737p2_sixteen_days_late` | draft; needs semantic audit |
| `CIC:1737:p3@archive-7eb4bdf06c28` | `canon1737p3_superior_discretionary_stay_requires_grave_reason_and_soul_safety` | draft; needs semantic audit |
| `CIC:1738:main@archive-7eb4bdf06c28` | `canon1738_recurrent_may_use_advocate_or_procurator_and_be_personally_examined` | draft; needs semantic audit |
| `CIC:1739:main@archive-7eb4bdf06c28` | `canon1739_superior_has_full_range_of_case_appropriate_remedies` | draft; needs semantic audit |
| `CIC:1741:main@archive-7eb4bdf06c28` | `canon1741_enumerated_ground_alone_does_not_eliminate_effectiveness_requirement` | draft; needs semantic audit |
| `CIC:1741:maini1@archive-7eb4bdf06c28` | `canon1741i1_grave_ecclesial_communion_disruption_is_ground` | draft; needs semantic audit |
| `CIC:1741:maini2@archive-7eb4bdf06c28` | `canon1741i2_permanent_incapacity_is_ground` | draft; needs semantic audit |
| `CIC:1741:maini3@archive-7eb4bdf06c28` | `canon1741i3_durable_loss_of_esteem_or_aversion_is_ground` | draft; needs semantic audit |
| `CIC:1741:maini4@archive-7eb4bdf06c28` | `canon1741i4_persistent_neglect_after_warning_is_ground` | draft; needs semantic audit |
| `CIC:1741:maini5@archive-7eb4bdf06c28` | `canon1741i5_irremediable_grave_temporal_loss_is_ground` | draft; needs semantic audit |
| `CIC:1742:p2@archive-7eb4bdf06c28` | `canon1742p2_religious_pastor_uses_special_transfer_rule` | draft; needs semantic audit |
| `CIC:1743:main@archive-7eb4bdf06c28` | `canon1743_conditional_resignation_effective_only_if_accepted` | draft; needs semantic audit |
| `CIC:1744:p1@archive-7eb4bdf06c28` | `canon1744p1_no_reply_requires_renewed_invitation_and_more_time` | draft; needs semantic audit |
| `CIC:1744:p2@archive-7eb4bdf06c28` | `canon1744p2_removal_after_received_second_notice_and_unexcused_silence_or_ungrounded_refusal` | draft; needs semantic audit |
| `CIC:1745:main@archive-7eb4bdf06c28` | `canon1745_full_defense_and_deliberation_sequence_precedes_removal_decision` | draft; needs semantic audit |
| `CIC:1745:maini1@archive-7eb4bdf06c28` | `canon1745i1_pastor_may_inspect_acts_and_submit_written_rebuttal_and_proof` | draft; needs semantic audit |
| `CIC:1745:maini2@archive-7eb4bdf06c28` | `canon1745i2_priest_consultation_after_sufficient_inquiry` | draft; needs semantic audit |
| `CIC:1745:maini3@archive-7eb4bdf06c28` | `canon1745i3_decision_and_decree_follow_defense_stages` | draft; needs semantic audit |
| `CIC:1746:main@archive-7eb4bdf06c28` | `canon1746_removed_pastor_receives_support_appropriate_to_case` | draft; needs semantic audit |
| `CIC:1747:p1@archive-7eb4bdf06c28` | `canon1747p1_removed_pastor_stops_office_and_hands_over_parish_goods` | draft; needs semantic audit |
| `CIC:1747:p2@archive-7eb4bdf06c28` | `canon1747p2_infirm_pastor_retains_rectory_when_transfer_harmful` | draft; needs semantic audit |
| `CIC:1747:p3@archive-7eb4bdf06c28` | `canon1747p3_pending_appeal_blocks_successor_appointment` | draft; needs semantic audit |
| `CIC:1748:main@archive-7eb4bdf06c28` | `canon1748_transfer_proposed_in_writing_for_salvation_or_need` | draft; needs semantic audit |
| `CIC:1749:main@archive-7eb4bdf06c28` | `canon1749_pastor_refusal_reasons_given_in_writing` | draft; needs semantic audit |
| `CIC:1750:main@archive-7eb4bdf06c28` | `canon1750_bishop_weighs_reasons_with_two_consultors_and_repeats_exhortation` | draft; needs semantic audit |
| `CIC:1751:p1@archive-7eb4bdf06c28` | `canon1751p1_transfer_decree_sets_vacancy_after_deadline` | draft; needs semantic audit |
| `CIC:1751:p2@archive-7eb4bdf06c28` | `canon1751p2_vacancy_declared_after_deadline_elapses` | draft; needs semantic audit |
| `CIC:1752:main@archive-7eb4bdf06c28` | `canon1752_equity_and_salvation_of_souls_constrain_transfer_cases` | draft; needs semantic audit |

## c.1692-1731 declaration candidates by exact ID (compile-checked, not adequacy-checked)

| Stable ID | Clause-specific declaration candidates | Status |
|---|---|---|
| `CIC:1692:p1@archive-7eb4bdf06c28` | `canon1692p1_baptized_spouse_separation_requires_ecclesial_route_unless_local_law` | draft; needs semantic audit |
| `CIC:1692:p2@archive-7eb4bdf06c28` | `canon1692p2_civil_forum_needs_bishop_and_compatible_decision` | draft; needs semantic audit |
| `CIC:1692:p3@archive-7eb4bdf06c28` | `canon1692p3_civil_effects_case_is_referred_from_the_beginning` | draft; needs semantic audit |
| `CIC:1693:p1@archive-7eb4bdf06c28` | `canon1693p1_ordinary_process_request_prevents_oral_default` | draft; needs semantic audit |
| `CIC:1693:p2@archive-7eb4bdf06c28` | `canon1693p2_ordinary_case_appeal_enters_second_instance_procedure` | draft; needs semantic audit |
| `CIC:1694:main@archive-7eb4bdf06c28` | `canon1694_separation_competence_is_inherited_from_canon1673` | draft; needs semantic audit |
| `CIC:1695:main@archive-7eb4bdf06c28` | `canon1695_judge_uses_pastoral_means_before_acceptance_or_when_hopeful` | draft; needs semantic audit |
| `CIC:1696:main@archive-7eb4bdf06c28` | `canon1696_promoter_of_justice_participates_in_public_benefit_separation_causes` | draft; needs semantic audit |
| `CIC:1697:main@archive-7eb4bdf06c28` | `canon1697_only_spouse_may_petition_even_against_other_spouses_will` | draft; needs semantic audit |
| `CIC:1698:p1@archive-7eb4bdf06c28` | `canon1698p1_fact_and_just_cause_reserved_to_apostolic_see` | draft; needs semantic audit |
| `CIC:1698:p2@archive-7eb4bdf06c28` | `canon1698p2_grant_is_by_roman_pontiff` | draft; needs semantic audit |
| `CIC:1699:p1@archive-7eb4bdf06c28` | `canon1699p1_bishop_of_domicile_receives_and_orders_instruction_on_foundation`, `canon1699p1_instruction_order_requires_foundation` | draft; needs semantic audit |
| `CIC:1699:p2@archive-7eb4bdf06c28` | `canon1699p2_special_legal_or_moral_difficulty_triggers_consultation` | draft; needs semantic audit |
| `CIC:1699:p3@archive-7eb4bdf06c28` | `canon1699p3_bishop_rejection_allows_appeal_to_apostolic_see` | draft; needs semantic audit |
| `CIC:1700:p1@archive-7eb4bdf06c28` | `canon1700p1_instruction_may_be_delegated_to_tribunal_or_suitable_priest` | draft; needs semantic audit |
| `CIC:1700:p2@archive-7eb4bdf06c28` | `canon1700p2_joint_nullity_petition_requires_same_tribunal` | draft; needs semantic audit |
| `CIC:1701:p1@archive-7eb4bdf06c28` | `canon1701p1_defender_of_bond_participation_is_mandatory` | draft; needs semantic audit |
| `CIC:1701:p2@archive-7eb4bdf06c28` | `canon1701p2_patron_is_not_admitted` | draft; needs semantic audit |
| `CIC:1702:main@archive-7eb4bdf06c28` | `canon1702_both_spouses_heard_and_compatible_evidence_rules_applied` | draft; needs semantic audit |
| `CIC:1703:p1@archive-7eb4bdf06c28` | `canon1703p1_acts_are_not_published`, `canon1703p1_grave_obstruction_may_be_prudently_disclosed` | draft; needs semantic audit |
| `CIC:1703:p2@archive-7eb4bdf06c28` | `canon1703p2_submission_party_may_inspect_filed_proof` | draft; needs semantic audit |
| `CIC:1704:p1@archive-7eb4bdf06c28` | `canon1704p1_completed_inquiry_sent_to_bishop_with_report` | draft; needs semantic audit |
| `CIC:1704:p2@archive-7eb4bdf06c28` | `canon1704p2_commissioning_bishop_retains_opinion_duty` | draft; needs semantic audit |
| `CIC:1705:p1@archive-7eb4bdf06c28` | `canon1705p1_acts_opinion_and_defender_observations_transmitted` | draft; needs semantic audit |
| `CIC:1705:p2@archive-7eb4bdf06c28` | `canon1705p2_requested_supplement_is_completed` | draft; needs semantic audit |
| `CIC:1705:p3@archive-7eb4bdf06c28` | `canon1705p3_no_merits_inference_from_inconclusive_record` | draft; needs semantic audit |
| `CIC:1706:main@archive-7eb4bdf06c28` | `canon1706_rescript_notified_and_entered_in_both_registers` | draft; needs semantic audit |
| `CIC:1707:p1@archive-7eb4bdf06c28` | `canon1707p1_no_release_without_record_or_episcopal_declaration` | draft; needs semantic audit |
| `CIC:1707:p2@archive-7eb4bdf06c28` | `canon1707p2_absence_alone_never_establishes_death` | draft; needs semantic audit |
| `CIC:1707:p3@archive-7eb4bdf06c28` | `canon1707p3_uncertain_complex_case_triggers_consultation` | draft; needs semantic audit |
| `CIC:1708:main@archive-7eb4bdf06c28` | `canon1708_only_eligible_cleric_or_ordinary_accuses_ordination_validity` | draft; needs semantic audit |
| `CIC:1709:p1@archive-7eb4bdf06c28` | `canon1709p1_congregation_designates_forum` | draft; needs semantic audit |
| `CIC:1709:p2@archive-7eb4bdf06c28` | `canon1709p2_orders_forbidden_once_libellus_sent` | draft; needs semantic audit |
| `CIC:1710:main@archive-7eb4bdf06c28` | `canon1710_ordinary_judicial_rules_apply_unless_nature_obstructs` | draft; needs semantic audit |
| `CIC:1711:main@archive-7eb4bdf06c28` | `canon1711_defender_has_matrimonial_defender_rights_and_duties` | draft; needs semantic audit |
| `CIC:1712:main@archive-7eb4bdf06c28` | `canon1712_second_confirming_sentence_effects_state_rights_and_obligations` | draft; needs semantic audit |
| `CIC:1713:main@archive-7eb4bdf06c28` | `canon1713_controversy_may_use_settlement_or_arbitration` | draft; needs semantic audit |
| `CIC:1714:main@archive-7eb4bdf06c28` | `canon1714_party_choice_controls_arbitration_rules`, `canon1714_conference_law_precedes_local_law_when_no_party_choice` | draft; needs semantic audit |
| `CIC:1715:p1@archive-7eb4bdf06c28` | `canon1715p1_public_good_or_non_disposable_matter_blocks_valid_settlement` | draft; needs semantic audit |
| `CIC:1715:p2@archive-7eb4bdf06c28` | `canon1715p2_ecclesiastical_goods_require_alienation_formalities` | draft; needs semantic audit |
| `CIC:1716:p1@archive-7eb4bdf06c28` | `canon1716p1_required_judicial_confirmation_gives_canonical_force` | draft; needs semantic audit |
| `CIC:1716:p2@archive-7eb4bdf06c28` | `canon1716p2_civil_arbitral_challenge_available_in_canonical_forum` | draft; needs semantic audit |
| `CIC:1717:p2@archive-7eb4bdf06c28` | `canon1717p2_name_protection_is_independent_of_guilt` | draft; needs semantic audit |
| `CIC:1717:p3@archive-7eb4bdf06c28` | `canon1717p3_investigator_cannot_be_later_trial_judge` | draft; needs semantic audit |
| `CIC:1718:p1@archive-7eb4bdf06c28` | `canon1718p1_ordinarius_tests_processability_and_opportunity_and_route` | draft; needs semantic audit |
| `CIC:1718:p1i1@archive-7eb4bdf06c28` | `canon1718p1i1_processability_requires_sufficient_collected_elements` | draft; needs semantic audit |
| `CIC:1718:p1i2@archive-7eb4bdf06c28` | `canon1718p1i2_process_route_also_requires_pastoral_opportunity` | draft; needs semantic audit |
| `CIC:1718:p1i3@archive-7eb4bdf06c28` | `canon1718p1i3_extrajudicial_route_requires_law_permission` | draft; needs semantic audit |
| `CIC:1718:p2@archive-7eb4bdf06c28` | `canon1718p2_new_elements_reopen_route_decision` | draft; needs semantic audit |
| `CIC:1718:p3@archive-7eb4bdf06c28` | `canon1718p3_consulted_experts_do_not_replace_ordinarius_decision`, `canon1718p3_consultation_is_optional_prudentially_but_does_not_transfer_decision` | draft; needs semantic audit |
| `CIC:1718:p4@archive-7eb4bdf06c28` | `canon1718p4_damages_settlement_requires_party_consent` | draft; needs semantic audit |
| `CIC:1719:main@archive-7eb4bdf06c28` | `canon1719_unnecessary_inquiry_records_kept_in_secret_archive` | draft; needs semantic audit |
| `CIC:1720:main@archive-7eb4bdf06c28` | `canon1720_entire_extrajudicial_route_requires_defense_review_and_merits_preconditions` | draft; needs semantic audit |
| `CIC:1720:maini1@archive-7eb4bdf06c28` | `canon1720i1_accusation_and_evidence_with_defense_opportunity` | draft; needs semantic audit |
| `CIC:1720:maini2@archive-7eb4bdf06c28` | `canon1720i2_all_evidence_and_arguments_reviewed_with_two_assessors` | draft; needs semantic audit |
| `CIC:1720:maini3@archive-7eb4bdf06c28` | `canon1720i3_decree_requires_certain_live_delict_and_reasons` | draft; needs semantic audit |
| `CIC:1721:p2@archive-7eb4bdf06c28` | `canon1721p2_upper_tribunal_uses_its_own_promoter` | draft; needs semantic audit |
| `CIC:1722:main@archive-7eb4bdf06c28` | `canon1722_precaution_requires_hearing_promoter_citation_and_live_process`, `canon1722_precaution_revoked_when_cause_or_process_ends` | draft; needs semantic audit |
| `CIC:1723:p1@archive-7eb4bdf06c28` | `canon1723p1_accused_invited_to_appoint_counsel` | draft; needs semantic audit |
| `CIC:1723:p2@archive-7eb4bdf06c28` | `canon1723p2_judge_appoints_if_accused_fails_before_litis_contestatio` | draft; needs semantic audit |
| `CIC:1724:p1@archive-7eb4bdf06c28` | `canon1724p1_promoter_needs_ordinary_mandate_or_consent` | draft; needs semantic audit |
| `CIC:1724:p2@archive-7eb4bdf06c28` | `canon1724p2_renunciation_requires_accused_acceptance_unless_absent` | draft; needs semantic audit |
| `CIC:1725:main@archive-7eb4bdf06c28` | `canon1725_accused_or_defense_has_last_word` | draft; needs semantic audit |
| `CIC:1726:main@archive-7eb4bdf06c28` | `canon1726_court_must_acquit_when_noncommission_is_evident_even_if_action_extinguished` | draft; needs semantic audit |
| `CIC:1727:p1@archive-7eb4bdf06c28` | `canon1727p1_accused_retains_appeal_from_lenient_disposition` | draft; needs semantic audit |
| `CIC:1727:p2@archive-7eb4bdf06c28` | `canon1727p2_promoter_appeals_if_scandal_or_justice_unrepaired` | draft; needs semantic audit |
| `CIC:1728:p1@archive-7eb4bdf06c28` | `canon1728p1_general_judicial_rules_apply_unless_penal_nature_obstructs` | draft; needs semantic audit |
| `CIC:1728:p2@archive-7eb4bdf06c28` | `canon1728p2_no_compelled_confession_or_oath` | draft; needs semantic audit |
| `CIC:1729:p1@archive-7eb4bdf06c28` | `canon1729p1_injured_party_may_join_for_damages` | draft; needs semantic audit |
| `CIC:1729:p2@archive-7eb4bdf06c28` | `canon1729p2_late_injured_party_intervention_barred` | draft; needs semantic audit |
| `CIC:1729:p3@archive-7eb4bdf06c28` | `canon1729p3_damages_appeal_survives_unavailable_penal_appeal` | draft; needs semantic audit |
| `CIC:1730:p1@archive-7eb4bdf06c28` | `canon1730p1_damages_claim_may_be_deferred_to_avoid_penal_delay` | draft; needs semantic audit |
| `CIC:1730:p2@archive-7eb4bdf06c28` | `canon1730p2_deferred_damages_decided_despite_penal_appeal_or_acquittal` | draft; needs semantic audit |
| `CIC:1731:main@archive-7eb4bdf06c28` | `canon1731_penal_sentence_does_not_create_injured_party_civil_right_absent_intervention` | draft; needs semantic audit |

## Coordinator ownership and adequacy update (2026-12-18)

- Original assignment: 144 pinned witness IDs. Coordinator has reassigned three non-overlapping tranches for supplemental review: the prior 20 IDs (cc.1693-1715), penal tranche of 21 IDs (cc.1717-1731), and recourse tranche of 19 IDs (cc.1732-1739, manifest-exact). I have frozen all 60 and do not count them as Agent4 remediation work. Current Agent4 retained scope: 84 IDs, subject to coordinator manifest reconciliation.
- Mathematical completion: 0/84 promoted. All original 144 had draft declarations, but source-span/prefix tests do not prove adequacy. Exact source witness coverage is available in the local coverage inventory; each claimed completed row still requires semantic adequacy review and explicit source-to-declaration test.
- Latest remediation candidates (not promoted; 29 distinct stable IDs revised in this batch):
  - `CIC:1741:maini2@archive-7eb4bdf06c28`: qualified alternative for incompetence or permanent illness that makes the pastor unable to minister; negative result for non-disabling illness with no other enumerated ground.
  - `CIC:1742:p2@archive-7eb4bdf06c28`: typed religious-office removal route tied to the reciprocal notice requirement referenced by c.682 Â§2; local interpretation should be reviewed against the exact c.682 witness.
  - `CIC:1745:main`, `maini1`, `maini2`, `maini3`: defense sequence now records access to acts, written defense and proof opportunity, completed inquiry, consultation, and reasoned decree; negative proof for denied access.
  - `CIC:1747:p1-p3`: adds rectory vacation as soon as possible; retains illness exception and pending-recourse administrator/successor constraint.
  - `CIC:1748:main`, `1749:main`, `1750:main`: typed proposal grounds and writing/exhortation, written reasons following refusal, two-pastor consultation, weighing presented favorable/adverse reasons, and renewed exhortation if necessity persists.
  - `CIC:1751:p1-p2`: deadline declaration now has an inclusive day-of boundary and a pre-deadline prohibition.\n  - `CIC:1752:main`: transfer compliance now composes the c.1747 removal/recourse protections with both canonical equity and salvation-of-souls constraints.: typed decree requires continuing refusal and necessity, specifies a deadline, and bars vacancy declaration until that date.
- Validation after this batch: `lake env lean CanonLaw/BookVII/Parallel/Agent4.lean` passed (existing unused-variable warnings); `python -m pytest tests/book7_parallel/test_agent4.py -q` passed 4/4. No full build rerun per coordinator direction. Recent tests now map the listed retained clauses to explicit theorem names and audit their exact witness hashes.
- Current canon: c.1752 candidate refinement; next audit retained clauses outside all three transferred tranches, including earlier appeal-effects models. Pace/ETA for full retained audit is not reliable yet.
- Known limitations: the assigned archive witness is a pinned Latin webpage transcription, not proof of authoritative current law or a certified translation. Cross-canon reference c.682 Â§2 needs local witness verification. Candidate mathematical models do not establish substantive correctness of actual legal interpretations.



### c.1699 and c.1701 remediation batch (2026-12-18)

- Revised five retained IDs: `CIC:1699:p1`, `p2`, `p3`, and `CIC:1701:p1`, `p2` (all pinned to `archive-7eb4bdf06c28`).
- c.1699p1 now types petitioner territory (domicile/quasi-domicile/elsewhere), accepted petition, established foundation, and instruction order. Theorems enforce competence, foundation-gated instruction, reject an elsewhere petition, and reject instruction when foundation is absent.
- c.1699p2 now distinguishes no special difficulty from special difficulty requiring Apostolic consultation; includes a negative counterexample for an unconsulted difficult case. c.1699p3 now yields a typed Apostolic See appeal remedy only on rejection, and a negative unrejected case.
- c.1701p1 models an opened dispensation process and invalidates it when the defender of the bond is absent. c.1701p2 rejects a patron while permitting jurist assistance only when exceptional difficulty and episcopal permission both hold; includes a no-permission negative result.
- Exact source-witness-to-theorem mappings were added for the five IDs. Direct Lean module compile passes (existing warnings only); owned pytest suite passes 4/4. These five are remediation candidates, still not promoted pending full semantic audit.
- Current canon: c.1701; next c.1703-1705, then c.1707p2 and c.1716 onward as retained. Current retained assignment is 33 IDs after parent reallocations; no full build rerun.

### c.1703–1705 clarification batch (2026-12-18)

- Revised three retained IDs: `CIC:1703:p2`, `CIC:1704:p2`, `CIC:1705:p3` (pinned archive witness).
- c.1703p2 models judicial disclosure as discretionary but, once selected, requires a party submission and a set period for deductions; a negative theorem blocks disclosure when no party submission exists.
- c.1704p2 models a foreign-tribunal assignment: defender observations are prepared at the instruction forum, the instructor sends the relation to the commissioning bishop, and the commissioning bishop supplies the opinion.
- c.1705p3 now reflects the exact source route after the Apostolic See does not establish non-consummation: permitted jurist assistance inspects the process acts, excludes the bishop's opinion, and a renewed petition requires grave new matter. A negative theorem blocks renewal without grave new matter.
- Source-to-declaration mappings added for these IDs. Direct Lean module compile passes and owned pytest passes 4/4. No row promoted pending full adequacy review.
- Current canon: c.1705. Next retained clauses: c.1707p2 and c.1716, then c.1718–1723.

### c.1716 and c.1718 decision-route batch (2026-12-18)

- Revised six retained IDs: `CIC:1716:p1`, `p2`, `CIC:1718:p1`, and `p1i1`, `p1i2`, `p1i3`.
- c.1716p2 now returns a typed canonical challenge forum, selecting the competent first-instance ecclesiastical judge only when civil law admits a challenge; a negative case excludes the route otherwise. c.1716p1's confirmation predicate and implication are retained with exact mapping.
- c.1718p1 models sufficiency, possibility, can.1341 expediency, a judicial/extrajudicial route or no route, and the law-permission restriction. Theorems block a route when elements are insufficient or prosecution is not opportune and prohibit an extrajudicial route when law forbids it.
- Exact source mappings added for all six IDs. Direct Lean compile passes; pytest passes 4/4. No row promoted pending audit of source/legal interpretation and model adequacy.
- Current canon: c.1718 §1; next c.1707 §2, then c.1719–1723.

### c.1707, c.1719, c.1720, and c.1723 process-state batch (2026-12-18)

- Revised eight retained IDs: `CIC:1707:p2`, `CIC:1719:main`, `CIC:1720:main`, `CIC:1720:maini1-i3`, and `CIC:1723:p2`.
- c.1707p2 now separates episcopal declaration from underlying investigation, evidence (witnesses, public reputation, or signs), and moral certainty. A positive derivation requires all three and a negative theorem shows long absence alone cannot support declaration.
- c.1719 types archive item categories (investigation acts, opening/closing decrees, antecedent material) and requires unnecessary records be held in the secret curial archive; counterexample theorem rejects an unnecessary item outside it.
- c.1720 adds explicit review of all evidence and arguments to the two-assessor prerequisite. It keeps defense opportunity conditional on proper summons and non-negligent appearance; missing merits review invalidates the route.
- c.1723p2 now has an appointment state machine: accused appointment, term expiry, judge appointment, and litis contestatio. Transition proofs prevent starting contestation before either counsel route is complete.
- Exact source-to-theorem mappings added. Direct Lean module compile passes; owned pytest 4/4. No row promoted pending full review.
- Current canon: c.1723p2. Retained assignment count: 33; this batch revises eight candidates, but none has been promoted, so 33 remain incomplete. Next retained clauses: c.1692, 1699–1706, 1700 and c.1722, subject to exact manifest reconciliation.


### Ownership update after parent redistribution (2026-12-18)

- Parent reassigned the exact 15-ID c.1692/1699–1704 block to Agent1 and 13-ID c.1716/1718–1723 block to Agent2. These are frozen; all prior work remains preserved. Current Agent4 ownership is five IDs only: `CIC:1705:p1-p3`, `CIC:1706:main`, `CIC:1707:p2`.
- Pre-hold c.1692:p1-p3 edits were made and validated before the transfer message; committed separately here as transfer-pending. Do not count them as complete. They add baptized-spouse authority routing, correct the civil-forum condition to use a decision not contrary to divine law, and prohibit permission-free referral.
- Current retained candidates: c.1705p1/p2 prior drafts; c.1705p3 reviewed in commit `94b2898`; c.1706 source declarations from earlier draft; c.1707p2 strengthened in commit `51f4c3a` to require investigation, evidentiary basis, and moral certainty and reject long absence alone. All five remain incomplete pending final audit.
- Recent direct compilation and pytest passed 4/4 before the hold. No full build rerun. Current canon for remaining retained work: c.1705p1; next c.1705p2, c.1706, c.1707p2.

### Final retained five-row adequacy audit (2026-12-18)

- Exact retained IDs from coordinator manifest: `CIC:1705:p1`, `CIC:1705:p2`, `CIC:1705:p3`, `CIC:1706:main`, `CIC:1707:p2`.
- `1705:p1`: an Apostolic submission is complete only when transmitted and includes all acts, the bishop's opinion, and defender observations; positive extraction and a missing-opinion counterexample.
- `1705:p2`: when supplement is required, its elements and communication to the bishop are required. A missing-elements case blocks valid communication. This does not claim that c.1705 §2 itself formally specifies supplement completion.
- `1705:p3`: after a negative rescript, permitted jurist assistance inspects process acts, excludes the bishop's opinion, and renewal requires grave new matter; includes no-grave-matter counterexample.
- `1706`: conditional on bishop's receipt, parties are notified, both parish notices and registry entries occur, and parish notice is prompt. Counterexamples cover non-prompt ordering and a missing marriage-register entry. The source's “quam primum” is qualitative; no numeric threshold is invented, so this row remains partial pending interpretation.
- `1707:p2`: presumed-death declaration requires opportune investigation, moral certainty, and at least one of witness depositions, public reputation, or indications. Long absence alone is explicitly insufficient. A positive derivation and absence-only negative proof are included.
- Status: exact source/test mappings 5/5; substantive candidates 4; partial 1 (`1706` qualitative promptness); complete/promoted 0; unstarted 0. No numeric deadline/boundary exists in these five source clauses, so a numerical boundary test would invent law. Direct module compile and owned pytest 4/4 pass; comprehensive build remains for coordinator integration.
- All five clauses retain source-to-declaration tests. No source transcription gaps. Legal interpretation blocker: c.1706 promptness has no quantified local standard and remains an input judgment.

### Permission-versus-duty re-audit of the retained five rows (2026-12-18)

- Current assignment is exactly five stable IDs: c.1705 §§1–3, c.1706, and c.1707 §2. The owned test now filters the historical mapping to those five IDs; the worktree's 144-row assignment manifest is stale and was not edited.
- c.1705 §1 now uses `transmitApostolicSubmission`, which returns a receipt only when all process acts, the bishop's opinion, and defender observations are included. The theorem derives transmitted output from the executable function; missing opinion yields no receipt.
- c.1705 §2 now uses `communicateSupplementRequirement`: the Bishop receives a notice only if the Apostolic See requested a supplement, specified the elements, and informed the Bishop. Missing elements produce `noNotice`. The model does not claim completion of the supplement because §2 only governs communication.
- c.1705 §3 separates permission (`juristMayInspectProcessActs`), actual choice/action (`juristActuallyInspectsProcessActs`), and the forbidden opinion (`juristMayInspectBishopOpinion = false`). Permission requires a non-establishing rescript, episcopal permission, and inspection at the tribunal seat. Grave-matter assessment and availability are separate inputs; renewed-petition permission depends on the rescript outcome and grave matter availability, not on whether the jurist chose to inspect. Countermodels show permission does not compel inspection, inspection away from the tribunal seat is unavailable, and absence of grave matter gives no renewal support.
- c.1706 now uses `executeRescriptNotice` to produce a receipt only when the bishop has received the rescript, the parties and both parishes are notified, parish instructions are prompt, and both registry entries are made. Missing a registry entry or prompt parish instruction yields no receipt. Promptness remains qualitative and is deliberately an input; this clause remains partial.
- c.1707 §2's executable `bishopMayDeclarePresumedDeath` gate requires completed opportune investigations, moral certainty, and witness depositions, public fame, or indications. Proofs derive both necessary conditions and permission when those inputs hold; long absence without evidence gives false. This models eligibility, not an actual declaration or proof of death.
- Exact source witness and declaration tests cover 5/5 retained rows. Direct `lake env lean CanonLaw/BookVII/Parallel/Agent4.lean` passes (only prior unused-variable warnings); `python -m pytest tests/book7_parallel/test_agent4.py -q` passes 4/4. No numeric deadline boundary is stated in these clauses; no numeric threshold is invented for c.1706 “quam primum.”
- Status: c.1705 §§1–3 and c.1707 §2 are substantive candidates pending coordinator adequacy review; c.1706 remains partial; 0 rows promoted complete.
