# Agent 3 transferred audit and formalization progress

## Status

- Transferred workload: 20 distinct pinned archive witnesses, cc. 1693–1715.
- Completed: 20 / 20. Each row below has an exact-span source witness, a clause-specific stable-ID association, and one or more compiled Lean theorems in `CanonLaw/BookVII/Parallel/Agent3Transfer.lean`.
- Blocked: 0. No shared-definition changes requested.
- Verification: direct Lean compilation of `Agent3Transfer.lean` passes after compiling its imported Agent3 module; `test_agent3_transfer.py` passes (3 tests). Original Agent3 module direct compile and its 25 tests had passed; the full checkpoint build passed (1948/1948 jobs) before this supplement was added.
- Scope: procedural facts are modeled as stipulated inputs and rule consequences. The supplement does not decide matrimonial or ordination merits and does not establish law-in-force beyond its pinned archive witnesses.
- Current canon: 1715 complete; no active source blockers in this transferred batch.

## Per-witness completion ledger

| Stable ID | Lean theorem mapping | Validation / status |
|---|---|---|
| `CIC:1693:p1@archive-7eb4bdf06c28` | `canon1693p1_no_ordinary_request_requires_oral_process`; `canon1693p1_request_selects_ordinary_route` | Compiled; exact Latin checked; complete |
| `CIC:1693:p2@archive-7eb4bdf06c28` | `canon1693p2_both_predicates_trigger_1682_route`; `canon1693p2_each_missing_predicate_prevents_trigger` | Compiled; exact Latin checked; complete |
| `CIC:1694:main@archive-7eb4bdf06c28` | `canon1694_no_forum_outside_1673` | Compiled; exact Latin checked; complete |
| `CIC:1695:main@archive-7eb4bdf06c28` | `canon1695_required_before_acceptance`; `canon1695_required_when_hope_persists_after_acceptance`; `canon1695_not_required_after_acceptance_without_hope` | Compiled; exact Latin checked; complete |
| `CIC:1696:main@archive-7eb4bdf06c28` | `canon1696_absent_promoter_makes_proceeding_noncompliant`; `canon1696_participating_promoter_satisfies_this_requirement` | Compiled; absence/presence boundary checked; complete |
| `CIC:1697:main@archive-7eb4bdf06c28` | `canon1697_either_spouse_may_petition_without_consent`; `canon1697_nonspouse_cannot_petition` | Compiled; exact Latin checked; complete |
| `CIC:1698:p1@archive-7eb4bdf06c28` | `canon1698p1_other_authority_lacks_cognizance` | Compiled; exact Latin checked; complete |
| `CIC:1698:p2@archive-7eb4bdf06c28` | `canon1698p2_only_roman_pontiff_may_grant` | Compiled; exact Latin checked; complete |
| `CIC:1707:p1@archive-7eb4bdf06c28` | `canon1707p1_no_document_needs_bishop_declaration`; `canon1707p1_authenticated_document_suffices` | Compiled; exact Latin checked; complete |
| `CIC:1707:p3@archive-7eb4bdf06c28` | `canon1707p3_uncertain_complex_case_requires_consultation`; `canon1707p3_missing_condition_not_triggered` | Compiled; exact Latin checked; complete |
| `CIC:1708:main@archive-7eb4bdf06c28` | `canon1708_cleric_can_accuse`; `canon1708_ordinary_needs_subject_or_ordination_link` | Compiled; exact Latin checked; complete |
| `CIC:1709:p1@archive-7eb4bdf06c28` | `canon1709_wrong_recipient_does_not_satisfy_referral`; `canon1709_competent_congregation_selects_one_of_two_forums`; `canon1709_no_referral_yields_no_forum_selection` | Compiled; both forum outcomes and no-referral boundary checked; complete |
| `CIC:1709:p2@archive-7eb4bdf06c28` | `canon1709p2_filing_prohibits_exercise`; `canon1709p2_before_filing_no_this_canon_prohibition` | Compiled; exact Latin checked; complete |
| `CIC:1710:main@archive-7eb4bdf06c28` | `canon1710_remittance_without_obstacle_uses_supplementary_rules`; `canon1710_no_remittance_or_obstacle_blocks_supplementation` | Compiled; exact Latin checked; complete |
| `CIC:1711:main@archive-7eb4bdf06c28` | `canon1711_equal_profile_complies`; `canon1711_missing_a_duty_is_noncompliant` | Compiled; exact Latin checked; complete |
| `CIC:1712:main@archive-7eb4bdf06c28` | `canon1712_second_confirmation_triggers_both_effects`; `canon1712_first_or_nonconfirming_sentence_not_enough` | Compiled; exact Latin checked; complete |
| `CIC:1713:main@archive-7eb4bdf06c28` | `canon1713_settlement_route_available`; `canon1713_arbitration_requires_at_least_one_arbitrator` | Compiled; exact Latin checked; complete |
| `CIC:1714:main@archive-7eb4bdf06c28` | `canon1714_party_choice_has_priority`; `canon1714_conference_law_is_fallback`; `canon1714_local_civil_law_is_last_fallback` | Compiled; exact Latin checked; complete |
| `CIC:1715:p1@archive-7eb4bdf06c28` | `canon1715p1_restricted_subjects_bar_valid_transaction`; `canon1715p1_disposable_private_matter_can_pass_this_gate` | Compiled; exact Latin checked; complete |
| `CIC:1715:p2@archive-7eb4bdf06c28` | `canon1715p2_required_only_when_goods_and_matter_trigger` | Compiled; exact Latin checked; complete |

## Throughput and next work

This transferred batch was completed in one implementation/verification pass. Per-clause elapsed-speed estimates are not statistically meaningful from a single batch. No work remains in the transferred assignment. The original 144-row tranche now has 138 source-backed rows complete, including recovered c. 1641 item 4; its six remaining archive-span blockers were transferred to Agent 1 and are no longer Agent 3 work. Combined Agent 3 assignment: 158/158 complete, as summarized in `agent-3-progress.md`.
