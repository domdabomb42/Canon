import CanonLaw.Stage4.EpiscopalGovernance
import CanonLaw.Stage4.RegionalAndDiocesanCouncils
import CanonLaw.Stage4.ConsecratedLife

namespace Worker1.OwnerRemediation.W4
open CanonLaw.Ontology
open CanonLaw.Stage4.EpiscopalGovernance

-- c.408 paragraph 2: the source prohibition can be violated, and applies
-- only to habitual entrustment of the same function to another.
theorem c408p2_prohibition_and_violation (c : EpiscopalFunctionReassignmentCase)
    (prohibited : NoHabitualReassignmentByCanon408p2 c)
    (actual : ActualHabitualReassignmentByCanon408p2 c) :
    HabitualReassignmentViolationByCanon408p2 c := ⟨prohibited, actual⟩
#print axioms c408p2_prohibition_and_violation

theorem c408p2_same_recipient_or_no_function_scope (c : EpiscopalFunctionReassignmentCase)
    (same : c.recipient = c.role.officeholder) : Not (NoHabitualReassignmentByCanon408p2 c) :=
  fun h => h.2.2.2.2 same
#print axioms c408p2_same_recipient_or_no_function_scope

-- c.409 paragraph 1: the title follows at vacancy, only after the same
-- appointed coadjutor's lawful possession.
theorem c409p1_at_vacancy (c : CoadjutorSuccessionCase)
    (h : AutomaticSuccessionByCanon409p1 c) :
    SucceedsAsDiocesanBishopAtCanon409p1 c c.vacancy.vacancyAt :=
  coadjutor_succession_requires_vacancy_and_possession c h
#print axioms c409p1_at_vacancy

theorem c409p1_possession_after_vacancy_excluded (c : CoadjutorSuccessionCase)
    (late : c.vacancy.vacancyAt.tick < c.possessedAt.tick) :
    Not (AutomaticSuccessionByCanon409p1 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.2.2.2 late
#print axioms c409p1_possession_after_vacancy_excluded

theorem c409p1_other_see_possession_not_established (c : CoadjutorSuccessionCase)
    (missing : Not (c.legitimatePossessionFor c.possession c.coadjutor c.vacancy.scope.see)) :
    Not (AutomaticSuccessionByCanon409p1 c) := fun h => missing h.2.2.2.2.1
#print axioms c409p1_other_see_possession_not_established

-- c.409 paragraph 2: previously held powers, no override, and actual
-- continuing vacancy; designation changes the subordination duty.
theorem c409p2_retains_actual_former_power (c : AuxiliaryContinuityCase) power
    (continuity : AuxiliaryContinuityByCanon409p2 c)
    (former : c.heldFormerPowerAsVicar c.auxiliary c.vacancy.scope.see c.vacancy.vacancyEvent power) :
    RetainedAuxiliaryPowerByCanon409p2 c power := ⟨continuity, former⟩
#print axioms c409p2_retains_actual_former_power

theorem c409p2_override_or_new_possession_blocks (c : AuxiliaryContinuityCase)
    (override : c.competentAuthorityProvidesOtherwise c.auxiliary c.vacancy.scope.see c.vacancy.scope.assessedAt) :
    Not (AuxiliaryContinuityByCanon409p2 c) := fun h => h.2.2.2 override
#print axioms c409p2_override_or_new_possession_blocks

theorem c409p2_new_possession_blocks (c : AuxiliaryContinuityCase)
    (successor : SuccessorHasPossessionByCanon416 c.vacancy) :
    Not (AuxiliaryContinuityByCanon409p2 c) := fun h => h.1.2.2.1 successor
#print axioms c409p2_new_possession_blocks

theorem c409p2_designated_auxiliary_not_subject_to_subordination_route
    (c : AuxiliaryContinuityCase) power
    (designated : c.auxiliaryDesignatedAdministrator c.auxiliary c.vacancy.scope.see c.vacancy.scope.assessedAt) :
    Not (SubordinateExerciseDutyByCanon409p2 c power) :=
  fun h => h.2.2.1 designated
#print axioms c409p2_designated_auxiliary_not_subject_to_subordination_route

-- c.410: office-related absence does not inherit the vacation limit.
theorem c410_external_office_absence_without_vacation_limit (c : AuxiliaryResidenceCase)
    (role : AuxiliaryResidenceByCanon410 c) (reason : c.reason = .externalOffice)
    (office : c.externalOfficeDuty c.role.officeholder c.role.scope.see c.absence)
    (_noVacationLimit : Not (c.vacationAtMostOneMonthByLaw c.absence)) :
    PermittedAbsenceByCanon410 c := by
  refine ⟨role, ?_⟩
  rw [reason]
  exact office
#print axioms c410_external_office_absence_without_vacation_limit

theorem c410_vacation_beyond_month_not_permitted (c : AuxiliaryResidenceCase)
    (reason : c.reason = .vacation) (beyond : Not (c.vacationAtMostOneMonthByLaw c.absence)) :
    Not (PermittedAbsenceByCanon410 c) := by
  intro h
  have permitted := h.2
  rw [reason] at permitted
  exact beyond permitted
#print axioms c410_vacation_beyond_month_not_permitted

theorem c410_other_absence_requires_shortness (c : AuxiliaryResidenceCase)
    (reason : c.reason = .other) (long : Not (c.briefAbsence c.role.officeholder c.role.scope.see c.absence)) :
    Not (PermittedAbsenceByCanon410 c) := by
  intro h
  have permitted := h.2
  rw [reason] at permitted
  exact long permitted
#print axioms c410_other_absence_requires_shortness

-- c.411: c.401 age/incapacity routes and accepted resignation support.
theorem c411_age_boundary (c : AuxiliaryResignationCase) (role : AuxiliaryRoleAt c.role)
    (age : c.role.scope.facts.ageAt c.role.officeholder c.role.scope.assessedAt = some ⟨75⟩) :
    AuxiliaryResignationByCanon411 c := ⟨role, Or.inl ⟨⟨75⟩, age, Nat.le_refl _⟩⟩
#print axioms c411_age_boundary

theorem c411_grave_incapacity_independent_of_age (c : AuxiliaryResignationCase)
    (role : AuxiliaryRoleAt c.role)
    (incapacity : c.diminishedCapacityByIllHealthOrGraveCause c.role.officeholder c.role.scope.see c.role.scope.assessedAt) :
    AuxiliaryResignationByCanon411 c := ⟨role, Or.inr incapacity⟩
#print axioms c411_grave_incapacity_independent_of_age

theorem c411_support_requires_accepted_same_resignation (c : AuxiliaryResignationCase)
    (missing : Not (c.romanoPontiffAcceptedResignation c.resignationAcceptance c.role.officeholder c.role.scope.see c.resignation)) :
    Not (AuxiliaryRetirementSupportByCanon411 c) := fun h => missing h.1.2.2.1
#print axioms c411_support_requires_accepted_same_resignation

-- c.412: complete pastoral inability and inability even by letters.
theorem c412_all_conditions (c : ImpededSeeCase) (bishop : DiocesanBishopAtScope c.scope)
    (cause : c.actualCause c.cause c.scope.bishop c.scope.see c.scope.assessedAt)
    (prevented : c.completelyPreventedPastoralGovernance c.scope.bishop c.scope.see c.scope.assessedAt)
    (letters : c.unableCommunicateEvenByLetter c.scope.bishop c.scope.see c.scope.assessedAt) :
    SeeImpedimentByCanon412 c := ⟨bishop, cause, prevented, letters⟩
#print axioms c412_all_conditions

theorem c412_can_communicate_excludes_impediment (c : ImpededSeeCase)
    (letters : Not (c.unableCommunicateEvenByLetter c.scope.bishop c.scope.see c.scope.assessedAt)) :
    Not (SeeImpedimentByCanon412 c) := fun h => letters h.2.2.2
#print axioms c412_can_communicate_excludes_impediment

-- c.413 paragraph 1: default coadjutor or ordered list; list duties and
-- higher-ranking eligible persons cannot be bypassed.
theorem c413p1_available_coadjutor (c : ImpededGovernanceCase)
    (impeded : SeeImpedimentByCanon412 c.impeded)
    (noOverride : NoContraryProvisionByCanon413 c)
    (role : c.eligibleRoleAt c.governor c.role c.impeded.scope.see c.impeded.scope.assessedAt)
    (coad : c.role = .coadjutor)
    (available : c.coadjutorAvailable c.governor c.impeded.scope.see c.impeded.scope.assessedAt)
    (notImpeded : Not (c.coadjutorImpeded c.governor c.impeded.scope.see c.impeded.scope.assessedAt)) :
    ImpededGovernanceByCanon413p1 c := ⟨impeded, noOverride, role, Or.inl ⟨coad, available, notImpeded⟩⟩
#print axioms c413p1_available_coadjutor

theorem c413p1_higher_ranked_person_blocks_list_choice (c : ImpededGovernanceCase)
    person role rank
    (notCoad : Not (c.role = .coadjutor)) (earlier : rank < c.rank)
    (listed : c.listedAtRank c.list person rank)
    (eligible : c.eligibleRoleAt person role c.impeded.scope.see c.impeded.scope.assessedAt)
    (available : c.listedPersonAvailableAt person c.impeded.scope.see c.impeded.scope.assessedAt) :
    Not (ImpededGovernanceByCanon413p1 c) := by
  intro h
  cases h.2.2.2 with
  | inl coad => exact notCoad coad.1
  | inr alternative => exact alternative.2.2.2.2.2.2.2 person role rank earlier listed ⟨eligible, available⟩
#print axioms c413p1_higher_ranked_person_blocks_list_choice

theorem c413p1_missing_list_renewal_inadequate (c : ImpededGovernanceCase)
    (missing : Not (c.listRenewedAtLeastEveryThreeYears c.list c.impeded.scope.see c.impeded.scope.assessedAt)) :
    Not (OrderedListByCanon413p1 c) := fun h => missing h.2.2.2.2.2.1
#print axioms c413p1_missing_list_renewal_inadequate

-- c.413 paragraphs 2 and 3: selection duty and actual selection, then
-- reporting after assumption of interim governance.
theorem c413p2_selection_duty_without_actual_selection (c : ImpededGovernanceCase)
    (duty : ImpededGovernanceFallbackByCanon413p2 c) (none : Not (ActualConsultorSelectionByCanon413p2 c)) :
    And (ImpededGovernanceFallbackByCanon413p2 c) (Not (ActualConsultorSelectionByCanon413p2 c)) :=
  ⟨duty, none⟩
#print axioms c413p2_selection_duty_without_actual_selection

theorem c413p2_available_list_blocks_fallback (c : ImpededGovernanceCase) list
    (operative : c.operativeStatutoryListAt list c.impeded.scope.see c.impeded.scope.assessedAt)
    (available : c.listAvailable list c.impeded.scope.see c.impeded.scope.assessedAt) :
    Not (ImpededGovernanceFallbackByCanon413p2 c) := fun h => h.2.2.2.2.1 list ⟨operative, available⟩
#print axioms c413p2_available_list_blocks_fallback

theorem c413p2_missing_priest_blocks_actual_selection (c : ImpededGovernanceCase)
    (missing : Not (c.isPriestAt c.governor c.selectionAt)) :
    Not (ActualConsultorSelectionByCanon413p2 c) := fun h => missing h.2.1
#print axioms c413p2_missing_priest_blocks_actual_selection

theorem c413p3_assumed_governance_notice_due_before_compliance (c : ImpededGovernanceCase)
    (assumed : ActualAssumedGovernanceByCanon413 c) (none : Not (ActualNoticeByCanon413p3 c)) :
    And (ImpededGovernorNoticeByCanon413p3 c) (Not (ActualNoticeByCanon413p3 c)) := ⟨assumed, none⟩
#print axioms c413p3_assumed_governance_notice_due_before_compliance

theorem c413p3_unassumed_governance_does_not_trigger_notice (c : ImpededGovernanceCase)
    (missing : Not (ActualAssumedGovernanceByCanon413 c)) :
    Not (ImpededGovernorNoticeByCanon413p3 c) := missing
#print axioms c413p3_unassumed_governance_does_not_trigger_notice

-- c.414: the equivalence stops when the impeded see condition stops,
-- and concerns specific recognized administrator powers/duties.
theorem c414_actual_interim_equivalent_power (c : InterimAdministratorCompetenceCase)
    (interim : InterimAdministratorLawByCanon414 c.governor)
    (law : c.administratorPowerRecognized c.matter c.governor.impeded.scope.see c.governor.assessedAt) :
    InterimAdministratorPowerByCanon414 c := ⟨interim, law⟩
#print axioms c414_actual_interim_equivalent_power

theorem c414_ended_impediment_blocks_scope (c : ImpededGovernanceCase)
    (ceased : Not (c.impedimentContinuesAt c.impeded.scope.see c.assessedAt)) :
    Not (InterimAdministratorLawByCanon414 c) := fun h => ceased h.2.1
#print axioms c414_ended_impediment_blocks_scope

-- c.415: default metropolitan and fallback senior suffragan separately.
theorem c415_metropolitan_normal_route (c : PenalImpedimentCase)
    (h : MetropolitanReferralByCanon415 c) : PenalImpedimentByCanon415 c := Or.inl h
#print axioms c415_metropolitan_normal_route

theorem c415_absent_or_concerned_metropolitan_fallback (c : PenalImpedimentCase)
    (h : SuffraganReferralByCanon415 c) : PenalImpedimentByCanon415 c := Or.inr h
#print axioms c415_absent_or_concerned_metropolitan_fallback

theorem c415_no_personal_scope_review_blocks_both (c : PenalImpedimentCase)
    (missing : Not c.metropolitanStatusReviewed) : Not (PenalImpedimentByCanon415 c) := by
  intro h
  cases h with
  | inl a => exact missing a.2.2.1
  | inr b => exact missing b.2.2.1
#print axioms c415_no_personal_scope_review_blocks_both

-- c.416: classified cause is not actual vacancy without the event.
theorem c416_actual_cause_with_same_event (c : VacantSeeAdministration)
    (diocese : c.scope.isDiocese c.scope.see)
    (holder : c.bishopHeldSeeBefore c.scope.bishop c.scope.see c.vacancyEvent)
    (event : c.scope.facts.facts.eventOccurred c.vacancyEvent c.vacancyAt)
    (timely : c.vacancyAt.tick <= c.scope.assessedAt.tick) (cause : ActualVacancyCauseByCanon416 c) :
    SeeVacancyByCanon416 c := ⟨diocese, holder, event, timely, cause⟩
#print axioms c416_actual_cause_with_same_event

theorem c416_enum_without_event_insufficient (c : VacantSeeAdministration)
    (none : Not (c.scope.facts.facts.eventOccurred c.vacancyEvent c.vacancyAt)) :
    Not (SeeVacancyByCanon416 c) := fun h => none h.2.2.1
#print axioms c416_enum_without_event_insufficient

theorem c416_successor_or_automatic_succession_prevents_continuing_vacancy
    (c : VacantSeeAdministration)
    (automatic : c.automaticCoadjutorSuccessionOnVacancy c.vacancyEvent c.scope.see) :
    Not (VacantSeeAt c) := fun h => h.2.2.2.2 automatic
#print axioms c416_successor_or_automatic_succession_prevents_continuing_vacancy

-- c.417: an actual act before certain notice, from either statutory branch.
theorem c417_death_branch_only_vicars (c : VicarActContinuityCase)
    (h : VicarContinuityByCanon417 c)
    (death : c.vacancy.cause = .death) :
    c.actedAsVicarGeneralOrEpiscopal c.act c.actor c.vacancy.scope.see := by
  cases h.2.2.2.2 with
  | inl deathRoute => exact deathRoute.2.2.2
  | inr pontifical => exact False.elim (pontifical.2.1 death)
#print axioms c417_death_branch_only_vicars

theorem c417_certain_notice_already_received_blocks_continuity (c : VicarActContinuityCase) event time
    (actual : c.vacancy.scope.facts.facts.eventOccurred event time)
    (notice : c.certainNoticeReceived event c.actor c.noticeTarget)
    (prior : time.tick <= c.actedAt.tick) : Not (VicarContinuityByCanon417 c) :=
  fun h => Nat.not_lt_of_ge prior (vicar_acts_remain_effective_before_certain_notice c h event time actual notice)
#print axioms c417_certain_notice_already_received_blocks_continuity

-- c.418: duties from notice, old-see vacancy on actual new possession,
-- and interim status/remuneration confined to the interval.
theorem c418p1_actual_possession_causes_old_vacancy_even_if_late (c : EpiscopalTransferCase)
    (transfer : ActualEpiscopalTransferByCanon418 c) (actual : ActualNewSeePossessionByCanon418p1 c)
    (_late : c.twoMonthDeadline.tick < c.possessionAt.tick) :
    OldSeeVacantAtNewPossessionByCanon418p1 c c.possessionAt := ⟨transfer, actual, rfl⟩
#print axioms c418p1_actual_possession_causes_old_vacancy_even_if_late

theorem c418p1_no_actual_possession_no_old_vacancy (c : EpiscopalTransferCase) time
    (missing : Not (ActualNewSeePossessionByCanon418p1 c)) :
    Not (OldSeeVacantAtNewPossessionByCanon418p1 c time) := fun h => missing h.2.1
#print axioms c418p1_no_actual_possession_no_old_vacancy

theorem c418p1_late_possession_not_fulfillment (c : EpiscopalTransferCase)
    (late : c.twoMonthDeadline.tick < c.possessionAt.tick) :
    Not (TransferDutyFulfilledByCanon418p1 c) := fun h => Nat.not_lt_of_ge h.2.2.1 late
#print axioms c418p1_late_possession_not_fulfillment

theorem c418p2_common_scope_ends_at_new_possession (c : EpiscopalTransferCase)
    (actual : ActualNewSeePossessionByCanon418p1 c) :
    Not (TransferInterimScopeByCanon418p2 c) := fun h => h.2.2 c.newPossession c.possessionAt actual
#print axioms c418p2_common_scope_ends_at_new_possession

theorem c418p2i1_retained_vicar_power_not_ceased (c : EpiscopalTransferCase) vicar power
    (retained : c.retainedByCanon409p2 vicar c.scope.see power c.scope.assessedAt) :
    Not (FormerVicarPowerCeasesByCanon418p2i1 c vicar power) := fun h => h.2.2.2 retained
#print axioms c418p2i1_retained_vicar_power_not_ceased

theorem c418p2i2_entitlement_exact_office_amount (c : EpiscopalTransferCase) amount
    (interim : TransferInterimScopeByCanon418p2 c) (full : c.fullOfficeRemuneration c.oldOffice amount) :
    TransferRemunerationByCanon418p2i2 c amount := ⟨interim, full⟩
#print axioms c418p2i2_entitlement_exact_office_amount

theorem c418p2i2_wrong_amount_or_ended_scope_blocks (c : EpiscopalTransferCase) amount
    (wrong : Not (c.fullOfficeRemuneration c.oldOffice amount)) :
    Not (TransferRemunerationByCanon418p2i2 c amount) := fun h => wrong h.2
#print axioms c418p2i2_wrong_amount_or_ended_scope_blocks

-- c.419: the consultors may act only without an available auxiliary,
-- and the actual governor owes the summons.
theorem c419_consultors_cannot_preempt_auxiliary (c : VacancyGovernanceCase) college person
    (role : c.governor = .consultors college)
    (available : c.auxiliaryFor person c.vacancy.scope.see c.vacancy.scope.assessedAt) :
    Not (InterimGovernanceByCanon419 c) := by
  intro h
  have route := h.2.2.2.2
  rw [role] at route
  exact route.1 person available
#print axioms c419_consultors_cannot_preempt_auxiliary

theorem c419_summons_due_without_actual_event (c : VacancyGovernanceCase)
    (assumed : ActualGovernanceAssumedByCanon419 c)
    (competent : c.collegeCompetentFor c.competentElectoralCollege c.vacancy.scope.see c.vacancy.scope.assessedAt)
    (none : Not (ActualSummonsByCanon419 c)) :
    And (InterimGovernanceSummonsByCanon419 c) (Not (ActualSummonsByCanon419 c)) :=
  ⟨⟨assumed, competent⟩, none⟩
#print axioms c419_summons_due_without_actual_event

-- c.420: appointment immediately after possession, actual mission vacancy.
theorem c420_actual_specific_designation (c : MissionVacancyCase)
    (h : ProVicarVacancyByCanon420 c) :
    c.designatedOnlyForVacancy c.designationEvent c.incumbent c.proGovernor c.church c.kind :=
  canon420_vicar_or_prefect_designates_limited_pro_vicar_for_vacancy c h
#print axioms c420_actual_specific_designation

theorem c420_missing_immediate_designation_excludes_route (c : MissionVacancyCase)
    (missing : Not (c.immediatelyAfterPossession c.designationEvent c.possessionEvent)) :
    Not (ProVicarVacancyByCanon420 c) := fun h => missing h.2.2.2.2.2.2.2.2.2.2.1
#print axioms c420_missing_immediate_designation_excludes_route

-- c.421: actual notice and legally identified deadline, no timely valid
-- election triggers fallback; metropolitan and senior suffragan separate.
theorem c421p1_election_duty_without_actual_election (c : AdministratorElectionCase)
    (notice : ActualVacancyNoticeByCanon421 c) (college : ElectoralCollegeByCanon421 c)
    (deadline : c.legalEightDayDeadlineFrom c.receivedNotice c.vacancy.scope.see c.electionDeadline)
    (ordered : c.noticeAt.tick <= c.electionDeadline.tick)
    (none : Not (ElectionWithinEightDaysByCanon421p1 c)) :
    And (AdministratorElectionByCanon421 c) (Not (ElectionWithinEightDaysByCanon421p1 c)) :=
  ⟨⟨notice, college, deadline, ordered⟩, none⟩
#print axioms c421p1_election_duty_without_actual_election

theorem c421p1_late_actual_election_not_timely (c : AdministratorElectionCase)
    (late : c.electionDeadline.tick < c.electedAt.tick) : Not (ElectionWithinEightDaysByCanon421p1 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.2.1 late
#print axioms c421p1_late_actual_election_not_timely

theorem c421p2_deadline_inclusive_no_fallback_yet (c : AdministratorElectionCase)
    (atDeadline : c.vacancy.scope.assessedAt = c.electionDeadline) :
    Not (MissedAdministratorElectionByCanon421p2 c) := by
  intro h
  have late := h.2.1
  rw [atDeadline] at late
  exact Nat.lt_irrefl _ late
#print axioms c421p2_deadline_inclusive_no_fallback_yet

theorem c421p2_timely_valid_election_blocks_fallback (c : AdministratorElectionCase)
    (valid : c.legitimateElectionWithinDeadline c.vacancy.scope.see c.receivedNotice) :
    Not (AdministratorFallbackByCanon421p2 c) :=
  fun h => (canon421p2_missed_election_deadline_devolves_designation c h).2.2.2 valid
#print axioms c421p2_timely_valid_election_blocks_fallback

theorem c421p2_metropolitan_vacancy_uses_senior_suffragan (c : AdministratorElectionCase)
    (senior : SeniorSuffraganDesignationByCanon421p2 c) :
    And (AdministratorFallbackByCanon421p2 c) (Not (MetropolitanDesignationByCanon421p2 c)) :=
  ⟨Or.inr senior, fun h => h.2.2.2.1 senior.2.2.2.1⟩
#print axioms c421p2_metropolitan_vacancy_uses_senior_suffragan

-- c.422: distinct death notice and election notification.
theorem c422_election_notice_independent_of_death (c : VacancyNoticeCase)
    (elected : ElectionNoticeDutyByCanon422 c) (_notDeath : Not (DeathNoticeDutyByCanon422 c)) :
    NoticeByCanon422 c := Or.inr elected
#print axioms c422_election_notice_independent_of_death

theorem c422_death_route_excludes_non_death (c : VacancyNoticeCase)
    (other : Not (c.vacancy.cause = .death)) : Not (DeathNoticeDutyByCanon422 c) :=
  fun h => other h.2.1
#print axioms c422_death_route_excludes_non_death

theorem c422_actual_election_notice_after_election (c : VacancyNoticeCase)
    (h : ActualElectionNoticeByCanon422 c) : c.electedAdministrator.electedAt.tick <= c.electionNoticeAt.tick :=
  h.2.2.1
#print axioms c422_actual_election_notice_after_election

-- c.423 paragraph 1: verified count exactly one, contrary custom irrelevant.
theorem c423p1_single_admin_count (c : AdministratorElectionCase)
    (verified : c.candidateCountVerifiedForElection c.election c.candidateCount)
    (one : c.candidateCount = 1) : AdministratorUniquenessByCanon423p1 c := ⟨verified, one⟩
#print axioms c423p1_single_admin_count

theorem c423p1_two_admins_invalid_even_claimed_custom (c : AdministratorElectionCase)
    (elected : ActualAdministratorElection c)
    (verified : c.candidateCountVerifiedForElection c.election c.candidateCount)
    (multiple : Not (c.candidateCount = 1)) (_custom : c.contraryCustomAsserted) :
    InvalidMultipleElectionByCanon423p1 c := ⟨elected, verified, multiple⟩
#print axioms c423p1_two_admins_invalid_even_claimed_custom

-- c.423 paragraph 2: finance council acts and appoints another person.
theorem c423p2_replacement_due_before_actual_election (c : AdministratorElectionCase)
    (election : ActualAdministratorElection c)
    (finance : c.actualFinanceOfficerAt c.candidate c.vacancy.scope.see c.electedAt)
    (council : c.financeCouncilOf c.financeCouncil c.vacancy.scope.see)
    (none : Not (ActualTemporaryFinanceReplacementByCanon423p2 c)) :
    And (AdministratorFinanceSeparationByCanon423p2 c) (Not (ActualTemporaryFinanceReplacementByCanon423p2 c)) :=
  ⟨⟨election, finance, council⟩, none⟩
#print axioms c423p2_replacement_due_before_actual_election

theorem c423p2_same_candidate_cannot_be_replacement (c : AdministratorElectionCase)
    (same : c.replacementEconomus = c.candidate) :
    Not (ActualTemporaryFinanceReplacementByCanon423p2 c) := fun h => h.2.1 same
#print axioms c423p2_same_candidate_cannot_be_replacement

-- c.424: applicable cc.165-178 evidence per canon, not one opaque flag.
theorem c424_each_inclusive_boundary_canon_checked (c : AdministratorElectionCase)
    (h : AdministratorElectionNormsByCanon424 c) :
    And (c.appliedElectionNorms 165 c.election c.electoralCollege ∨
      c.establishedNonapplicableElectionNorm 165 c.election c.electoralCollege)
      (c.appliedElectionNorms 178 c.election c.electoralCollege ∨
      c.establishedNonapplicableElectionNorm 178 c.election c.electoralCollege) :=
  ⟨h.2.2 165 (by decide) (by decide), h.2.2 178 (by decide) (by decide)⟩
#print axioms c424_each_inclusive_boundary_canon_checked

theorem c424_missing_canon178_evidence_blocks (c : AdministratorElectionCase)
    (notApplied : Not (c.appliedElectionNorms 178 c.election c.electoralCollege))
    (notExcepted : Not (c.establishedNonapplicableElectionNorm 178 c.election c.electoralCollege)) :
    Not (AdministratorElectionNormsByCanon424 c) :=
  fun h => (h.2.2 178 (by decide) (by decide)).elim notApplied notExcepted
#print axioms c424_missing_canon178_evidence_blocks

-- c.425 paragraphs 1-3: eligibility and suitability independent, null
-- acts precede remedial designation, underage and prior-status cases explicit.
theorem c425p1_age_35_eligible_with_same_see_review (c : AdministratorElectionCase)
    (priest : c.isPriestAt c.candidate c.electedAt)
    (age : c.vacancy.scope.facts.ageAt c.candidate c.electedAt = some ⟨35⟩)
    (review : c.administratorCandidateSurveyComplete)
    (noPrior : Not (c.candidateAlreadyElectedNominatedPresentedToSee c.candidate c.vacancy.scope.see c.electedAt)) :
    AdministratorEligibilityByCanon425 c := ⟨priest, ⟨⟨35⟩, age, Nat.le_refl _⟩, review, noPrior⟩
#print axioms c425p1_age_35_eligible_with_same_see_review

theorem c425p1_age_34_ineligible (c : AdministratorElectionCase)
    (age : c.vacancy.scope.facts.ageAt c.candidate c.electedAt = some ⟨34⟩) :
    Not (AdministratorEligibilityByCanon425 c) := by
  intro h
  obtain ⟨actualAge, actual, enough⟩ := h.2.1
  have equal : actualAge = ⟨34⟩ := Option.some.inj (actual.symm.trans age)
  rw [equal] at enough
  exact (by decide : Not (35 <= 34)) enough
#print axioms c425p1_age_34_ineligible

theorem c425p1_prior_election_nomination_or_presentation_excludes (c : AdministratorElectionCase)
    (prior : c.candidateAlreadyElectedNominatedPresentedToSee c.candidate c.vacancy.scope.see c.electedAt) :
    Not (AdministratorEligibilityByCanon425 c) := fun h => h.2.2.2 prior
#print axioms c425p1_prior_election_nomination_or_presentation_excludes

theorem c425p2_suitability_requires_both_qualities (c : AdministratorElectionCase)
    (priest : c.isPriestAt c.candidate c.electedAt)
    (doctrine : c.outstandingDoctrine c.candidate c.electedAt)
    (prudence : c.outstandingPrudence c.candidate c.electedAt) :
    AdministratorSuitabilityByCanon425p2 c := ⟨priest, doctrine, prudence⟩
#print axioms c425p2_suitability_requires_both_qualities

theorem c425p2_prudence_independently_required (c : AdministratorElectionCase)
    (missing : Not (c.outstandingPrudence c.candidate c.electedAt)) :
    Not (AdministratorSuitabilityByCanon425p2 c) := fun h => missing h.2.2
#print axioms c425p2_prudence_independently_required

theorem c425p3_null_acts_without_remedial_designation (c : InvalidAdministratorActCase)
    (invalid : InvalidCandidateConditionsByCanon425p3 c.election)
    (actual : c.election.vacancy.scope.facts.facts.eventOccurred c.act c.actedAt)
    (ordered : c.election.electedAt.tick <= c.actedAt.tick)
    (before : c.actedAt.tick <= c.election.vacancy.scope.assessedAt.tick)
    (underElection : c.actsAsAdministratorUnderElection c.act c.election.candidate c.election.election c.election.vacancy.scope.see)
    (_noRemedy : Not (InvalidAdministratorRemedyByCanon425p3 c.election)) :
    NullAdministratorActByCanon425p3 c := ⟨invalid, actual, ordered, before, underElection⟩
#print axioms c425p3_null_acts_without_remedial_designation

theorem c425p3_suffragan_remedy_requires_facts_review (c : AdministratorElectionCase)
    (missing : Not (c.validityFactsAscertainedBy c.seniorSuffragan c.election)) :
    Not (SuffraganRemedialDesignationByCanon425p3 c) := fun h => missing h.2.2.2.2.2
#print axioms c425p3_suffragan_remedy_requires_facts_review

-- c.426: temporary governor has vicar-general power before administrator.
theorem c426_actual_interim_role_confers_power (c : VacancyGovernanceCase)
    (role : ActualGovernanceAssumedByCanon419 c) : CaretakerPowerByCanon426 c := role
#print axioms c426_actual_interim_role_confers_power

theorem c426_established_administrator_ends_route (c : VacancyGovernanceCase)
    (existsAdmin : c.administratorEstablished c.vacancy.scope.see c.vacancy.scope.assessedAt) :
    Not (CaretakerPowerByCanon426 c) := fun h => h.1.1.2.2 existsAdmin
#print axioms c426_established_administrator_ends_route

-- c.427: same accepted election yields power without confirmation, and
-- the oath duty remains; individual diocesan-bishop powers/duties excepted.
theorem c427p1_same_power_not_excepted (c : AdministratorStatusCase) power
    (scope : AdministratorPowerLimitsByCanon427p1 c power)
    (source : c.powerOfDiocesanBishop power c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt) :
    AdministratorPowerByCanon427p1 c power := ⟨scope, source⟩
#print axioms c427p1_same_power_not_excepted

theorem c427p1_natural_or_legal_exception_blocks_both (c : AdministratorStatusCase) matter
    (excepted : c.matterExceptedByNatureOrLaw matter c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt) :
    And (Not (AdministratorPowerByCanon427p1 c matter)) (Not (AdministratorDutyByCanon427p1 c matter)) :=
  ⟨fun h => h.1.2.2 excepted, fun h => h.1.2.2 excepted⟩
#print axioms c427p1_natural_or_legal_exception_blocks_both

theorem c427p2_accepted_election_without_confirmation_oath_due (c : AdministratorStatusCase)
    (actual : AdministratorPowerByCanon427p2 c) (_noConfirmation : Not c.confirmationReceived) :
    And (AdministratorPowerByCanon427p2 c) (AdministratorProfessionDutyByCanon427p2 c) :=
  ⟨actual, actual⟩
#print axioms c427p2_accepted_election_without_confirmation_oath_due

theorem c427p2_wrong_election_acceptance_excluded (c : AdministratorStatusCase)
    (missing : Not (c.acceptsElection c.acceptance c.election.candidate c.election.election c.election.vacancy.scope.see)) :
    Not (AdministratorPowerByCanon427p2 c) := fun h => missing h.2.2.2.1
#print axioms c427p2_wrong_election_acceptance_excluded

-- c.428: innovation and prejudice separate; document prohibitions apply
-- to direct and indirect conduct and any actor.
theorem c428p1_innovation_prohibited_without_prejudice_evidence (c : CaretakerRestraintCase)
    (vacant : VacantSeeAt c.vacancy) (time : c.actedAt = c.vacancy.scope.assessedAt)
    (innovation : c.innovationInSee c.act c.actor c.vacancy.scope.see)
    (_noHarm : Not (c.canPrejudiceDioceseOrEpiscopalRights c.act c.actor c.vacancy.scope.see)) :
    InnovationProhibitedByCanon428p1 c := ⟨vacant, time, innovation⟩
#print axioms c428p1_innovation_prohibited_without_prejudice_evidence

theorem c428p1_other_time_not_scoped (c : CaretakerRestraintCase)
    (wrongTime : Not (c.actedAt = c.vacancy.scope.assessedAt)) :
    Not (InnovationProhibitedByCanon428p1 c) := fun h => wrongTime h.2.1
#print axioms c428p1_other_time_not_scoped

theorem c428p2_non_governor_indirect_doc_interference_prohibited (c : CaretakerRestraintCase)
    (vacant : VacantSeeAt c.vacancy) (time : c.actedAt = c.vacancy.scope.assessedAt)
    (document : c.curialDocumentOf c.document c.vacancy.scope.see)
    (through : c.actsThrough c.act c.actor c.intermediary)
    (altered : c.removalDestructionOrAlteration c.act c.intermediary c.document)
    (_notGovernor : Not (c.interimGovernorAt c.actor c.vacancy.scope.see c.actedAt)) :
    DocumentInterferenceProhibitedByCanon428p2 c := ⟨vacant, time, document, Or.inr ⟨through, altered⟩⟩
#print axioms c428p2_non_governor_indirect_doc_interference_prohibited

theorem c428p2_wrong_document_blocks_this_route (c : CaretakerRestraintCase)
    (wrong : Not (c.curialDocumentOf c.document c.vacancy.scope.see)) :
    Not (DocumentInterferenceProhibitedByCanon428p2 c) := fun h => wrong h.2.2.1
#print axioms c428p2_wrong_document_blocks_this_route

-- c.429: duty persists if not exercised; applicable c.388 Mass source.
theorem c429_residence_duty_without_actual_residence (c : AdministratorStatusCase)
    (duty : AdministratorResidenceDutyByCanon429 c)
    (none : Not (ActualAdministratorResidenceByCanon429 c)) :
    And (AdministratorResidenceDutyByCanon429 c) (Not (ActualAdministratorResidenceByCanon429 c)) :=
  ⟨duty, none⟩
#print axioms c429_residence_duty_without_actual_residence

theorem c429_applicable_mass_duty_independent_of_actual_mass (c : AdministratorStatusCase)
    (acting : ActingAdministratorAt c)
    (fromAcceptance : c.acceptedAt.tick <= c.obligationDay.tick)
    (throughAssessment : c.obligationDay.tick <= c.election.vacancy.scope.assessedAt.tick)
    (atDay : c.administratorAtObligationDay c.election.candidate c.election.vacancy.scope.see c.obligationDay)
    (canon388 : c.canon388ApplicableMassDuty c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)
    (none : Not (ActualAdministratorMassByCanon429 c)) :
    And (ApplicableMassObligationByCanon429 c) (Not (ActualAdministratorMassByCanon429 c)) :=
  ⟨⟨acting, fromAcceptance, throughAssessment, atDay, canon388⟩, none⟩
#print axioms c429_applicable_mass_duty_independent_of_actual_mass

-- c.430: actual possession ends office, removal/resignation/death each
-- triggers successor election; resignation no acceptance prerequisite.
theorem c430p1_same_successor_possession_ends_status (c : AdministratorCessationCase)
    (actual : ActualAdministratorEvent c)
    (possession : c.status.election.vacancy.newBishopPossession c.event c.successor c.status.election.vacancy.scope.see) :
    AdministratorCessationByCanon430p1 c := ⟨actual, possession⟩
#print axioms c430p1_same_successor_possession_ends_status

theorem c430p1_other_see_possession_insufficient (c : AdministratorCessationCase)
    (missing : Not (c.status.election.vacancy.newBishopPossession c.event c.successor c.status.election.vacancy.scope.see)) :
    Not (AdministratorCessationByCanon430p1 c) := fun h => missing h.2
#print axioms c430p1_other_see_possession_insufficient

theorem c430p2_authentic_resignation_triggers_replacement_without_acceptance
    (c : AdministratorCessationCase) college
    (actual : ActualAdministratorEvent c)
    (competent : c.competentElectoralCollege college c.status.election.vacancy.scope.see c.occurredAt)
    (presented : c.resignationAuthenticallyPresentedTo c.event c.status.election.candidate college c.status.election.vacancy.scope.see)
    (vacant : SameVacancyContinuesAtCessationByCanon430p2 c) :
    AdministratorReplacementDutyByCanon430p2 c := And.intro vacant (Or.inr (Or.inl ⟨actual, college, competent, presented⟩))
#print axioms c430p2_authentic_resignation_triggers_replacement_without_acceptance

theorem c430p2_removal_requires_same_holy_see_act (c : AdministratorCessationCase)
    (missing : Not (c.removedByHolySee c.event c.status.election.candidate c.status.election.vacancy.scope.see)) :
    Not (AdministratorRemovalByCanon430p2 c) := fun h => missing h.2
#print axioms c430p2_removal_requires_same_holy_see_act

theorem c430p2_actual_death_triggers_new_election (c : AdministratorCessationCase)
    (actual : ActualAdministratorEvent c) (died : c.administratorDied c.event c.status.election.candidate)
    (vacant : SameVacancyContinuesAtCessationByCanon430p2 c) :
    AdministratorReplacementDutyByCanon430p2 c := ⟨vacant, Or.inr (Or.inr ⟨actual, died⟩)⟩
#print axioms c430p2_actual_death_triggers_new_election

theorem c413p3_reporting_duty_survives_ended_impediment
    (c : ImpededGovernanceCase) (assumed : ActualAssumedGovernanceByCanon413 c)
    (ended : Not (c.impedimentContinuesAt c.impeded.scope.see c.assessedAt)) :
    And (ImpededGovernorNoticeByCanon413p3 c) (Not (InterimAdministratorLawByCanon414 c)) :=
  ⟨assumed, fun h => ended h.2.1⟩
#print axioms c413p3_reporting_duty_survives_ended_impediment

theorem c423p2_current_dual_office_prohibited (c : AdministratorStatusCase)
    (acting : ActingAdministratorAt c)
    (finance : c.election.actualFinanceOfficerAt c.election.candidate c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt) :
    FinanceConcurrentOfficeProhibitedByCanon423p2 c := ⟨acting, finance⟩
#print axioms c423p2_current_dual_office_prohibited

theorem c426_only_vicar_general_powers (c : VacancyGovernanceCase) power
    (missing : Not (c.vicarGeneralPowerRecognized power c.vacancy.scope.see c.vacancy.scope.assessedAt)) :
    Not (CaretakerSpecificPowerByCanon426 c power) := fun h => missing h.2
#print axioms c426_only_vicar_general_powers

theorem c430p2_replacement_deadline_same_cessation_notice (c : AdministratorReplacementElectionCase)
    (missing : Not (c.noticeOfAdministratorCessationTo c.notice c.cessation.event c.replacement.electoralCollege)) :
    Not (ReplacementElectionByCanon430p2 c) := fun h => missing h.2.2.2.2.2.2.2.2.2.2.1
#print axioms c430p2_replacement_deadline_same_cessation_notice

open CanonLaw.Stage4.RegionalAndDiocesanCouncils

-- c.431: circumstances, territory, per-church assignment and supreme
-- authority gate with prior hearing for each kind of province change.
theorem c431p1_formation_duty_context_not_actual_grouping (c : ProvinceFormationCase)
    (route : ProvinceFormationByCanon431p1 c)
    (none : Not (ActualProvinceFormationByCanon431p1 c)) :
    And (ProvinceFormationByCanon431p1 c) (Not (ActualProvinceFormationByCanon431p1 c)) := ⟨route, none⟩
#print axioms c431p1_formation_duty_context_not_actual_grouping

theorem c431p1_missing_local_circumstances_blocks (c : ProvinceFormationCase)
    (missing : Not (c.localPersonsAndPlacesConsidered c.churches c.scope.territory)) :
    Not (ProvinceFormationByCanon431p1 c) := fun h => missing h.2.1
#print axioms c431p1_missing_local_circumstances_blocks

theorem c431p2_individual_church_assignment_due (c : ProvinceAssignmentCase)
    (province : CanonicalProvinceAt c.scope)
    (church : c.particularChurchAt c.church c.scope.assessedAt)
    (within : c.existsWithinProvinceTerritory c.church c.scope.territory c.scope.assessedAt)
    (survey : c.exceptionSurveyComplete)
    (notExempt : Not (c.specificLawfulExemption c.church c.scope.province c.scope.assessedAt)) :
    ProvinceAssignmentByCanon431p2 c := ⟨province, church, within, survey, notExempt⟩
#print axioms c431p2_individual_church_assignment_due

theorem c431p2_outside_territory_not_assigned_by_this_route (c : ProvinceAssignmentCase)
    (outside : Not (c.existsWithinProvinceTerritory c.church c.scope.territory c.scope.assessedAt)) :
    Not (ProvinceAssignmentByCanon431p2 c) := fun h => outside h.2.2.1
#print axioms c431p2_outside_territory_not_assigned_by_this_route

theorem c431p3_suppress_or_alter_same_gate (c : ProvinceChangeCase)
    (authority : c.isSupremeChurchAuthorityAt c.authority c.actAt)
    (survey : c.interestedBishopSurveyComplete)
    (heard : forall bishop, c.bishopsInterestedInChange bishop c.scope.province c.kind ->
      ∃ event time, c.scope.facts.facts.eventOccurred event time ∧ time.tick < c.actAt.tick ∧
       c.priorHearingOfBishop event bishop c.scope.province c.kind) :
    ProvinceChangeByCanon431p3 c := ⟨authority, survey, heard⟩
#print axioms c431p3_suppress_or_alter_same_gate

theorem c431p3_late_hearing_does_not_satisfy_gate (c : ProvinceChangeCase) bishop
    (interested : c.bishopsInterestedInChange bishop c.scope.province c.kind)
    (late : forall event time, c.scope.facts.facts.eventOccurred event time ->
      c.priorHearingOfBishop event bishop c.scope.province c.kind -> c.actAt.tick <= time.tick) :
    Not (ProvinceChangeByCanon431p3 c) := by
  intro h
  obtain ⟨event, time, actual, before, hearing⟩ := h.2.2 bishop interested
  exact Nat.not_lt_of_ge (late event time actual hearing) before
#print axioms c431p3_late_hearing_does_not_satisfy_gate

-- c.432: authority qualified by identified law and same province; juridic
-- personality follows ipso iure from an actual legitimate province.
theorem c432p1_council_specific_power_under_law (c : ProvinceAuthorityCase)
    (province : CanonicalProvinceAt c.scope)
    (council : c.provincialCouncilOf c.council c.scope.province c.scope.assessedAt)
    law (grant : c.applicableLawConfersCouncilPower law c.council c.scope.province c.power c.scope.assessedAt) :
    ProvinceCouncilAuthorityByCanon432p1 c := ⟨province, council, law, grant⟩
#print axioms c432p1_council_specific_power_under_law

theorem c432p1_no_metropolitan_power_without_same_law (c : ProvinceAuthorityCase)
    (missing : forall law, Not (c.applicableLawConfersMetropolitanPower law c.metropolitan c.scope.province c.power c.scope.assessedAt)) :
    Not (ProvinceMetropolitanAuthorityByCanon432p1 c) := by
  intro h
  obtain ⟨law, granted⟩ := h.2.2
  exact missing law granted
#print axioms c432p1_no_metropolitan_power_without_same_law

theorem c432p2_juridic_personality_by_law (c : ProvinceScope) (province : CanonicalProvinceAt c) :
    ProvincePersonalityByCanon432p2 c := province_personality_is_acquired_ipso_iure c province
#print axioms c432p2_juridic_personality_by_law

theorem c432p2_unconstituted_province_excluded (c : ProvinceScope)
    (missing : Not (c.legitimatelyConstitutedProvinceAt c.province c.territory c.assessedAt)) :
    Not (ProvincePersonalityByCanon432p2 c) := missing
#print axioms c432p2_unconstituted_province_excluded

-- c.433: Holy See ability distinct from actual union and regional erection.
theorem c433p1_union_possible_without_approval_or_actual_union (c : RegionalUnionCase)
    (conditions : RegionalUnionByCanon433p1 c) (none : Not (ActualRegionalUnionByCanon433p1 c)) :
    And (RegionalUnionByCanon433p1 c) (Not (ActualRegionalUnionByCanon433p1 c)) :=
  ⟨conditions, none⟩
#print axioms c433p1_union_possible_without_approval_or_actual_union

theorem c433p1_wrong_conference_proposal_not_scoped (c : RegionalUnionCase)
    (missing : Not (c.conferenceProposesUnion c.proposal c.conference c.provinces c.region)) :
    Not (RegionalUnionByCanon433p1 c) := fun h => missing h.2.2.2.2.2
#print axioms c433p1_wrong_conference_proposal_not_scoped

theorem c433p2_region_erection_permission_without_erection (c : RegionalUnionCase) authority
    (permission : RegionalPersonalityByCanon433p2 c authority)
    (none : Not (ActualRegionalPersonalityErectionByCanon433p2 c authority)) :
    And (RegionalPersonalityByCanon433p2 c authority) (Not (ActualRegionalPersonalityErectionByCanon433p2 c authority)) :=
  ⟨permission, none⟩
#print axioms c433p2_region_erection_permission_without_erection

theorem c433p2_unrecognized_region_not_eligible (c : RegionalUnionCase) authority
    (wrong : Not (c.regionLegitimatelyExists c.region c.assessedAt)) :
    Not (RegionalPersonalityByCanon433p2 c authority) := fun h => wrong h.1
#print axioms c433p2_unrecognized_region_not_eligible

-- c.434: both pastoral functions, each specific power needs a grant,
-- and the authentic c.434/452 reply is kept conditional on applicability.
theorem c434_both_regional_pastoral_functions (c : RegionalMeetingCase)
    (meeting : RegionalMeetingLimitsByCanon434 c)
    (cooperate : c.fostersCooperation c.meeting c.region c.assessedAt)
    (pastoral : c.fostersCommonPastoralAction c.meeting c.region c.assessedAt) :
    RegionalPastoralFunctionsFulfilledByCanon434 c := ⟨meeting, cooperate, pastoral⟩
#print axioms c434_both_regional_pastoral_functions

theorem c434_grant_for_different_power_insufficient (c : RegionalMeetingCase) power
    (meeting : RegionalMeetingLimitsByCanon434 c) (conference : c.conferenceLegalPower power)
    (survey : c.grantSurveyComplete)
    (absent : forall grant, Not (c.specificallyGrantedByHolySee grant c.meeting power)) :
    ConferencePowerUnavailableByCanon434 c power := by
  refine ⟨meeting, conference, survey, ?_⟩
  intro h
  obtain ⟨grant, _, _, _, particular, _⟩ := h.2.2
  exact absent grant particular
#print axioms c434_grant_for_different_power_insufficient

theorem c434_authentic_reply_auxiliary_regional_president_excluded
    (c : AuxiliaryConventionLeadershipCase)
    (law : c.applicableAuthenticReply1988For434And452 c.interpretation c.convention c.assessedAt)
    (auxiliary : c.auxiliaryBishopAt c.candidate c.assessedAt)
    (regional : c.regionalBishopsConventionAt c.convention c.assessedAt) :
    AuxiliaryConventionLeadershipExcludedByAuthentic434And452 c := ⟨law, auxiliary, Or.inr regional⟩
#print axioms c434_authentic_reply_auxiliary_regional_president_excluded

theorem c434_authentic_reply_scope_not_inferred (c : AuxiliaryConventionLeadershipCase)
    (missing : Not (c.applicableAuthenticReply1988For434And452 c.interpretation c.convention c.assessedAt)) :
    Not (AuxiliaryConventionLeadershipExcludedByAuthentic434And452 c) := fun h => missing h.1
#print axioms c434_authentic_reply_scope_not_inferred

-- c.435: same archbishop's actual metropolitan office is attached to the
-- see determined/approved by the Roman Pontiff.
theorem c435_same_province_and_actual_approval (c : MetropolitanOfficeCase)
    (h : MetropolitanOfficeByCanon435 c) :
    c.archbishopOfDiocese c.bishop c.archdiocese c.scope.assessedAt ∧
      c.officeAttachedToSee c.office c.archdiocese c.scope.assessedAt :=
  ⟨h.2.2.1, h.2.2.2.1⟩
#print axioms c435_same_province_and_actual_approval

theorem c435_wrong_see_approval_excluded (c : MetropolitanOfficeCase)
    (none : forall event, Not (c.romanPontiffDeterminedOrApprovedSee event c.archdiocese c.office)) :
    Not (MetropolitanOfficeByCanon435 c) := by
  intro h
  obtain ⟨event, _, _, _, approval⟩ := h.2.2.2.2
  exact none event approval
#print axioms c435_wrong_see_approval_excluded

-- c.436 paragraph 1: scope, vigilance and conditional abuse reporting,
-- approval before actual visit, exact cc.421/425 appointment bridge.
theorem c436p1_scope_in_suffragan_see (c : MetropolitanCompetenceCase)
    (office : MetropolitanOfficeByCanon435 c.metropolitan)
    (suffragan : c.isSuffraganInProvince c.suffraganSee c.metropolitan.scope.province c.metropolitan.scope.assessedAt) :
    MetropolitanEnumeratedCompetenceByCanon436p1 c := ⟨office, suffragan⟩
#print axioms c436p1_scope_in_suffragan_see

theorem c436p1_different_province_blocks_route (c : MetropolitanCompetenceCase)
    (wrong : Not (c.isSuffraganInProvince c.suffraganSee c.metropolitan.scope.province c.metropolitan.scope.assessedAt)) :
    Not (MetropolitanEnumeratedCompetenceByCanon436p1 c) := fun h => wrong h.2
#print axioms c436p1_different_province_blocks_route

theorem c436p1i1_vigilance_without_abuse_reporting (c : MetropolitanCompetenceCase)
    (vigilance : SuffraganVigilanceByCanon436p1i1 c)
    (noAbuse : Not (c.ecclesiasticalAbusePresent c.particularAbuse c.suffraganSee c.metropolitan.scope.assessedAt)) :
    And (SuffraganVigilanceByCanon436p1i1 c) (Not (AbuseReportingDutyByCanon436p1i1 c)) :=
  ⟨vigilance, fun h => noAbuse h.2⟩
#print axioms c436p1i1_vigilance_without_abuse_reporting

theorem c436p1i1_abuse_report_due_even_if_not_performed (c : MetropolitanCompetenceCase)
    (vigilance : SuffraganVigilanceByCanon436p1i1 c)
    (abuse : c.ecclesiasticalAbusePresent c.particularAbuse c.suffraganSee c.metropolitan.scope.assessedAt)
    (none : Not (ActualAbuseReportByCanon436p1i1 c)) :
    And (AbuseReportingDutyByCanon436p1i1 c) (Not (ActualAbuseReportByCanon436p1i1 c)) :=
  ⟨⟨vigilance, abuse⟩, none⟩
#print axioms c436p1i1_abuse_report_due_even_if_not_performed

theorem c436p1i2_permission_without_actual_visitation (c : MetropolitanCompetenceCase)
    (right : MetropolitanVisitationByCanon436p1i2 c) (none : Not (ActualMetropolitanVisitationByCanon436p1i2 c)) :
    And (MetropolitanVisitationByCanon436p1i2 c) (Not (ActualMetropolitanVisitationByCanon436p1i2 c)) :=
  ⟨right, none⟩
#print axioms c436p1i2_permission_without_actual_visitation

theorem c436p1i2_missing_neglect_excluded (c : MetropolitanCompetenceCase)
    (missing : Not (c.suffraganNeglectedCanonicalVisit c.suffraganBishop c.suffraganSee c.visitationCause c.metropolitan.scope.assessedAt)) :
    Not (MetropolitanVisitationByCanon436p1i2 c) := fun h => missing h.2.2.1
#print axioms c436p1i2_missing_neglect_excluded

theorem c436p1i2_actual_visit_requires_prior_approval (c : MetropolitanCompetenceCase)
    (h : ActualMetropolitanVisitationByCanon436p1i2 c) :
    ∃ approval approvedAt visit visitedAt,
      c.metropolitan.scope.facts.facts.eventOccurred approval approvedAt ∧
      c.seeApprovedCauseForCanonicalVisit approval c.suffraganSee c.visitationCause ∧
      c.metropolitan.scope.facts.facts.eventOccurred visit visitedAt ∧ approvedAt.tick < visitedAt.tick := by
  obtain ⟨approval, approvedAt, visit, visitedAt, actual, cause, visited, before, _, _⟩ := h.2
  exact ⟨approval, approvedAt, visit, visitedAt, actual, cause, visited, before⟩
#print axioms c436p1i2_actual_visit_requires_prior_approval

theorem c436p1i3_same_case_exact_metropolitan_fallback (c : MetropolitanCompetenceCase)
    (h : AdministratorDesignationByCanon436p1i3 c) :
    MetropolitanDesignationByCanon421p2 c.appointmentCase ∨ MetropolitanRemedialDesignationByCanon425p3 c.appointmentCase :=
  canon436p1i3_metropolitan_designates_administrator_in_statutory_fallback_cases c h
#print axioms c436p1i3_same_case_exact_metropolitan_fallback

theorem c436p1i3_wrong_see_or_actor_blocks_bridge (c : MetropolitanCompetenceCase)
    (wrong : Not (c.appointmentCase.vacancy.scope.see = c.suffraganSee)) :
    Not (AdministratorDesignationByCanon436p1i3 c) := fun h => wrong h.2.2.1
#print axioms c436p1i3_wrong_see_or_actor_blocks_bridge

-- c.436 paragraph 2: mere circumstances never imply actual grant.
theorem c436p2_possible_endowment_without_actual_grant (c : MetropolitanCompetenceCase)
    (permission : MetropolitanSpecialPowersByCanon436p2 c) (none : Not (MetropolitanSpecialFacultyByCanon436p2 c)) :
    And (MetropolitanSpecialPowersByCanon436p2 c) (Not (MetropolitanSpecialFacultyByCanon436p2 c)) :=
  ⟨permission, none⟩
#print axioms c436p2_possible_endowment_without_actual_grant

theorem c436p2_grant_requires_same_particular_law (c : MetropolitanCompetenceCase)
    (missing : Not (c.particularLawDefinesSpecialPower c.particularLaw c.specialMatter
      c.metropolitan.archdiocese c.metropolitan.scope.province c.metropolitan.scope.assessedAt)) :
    Not (MetropolitanSpecialFacultyByCanon436p2 c) := fun h => missing h.2.1
#print axioms c436p2_grant_requires_same_particular_law

end Worker1.OwnerRemediation.W4

namespace Worker1.OwnerRemediation.W5
open CanonLaw.Ontology
open CanonLaw.Stage4.ConsecratedLife

-- c.639 paragraph 1: the permission is immaterial to the actual juridic
-- person's obligation to answer for its own contracted debt.
theorem c639p1_own_contracted_debt_despite_no_license (c : JuridicDebtCaseByCanon639p1)
    (person : c.juridicPersonAt c.debtor c.contractedAt)
    (actual : c.facts.facts.eventOccurred c.contract c.contractedAt)
    (before : c.contractedAt.tick <= c.assessedAt.tick)
    (debt : c.contractsOwnDebtOrObligation c.contract c.debtor c.obligation)
    (_noLicense : Not (c.superiorLicenseForContract c.contract c.debtor)) :
    JuridicDebtLiabilityByCanon639p1 c := ⟨person, actual, before, debt⟩
#print axioms c639p1_own_contracted_debt_despite_no_license

theorem c639p1_superior_license_without_actual_contract_insufficient (c : JuridicDebtCaseByCanon639p1)
    (_license : c.superiorLicenseForContract c.contract c.debtor)
    (none : Not (c.facts.facts.eventOccurred c.contract c.contractedAt)) :
    Not (JuridicDebtLiabilityByCanon639p1 c) := fun h => none h.2.1
#print axioms c639p1_superior_license_without_actual_contract_insufficient

theorem c639p1_unrelated_debtor_not_identified (c : JuridicDebtCaseByCanon639p1)
    (wrong : Not (c.contractsOwnDebtOrObligation c.contract c.debtor c.obligation)) :
    Not (JuridicDebtLiabilityByCanon639p1 c) := fun h => wrong h.2.2.2
#print axioms c639p1_unrelated_debtor_not_identified

-- c.639 paragraph 4: action available against actual beneficiary, with
-- standing for the claimant and no need that an action has been instituted.
theorem c639p4_noninstitute_beneficiary_action_available (c : EnrichmentActionCaseByCanon639p4)
    (actual : c.facts.facts.eventOccurred c.contract c.contractedAt)
    (before : c.contractedAt.tick <= c.assessedAt.tick) (contract : c.enteredContract c.contract)
    (benefit : c.benefitFromContract c.contract c.benefit c.beneficiary)
    (standing : c.claimantHasStandingForAction c.claimant c.contract c.beneficiary c.assessedAt)
    (none : Not (ActualEnrichmentActionByCanon639p4 c)) :
    And (EnrichmentActionAvailableByCanon639p4 c) (Not (ActualEnrichmentActionByCanon639p4 c)) :=
  ⟨⟨actual, before, contract, benefit, standing⟩, none⟩
#print axioms c639p4_noninstitute_beneficiary_action_available

theorem c639p4_wrong_beneficiary_or_claimant_blocks_this_action (c : EnrichmentActionCaseByCanon639p4)
    (other : Not (c.benefitFromContract c.contract c.benefit c.beneficiary)) :
    Not (EnrichmentActionAvailableByCanon639p4 c) := fun h => other h.2.2.2.1
#print axioms c639p4_wrong_beneficiary_or_claimant_blocks_this_action

theorem c639p4_standing_bound_to_same_contract_and_beneficiary (c : EnrichmentActionCaseByCanon639p4)
    (missing : Not (c.claimantHasStandingForAction c.claimant c.contract c.beneficiary c.assessedAt)) :
    Not (EnrichmentActionAvailableByCanon639p4 c) := fun h => missing h.2.2.2.2
#print axioms c639p4_standing_bound_to_same_contract_and_beneficiary

-- c.640: general duties, effort toward witness, and own-goods contribution
-- according to means, separately from their actual performance.
theorem c640_institute_duty_without_guaranteed_effort_or_contribution (c : InstituteCharityCaseByCanon640)
    (institute : c.religiousInstituteAt c.institute c.assessedAt)
    (noWitness : Not (ActualCollectiveWitnessEffortByCanon640 c))
    (noContribution : Not (ActualContributionToPoorByCanon640 c)) :
    And (InstituteAlmsgivingByCanon640 c)
      (And (Not (ActualCollectiveWitnessEffortByCanon640 c)) (Not (ActualContributionToPoorByCanon640 c))) :=
  ⟨institute, noWitness, noContribution⟩
#print axioms c640_institute_duty_without_guaranteed_effort_or_contribution

theorem c640_zero_or_other_persons_goods_not_required_contribution (c : InstituteCharityCaseByCanon640) event time
    (zero : c.amount = 0) : Not (AppropriateOwnGoodsContributionByCanon640 c event time) := by
  intro h
  have positive := h.2.2.1
  rw [zero] at positive
  exact (Nat.not_lt_zero 0) positive
#print axioms c640_zero_or_other_persons_goods_not_required_contribution

theorem c640_contribution_requires_own_goods (c : InstituteCharityCaseByCanon640) event time
    (missing : Not (c.ownsGoodsImmediatelyBeforeContribution event c.institute c.goods time)) :
    Not (AppropriateOwnGoodsContributionByCanon640 c event time) := fun h => missing h.2.1
#print axioms c640_contribution_requires_own_goods

end Worker1.OwnerRemediation.W5
