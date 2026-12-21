import CanonLaw.Stage4.EpiscopalGovernance
import CanonLaw.Stage4.RegionalAndDiocesanCouncils
import CanonLaw.Stage4.ConsecratedLife

namespace Worker1.OwnerRemediation.IndependentFollowup
open CanonLaw.Ontology
open CanonLaw.Stage4.EpiscopalGovernance
open CanonLaw.Stage4.RegionalAndDiocesanCouncils
open CanonLaw.Stage4.ConsecratedLife

-- c.411: distinct requests and incorporated support duties.
theorem c411_age_request_at_exact_threshold (c : AuxiliaryResignationCase)
    (role : AuxiliaryRoleAt c.role)
    (age : c.role.scope.facts.ageAt c.role.officeholder c.role.scope.assessedAt = some ⟨75⟩) :
    AuxiliaryAgeResignationRequestByCanon411 c := ⟨role, ⟨75⟩, age, Nat.le_refl _⟩

theorem c411_earnest_grave_cause_request_without_age_request (c : AuxiliaryResignationCase)
    (role : AuxiliaryRoleAt c.role)
    (grave : c.diminishedCapacityByIllHealthOrGraveCause c.role.officeholder c.role.scope.see c.role.scope.assessedAt)
    (notAge : Not (AuxiliaryAgeResignationRequestByCanon411 c)) :
    AuxiliaryGraveCauseEarnestRequestByCanon411 c ∧ Not (AuxiliaryAgeResignationRequestByCanon411 c) :=
  ⟨⟨role, grave⟩, notAge⟩

theorem c411_support_duties_with_unfulfilled_primary_support (c : AuxiliaryResignationCase)
    (retired : AuxiliaryRetirementSupportByCanon411 c)
    (missing : Not (c.primaryDiocesanRetirementSupportFulfilled c.role.scope.see c.role.officeholder c.role.scope.assessedAt)) :
    AuxiliaryConferenceSupportDutyByCanon411 c ∧ AuxiliaryPrimaryDiocesanSupportDutyByCanon411 c ∧
      Not (AuxiliaryRetirementSupportFulfilledByCanon411 c) :=
  ⟨retired, retired.1, fun h => missing h.2.2.2.1⟩

theorem c411_support_actual_fulfillment (c : AuxiliaryResignationCase)
    (retired : AuxiliaryRetirementSupportByCanon411 c)
    (conference : c.conferenceSecuresAdequateDecentRetirementSupport c.conference c.role.officeholder c.role.scope.see c.role.scope.assessedAt)
    (primary : c.primaryDiocesanRetirementSupportFulfilled c.role.scope.see c.role.officeholder c.role.scope.assessedAt)
    (adequate : c.receivesAdequateDecentRetirementSupport c.role.officeholder c.role.scope.see c.role.scope.assessedAt) :
    AuxiliaryRetirementSupportFulfilledByCanon411 c := ⟨retired, retired.1, conference, primary, adequate⟩

-- c.413: operative list is not disqualified solely by breach of duties.
theorem c413p1_list_choice_despite_ancillary_noncompliance (c : ImpededGovernanceCase)
    (impeded : SeeImpedimentByCanon412 c.impeded) (noOverride : NoContraryProvisionByCanon413 c)
    (eligible : c.eligibleRoleAt c.governor c.role c.impeded.scope.see c.impeded.scope.assessedAt)
    (notCoad : c.role ≠ .coadjutor) (noCoad : NoAvailableCoadjutorByCanon413 c)
    (operative : OperativeOrderedListByCanon413p1 c)
    (availableList : c.listAvailable c.list c.impeded.scope.see c.impeded.scope.assessedAt)
    (listed : c.listedAtRank c.list c.governor c.rank)
    (availablePerson : c.listedPersonAvailableAt c.governor c.impeded.scope.see c.impeded.scope.assessedAt)
    (survey : c.listedPersonAvailabilitySurveyComplete)
    (earlierUnavailable : ∀ person role rank, rank < c.rank -> c.listedAtRank c.list person rank ->
      Not (c.eligibleRoleAt person role c.impeded.scope.see c.impeded.scope.assessedAt ∧
        c.listedPersonAvailableAt person c.impeded.scope.see c.impeded.scope.assessedAt))
    (notRenewed : Not (c.listRenewedAtLeastEveryThreeYears c.list c.impeded.scope.see c.impeded.scope.assessedAt)) :
    ImpededGovernanceByCanon413p1 c ∧ Not (OrderedListByCanon413p1 c) :=
  ⟨⟨impeded, noOverride, eligible, Or.inr ⟨notCoad, noCoad, operative, availableList, listed,
    availablePerson, survey, earlierUnavailable⟩⟩, fun h => notRenewed h.2.2.2.2.2.1⟩

theorem c413p1_unavailable_selected_person_blocks_list_route (c : ImpededGovernanceCase)
    (notCoad : c.role ≠ .coadjutor)
    (unavailable : Not (c.listedPersonAvailableAt c.governor c.impeded.scope.see c.impeded.scope.assessedAt)) :
    Not (ImpededGovernanceByCanon413p1 c) := by
  intro h
  cases h.2.2.2 with
  | inl coad => exact notCoad coad.1
  | inr list => exact unavailable list.2.2.2.2.2.1

theorem c413p1_eligible_but_unavailable_prior_person_does_not_violate_order (c : ImpededGovernanceCase)
    person role rank
    (_earlier : rank < c.rank) (_listed : c.listedAtRank c.list person rank)
    (_eligible : c.eligibleRoleAt person role c.impeded.scope.see c.impeded.scope.assessedAt)
    (unavailable : Not (c.listedPersonAvailableAt person c.impeded.scope.see c.impeded.scope.assessedAt)) :
    Not (c.eligibleRoleAt person role c.impeded.scope.see c.impeded.scope.assessedAt ∧
      c.listedPersonAvailableAt person c.impeded.scope.see c.impeded.scope.assessedAt) :=
  fun h => unavailable h.2

theorem c413p2_no_operative_available_list_gives_fallback (c : ImpededGovernanceCase)
    (impeded : SeeImpedimentByCanon412 c.impeded) (noOverride : NoContraryProvisionByCanon413 c)
    (coad : NoAvailableCoadjutorByCanon413 c) (survey : c.listAvailabilitySurveyComplete)
    (none : ∀ list, Not (c.operativeStatutoryListAt list c.impeded.scope.see c.impeded.scope.assessedAt ∧
      c.listAvailable list c.impeded.scope.see c.impeded.scope.assessedAt))
    (consultors : c.consultorsOf c.consultors c.impeded.scope.see) :
    ImpededGovernanceFallbackByCanon413p2 c := ⟨impeded, noOverride, coad, survey, none, consultors⟩

theorem c413p2_available_other_operative_list_blocks (c : ImpededGovernanceCase) other
    (_different : other ≠ c.list)
    (operative : c.operativeStatutoryListAt other c.impeded.scope.see c.impeded.scope.assessedAt)
    (available : c.listAvailable other c.impeded.scope.see c.impeded.scope.assessedAt) :
    Not (ImpededGovernanceFallbackByCanon413p2 c) := fun h => h.2.2.2.2.1 other ⟨operative, available⟩

-- c.415: actual immediate recourse and duty are independent.
theorem c415_actual_metropolitan_immediate_referral (c : PenalImpedimentCase) event time
    (restriction : c.scope.facts.facts.eventOccurred c.restrictionEvent c.restrictedAt)
    (cause : c.restrictionOperativeFromEvent c.restrictionEvent c.scope.bishop c.scope.see)
    (occurred : c.scope.facts.facts.eventOccurred event time)
    (after : c.restrictedAt.tick <= time.tick) (before : time.tick <= c.scope.assessedAt.tick)
    (duty : MetropolitanReferralByCanon415 c)
    (referral : c.immediatelyRefersToHolySee event c.metropolitan c.scope.see c.restrictionEvent) :
    ActualImmediateHolySeeReferralByCanon415 c := ⟨restriction, cause, event, time, occurred, after, before,
      Or.inl ⟨duty, referral⟩⟩

theorem c415_referral_duty_without_actual_referral (c : PenalImpedimentCase)
    (duty : PenalImpedimentByCanon415 c)
    (noActual : ∀ event, Not (c.immediatelyRefersToHolySee event c.metropolitan c.scope.see c.restrictionEvent) ∧
      Not (c.immediatelyRefersToHolySee event c.seniorSuffragan c.scope.see c.restrictionEvent)) :
    PenalImpedimentByCanon415 c ∧ Not (ActualImmediateHolySeeReferralByCanon415 c) := by
  refine ⟨duty, ?_⟩
  intro h
  obtain ⟨_, _, event, _, _, _, _, route⟩ := h
  cases route with
  | inl metro => exact (noActual event).1 metro.2
  | inr suffragan => exact (noActual event).2 suffragan.2

-- c.417: notice of the pontifical transfer act may precede eventual vacancy.
theorem c417_pontifical_notice_target_distinct_from_effective_vacancy (c : VicarActContinuityCase)
    (pontifical : PontificalContinuityReferenceByCanon417 c)
    (_different : c.noticeTarget ≠ c.vacancy.vacancyEvent)
    (_notVacantYet : Not (SeeVacancyByCanon416 c.vacancy))
    (act : c.vacancy.scope.facts.facts.eventOccurred c.act c.actedAt)
    (atTime : c.actedAt.tick <= c.vacancy.scope.assessedAt.tick) (survey : c.noticeSurveyComplete c.actor c.noticeTarget c.vacancy.scope.assessedAt)
    (before : ∀ event time, c.vacancy.scope.facts.facts.eventOccurred event time ->
      c.certainNoticeReceived event c.actor c.noticeTarget -> c.actedAt.tick < time.tick) :
    VicarContinuityByCanon417 c := ⟨act, atTime, survey, before, Or.inr pontifical⟩

theorem c417_wrong_notice_target_not_death_reference (c : VicarActContinuityCase)
    (different : c.noticeTarget ≠ c.vacancy.vacancyEvent) :
    Not (DeathContinuityReferenceByCanon417 c) := fun h => different h.2.2.1

-- c.418: independent deadline/possession, every actual same-see event.
theorem c418p1_old_vacancy_despite_unclassified_deadline (c : EpiscopalTransferCase)
    (transfer : ActualEpiscopalTransferByCanon418 c) (actual : ActualNewSeePossessionByCanon418p1 c)
    (unclassified : Not (c.legalTwoMonthDeadlineFrom c.transferNotice c.scope.bishop c.newSee c.twoMonthDeadline)) :
    OldSeeVacantAtNewPossessionByCanon418p1 c c.possessionAt ∧ Not (TransferPossessionByCanon418p1 c) :=
  ⟨⟨transfer, actual, rfl⟩, fun h => unclassified h.2⟩

theorem c418p2_interim_with_unclassified_deadline (c : EpiscopalTransferCase)
    (notice : TransferNoticeContextByCanon418 c) (survey : c.possessionSurveyComplete)
    (noPossession : ∀ event time, Not (NewSeePossessionEventByCanon418 c event time))
    (_unclassified : Not (c.legalTwoMonthDeadlineFrom c.transferNotice c.scope.bishop c.newSee c.twoMonthDeadline)) :
    TransferInterimScopeByCanon418p2 c := ⟨notice, survey, noPossession⟩

theorem c418p2_actual_other_possession_ends_all_interim_routes (c : EpiscopalTransferCase) event time vicar power amount
    (_other : event ≠ c.newPossession) (actual : NewSeePossessionEventByCanon418 c event time) :
    Not (TransferInterimScopeByCanon418p2 c) ∧
    Not (FormerVicarPowerCeasesByCanon418p2i1 c vicar power) ∧
    Not (TransferRemunerationByCanon418p2i2 c amount) :=
  ⟨fun h => h.2.2 event time actual, fun h => h.1.2.2 event time actual, fun h => h.1.2.2 event time actual⟩

theorem c418p2i2_actual_full_remuneration_receipt (c : EpiscopalTransferCase) amount event time
    (entitled : TransferRemunerationByCanon418p2i2 c amount)
    (actual : c.scope.facts.facts.eventOccurred event time)
    (after : c.noticeAt.tick <= time.tick) (before : time.tick <= c.scope.assessedAt.tick)
    (received : c.remunerationActuallyReceived event c.scope.bishop c.oldOffice amount) :
    ActualTransferRemunerationByCanon418p2i2 c amount := ⟨entitled, event, time, actual, after, before, received⟩

theorem c418p2i2_full_entitlement_without_receipt (c : EpiscopalTransferCase) amount
    (entitled : TransferRemunerationByCanon418p2i2 c amount)
    (none : ∀ event, Not (c.remunerationActuallyReceived event c.scope.bishop c.oldOffice amount)) :
    TransferRemunerationByCanon418p2i2 c amount ∧ Not (ActualTransferRemunerationByCanon418p2i2 c amount) := by
  refine ⟨entitled, ?_⟩
  intro h
  obtain ⟨event, _, _, _, _, received⟩ := h.2
  exact none event received

-- c.420: actual governance is the same vacancy's actual assumption.
theorem c420_designated_pro_governor_actual_assumption (c : MissionVacancyCase) event time
    (route : ProVicarVacancyByCanon420 c) (actual : c.facts.facts.eventOccurred event time)
    (after : c.vacancyAt.tick <= time.tick) (before : time.tick <= c.assessedAt.tick)
    (assumes : c.actualProGovernorAssumes event c.proGovernor c.church c.vacancyEvent) :
    ActualProGovernanceByCanon420 c := ⟨route, event, time, actual, after, before, assumes⟩

theorem c420_other_vacancy_cannot_supply_assumption (c : MissionVacancyCase)
    (route : ProVicarVacancyByCanon420 c)
    (none : ∀ event, Not (c.actualProGovernorAssumes event c.proGovernor c.church c.vacancyEvent)) :
    ProVicarVacancyByCanon420 c ∧ Not (ActualProGovernanceByCanon420 c) := by
  refine ⟨route, ?_⟩
  intro h
  obtain ⟨event, _, _, _, _, assumed⟩ := h.2
  exact none event assumed

theorem c420_ended_vacancy_blocks_current_route (c : MissionVacancyCase)
    (ended : Not (c.sameMissionVacancyContinuesAt c.vacancyEvent c.church c.kind c.assessedAt)) :
    Not (ProVicarVacancyByCanon420 c) := fun h => ended h.1.2.2.2

-- c.422: notice of another vacancy in the same see is not this case.
theorem c422_same_vacancy_election_notice_duty (c : VacancyNoticeCase)
    (see : c.electedAdministrator.vacancy.scope.see = c.vacancy.scope.see)
    (event : c.electedAdministrator.vacancy.vacancyEvent = c.vacancy.vacancyEvent)
    (atTime : c.electedAdministrator.vacancy.vacancyAt = c.vacancy.vacancyAt)
    (assessedAt : c.electedAdministrator.vacancy.scope.assessedAt = c.vacancy.scope.assessedAt)
    (actual : ActualAdministratorElection c.electedAdministrator) :
    ElectionNoticeDutyByCanon422 c := ⟨see, event, atTime, assessedAt, actual⟩

theorem c422_same_see_different_vacancy_blocks_election_notice (c : VacancyNoticeCase)
    (_see : c.electedAdministrator.vacancy.scope.see = c.vacancy.scope.see)
    (different : c.electedAdministrator.vacancy.vacancyEvent ≠ c.vacancy.vacancyEvent) :
    Not (ActualElectionNoticeByCanon422 c) := fun h => different h.1.2.1

-- c.429: one obligation, including c.388's qualified alternate discharge.
theorem c429_actual_mass_for_exact_obligation (c : AdministratorStatusCase) event time celebrant
    (duty : ApplicableMassObligationByCanon429 c)
    (occurred : c.election.vacancy.scope.facts.facts.eventOccurred event time)
    (after : c.acceptedAt.tick <= time.tick)
    (before : time.tick <= c.election.vacancy.scope.assessedAt.tick)
    (applied : c.appliesMassForPeople event celebrant c.election.vacancy.scope.see time)
    (credited : c.massCreditedToCanon388Obligation event c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)
    (route : Canon388DischargeRouteByCanon429 c event celebrant time) :
    ActualAdministratorMassByCanon429 c := ⟨duty, event, time, celebrant, occurred, after, before, applied, credited, route⟩

theorem c429_earlier_other_obligation_not_credited (c : AdministratorStatusCase)
    (wrongDay : ∀ event, Not (c.massCreditedToCanon388Obligation event c.election.candidate
      c.election.vacancy.scope.see c.massObligation c.obligationDay)) :
    Not (ActualAdministratorMassByCanon429 c) := by
  intro h
  obtain ⟨event, _, _, _, _, _, _, credit, _⟩ := h.2
  exact wrongDay event credit

theorem c429_substitute_same_day_with_legitimate_impediment (c : AdministratorStatusCase) event time celebrant
    (impeded : c.legitimatelyImpededFromMass c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)
    (other : celebrant ≠ c.election.candidate) (sameDay : c.sameLegalDay time c.obligationDay)
    (through : c.appliesThroughSubstitute event c.election.candidate celebrant c.election.vacancy.scope.see) :
    Canon388DischargeRouteByCanon429 c event celebrant time :=
  Or.inr (Or.inl ⟨impeded, Or.inl ⟨other, sameDay, through⟩⟩)

theorem c429_personally_deferred_due_to_impediment (c : AdministratorStatusCase) event time
    (impeded : c.legitimatelyImpededFromMass c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)
    (differentDay : Not (c.sameLegalDay time c.obligationDay)) :
    Canon388DischargeRouteByCanon429 c event c.election.candidate time :=
  Or.inr (Or.inl ⟨impeded, Or.inr ⟨rfl, differentDay⟩⟩)

theorem c429_prompt_makeup_same_omitted_obligation (c : AdministratorStatusCase) event time
    (after : c.obligationDay.tick <= time.tick)
    (omitted : c.canon388ObligationWasOmitted c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)
    (prompt : c.makesUpMassAsSoonAsPossible event c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay) :
    Canon388DischargeRouteByCanon429 c event c.election.candidate time := Or.inr (Or.inr ⟨rfl, after, omitted, prompt⟩)

-- c.430: cessation of a formerly serving administrator is insufficient.
theorem c430p2_ended_vacancy_blocks_replacement_duty (c : AdministratorCessationCase)
    (_death : AdministratorDeathByCanon430p2 c)
    (ended : Not (SameVacancyContinuesAtCessationByCanon430p2 c)) :
    Not (AdministratorReplacementDutyByCanon430p2 c) := fun h => ended h.1

theorem c430p2_same_see_different_vacancy_election_excluded (c : AdministratorReplacementElectionCase)
    (_see : c.replacement.vacancy.scope.see = c.cessation.status.election.vacancy.scope.see)
    (different : c.replacement.vacancy.vacancyEvent ≠ c.cessation.status.election.vacancy.vacancyEvent) :
    Not (ReplacementElectionByCanon430p2 c) := fun h => different h.2.2.1

theorem c430p2_actual_cessation_requires_immediately_prior_service (c : AdministratorCessationCase)
    (formerOnly : Not (c.administratorServedImmediatelyBefore c.event c.status.election.candidate c.status.election.vacancy.scope.see)) :
    Not (ActualAdministratorEvent c) := fun h => formerOnly h.2.2.2.1

-- c.431 and c.434: duty without conforming action or performance.
theorem c431p1_formation_duty_without_compliant_proposal (c : ProvinceFormationCase)
    (neighbors : c.neighboringParticularChurches c.churches)
    (missingAim : Not (c.proposedToFosterBishopRelations c.churches c.scope.territory)) :
    ProvinceFormationDutyByCanon431p1 c ∧ Not (ProvinceFormationByCanon431p1 c) :=
  ⟨neighbors, fun h => missingAim h.2.2.2.1⟩

theorem c431p1_non_neighboring_group_not_source_duty (c : ProvinceFormationCase)
    (other : Not (c.neighboringParticularChurches c.churches)) :
    Not (ProvinceFormationDutyByCanon431p1 c) := other

theorem c434_pastoral_functions_due_without_actual_cooperation (c : RegionalMeetingCase)
    (meeting : RegionalMeetingLimitsByCanon434 c)
    (notPerformed : Not (c.fostersCooperation c.meeting c.region c.assessedAt)) :
    RegionalPastoralFunctionsDutyByCanon434 c ∧ Not (RegionalPastoralFunctionsFulfilledByCanon434 c) :=
  ⟨meeting, fun h => notPerformed h.2.1⟩

-- c.436: current special faculty needs operative particular grant.
theorem c436p2_actual_operative_grant (m : MetropolitanCompetenceCase) grant time
    (possible : MetropolitanSpecialPowersByCanon436p2 m)
    (law : m.particularLawDefinesSpecialPower m.particularLaw m.specialMatter m.metropolitan.archdiocese
      m.metropolitan.scope.province m.metropolitan.scope.assessedAt)
    (actual : m.metropolitan.scope.facts.facts.eventOccurred grant time)
    (prior : time.tick <= m.metropolitan.scope.assessedAt.tick)
    (conferred : m.seeConfersSpecialPower grant m.metropolitan.bishop m.metropolitan.scope.province m.specialMatter m.particularLaw)
    (operative : m.specialPowerGrantOperativeAt grant m.metropolitan.bishop m.metropolitan.scope.province m.specialMatter
      m.particularLaw m.metropolitan.scope.assessedAt) :
    MetropolitanSpecialFacultyByCanon436p2 m := ⟨possible, law, grant, time, actual, prior, conferred, operative⟩

theorem c436p2_expired_or_revoked_grants_do_not_give_current_faculty (m : MetropolitanCompetenceCase)
    (none : ∀ grant, Not (m.specialPowerGrantOperativeAt grant m.metropolitan.bishop m.metropolitan.scope.province
      m.specialMatter m.particularLaw m.metropolitan.scope.assessedAt)) :
    Not (MetropolitanSpecialFacultyByCanon436p2 m) := by
  intro h
  obtain ⟨grant, _, _, _, _, operative⟩ := h.2.2
  exact none grant operative

-- c.640: one actual contribution with pre-transfer ownership and means.
theorem c640_actual_contribution_despite_later_assessment (c : InstituteCharityCaseByCanon640) event time
    (actual : c.facts.facts.eventOccurred event time) (earlier : time.tick < c.assessedAt.tick)
    (ownedAndMeans : AppropriateOwnGoodsContributionByCanon640 c event time)
    (contributes : c.actualContributionForChurchNeeds event c.institute c.goods c.amount) :
    ActualContributionToChurchByCanon640 c := ⟨event, time, actual, Nat.le_of_lt earlier, ownedAndMeans, contributes⟩

theorem c640_other_persons_goods_at_actual_transfer_excluded (c : InstituteCharityCaseByCanon640)
    (notOwned : ∀ event time, Not (c.ownsGoodsImmediatelyBeforeContribution event c.institute c.goods time)) :
    Not (ActualContributionToPoorByCanon640 c) := by
  intro h
  obtain ⟨event, time, _, _, appropriate, _⟩ := h
  exact notOwned event time appropriate.2.1

theorem c640_transfer_beyond_means_not_compliant (c : InstituteCharityCaseByCanon640) event time
    (beyond : Not (c.contributionAccordingToMeansImmediatelyBefore event c.institute c.goods c.amount time)) :
    Not (AppropriateOwnGoodsContributionByCanon640 c event time) := fun h => beyond h.2.2.2

theorem c640_distinct_amounts_for_church_and_poor (church poor : InstituteCharityCaseByCanon640)
    churchEvent churchTime poorEvent poorTime
    (_sameInstitute : church.institute = poor.institute)
    (_sameLocality : church.locality = poor.locality)
    (_sameAssessment : church.assessedAt = poor.assessedAt)
    (_different : church.amount ≠ poor.amount)
    (churchOccurred : church.facts.facts.eventOccurred churchEvent churchTime)
    (churchBefore : churchTime.tick <= church.assessedAt.tick)
    (churchOwnGoods : AppropriateOwnGoodsContributionByCanon640 church churchEvent churchTime)
    (churchGiven : church.actualContributionForChurchNeeds churchEvent church.institute church.goods church.amount)
    (poorOccurred : poor.facts.facts.eventOccurred poorEvent poorTime)
    (poorBefore : poorTime.tick <= poor.assessedAt.tick)
    (poorOwnGoods : AppropriateOwnGoodsContributionByCanon640 poor poorEvent poorTime)
    (poorGiven : poor.actualContributionForPoorSupport poorEvent poor.institute poor.goods poor.amount) :
    ActualContributionToChurchByCanon640 church ∧ ActualContributionToPoorByCanon640 poor :=
  ⟨⟨churchEvent, churchTime, churchOccurred, churchBefore, churchOwnGoods, churchGiven⟩,
    ⟨poorEvent, poorTime, poorOccurred, poorBefore, poorOwnGoods, poorGiven⟩⟩

theorem c413p3_actual_notice_requires_assumed_governance (c : ImpededGovernanceCase)
    (missing : Not (ActualAssumedGovernanceByCanon413 c)) :
    Not (ActualNoticeByCanon413p3 c) := fun h => missing h.1

theorem c413p3_actual_prompt_notice_after_same_assumption (c : ImpededGovernanceCase) event time
    (assumed : ActualAssumedGovernanceByCanon413 c)
    (actual : c.impeded.scope.facts.facts.eventOccurred event time)
    (after : c.assumedAt.tick <= time.tick) (before : time.tick <= c.assessedAt.tick)
    (notice : c.promptlyNotifiesHolySeeOfImpedimentAndFunction event c.governor c.impeded.scope.see c.assumptionEvent) :
    ActualNoticeByCanon413p3 c := ⟨assumed, event, time, actual, after, before, notice⟩

theorem c415_actual_senior_suffragan_immediate_referral (c : PenalImpedimentCase) event time
    (restriction : c.scope.facts.facts.eventOccurred c.restrictionEvent c.restrictedAt)
    (cause : c.restrictionOperativeFromEvent c.restrictionEvent c.scope.bishop c.scope.see)
    (occurred : c.scope.facts.facts.eventOccurred event time)
    (after : c.restrictedAt.tick <= time.tick) (before : time.tick <= c.scope.assessedAt.tick)
    (duty : SuffraganReferralByCanon415 c)
    (referral : c.immediatelyRefersToHolySee event c.seniorSuffragan c.scope.see c.restrictionEvent) :
    ActualImmediateHolySeeReferralByCanon415 c := ⟨restriction, cause, event, time, occurred, after, before,
      Or.inr ⟨duty, referral⟩⟩

theorem c429_other_celebrant_without_legitimate_impediment_cannot_discharge (c : AdministratorStatusCase) event celebrant time
    (other : celebrant ≠ c.election.candidate)
    (notImpeded : Not (c.legitimatelyImpededFromMass c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)) :
    Not (Canon388DischargeRouteByCanon429 c event celebrant time) := by
  intro h
  cases h with
  | inl ordinary => exact other ordinary.1
  | inr exceptional =>
    cases exceptional with
    | inl impeded => exact notImpeded impeded.1
    | inr makeup => exact other makeup.1

theorem c411_primary_diocesan_support_duty_without_competent_conference (c : AuxiliaryResignationCase)
    (retired : AuxiliaryRetiredFromSameSeeByCanon411 c)
    (missingConference : Not (c.episcopalConferenceForSee c.conference c.role.scope.see)) :
    AuxiliaryPrimaryDiocesanSupportDutyByCanon411 c ∧ Not (AuxiliaryConferenceSupportDutyByCanon411 c) :=
  ⟨retired, fun h => missingConference h.2⟩

#print axioms c411_primary_diocesan_support_duty_without_competent_conference
#print axioms c413p3_actual_notice_requires_assumed_governance
#print axioms c413p3_actual_prompt_notice_after_same_assumption
#print axioms c415_actual_senior_suffragan_immediate_referral
#print axioms c429_other_celebrant_without_legitimate_impediment_cannot_discharge
#print axioms c411_age_request_at_exact_threshold
#print axioms c411_earnest_grave_cause_request_without_age_request
#print axioms c411_support_duties_with_unfulfilled_primary_support
#print axioms c411_support_actual_fulfillment
#print axioms c413p1_list_choice_despite_ancillary_noncompliance
#print axioms c413p1_unavailable_selected_person_blocks_list_route
#print axioms c413p1_eligible_but_unavailable_prior_person_does_not_violate_order
#print axioms c413p2_no_operative_available_list_gives_fallback
#print axioms c413p2_available_other_operative_list_blocks
#print axioms c415_actual_metropolitan_immediate_referral
#print axioms c415_referral_duty_without_actual_referral
#print axioms c417_pontifical_notice_target_distinct_from_effective_vacancy
#print axioms c417_wrong_notice_target_not_death_reference
#print axioms c418p1_old_vacancy_despite_unclassified_deadline
#print axioms c418p2_interim_with_unclassified_deadline
#print axioms c418p2_actual_other_possession_ends_all_interim_routes
#print axioms c418p2i2_actual_full_remuneration_receipt
#print axioms c418p2i2_full_entitlement_without_receipt
#print axioms c420_designated_pro_governor_actual_assumption
#print axioms c420_other_vacancy_cannot_supply_assumption
#print axioms c420_ended_vacancy_blocks_current_route
#print axioms c422_same_vacancy_election_notice_duty
#print axioms c422_same_see_different_vacancy_blocks_election_notice
#print axioms c429_actual_mass_for_exact_obligation
#print axioms c429_earlier_other_obligation_not_credited
#print axioms c429_substitute_same_day_with_legitimate_impediment
#print axioms c429_personally_deferred_due_to_impediment
#print axioms c429_prompt_makeup_same_omitted_obligation
#print axioms c430p2_ended_vacancy_blocks_replacement_duty
#print axioms c430p2_same_see_different_vacancy_election_excluded
#print axioms c430p2_actual_cessation_requires_immediately_prior_service
#print axioms c431p1_formation_duty_without_compliant_proposal
#print axioms c431p1_non_neighboring_group_not_source_duty
#print axioms c434_pastoral_functions_due_without_actual_cooperation
#print axioms c436p2_actual_operative_grant
#print axioms c436p2_expired_or_revoked_grants_do_not_give_current_faculty
#print axioms c640_actual_contribution_despite_later_assessment
#print axioms c640_other_persons_goods_at_actual_transfer_excluded
#print axioms c640_transfer_beyond_means_not_compliant
#print axioms c640_distinct_amounts_for_church_and_poor

end Worker1.OwnerRemediation.IndependentFollowup
