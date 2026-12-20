import CanonLaw.Stage4.TemporalGoods
import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.Governance

/-! Book II, cc.492-514. Diocesan finance, presbyteral, consultor, and
pastoral councils are kept institutionally distinct, with consultative and
deliberative roles not conflated. -/
namespace CanonLaw.Stage4.DiocesanCouncilsAndFinance

structure DiocesanFinance where
  financeCouncilEstablished : Prop
  bishopOrDelegatePresides : Prop
  financeCouncilMemberAppointed : Prop
  fiveYearTerm : Prop
  bishopRelativeWithinFourthDegree : Prop
  relativeExcluded : Prop
  financeOfficerAppointed : Prop
  consultorsHeard : Prop
  financeCouncilHeard : Prop
  officerAdministersDiocesanGoods : Prop
  underBishopAuthorityAndBudget : Prop
  annualAccountRendered : Prop
  financeCouncilReceivesAccount : Prop
  economistFiveYearTerm : Prop
  graveCauseForEconomistRemoval : Prop
  bishopJudgesGraveCause : Prop
  consultorsHeardForRemoval : Prop
  financeCouncilHeardForRemoval : Prop
  economistRemoved : Prop

def FinanceCouncilByCanon492p1 (c : DiocesanFinance) : Prop :=
  c.financeCouncilEstablished ∧ c.bishopOrDelegatePresides

def FinanceCouncilTermByCanon492p2 (c : DiocesanFinance) : Prop :=
  c.financeCouncilMemberAppointed → c.fiveYearTerm

def RelativeExclusionByCanon492p3 (c : DiocesanFinance) : Prop :=
  (c.bishopRelativeWithinFourthDegree) → c.relativeExcluded

def FinanceOfficerAppointmentByCanon494p1 (c : DiocesanFinance) : Prop :=
  (c.consultorsHeard ∧ c.financeCouncilHeard) → c.financeOfficerAppointed

def FinanceAdministrationByCanon494p3 (c : DiocesanFinance) : Prop :=
  c.officerAdministersDiocesanGoods → c.underBishopAuthorityAndBudget

def FinanceAccountByCanon494p4 (c : DiocesanFinance) : Prop :=
  c.annualAccountRendered → c.financeCouncilReceivesAccount

def EconomistRemovalByCanon494p2 (c : DiocesanFinance) : Prop :=
  c.economistRemoved →
    (c.graveCauseForEconomistRemoval ∧ c.bishopJudgesGraveCause ∧
      c.consultorsHeardForRemoval ∧ c.financeCouncilHeardForRemoval)

theorem diocesan_finance_council_is_established_under_bishop_or_delegate
    (c : DiocesanFinance) (h : FinanceCouncilByCanon492p1 c) :
    c.financeCouncilEstablished ∧ c.bishopOrDelegatePresides := h

theorem canon492p2_finance_council_member_has_five_year_appointment
    (c : DiocesanFinance) (h : FinanceCouncilTermByCanon492p2 c)
    (appointed : c.financeCouncilMemberAppointed) : c.fiveYearTerm := h appointed

theorem bishop_relative_within_fourth_degree_is_excluded_from_finance_council
    (c : DiocesanFinance) (h : RelativeExclusionByCanon492p3 c)
    (relative : c.bishopRelativeWithinFourthDegree) : c.relativeExcluded := h relative

theorem finance_officer_appointment_follows_hearing_both_councils
    (c : DiocesanFinance) (h : FinanceOfficerAppointmentByCanon494p1 c)
    (consultors : c.consultorsHeard) (finance : c.financeCouncilHeard) :
    c.financeOfficerAppointed := h ⟨consultors, finance⟩

theorem diocesan_finance_officer_observes_bishop_authority_and_budget
    (c : DiocesanFinance) (h : FinanceAdministrationByCanon494p3 c)
    (administers : c.officerAdministersDiocesanGoods) : c.underBishopAuthorityAndBudget := h administers

theorem annual_financial_account_is_rendered_to_finance_council
    (c : DiocesanFinance) (h : FinanceAccountByCanon494p4 c)
    (rendered : c.annualAccountRendered) : c.financeCouncilReceivesAccount := h rendered

theorem economist_removal_requires_grave_cause_and_hearing_both_councils
    (c : DiocesanFinance) (h : EconomistRemovalByCanon494p2 c)
    (removed : c.economistRemoved) :
    c.graveCauseForEconomistRemoval ∧ c.bishopJudgesGraveCause ∧
      c.consultorsHeardForRemoval ∧ c.financeCouncilHeardForRemoval := h removed

structure AnnualDiocesanBudget where
  bishopIndications : Prop
  upcomingYearIncomeAndExpenditurePrepared : Prop
  currentYearAccountsReviewed : Prop
  financeCouncilPerformsAnnualBudgetDuty : Prop

def BudgetCouncilDutyByCanon493 (b : AnnualDiocesanBudget) : Prop :=
  b.financeCouncilPerformsAnnualBudgetDuty →
    (b.bishopIndications ∧ b.upcomingYearIncomeAndExpenditurePrepared ∧ b.currentYearAccountsReviewed)

theorem canon493_finance_council_prepares_forecast_and_reviews_closed_year_accounts
    (b : AnnualDiocesanBudget) (h : BudgetCouncilDutyByCanon493 b)
    (duty : b.financeCouncilPerformsAnnualBudgetDuty) :
    b.bishopIndications ∧ b.upcomingYearIncomeAndExpenditurePrepared ∧ b.currentYearAccountsReviewed := h duty

structure PresbyteralCouncil where
  establishedInDiocese : Prop
  representsPresbyterium : Prop
  bishopPresides : Prop
  assistsBishopInGovernance : Prop
  consultativeByNature : Prop
  presbyteralCouncilConsultedWhenLawRequires : Prop
  abusesFunctionOrFailsForGoodOfDiocese : Prop
  bishopReconstitutesAfterHearingMetropolitan : Prop
  dissolvedWhenVacancy : Prop
  newCouncilConstitutedWithinOneYear : Prop
  statutesApprovedByBishop : Prop
  conferenceNormsObserved : Prop
  bishopConvenes : Prop
  bishopPresidesAtMeeting : Prop
  bishopSetsOrReceivesQuestions : Prop
  bishopConsentRequiredOnlyByExpressLaw : Prop
  councilActsWithoutBishop : Prop
  bishopConsultsInMoreImportantMatters : Prop
  bishopAlonePublishesCouncilDeterminations : Prop
  membersServeStatutoryTerm : Prop
  entireCouncilOrPartRenewedWithinFiveYears : Prop

def PresbyteralCouncilNatureByCanon495p1 (c : PresbyteralCouncil) : Prop :=
  c.establishedInDiocese ∧ c.representsPresbyterium ∧ c.assistsBishopInGovernance

def PresbyteralCouncilDissolutionByCanon501p3 (c : PresbyteralCouncil) : Prop :=
  (c.abusesFunctionOrFailsForGoodOfDiocese) → c.bishopReconstitutesAfterHearingMetropolitan

def PresbyteralCouncilVacancyByCanon501p2 (c : PresbyteralCouncil) : Prop :=
  c.dissolvedWhenVacancy → c.newCouncilConstitutedWithinOneYear

def PresbyteralTermByCanon501p1 (c : PresbyteralCouncil) : Prop :=
  c.membersServeStatutoryTerm ∧ c.entireCouncilOrPartRenewedWithinFiveYears

def PresbyteralStatutesByCanon496 (c : PresbyteralCouncil) : Prop :=
  c.statutesApprovedByBishop ∧ c.conferenceNormsObserved

def PresbyteralConvocationByCanon500p1 (c : PresbyteralCouncil) : Prop :=
  c.bishopConvenes ∧ c.bishopPresidesAtMeeting ∧ c.bishopSetsOrReceivesQuestions

def PresbyteralConsultationByCanon500p2 (c : PresbyteralCouncil) : Prop :=
  c.consultativeByNature ∧ c.bishopConsultsInMoreImportantMatters ∧
    c.bishopConsentRequiredOnlyByExpressLaw

def PresbyteralNonAutonomyByCanon500p3 (c : PresbyteralCouncil) : Prop :=
  ¬ c.councilActsWithoutBishop ∧ c.bishopAlonePublishesCouncilDeterminations

theorem presbyteral_council_represents_priests_and_assists_bishop
    (c : PresbyteralCouncil) (h : PresbyteralCouncilNatureByCanon495p1 c) :
    c.establishedInDiocese ∧ c.representsPresbyterium ∧ c.assistsBishopInGovernance := h

theorem canon496_statutes_need_bishop_approval_and_conference_norms
    (c : PresbyteralCouncil) (h : PresbyteralStatutesByCanon496 c) :
    c.statutesApprovedByBishop ∧ c.conferenceNormsObserved := h

theorem canon500p1_bishop_convenes_presides_and_sets_the_agenda
    (c : PresbyteralCouncil) (h : PresbyteralConvocationByCanon500p1 c) :
    c.bishopConvenes ∧ c.bishopPresidesAtMeeting ∧ c.bishopSetsOrReceivesQuestions := h

theorem canon500p2_presbyteral_council_is_consultative_and_consent_is_exceptional
    (c : PresbyteralCouncil) (h : PresbyteralConsultationByCanon500p2 c) :
    c.consultativeByNature ∧ c.bishopConsultsInMoreImportantMatters ∧
      c.bishopConsentRequiredOnlyByExpressLaw := h

theorem canon500p3_council_cannot_act_without_bishop
    (c : PresbyteralCouncil) (h : PresbyteralNonAutonomyByCanon500p3 c) :
    ¬ c.councilActsWithoutBishop ∧ c.bishopAlonePublishesCouncilDeterminations := h

theorem canon501p2_vacancy_transfer_has_one_year_reconstitution_limit
    (c : PresbyteralCouncil) (h : PresbyteralCouncilVacancyByCanon501p2 c)
    (vacancy : c.dissolvedWhenVacancy) : c.newCouncilConstitutedWithinOneYear := h vacancy

theorem canon501p1_members_have_statutory_term_and_renewal_within_five_years
    (c : PresbyteralCouncil) (h : PresbyteralTermByCanon501p1 c) :
    c.membersServeStatutoryTerm ∧ c.entireCouncilOrPartRenewedWithinFiveYears := h

structure MissionConsultation where
  vicariateOrPrefecture : Prop
  atLeastThreeMissionaryPresbyters : Prop
  vicarOrPrefectConstitutesCouncil : Prop
  graveMatter : Prop
  councilHeard : Prop
  consultationByLetterAllowed : Prop

def MissionCouncilByCanon495p2 (m : MissionConsultation) : Prop :=
  m.vicariateOrPrefecture →
    (m.atLeastThreeMissionaryPresbyters ∧ m.vicarOrPrefectConstitutesCouncil ∧
      (m.graveMatter → (m.councilHeard ∨ m.consultationByLetterAllowed)))

theorem canon495p2_mission_superior_hears_three_presbyters_on_grave_matters
    (m : MissionConsultation) (h : MissionCouncilByCanon495p2 m)
    (missionJurisdiction : m.vicariateOrPrefecture)
    (graveMatter : m.graveMatter) :
    m.atLeastThreeMissionaryPresbyters ∧ m.vicarOrPrefectConstitutesCouncil ∧
      (m.councilHeard ∨ m.consultationByLetterAllowed) := by
  rcases h missionJurisdiction with ⟨threePresbyters, constituted, hearRule⟩
  exact ⟨threePresbyters, constituted, hearRule graveMatter⟩

theorem grave_failure_allows_reconstitution_after_metropolitan_is_heard
    (c : PresbyteralCouncil) (h : PresbyteralCouncilDissolutionByCanon501p3 c)
    (failure : c.abusesFunctionOrFailsForGoodOfDiocese) :
    c.bishopReconstitutesAfterHearingMetropolitan := h failure

structure ConsultorsCollege where
  selectedFromPresbyteralCouncil : Prop
  sixToTwelveMembers : Prop
  bishopAppointsMembers : Prop
  fiveYearTerm : Prop
  bishopPresides : Prop
  functionsDuringVacancyOrImpediment : Prop
  vacancyOrImpediment : Prop
  chosenForTemporaryGovernance : Prop
  bishopPresidesWhenSeeNotImpededOrVacant : Prop
  interimBishopDeputyPresidesWhenImpededOrVacant : Prop
  seniorPriestPresidesIfDeputyNotNamed : Prop
  conferenceAssignsFunctionsToCathedralChapter : Prop
  missionCouncilAssumesConsultorsFunctions : Prop

def ConsultorsSelectionByCanon502p1 (c : ConsultorsCollege) : Prop :=
  c.selectedFromPresbyteralCouncil ∧ c.sixToTwelveMembers ∧ c.bishopAppointsMembers ∧ c.fiveYearTerm

def ConsultorsGovernanceByCanon502p2 (c : ConsultorsCollege) : Prop :=
  (c.vacancyOrImpediment ∧ c.functionsDuringVacancyOrImpediment) → c.chosenForTemporaryGovernance

theorem consultors_come_from_presbyteral_council_in_statutory_number_for_five_years
    (c : ConsultorsCollege) (h : ConsultorsSelectionByCanon502p1 c) :
    c.selectedFromPresbyteralCouncil ∧ c.sixToTwelveMembers ∧ c.fiveYearTerm :=
  ⟨h.1, h.2.1, h.2.2.2⟩

def ConsultorsPresidencyByCanon502p2 (c : ConsultorsCollege) : Prop :=
  c.bishopPresidesWhenSeeNotImpededOrVacant ∧
    c.interimBishopDeputyPresidesWhenImpededOrVacant ∧
    c.seniorPriestPresidesIfDeputyNotNamed

def ConsultorsTransferToChapterByCanon502p3 (c : ConsultorsCollege) : Prop :=
  c.conferenceAssignsFunctionsToCathedralChapter

def MissionConsultorsEquivalentByCanon502p4 (c : ConsultorsCollege) : Prop :=
  c.missionCouncilAssumesConsultorsFunctions

theorem canon502p2_consultors_presidency_tracks_vacancy_and_impediment
    (c : ConsultorsCollege) (h : ConsultorsPresidencyByCanon502p2 c) :
    c.bishopPresidesWhenSeeNotImpededOrVacant ∧
      c.interimBishopDeputyPresidesWhenImpededOrVacant ∧
      c.seniorPriestPresidesIfDeputyNotNamed := h

theorem canon502p3_chapter_receives_consultors_functions_only_by_conference_rule
    (c : ConsultorsCollege) (h : ConsultorsTransferToChapterByCanon502p3 c) :
    c.conferenceAssignsFunctionsToCathedralChapter := h

theorem canon502p4_mission_council_exercises_consultors_functions
    (c : ConsultorsCollege) (h : MissionConsultorsEquivalentByCanon502p4 c) :
    c.missionCouncilAssumesConsultorsFunctions := h

structure PastoralCouncil where
  pastoralCircumstancesSuggest : Prop
  established : Prop
  membersInFullCommunion : Prop
  clericsReligiousLaityRepresented : Prop
  membersFirmInFaithAndMoralsAndPrudent : Prop
  bishopStatutesGovernTerm : Prop
  seeVacant : Prop
  ceasesAtVacancy : Prop
  consultativeVoteOnly : Prop
  bishopConvenesAsNeeded : Prop
  meetsAtLeastAnnually : Prop
  constitutedForStatutoryTerm : Prop

def PastoralCouncilEstablishmentByCanon511 (c : PastoralCouncil) : Prop :=
  c.pastoralCircumstancesSuggest → c.established

def PastoralCouncilMembershipByCanon512 (c : PastoralCouncil) : Prop :=
  (c.membersInFullCommunion ∧ c.clericsReligiousLaityRepresented ∧
    c.membersFirmInFaithAndMoralsAndPrudent)

def PastoralCouncilVacancyByCanon513p2 (c : PastoralCouncil) : Prop :=
  c.seeVacant → c.ceasesAtVacancy

def PastoralCouncilConsultativeByCanon514p1 (c : PastoralCouncil) : Prop :=
  c.consultativeVoteOnly ∧ c.bishopConvenesAsNeeded

def PastoralCouncilTermByCanon513p1 (c : PastoralCouncil) : Prop :=
  c.constitutedForStatutoryTerm

def PastoralCouncilMeetingFrequencyByCanon514p2 (c : PastoralCouncil) : Prop :=
  c.meetsAtLeastAnnually

theorem pastoral_council_formation_depends_on_pastoral_circumstances
    (c : PastoralCouncil) (h : PastoralCouncilEstablishmentByCanon511 c)
    (circumstances : c.pastoralCircumstancesSuggest) : c.established := h circumstances

theorem pastoral_council_membership_requires_communion_and_prudence
    (c : PastoralCouncil) (h : PastoralCouncilMembershipByCanon512 c) :
    c.membersInFullCommunion ∧ c.clericsReligiousLaityRepresented ∧
      c.membersFirmInFaithAndMoralsAndPrudent := h

theorem pastoral_council_ceases_when_see_becomes_vacant
    (c : PastoralCouncil) (h : PastoralCouncilVacancyByCanon513p2 c)
    (vacant : c.seeVacant) : c.ceasesAtVacancy := h vacant

theorem pastoral_council_only_advises_and_bishop_convenes_it
    (c : PastoralCouncil) (h : PastoralCouncilConsultativeByCanon514p1 c) :
    c.consultativeVoteOnly ∧ c.bishopConvenesAsNeeded := h

theorem canon513p1_pastoral_council_term_is_set_by_statutes
    (c : PastoralCouncil) (h : PastoralCouncilTermByCanon513p1 c) :
    c.constitutedForStatutoryTerm := h

theorem canon514p2_pastoral_council_meets_at_least_annually
    (c : PastoralCouncil) (h : PastoralCouncilMeetingFrequencyByCanon514p2 c) :
    c.meetsAtLeastAnnually := h

structure PresbyteralElectionFacts where
  approximatelyHalfFreelyElected : Prop
  someMembersExOfficioByStatutes : Prop
  bishopMayFreelyAppointSome : Prop
  diocesanIncardinatedSecularPriest : Prop
  otherResidentPriestWithOfficeForDiocesanGood : Prop
  activelyOrPassivelyEligible : Prop
  statutesExtendRightsToOtherDomiciledPriests : Prop
  otherPriestHasDomicileOrQuasiDomicile : Prop
  electionMethodSetByStatutes : Prop
  representationAsFarAsPossible : Prop
  differentMinistriesRepresented : Prop
  diocesanRegionsRepresented : Prop

def PresbyteralDesignationByCanon497 (e : PresbyteralElectionFacts) : Prop :=
  e.approximatelyHalfFreelyElected ∧ e.someMembersExOfficioByStatutes ∧
    e.bishopMayFreelyAppointSome

def PresbyteralElectorateByCanon498p1 (e : PresbyteralElectionFacts) : Prop :=
  (e.diocesanIncardinatedSecularPriest ∨ e.otherResidentPriestWithOfficeForDiocesanGood) →
    e.activelyOrPassivelyEligible

def ExtendedPresbyteralElectorateByCanon498p2 (e : PresbyteralElectionFacts) : Prop :=
  e.statutesExtendRightsToOtherDomiciledPriests → e.otherPriestHasDomicileOrQuasiDomicile →
    e.activelyOrPassivelyEligible

def RepresentativeElectionByCanon499 (e : PresbyteralElectionFacts) : Prop :=
  e.electionMethodSetByStatutes ∧ e.representationAsFarAsPossible ∧
    e.differentMinistriesRepresented ∧ e.diocesanRegionsRepresented

theorem canon497_presbyteral_council_uses_election_ex_officio_and_episcopal_appointment
    (e : PresbyteralElectionFacts) (h : PresbyteralDesignationByCanon497 e) :
    e.approximatelyHalfFreelyElected ∧ e.someMembersExOfficioByStatutes ∧
      e.bishopMayFreelyAppointSome := h

theorem canon498p1_eligible_priests_have_active_and_passive_electoral_rights
    (e : PresbyteralElectionFacts) (h : PresbyteralElectorateByCanon498p1 e)
    (eligibleClass : e.diocesanIncardinatedSecularPriest ∨ e.otherResidentPriestWithOfficeForDiocesanGood) :
    e.activelyOrPassivelyEligible := h eligibleClass

theorem canon498p2_other_domiciled_priests_require_statutory_extension
    (e : PresbyteralElectionFacts) (h : ExtendedPresbyteralElectorateByCanon498p2 e)
    (statute : e.statutesExtendRightsToOtherDomiciledPriests)
    (domicile : e.otherPriestHasDomicileOrQuasiDomicile) : e.activelyOrPassivelyEligible :=
  h statute domicile

theorem canon499_election_rules_aim_at_ministry_and_regional_representation
    (e : PresbyteralElectionFacts) (h : RepresentativeElectionByCanon499 e) :
    e.electionMethodSetByStatutes ∧ e.representationAsFarAsPossible ∧
      e.differentMinistriesRepresented ∧ e.diocesanRegionsRepresented := h

/- Cathedral and collegiate chapters are represented separately from diocesan
   councils: their liturgical and delegated functions do not themselves make
   them diocesan legislators. -/
structure CathedralChapterRules where
  cathedralOrCollegiateChapter : Prop
  clericalCollege : Prop
  solemnLiturgicalFunctions : Prop
  furtherFunctionsAssignedByLawOrBishop : Prop
  chapterActionReservedToApostolicSee : Prop
  erectionInnovationOrSuppression : Prop
  statutesAdoptedByLegitimateChapterAct : Prop
  bishopApprovesStatutes : Prop
  statuteAmendmentOrAbrogation : Prop
  priorBishopApproval : Prop
  bishopHearsChapterBeforeCanonryAppointment : Prop
  diocesanBishopConfersCanonries : Prop
  diocesanAdministratorConfersCanonry : Prop
  chapterElectedPresident : Prop
  bishopConfirmsPresident : Prop
  candidateIsPriest : Prop
  candidateDoctrineAndIntegrity : Prop
  candidateCommendableMinistry : Prop
  canonryConferredOnSuitablePriest : Prop
  parishUnitedToChapter : Prop
  newParishUnionToChapter : Prop
  parishSeparatedFromChapterByBishop : Prop
  parishAndChapterSameChurch : Prop
  pastorDesignated : Prop
  pastorParishRightsAndDutiesPreserved : Prop
  bishopCoordinatesPastoralAndChapterFunctions : Prop
  pastorAndChapterDoNotObstructEachOther : Prop
  conflictResolvedByBishopForPastoralNeeds : Prop
  offeringGivenToParishChurch : Prop
  contraryOfferingEvidence : Prop
  offeringPresumedParochial : Prop
  foundationLawsPreservedInStatutes : Prop
  chapterConstitutionAndCanonNumberDefined : Prop
  worshipAndAdministrationFunctionsDefined : Prop
  chapterMeetingAndValidityConditionsDefined : Prop
  stableAndOccasionalEmolumentsDefined : Prop
  canonicalInsigniaDefinedByHolySeeNorms : Prop
  chapterPresidentEstablished : Prop
  otherStatutoryChapterOfficesEstablished : Prop
  nonmemberClericAssignedAssistance : Prop
  assistanceAssignmentFollowsStatutes : Prop
  chapterAbsent : Prop
  bishopAppointsPriestToPenitentiaryFunction : Prop

def ChapterNatureByCanon503 (c : CathedralChapterRules) : Prop :=
  c.cathedralOrCollegiateChapter →
    (c.clericalCollege ∧ c.solemnLiturgicalFunctions ∧ c.furtherFunctionsAssignedByLawOrBishop)

def ChapterReservationByCanon504 (c : CathedralChapterRules) : Prop :=
  c.erectionInnovationOrSuppression → c.chapterActionReservedToApostolicSee

def ChapterStatutesByCanon505 (c : CathedralChapterRules) : Prop :=
  c.statutesAdoptedByLegitimateChapterAct ∧ c.bishopApprovesStatutes ∧
    (c.statuteAmendmentOrAbrogation → c.priorBishopApproval)

def CanonryAppointmentByCanon509 (c : CathedralChapterRules) : Prop :=
  c.diocesanBishopConfersCanonries ∧ c.bishopHearsChapterBeforeCanonryAppointment ∧
    ¬ c.diocesanAdministratorConfersCanonry

def CanonrySuitabilityByCanon509p2 (c : CathedralChapterRules) : Prop :=
  c.canonryConferredOnSuitablePriest →
    (c.candidateIsPriest ∧ c.candidateDoctrineAndIntegrity ∧ c.candidateCommendableMinistry)

def ParishChapterSeparationByCanon510p1 (c : CathedralChapterRules) : Prop :=
  ¬ c.newParishUnionToChapter ∧
    (c.parishUnitedToChapter → c.parishSeparatedFromChapterByBishop)

def CombinedParishChapterByCanon510p2p3 (c : CathedralChapterRules) : Prop :=
  c.parishAndChapterSameChurch →
    (c.pastorDesignated ∧ c.pastorParishRightsAndDutiesPreserved ∧
      c.bishopCoordinatesPastoralAndChapterFunctions ∧
      c.pastorAndChapterDoNotObstructEachOther ∧ c.conflictResolvedByBishopForPastoralNeeds)

def OfferingPresumptionByCanon510p4 (c : CathedralChapterRules) : Prop :=
  (c.offeringGivenToParishChurch ∧ ¬ c.contraryOfferingEvidence) → c.offeringPresumedParochial

def ChapterStatuteContentByCanon506p1 (c : CathedralChapterRules) : Prop :=
  c.foundationLawsPreservedInStatutes ∧ c.chapterConstitutionAndCanonNumberDefined ∧
    c.worshipAndAdministrationFunctionsDefined ∧ c.chapterMeetingAndValidityConditionsDefined

def ChapterEmolumentsByCanon506p2 (c : CathedralChapterRules) : Prop :=
  c.stableAndOccasionalEmolumentsDefined ∧ c.canonicalInsigniaDefinedByHolySeeNorms

def ChapterOfficesByCanon507p1 (c : CathedralChapterRules) : Prop :=
  c.chapterPresidentEstablished ∧ c.otherStatutoryChapterOfficesEstablished

def NonmemberClericAssistanceByCanon507p2 (c : CathedralChapterRules) : Prop :=
  c.nonmemberClericAssignedAssistance → c.assistanceAssignmentFollowsStatutes

def MissingChapterPenitentiaryByCanon508p2 (c : CathedralChapterRules) : Prop :=
  c.chapterAbsent → c.bishopAppointsPriestToPenitentiaryFunction

/-! Canon 508 §1 models the scope and nondelegable character of the
penitentiary's ordinary faculty. It does not model whether an individual
absolution is sacramentally valid or whether a particular censure is incurred. -/
structure CanonicalPenitentiaryFaculty where
  officeIsCathedralOrCollegiate : Prop
  facultyArisesByOffice : Prop
  facultyIsOrdinary : Prop
  facultyDelegatedToAnother : Prop
  censureIsLataeSententiae : Prop
  censureIsUndeclared : Prop
  censureReservedToApostolicSee : Prop
  absolutionIsInSacramentalForum : Prop
  subjectIsDiocesan : Prop
  subjectIsOutsider : Prop
  subjectIsWithinPenitentiaryDiocese : Prop

def Canon508PenitentiaryFacultyByCanon508p1 (f : CanonicalPenitentiaryFaculty) : Prop :=
  (f.officeIsCathedralOrCollegiate ∧ f.facultyArisesByOffice ∧ f.facultyIsOrdinary) ∧
  ¬ f.facultyDelegatedToAnother ∧ f.censureIsLataeSententiae ∧ f.censureIsUndeclared ∧
  ¬ f.censureReservedToApostolicSee ∧ f.absolutionIsInSacramentalForum ∧
  (f.subjectIsDiocesan ∨ (f.subjectIsOutsider ∧ f.subjectIsWithinPenitentiaryDiocese))

theorem canon508p1_penitentiary_faculty_is_ordinary_limited_and_nondelegable
    (f : CanonicalPenitentiaryFaculty) (h : Canon508PenitentiaryFacultyByCanon508p1 f) :
    (f.officeIsCathedralOrCollegiate ∧ f.facultyArisesByOffice ∧ f.facultyIsOrdinary) ∧
    ¬ f.facultyDelegatedToAnother ∧ f.censureIsLataeSententiae ∧ f.censureIsUndeclared ∧
    ¬ f.censureReservedToApostolicSee ∧ f.absolutionIsInSacramentalForum ∧
    (f.subjectIsDiocesan ∨ (f.subjectIsOutsider ∧ f.subjectIsWithinPenitentiaryDiocese)) := h

theorem canon503_chapter_is_clerical_college_with_liturgical_function
    (c : CathedralChapterRules) (h : ChapterNatureByCanon503 c)
    (chapter : c.cathedralOrCollegiateChapter) :
    c.clericalCollege ∧ c.solemnLiturgicalFunctions ∧ c.furtherFunctionsAssignedByLawOrBishop := h chapter

theorem canon504_chapter_creation_and_suppression_are_reserved
    (c : CathedralChapterRules) (h : ChapterReservationByCanon504 c)
    (action : c.erectionInnovationOrSuppression) : c.chapterActionReservedToApostolicSee := h action

theorem canon505_statute_changes_require_prior_bishop_approval
    (c : CathedralChapterRules) (h : ChapterStatutesByCanon505 c)
    (change : c.statuteAmendmentOrAbrogation) : c.priorBishopApproval := h.2.2 change

theorem canon506p1_chapter_statutes_cover_structure_functions_and_meetings
    (c : CathedralChapterRules) (h : ChapterStatuteContentByCanon506p1 c) :
    c.foundationLawsPreservedInStatutes ∧ c.chapterConstitutionAndCanonNumberDefined ∧
      c.worshipAndAdministrationFunctionsDefined ∧ c.chapterMeetingAndValidityConditionsDefined := h

theorem canon506p2_emoluments_and_insignia_follow_applicable_norms
    (c : CathedralChapterRules) (h : ChapterEmolumentsByCanon506p2 c) :
    c.stableAndOccasionalEmolumentsDefined ∧ c.canonicalInsigniaDefinedByHolySeeNorms := h

theorem canon507p1_chapter_has_president_and_statutory_offices
    (c : CathedralChapterRules) (h : ChapterOfficesByCanon507p1 c) :
    c.chapterPresidentEstablished ∧ c.otherStatutoryChapterOfficesEstablished := h

theorem canon507p2_nonmember_cleric_assists_under_statutes
    (c : CathedralChapterRules) (h : NonmemberClericAssistanceByCanon507p2 c)
    (assigned : c.nonmemberClericAssignedAssistance) : c.assistanceAssignmentFollowsStatutes := h assigned

theorem canon508p2_absent_chapter_requires_bishop_to_appoint_priest
    (c : CathedralChapterRules) (h : MissingChapterPenitentiaryByCanon508p2 c)
    (absent : c.chapterAbsent) : c.bishopAppointsPriestToPenitentiaryFunction := h absent

theorem canon509_canonry_appointment_excludes_diocesan_administrator
    (c : CathedralChapterRules) (h : CanonryAppointmentByCanon509 c) :
    c.diocesanBishopConfersCanonries ∧ c.bishopHearsChapterBeforeCanonryAppointment ∧
      ¬ c.diocesanAdministratorConfersCanonry := h

theorem canon509p2_canonry_recipient_meets_priestly_and_ministry_criteria
    (c : CathedralChapterRules) (h : CanonrySuitabilityByCanon509p2 c)
    (appointment : c.canonryConferredOnSuitablePriest) :
    c.candidateIsPriest ∧ c.candidateDoctrineAndIntegrity ∧ c.candidateCommendableMinistry := h appointment

theorem canon510p1_parish_is_separated_from_chapter
    (c : CathedralChapterRules) (h : ParishChapterSeparationByCanon510p1 c) :
    ¬ c.newParishUnionToChapter ∧
      (c.parishUnitedToChapter → c.parishSeparatedFromChapterByBishop) := h

theorem canon510p2p3_shared_church_preserves_pastoral_office_and_resolves_conflict
    (c : CathedralChapterRules) (h : CombinedParishChapterByCanon510p2p3 c)
    (combined : c.parishAndChapterSameChurch) :
    c.pastorDesignated ∧ c.pastorParishRightsAndDutiesPreserved ∧
      c.bishopCoordinatesPastoralAndChapterFunctions ∧
      c.pastorAndChapterDoNotObstructEachOther ∧ c.conflictResolvedByBishopForPastoralNeeds := h combined

theorem canon510p4_offering_presumed_given_to_parish_absent_contrary_evidence
    (c : CathedralChapterRules) (h : OfferingPresumptionByCanon510p4 c)
    (parishOffering : c.offeringGivenToParishChurch)
    (noContraryEvidence : ¬ c.contraryOfferingEvidence) : c.offeringPresumedParochial :=
  h ⟨parishOffering, noContraryEvidence⟩

end CanonLaw.Stage4.DiocesanCouncilsAndFinance
