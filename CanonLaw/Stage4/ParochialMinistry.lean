import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.Offices
import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.ParticularChurches

/-! Book II, cc.515-572. Typed models separate parish juridic status,
pastoral office, collaborative care, vicarial assistance, and chaplaincy. -/
namespace CanonLaw.Stage4.ParochialMinistry

structure ParishStatus where
  stableCommunityOfFaithful : Prop
  constitutedInParticularChurch : Prop
  entrustedToPastor : Prop
  pastorIsPriest : Prop
  erectedByDiocesanBishop : Prop
  legitimatelyErected : Prop
  parishJuridicPersonByLaw : Prop
  territorialAsRule : Prop
  includesFaithfulOfTerritory : Prop
  personalPastoralNeed : Prop
  personalBoundaryEstablished : Prop
  quasiParish : Prop
  parishCareProvidedByOtherMeans : Prop

def ParishDefinitionByCanon515p1 (p : ParishStatus) : Prop :=
  p.stableCommunityOfFaithful ∧ p.constitutedInParticularChurch ∧ p.entrustedToPastor

def ParishErectionByCanon515p2 (p : ParishStatus) : Prop :=
  p.erectedByDiocesanBishop

structure ParishChangeCaseByCanon515p2 where
  parishErectedSuppressedOrNotablyAltered : Prop
  diocesanBishopIsActor : Prop
  presbyteralCouncilHeardBeforeChange : Prop

def ParishChangeCompetenceAndConsultationByCanon515p2
    (p : ParishChangeCaseByCanon515p2) : Prop :=
  p.parishErectedSuppressedOrNotablyAltered ->
    And p.diocesanBishopIsActor p.presbyteralCouncilHeardBeforeChange

theorem canon515p2_parish_changes_require_bishop_and_prior_presbyteral_hearing
    (p : ParishChangeCaseByCanon515p2)
    (h : ParishChangeCompetenceAndConsultationByCanon515p2 p)
    (change : p.parishErectedSuppressedOrNotablyAltered) :
    And p.diocesanBishopIsActor p.presbyteralCouncilHeardBeforeChange := h change

theorem canon515p2_missing_presbyteral_hearing_blocks_compliant_parish_change
    (p : ParishChangeCaseByCanon515p2)
    (change : p.parishErectedSuppressedOrNotablyAltered)
    (missing : Not p.presbyteralCouncilHeardBeforeChange) :
    Not (ParishChangeCompetenceAndConsultationByCanon515p2 p) := by
  intro compliant
  exact missing (compliant change).2

def ParishPersonalityByCanon515p3 (p : ParishStatus) : Prop :=
  p.legitimatelyErected → p.parishJuridicPersonByLaw

def ParishTerritoryByCanon518 (p : ParishStatus) : Prop :=
  p.territorialAsRule → p.includesFaithfulOfTerritory

theorem canon518_personal_parish_exception_requires_personal_pastoral_need
    (p : ParishStatus) (personal : p.personalPastoralNeed)
    (boundary : p.personalBoundaryEstablished) :
    p.personalPastoralNeed ∧ p.personalBoundaryEstablished := ⟨personal, boundary⟩

def QuasiParishByCanon516p1 (p : ParishStatus) : Prop := p.quasiParish

theorem parish_is_stable_community_within_particular_church_under_pastor
    (p : ParishStatus) (h : ParishDefinitionByCanon515p1 p) :
    p.stableCommunityOfFaithful ∧ p.constitutedInParticularChurch ∧ p.entrustedToPastor := h

theorem parish_erection_is_competence_of_diocesan_bishop
    (p : ParishStatus) (h : ParishErectionByCanon515p2 p) : p.erectedByDiocesanBishop := h

theorem legitimately_erected_parish_acquires_personality_by_law
    (p : ParishStatus) (h : ParishPersonalityByCanon515p3 p)
    (erected : p.legitimatelyErected) : p.parishJuridicPersonByLaw := h erected

structure PastorOffice where
  sacredOrderPresbyterate : Prop
  officeValidlyConferred : Prop
  suitabilityClearlyEvident : Prop
  parishProperPastor : Prop
  pastoralCareEntrusted : Prop
  indefiniteAppointment : Prop
  diocesanBishopProvidesOffice : Prop
  parishVacant : Prop
  bishopChoosesSuitableCandidate : Prop
  oneParishOnly : Prop
  severalParishesExceptionByScarcityOrCircumstance : Prop
  onlyOnePastorOrModerator : Prop
  pastorRepresentsParish : Prop
  canonicalPossessionTaken : Prop
  pastorExercisesCare : Prop
  entrustedCommunity : Prop
  underDiocesanBishopAuthority : Prop
  calledToShareBishopsMinistryOfChrist : Prop
  exercisesTeachingFunction : Prop
  exercisesSanctifyingFunction : Prop
  exercisesGoverningFunction : Prop
  cooperatesWithOtherPresbytersOrDeacons : Prop
  receivesAssistanceOfLayFaithful : Prop
  functionsExercisedAccordingToLaw : Prop
  soundDoctrineAndMoralIntegrity : Prop
  zealForSoulsAndOtherVirtues : Prop

def ValidPastorByCanon521p1 (p : PastorOffice) : Prop :=
  p.officeValidlyConferred → p.sacredOrderPresbyterate

def PastorSuitabilityByCanon521p3 (p : PastorOffice) : Prop :=
  p.suitabilityClearlyEvident → p.officeValidlyConferred

def StablePastorOfficeByCanon522 (p : PastorOffice) : Prop :=
  p.indefiniteAppointment

def ProvisionByCanon523 (p : PastorOffice) : Prop := p.diocesanBishopProvidesOffice

def VacantParishProvisionByCanon524 (p : PastorOffice) : Prop :=
  (p.parishVacant ∧ p.bishopChoosesSuitableCandidate) → p.officeValidlyConferred

def SingleParishByCanon526p1 (p : PastorOffice) : Prop :=
  p.oneParishOnly ∨ p.severalParishesExceptionByScarcityOrCircumstance

def SinglePastorByCanon526p2 (p : PastorOffice) : Prop := p.onlyOnePastorOrModerator

def ParishRepresentationByCanon532 (p : PastorOffice) : Prop := p.pastorRepresentsParish

def CareAfterPossessionByCanon527p1 (p : PastorOffice) : Prop :=
  p.canonicalPossessionTaken → p.pastorExercisesCare

def ProperPastorByCanon519 (p : PastorOffice) : Prop :=
  p.parishProperPastor /\ p.pastoralCareEntrusted /\ p.entrustedCommunity /\
    p.underDiocesanBishopAuthority /\ p.calledToShareBishopsMinistryOfChrist /\
    p.exercisesTeachingFunction /\ p.exercisesSanctifyingFunction /\
    p.exercisesGoverningFunction /\ p.cooperatesWithOtherPresbytersOrDeacons /\
    p.receivesAssistanceOfLayFaithful /\ p.functionsExercisedAccordingToLaw

def PastorSuitabilityByCanon521p2 (p : PastorOffice) : Prop :=
  p.soundDoctrineAndMoralIntegrity ∧ p.zealForSoulsAndOtherVirtues

theorem valid_pastor_office_requires_presbyteral_order
    (p : PastorOffice) (h : ValidPastorByCanon521p1 p)
    (valid : p.officeValidlyConferred) : p.sacredOrderPresbyterate := h valid

theorem pastor_suitability_must_be_clearly_evident
    (p : PastorOffice) (h : PastorSuitabilityByCanon521p3 p)
    (evident : p.suitabilityClearlyEvident) : p.officeValidlyConferred := h evident

theorem canon519_pastor_is_proper_shepherd_under_diocesan_bishop
    (p : PastorOffice) (h : ProperPastorByCanon519 p) :
    p.parishProperPastor /\ p.pastoralCareEntrusted /\ p.entrustedCommunity /\
      p.underDiocesanBishopAuthority /\ p.calledToShareBishopsMinistryOfChrist /\
      p.exercisesTeachingFunction /\ p.exercisesSanctifyingFunction /\
      p.exercisesGoverningFunction /\ p.cooperatesWithOtherPresbytersOrDeacons /\
      p.receivesAssistanceOfLayFaithful /\ p.functionsExercisedAccordingToLaw := h

theorem canon521p2_suitability_includes_doctrine_integrity_zeal_and_virtue
    (p : PastorOffice) (h : PastorSuitabilityByCanon521p2 p) :
    p.soundDoctrineAndMoralIntegrity ∧ p.zealForSoulsAndOtherVirtues := h

theorem vacant_parish_is_entrusted_after_candidate_suitability_is_considered
    (p : PastorOffice) (h : VacantParishProvisionByCanon524 p)
    (vacant : p.parishVacant) (suitable : p.bishopChoosesSuitableCandidate) :
    p.officeValidlyConferred := h ⟨vacant, suitable⟩

theorem parish_pastor_represents_parish_in_juridic_affairs
    (p : PastorOffice) (h : ParishRepresentationByCanon532 p) : p.pastorRepresentsParish := h

theorem pastor_care_begins_with_canonical_possession
    (p : PastorOffice) (h : CareAfterPossessionByCanon527p1 p)
    (possession : p.canonicalPossessionTaken) : p.pastorExercisesCare := h possession

/- Parish governance rules preserve the distinction between a parish as a
   juridic person, the office of pastor, and an arrangement for pastoral care. -/
structure ParishGovernanceRules where
  quasiParish : Prop
  lawTreatsQuasiParishLikeParishUnlessException : Prop
  communityCannotBeErectedAsParishOrQuasiParish : Prop
  bishopProvidesPastoralCareByOtherMeans : Prop
  circumstancesRequireSeveralPriestsForCare : Prop
  severalPriestsEntrustedInSolidum : Prop
  priestShortage : Prop
  bishopJudgesLayParticipationNecessary : Prop
  layPersonParticipatesInPastoralCareExercise : Prop
  priestModeratorAppointed : Prop
  juridicPersonNamedPastor : Prop
  instituteOrSocietyEntrustedParish : Prop
  majorSuperiorConsent : Prop
  perpetualOrFixedTermSpecified : Prop
  bishopAndSuperiorWrittenAgreement : Prop
  agreementDefinesDutiesAndPersons : Prop
  conferenceAllowsFixedTermPastor : Prop
  pastorAppointedForFixedTerm : Prop
  freeCollationByDiocesanBishop : Prop
  rightOfPresentationOrElection : Prop
  presentationOrElectionObserved : Prop
  diocesanSeeVacantOrImpeded : Prop
  administratorConfirmsLawfullyPresentedOrElectedPriest : Prop
  administratorNamesPastorAfterOneYear : Prop
  oneParishPerPastorAsRule : Prop
  multipleParishException : Prop
  onePastorOrModeratorPerParish : Prop

structure ParishPossessionRules where
  localOrdinaryOrDelegateInstallsPastor : Prop
  particularLawMethodObserved : Prop
  localOrdinarySetsPossessionDeadline : Prop
  possessionDeadlinePassed : Prop
  justImpedimentToTakingPossession : Prop
  officeMayBeDeclaredVacant : Prop

def PossessionMethodByCanon527p2 (r : ParishPossessionRules) : Prop :=
  r.localOrdinaryOrDelegateInstallsPastor → r.particularLawMethodObserved

def PossessionDeadlineByCanon527p3 (r : ParishPossessionRules) : Prop :=
  r.possessionDeadlinePassed ∧ ¬ r.justImpedimentToTakingPossession → r.officeMayBeDeclaredVacant

theorem canon527p2_possession_follows_particular_law_method
    (r : ParishPossessionRules) (h : PossessionMethodByCanon527p2 r)
    (install : r.localOrdinaryOrDelegateInstallsPastor) : r.particularLawMethodObserved := h install

theorem canon527p3_unexcused_failure_after_deadline_allows_vacancy_declaration
    (r : ParishPossessionRules) (h : PossessionDeadlineByCanon527p3 r)
    (elapsed : r.possessionDeadlinePassed)
    (noImpediment : ¬ r.justImpedimentToTakingPossession) : r.officeMayBeDeclaredVacant := h ⟨elapsed, noImpediment⟩

def QuasiParishTreatmentByCanon516p1 (g : ParishGovernanceRules) : Prop :=
  g.quasiParish → g.lawTreatsQuasiParishLikeParishUnlessException

def OtherPastoralProvisionByCanon516p2 (g : ParishGovernanceRules) : Prop :=
  g.communityCannotBeErectedAsParishOrQuasiParish → g.bishopProvidesPastoralCareByOtherMeans

def CollaborativeCareByCanon517p1 (g : ParishGovernanceRules) : Prop :=
  g.circumstancesRequireSeveralPriestsForCare → g.severalPriestsEntrustedInSolidum

def LayParticipationByCanon517p2 (g : ParishGovernanceRules) : Prop :=
  (g.priestShortage ∧ g.bishopJudgesLayParticipationNecessary) →
    (g.layPersonParticipatesInPastoralCareExercise ∧ g.priestModeratorAppointed)

def NoJuridicPersonPastorByCanon520p1 (g : ParishGovernanceRules) : Prop :=
  ¬ g.juridicPersonNamedPastor

def InstituteEntrustmentByCanon520p1 (g : ParishGovernanceRules) : Prop :=
  g.instituteOrSocietyEntrustedParish → g.majorSuperiorConsent

def InstituteEntrustmentTermByCanon520p2 (g : ParishGovernanceRules) : Prop :=
  g.instituteOrSocietyEntrustedParish →
    (g.perpetualOrFixedTermSpecified ∧ g.bishopAndSuperiorWrittenAgreement ∧
      g.agreementDefinesDutiesAndPersons)

def StablePastorAppointmentByCanon522 (g : ParishGovernanceRules) : Prop :=
  g.pastorAppointedForFixedTerm → g.conferenceAllowsFixedTermPastor

def PastorProvisionByCanon523 (g : ParishGovernanceRules) : Prop :=
  g.freeCollationByDiocesanBishop ∧
    (g.rightOfPresentationOrElection → g.presentationOrElectionObserved)

def AdministratorAppointmentLimitByCanon525 (g : ParishGovernanceRules) : Prop :=
  g.diocesanSeeVacantOrImpeded →
    (g.administratorConfirmsLawfullyPresentedOrElectedPriest ∧
      g.administratorNamesPastorAfterOneYear)

def PastorDistributionByCanon526 (g : ParishGovernanceRules) : Prop :=
  g.oneParishPerPastorAsRule ∧
    (g.multipleParishException → g.onePastorOrModeratorPerParish)

theorem canon516p1_quasi_parish_follows_parish_law_subject_to_exception
    (g : ParishGovernanceRules) (h : QuasiParishTreatmentByCanon516p1 g)
    (quasi : g.quasiParish) : g.lawTreatsQuasiParishLikeParishUnlessException := h quasi

theorem canon516p2_bishop_provides_care_when_parish_erection_is_impossible
    (g : ParishGovernanceRules) (h : OtherPastoralProvisionByCanon516p2 g)
    (cannotErect : g.communityCannotBeErectedAsParishOrQuasiParish) :
    g.bishopProvidesPastoralCareByOtherMeans := h cannotErect

theorem canon517p1_requires_collegial_entrustment_when_pastoral_circumstances_call
    (g : ParishGovernanceRules) (h : CollaborativeCareByCanon517p1 g)
    (circumstances : g.circumstancesRequireSeveralPriestsForCare) :
    g.severalPriestsEntrustedInSolidum := h circumstances

theorem canon517p2_lay_participation_requires_priest_shortage_and_moderator
    (g : ParishGovernanceRules) (h : LayParticipationByCanon517p2 g)
    (shortage : g.priestShortage) (judgment : g.bishopJudgesLayParticipationNecessary) :
    g.layPersonParticipatesInPastoralCareExercise ∧ g.priestModeratorAppointed :=
  h ⟨shortage, judgment⟩

theorem canon520p1_juridic_person_cannot_hold_pastor_office
    (g : ParishGovernanceRules) (h : NoJuridicPersonPastorByCanon520p1 g) :
    ¬ g.juridicPersonNamedPastor := h

theorem canon520p1_institute_entrustment_requires_major_superior_consent
    (g : ParishGovernanceRules) (h : InstituteEntrustmentByCanon520p1 g)
    (entrusted : g.instituteOrSocietyEntrustedParish) : g.majorSuperiorConsent := h entrusted

theorem canon520p2_institute_entrustment_requires_written_agreement_and_term
    (g : ParishGovernanceRules) (h : InstituteEntrustmentTermByCanon520p2 g)
    (entrusted : g.instituteOrSocietyEntrustedParish) :
    g.perpetualOrFixedTermSpecified ∧ g.bishopAndSuperiorWrittenAgreement ∧
      g.agreementDefinesDutiesAndPersons := h entrusted

theorem canon522_fixed_term_pastor_requires_conference_authorization
    (g : ParishGovernanceRules) (h : StablePastorAppointmentByCanon522 g)
    (fixed : g.pastorAppointedForFixedTerm) : g.conferenceAllowsFixedTermPastor := h fixed

theorem canon523_free_collation_respects_presentation_or_election_rights
    (g : ParishGovernanceRules) (h : PastorProvisionByCanon523 g)
    (presentation : g.rightOfPresentationOrElection) :
    g.freeCollationByDiocesanBishop ∧ g.presentationOrElectionObserved :=
  ⟨h.1, h.2 presentation⟩

theorem canon525_administrator_parish_provision_is_conditioned_by_vacancy_and_time
    (g : ParishGovernanceRules) (h : AdministratorAppointmentLimitByCanon525 g)
    (vacant : g.diocesanSeeVacantOrImpeded) :
    g.administratorConfirmsLawfullyPresentedOrElectedPriest ∧ g.administratorNamesPastorAfterOneYear :=
  h vacant

theorem canon526_multiple_parish_exception_keeps_one_pastor_or_moderator_per_parish
    (g : ParishGovernanceRules) (h : PastorDistributionByCanon526 g)
    (several : g.multipleParishException) :
    g.oneParishPerPastorAsRule ∧ g.onePastorOrModeratorPerParish := ⟨h.1, h.2 several⟩

structure CollaborativeParishCare where
  priestsEntrustedInSolidum : Prop
  priestsSuitable : Prop
  moderatorDesignated : Prop
  moderatorRepresentsParish : Prop
  onlyModeratorRepresents : Prop
  priestGroupHasPossession : Prop
  careBeginsAtPossession : Prop
  priestGroupResides : Prop
  commonMassArrangement : Prop
  eachPriestCelebratesMassForPeople : Prop

def SolidumAppointmentByCanon542 (c : CollaborativeParishCare) : Prop :=
  c.priestsEntrustedInSolidum → (c.priestsSuitable ∧ c.moderatorDesignated)

def ModeratorRepresentationByCanon543p2i3 (c : CollaborativeParishCare) : Prop :=
  (c.moderatorDesignated ∧ c.onlyModeratorRepresents) → c.moderatorRepresentsParish

def SolidumResidenceAndMassByCanon543 (c : CollaborativeParishCare) : Prop :=
  c.priestGroupResides ∧ c.commonMassArrangement ∧ c.eachPriestCelebratesMassForPeople

theorem in_solidum_parish_care_requires_suitable_priests_and_moderator
    (c : CollaborativeParishCare) (h : SolidumAppointmentByCanon542 c)
    (entrusted : c.priestsEntrustedInSolidum) : c.priestsSuitable ∧ c.moderatorDesignated :=
  h entrusted

theorem only_moderator_represents_group_entrusted_parishes
    (c : CollaborativeParishCare) (h : ModeratorRepresentationByCanon543p2i3 c)
    (moderator : c.moderatorDesignated) (only : c.onlyModeratorRepresents) :
    c.moderatorRepresentsParish := h ⟨moderator, only⟩

structure ParochialVicar where
  presbyteralOrder : Prop
  validlyAppointedByBishop : Prop
  assistsPastorInEntireMinistryOrPart : Prop
  pastorConsultedForAssignment : Prop
  assignedFunctions : Prop
  reportsToPastor : Prop
  residesInParish : Prop
  justCauseForRemoval : Prop
  bishopOrAdministratorRemoves : Prop
  pastoralNeedOrOpportunity : Prop
  bishopJudgesAppointmentUseful : Prop
  bishopJudgesPastorHearingPrudent : Prop
  pastorHeardBeforeAppointment : Prop
  assignmentToEntireOrPartOfMinistry : Prop
  appointmentHasDefinedFunctions : Prop
  diocesanAndLiturgicalNormsGovernFunctions : Prop
  pastorAbsent : Prop
  vicarAssumesPastorRightsAndDutiesDuringAbsence : Prop
  diocesanLawDefinesVicarObligations : Prop
  commonLifeWithPastor : Prop
  ordinaryFostersCommonLife : Prop
  vacationRightEquivalentToPastor : Prop
  offeringsFollowDiocesanNorms : Prop

def VicarValidityByCanon546 (v : ParochialVicar) : Prop :=
  v.validlyAppointedByBishop → v.presbyteralOrder

def VicarAssignmentByCanon545p2 (v : ParochialVicar) : Prop :=
  v.assistsPastorInEntireMinistryOrPart ∧ v.assignmentToEntireOrPartOfMinistry ∧
    v.appointmentHasDefinedFunctions ∧ v.diocesanAndLiturgicalNormsGovernFunctions

def VicarAppointmentByCanon545p1 (v : ParochialVicar) : Prop :=
  (v.pastoralNeedOrOpportunity ∧ v.bishopJudgesAppointmentUseful) →
    v.validlyAppointedByBishop

def VicarSelectionByCanon547 (v : ParochialVicar) : Prop :=
  v.bishopJudgesPastorHearingPrudent → v.pastorHeardBeforeAppointment

def VicarReportingByCanon548p3 (v : ParochialVicar) : Prop :=
  v.reportsToPastor

def VicarResidenceByCanon550p1 (v : ParochialVicar) : Prop := v.residesInParish

def VicarRemovalByCanon552 (v : ParochialVicar) : Prop :=
  v.bishopOrAdministratorRemoves → v.justCauseForRemoval

def VicarAbsenceByCanon549 (v : ParochialVicar) : Prop :=
  v.pastorAbsent → v.vicarAssumesPastorRightsAndDutiesDuringAbsence

def VicarObligationsByCanon548p1 (v : ParochialVicar) : Prop :=
  v.diocesanLawDefinesVicarObligations

def VicarCommonLifeByCanon550p2 (v : ParochialVicar) : Prop :=
  v.ordinaryFostersCommonLife → v.commonLifeWithPastor

def VicarVacationByCanon550p3 (v : ParochialVicar) : Prop :=
  v.vacationRightEquivalentToPastor

def VicarOfferingsByCanon551 (v : ParochialVicar) : Prop :=
  v.offeringsFollowDiocesanNorms

theorem parochial_vicar_validly_requires_presbyteral_order
    (v : ParochialVicar) (h : VicarValidityByCanon546 v)
    (valid : v.validlyAppointedByBishop) : v.presbyteralOrder := h valid

theorem vicar_reports_pastoral_undertakings_to_pastor
    (v : ParochialVicar) (h : VicarReportingByCanon548p3 v) : v.reportsToPastor := h

theorem canon545p1_appointment_responds_to_pastoral_need_or_opportunity
    (v : ParochialVicar) (h : VicarAppointmentByCanon545p1 v)
    (need : v.pastoralNeedOrOpportunity) (judgment : v.bishopJudgesAppointmentUseful) :
    v.validlyAppointedByBishop := h ⟨need, judgment⟩

theorem canon545p2_vicar_assignment_specifies_scope_and_functions
    (v : ParochialVicar) (h : VicarAssignmentByCanon545p2 v) :
    v.assistsPastorInEntireMinistryOrPart ∧ v.assignmentToEntireOrPartOfMinistry ∧
      v.appointmentHasDefinedFunctions ∧ v.diocesanAndLiturgicalNormsGovernFunctions := h

theorem canon547_bishop_hears_pastor_before_vicar_appointment
    (v : ParochialVicar) (h : VicarSelectionByCanon547 v)
    (prudent : v.bishopJudgesPastorHearingPrudent) : v.pastorHeardBeforeAppointment := h prudent

theorem canon549_vicar_assumes_parochial_duties_during_pastor_absence
    (v : ParochialVicar) (h : VicarAbsenceByCanon549 v)
    (absent : v.pastorAbsent) : v.vicarAssumesPastorRightsAndDutiesDuringAbsence := h absent

theorem canon552_vicar_removal_requires_just_cause
    (v : ParochialVicar) (h : VicarRemovalByCanon552 v)
    (removed : v.bishopOrAdministratorRemoves) : v.justCauseForRemoval := h removed

structure ParochialAdministratorRules where
  parishVacantOrPastorPrevented : Prop
  diocesanBishopAppointsAdministrator : Prop
  administratorHasPastorRightsAndDuties : Prop
  bishopProvidesExceptionToRightsAndDuties : Prop
  administratorReportsAccountsToPastor : Prop
  parishVacant : Prop
  parochialVicarExists : Prop
  chosenVicarAssumesGovernanceUntilAppointment : Prop
  noVicarExists : Prop
  particularLawPriestAssumesGovernance : Prop

def AdministratorAppointmentByCanon539 (a : ParochialAdministratorRules) : Prop :=
  a.parishVacantOrPastorPrevented → a.diocesanBishopAppointsAdministrator

def AdministratorRightsByCanon540p1 (a : ParochialAdministratorRules) : Prop :=
  ¬ a.bishopProvidesExceptionToRightsAndDuties → a.administratorHasPastorRightsAndDuties

def AdministratorAccountByCanon540p3 (a : ParochialAdministratorRules) : Prop :=
  a.administratorReportsAccountsToPastor

def InterimParishGovernanceByCanon541p1 (a : ParochialAdministratorRules) : Prop :=
  (a.parishVacant ∧ a.parochialVicarExists) → a.chosenVicarAssumesGovernanceUntilAppointment

def NoVicarInterimGovernanceByCanon541p1 (a : ParochialAdministratorRules) : Prop :=
  (a.parishVacant ∧ a.noVicarExists) → a.particularLawPriestAssumesGovernance

theorem canon539_vacancy_or_pastoral_impediment_calls_for_parish_administrator
    (a : ParochialAdministratorRules) (h : AdministratorAppointmentByCanon539 a)
    (condition : a.parishVacantOrPastorPrevented) : a.diocesanBishopAppointsAdministrator := h condition

theorem canon540p1_administrator_has_pastor_rights_and_duties_unless_excepted
    (a : ParochialAdministratorRules) (h : AdministratorRightsByCanon540p1 a)
    (noException : ¬ a.bishopProvidesExceptionToRightsAndDuties) :
    a.administratorHasPastorRightsAndDuties := h noException

theorem canon540p3_administrator_renders_account_to_pastor
    (a : ParochialAdministratorRules) (h : AdministratorAccountByCanon540p3 a) :
    a.administratorReportsAccountsToPastor := h

theorem canon541p1_vicar_assumes_interim_governance_until_administrator
    (a : ParochialAdministratorRules) (h : InterimParishGovernanceByCanon541p1 a)
    (vacant : a.parishVacant) (vicar : a.parochialVicarExists) :
    a.chosenVicarAssumesGovernanceUntilAppointment := h ⟨vacant, vicar⟩

theorem canon541p1_without_vicar_particular_law_selects_interim_priest
    (a : ParochialAdministratorRules) (h : NoVicarInterimGovernanceByCanon541p1 a)
    (vacant : a.parishVacant) (none : a.noVicarExists) :
    a.particularLawPriestAssumesGovernance := h ⟨vacant, none⟩

structure ForaneusAppointment where
  priest : Prop
  diocesanBishopAppoints : Prop
  pastorsHeardAsPrudenceSuggests : Prop
  officeNotTiedToPastorOffice : Prop
  selectedForDoctrineAndZeal : Prop
  termSetByParticularLaw : Prop
  bishopRemovesForJustCause : Prop

def ForaneusAppointmentByCanon553p1p2 (v : ForaneusAppointment) : Prop :=
  v.priest ∧ v.diocesanBishopAppoints ∧ v.pastorsHeardAsPrudenceSuggests

def ForaneusSuitabilityByCanon554p1 (v : ForaneusAppointment) : Prop :=
  v.officeNotTiedToPastorOffice ∧ v.selectedForDoctrineAndZeal

def ForaneusTermByCanon554p2 (v : ForaneusAppointment) : Prop :=
  v.termSetByParticularLaw

def ForaneusRemovalByCanon554p3 (v : ForaneusAppointment) : Prop :=
  v.bishopRemovesForJustCause

theorem canon553_vicar_foraneus_is_priest_appointee_after_prudent_consultation
    (v : ForaneusAppointment) (h : ForaneusAppointmentByCanon553p1p2 v) :
    v.priest ∧ v.diocesanBishopAppoints ∧ v.pastorsHeardAsPrudenceSuggests := h

theorem canon554p1_district_office_is_separate_from_parochial_pastorate
    (v : ForaneusAppointment) (h : ForaneusSuitabilityByCanon554p1 v) :
    v.officeNotTiedToPastorOffice ∧ v.selectedForDoctrineAndZeal := h

theorem canon554p2_district_vicar_term_follows_particular_law
    (v : ForaneusAppointment) (h : ForaneusTermByCanon554p2 v) : v.termSetByParticularLaw := h

theorem canon554p3_district_vicar_removal_is_for_just_cause
    (v : ForaneusAppointment) (h : ForaneusRemovalByCanon554p3 v) : v.bishopRemovesForJustCause := h

structure ForaneusDuties where
  promotesAndCoordinatesCommonPastoralAction : Prop
  ensuresClergyLiveAccordingToState : Prop
  ensuresClergyFulfillDuties : Prop
  ensuresLiturgicalFunctionsObserveNorms : Prop
  ensuresChurchesAndSacredFurnishingsAreMaintained : Prop
  parishRegistersAccuratelyWrittenAndPreserved : Prop
  ecclesiasticalGoodsCarefullyAdministered : Prop
  parishHouseDiligentlyMaintained : Prop
  clergyAttendMeetingsAtTimesSetByParticularLaw : Prop
  spiritualSupportAvailableToPresbyters : Prop
  concernForSickClergy : Prop
  concernForClergyInDifficultCircumstances : Prop
  concernForClergyWithProblems : Prop
  knowsSeriouslyIllClergy : Prop
  sickClergyReceiveSpiritualAndMaterialAid : Prop
  deceasedClergyFuneralsCelebratedWorthily : Prop
  churchBooksDocumentsAndSacredFurnishingsPreservedAtIllnessOrDeath : Prop
  episcopalDeterminationOfParishVisits : Prop
  visitsParishes : Prop

def ForaneusPastoralCoordinationByCanon555p1i1 (d : ForaneusDuties) : Prop :=
  d.promotesAndCoordinatesCommonPastoralAction

def ForaneusClergyVigilanceByCanon555p1i2 (d : ForaneusDuties) : Prop :=
  d.ensuresClergyLiveAccordingToState ∧ d.ensuresClergyFulfillDuties

def ForaneusChurchCareByCanon555p1i3 (d : ForaneusDuties) : Prop :=
  d.ensuresLiturgicalFunctionsObserveNorms ∧ d.ensuresChurchesAndSacredFurnishingsAreMaintained ∧
    d.parishRegistersAccuratelyWrittenAndPreserved ∧ d.ecclesiasticalGoodsCarefullyAdministered ∧
    d.parishHouseDiligentlyMaintained

def ForaneusContinuingFormationByCanon555p2i1 (d : ForaneusDuties) : Prop :=
  d.clergyAttendMeetingsAtTimesSetByParticularLaw

def ForaneusSupportByCanon555p2i2 (d : ForaneusDuties) : Prop :=
  d.spiritualSupportAvailableToPresbyters ∧ d.concernForSickClergy ∧
    d.concernForClergyInDifficultCircumstances ∧ d.concernForClergyWithProblems

def ForaneusSickClergyCareByCanon555p3 (d : ForaneusDuties) : Prop :=
  d.knowsSeriouslyIllClergy → d.sickClergyReceiveSpiritualAndMaterialAid

def ForaneusParishVisitByCanon555p4 (d : ForaneusDuties) : Prop := d.visitsParishes

def ForaneusOfficeScopeByCanon555p1 (d : ForaneusDuties) : Prop :=
  ForaneusPastoralCoordinationByCanon555p1i1 d ∧ ForaneusClergyVigilanceByCanon555p1i2 d ∧
    ForaneusChurchCareByCanon555p1i3 d

def ForaneusLocalDutyScopeByCanon555p2 (d : ForaneusDuties) : Prop :=
  ForaneusContinuingFormationByCanon555p2i1 d ∧ ForaneusSupportByCanon555p2i2 d

theorem canon555p1i1_district_vicar_coordinates_common_pastoral_action
    (d : ForaneusDuties) (h : ForaneusPastoralCoordinationByCanon555p1i1 d) :
    d.promotesAndCoordinatesCommonPastoralAction := h

theorem canon555p1i2_district_vicar_promotes_clergy_life_and_duties
    (d : ForaneusDuties) (h : ForaneusClergyVigilanceByCanon555p1i2 d) :
    d.ensuresClergyLiveAccordingToState ∧ d.ensuresClergyFulfillDuties := h

theorem canon555p1i3_district_vicar_watches_liturgy_and_church_care
    (d : ForaneusDuties) (h : ForaneusChurchCareByCanon555p1i3 d) :
    d.ensuresLiturgicalFunctionsObserveNorms ∧ d.ensuresChurchesAndSacredFurnishingsAreMaintained ∧
      d.parishRegistersAccuratelyWrittenAndPreserved ∧ d.ecclesiasticalGoodsCarefullyAdministered ∧
      d.parishHouseDiligentlyMaintained := h

theorem canon555p2i1_district_vicar_supports_clergy_continuing_formation
    (d : ForaneusDuties) (h : ForaneusContinuingFormationByCanon555p2i1 d) :
    d.clergyAttendMeetingsAtTimesSetByParticularLaw := h

theorem canon555p2i2_district_vicar_provides_spiritual_support_and_care
    (d : ForaneusDuties) (h : ForaneusSupportByCanon555p2i2 d) :
    d.spiritualSupportAvailableToPresbyters ∧ d.concernForSickClergy ∧
      d.concernForClergyInDifficultCircumstances ∧ d.concernForClergyWithProblems := h

theorem canon555p3_district_vicar_aids_seriously_ill_clergy
    (d : ForaneusDuties) (h : ForaneusSickClergyCareByCanon555p3 d)
    (known : d.knowsSeriouslyIllClergy) : d.sickClergyReceiveSpiritualAndMaterialAid := h known

theorem canon555p4_district_vicar_visits_parishes
    (d : ForaneusDuties) (h : ForaneusParishVisitByCanon555p4 d) : d.visitsParishes := h

theorem canon555p1_district_vicar_has_the_enumerated_office_and_rights
    (d : ForaneusDuties) (h : ForaneusOfficeScopeByCanon555p1 d) :
    ForaneusPastoralCoordinationByCanon555p1i1 d ∧ ForaneusClergyVigilanceByCanon555p1i2 d ∧
      ForaneusChurchCareByCanon555p1i3 d := h

theorem canon555p2_local_vicariate_duties_comprise_formation_and_clergy_support
    (d : ForaneusDuties) (h : ForaneusLocalDutyScopeByCanon555p2 d) :
    ForaneusContinuingFormationByCanon555p2i1 d ∧ ForaneusSupportByCanon555p2i2 d := h

structure ChurchRectorRules where
  churchIsNotParishOrReligiousHouseChurch : Prop
  bishopAppointsRector : Prop
  rightOfElectionOrPresentationObserved : Prop
  pontificalInstituteChurch : Prop
  instituteSuperiorConsulted : Prop
  seminaryOrClericalCollegeChurch : Prop
  seminaryRectorIsChurchRector : Prop
  rectorHasParishFunctions : Prop
  rectorAlsoPastor : Prop
  parishFunctionsPermittedByLaw : Prop
  rectorMayCelebrateLiturgy : Prop
  legitimateRestrictionsObserved : Prop
  localOrdinaryOrdersSpecifiedFunctions : Prop
  churchOpenedForFaithful : Prop
  rectorOrLegitimateSuperiorConsents : Prop
  personPerformsSacredFunctionInChurch : Prop
  worshipAndChurchMaintenanceProvided : Prop
  localOrdinaryAuthorityObserved : Prop
  justCauseForRemoval : Prop
  localOrdinaryUsesPrudentJudgmentForRemoval : Prop
  canon682p2Applies : Prop
  canon682p2Preserved : Prop
  localOrdinaryRemovesRector : Prop

def RectorDefinitionByCanon556 (r : ChurchRectorRules) : Prop :=
  r.churchIsNotParishOrReligiousHouseChurch

def RectorAppointmentByCanon557p1 (r : ChurchRectorRules) : Prop :=
  r.bishopAppointsRector ∧ r.rightOfElectionOrPresentationObserved

def InstituteRectorAppointmentByCanon557p2 (r : ChurchRectorRules) : Prop :=
  r.pontificalInstituteChurch → r.instituteSuperiorConsulted

def SeminaryChurchRectorByCanon557p3 (r : ChurchRectorRules) : Prop :=
  r.seminaryOrClericalCollegeChurch → r.seminaryRectorIsChurchRector

def RectorParishFunctionLimitByCanon558 (r : ChurchRectorRules) : Prop :=
  r.rectorHasParishFunctions → (r.rectorAlsoPastor ∧ r.parishFunctionsPermittedByLaw)

def RectorLiturgyByCanon559 (r : ChurchRectorRules) : Prop :=
  r.rectorMayCelebrateLiturgy → r.legitimateRestrictionsObserved

def OrdinaryOrdersByCanon560 (r : ChurchRectorRules) : Prop :=
  r.localOrdinaryOrdersSpecifiedFunctions → r.churchOpenedForFaithful

def ChurchUseConsentByCanon561 (r : ChurchRectorRules) : Prop :=
  r.personPerformsSacredFunctionInChurch → r.rectorOrLegitimateSuperiorConsents

def RectorDutiesByCanon562 (r : ChurchRectorRules) : Prop :=
  r.worshipAndChurchMaintenanceProvided ∧ r.localOrdinaryAuthorityObserved

def RectorRemovalByCanon563 (r : ChurchRectorRules) : Prop :=
  (r.localOrdinaryRemovesRector →
    (r.justCauseForRemoval ∧ r.localOrdinaryUsesPrudentJudgmentForRemoval)) ∧
    (r.canon682p2Applies → r.canon682p2Preserved)

theorem canon556_rector_cares_for_nonparochial_nonreligious_house_church
    (r : ChurchRectorRules) (h : RectorDefinitionByCanon556 r) :
    r.churchIsNotParishOrReligiousHouseChurch := h

theorem canon557p1_bishop_appoints_rector_subject_to_acquired_presentation_or_election
    (r : ChurchRectorRules) (h : RectorAppointmentByCanon557p1 r) : r.bishopAppointsRector := h.1

theorem canon557p2_pontifical_institute_superior_is_consulted
    (r : ChurchRectorRules) (h : InstituteRectorAppointmentByCanon557p2 r)
    (instituteChurch : r.pontificalInstituteChurch) : r.instituteSuperiorConsulted := h instituteChurch

theorem canon557p3_seminary_church_uses_seminary_rector
    (r : ChurchRectorRules) (h : SeminaryChurchRectorByCanon557p3 r)
    (seminaryChurch : r.seminaryOrClericalCollegeChurch) : r.seminaryRectorIsChurchRector := h seminaryChurch

theorem canon558_parish_functions_are_not_included_without_pastoral_office_or_law
    (r : ChurchRectorRules) (h : RectorParishFunctionLimitByCanon558 r)
    (performs : r.rectorHasParishFunctions) : r.rectorAlsoPastor ∧ r.parishFunctionsPermittedByLaw := h performs

theorem canon559_liturgical_celebrations_observe_legitimate_restrictions
    (r : ChurchRectorRules) (h : RectorLiturgyByCanon559 r)
    (celebrates : r.rectorMayCelebrateLiturgy) : r.legitimateRestrictionsObserved := h celebrates

theorem canon560_ordinary_may_order_functions_and_opening_for_faithful
    (r : ChurchRectorRules) (h : OrdinaryOrdersByCanon560 r)
    (ordered : r.localOrdinaryOrdersSpecifiedFunctions) : r.churchOpenedForFaithful := h ordered

theorem canon561_church_functions_require_rector_or_superior_consent
    (r : ChurchRectorRules) (h : ChurchUseConsentByCanon561 r)
    (function : r.personPerformsSacredFunctionInChurch) :
    r.rectorOrLegitimateSuperiorConsents := h function

theorem canon562_rector_provides_worship_and_maintenance_under_ordinary
    (r : ChurchRectorRules) (h : RectorDutiesByCanon562 r) :
    r.worshipAndChurchMaintenanceProvided ∧ r.localOrdinaryAuthorityObserved := h

theorem canon563_local_ordinary_removes_rector_for_just_cause
    (r : ChurchRectorRules) (h : RectorRemovalByCanon563 r)
    (removed : r.localOrdinaryRemovesRector) :
    r.justCauseForRemoval ∧ r.localOrdinaryUsesPrudentJudgmentForRemoval := h.1 removed

theorem canon563_removal_preserves_canon682p2_when_applicable
    (r : ChurchRectorRules) (h : RectorRemovalByCanon563 r)
    (applicable : r.canon682p2Applies) : r.canon682p2Preserved := h.2 applicable

structure Chaplaincy where
  priest : Prop
  stablePastoralCareOfCommunity : Prop
  appointedByLocalOrdinary : Prop
  contraryLawOnAppointment : Prop
  legitimateSpecialAppointmentRights : Prop
  presentedForInstitution : Prop
  localOrdinaryInstitutesPresentedCandidate : Prop
  electedForConfirmation : Prop
  localOrdinaryConfirmsElectedCandidate : Prop
  facultiesNeededForPastoralCare : Prop
  facultyToHearConfessionsOfEntrustedFaithful : Prop
  facultyToPreachWordOfGodToEntrustedFaithful : Prop
  facultyToAdministerViaticum : Prop
  facultyToAnointSick : Prop
  facultyToConfirmInDangerOfDeath : Prop
  localOrdinaryConsultsReligiousSuperiorWhenRequired : Prop
  directsLiturgicalFunctions : Prop
  interferesInInternalInstituteGovernance : Prop
  preservesRelationshipWithPastor : Prop
  removalForJustCause : Prop
  localOrdinaryRemoves : Prop
  hospitalPrisonOrSeaContext : Prop
  expandedFacultyLimitedToPeopleInContext : Prop
  chaplainOfLayReligiousHouse : Prop
  localOrdinaryConsultsSuperiorBeforeAppointment : Prop
  communityCannotReceiveOrdinaryParishCare : Prop
  chaplainAppointedForSpecialCommunity : Prop
  militaryChaplain : Prop
  militaryChaplainGovernedBySpecialLaws : Prop
  churchAttachedToCommunity : Prop
  chaplainIsChurchRector : Prop

def ChaplainDefinitionByCanon564 (c : Chaplaincy) : Prop :=
  c.priest ∧ c.stablePastoralCareOfCommunity

def ChaplainAppointmentByCanon565 (c : Chaplaincy) : Prop :=
  ((¬ c.contraryLawOnAppointment ∧ ¬ c.legitimateSpecialAppointmentRights) →
    c.appointedByLocalOrdinary) ∧
  (c.presentedForInstitution → c.localOrdinaryInstitutesPresentedCandidate) ∧
  (c.electedForConfirmation → c.localOrdinaryConfirmsElectedCandidate)

def ChaplainFacultiesByCanon566p1 (c : Chaplaincy) : Prop :=
  c.facultiesNeededForPastoralCare ∧ c.facultyToHearConfessionsOfEntrustedFaithful ∧
    c.facultyToPreachWordOfGodToEntrustedFaithful ∧ c.facultyToAdministerViaticum ∧
    c.facultyToAnointSick ∧ c.facultyToConfirmInDangerOfDeath

def ContextualChaplainFacultiesByCanon566p2 (c : Chaplaincy) : Prop :=
  c.hospitalPrisonOrSeaContext → c.expandedFacultyLimitedToPeopleInContext

def ReligiousHouseChaplainByCanon567p1 (c : Chaplaincy) : Prop :=
  c.chaplainOfLayReligiousHouse → c.localOrdinaryConsultsSuperiorBeforeAppointment

def SpecialCommunityChaplainByCanon568 (c : Chaplaincy) : Prop :=
  c.communityCannotReceiveOrdinaryParishCare → c.chaplainAppointedForSpecialCommunity

def MilitaryChaplainByCanon569 (c : Chaplaincy) : Prop :=
  c.militaryChaplain → c.militaryChaplainGovernedBySpecialLaws

def CommunityChurchRectorByCanon570 (c : Chaplaincy) : Prop :=
  c.churchAttachedToCommunity → c.chaplainIsChurchRector

def ChaplainBoundaryByCanon567p2 (c : Chaplaincy) : Prop :=
  c.directsLiturgicalFunctions ∧ ¬ c.interferesInInternalInstituteGovernance

def ChaplainRelationshipByCanon571 (c : Chaplaincy) : Prop := c.preservesRelationshipWithPastor

def ChaplainRemovalByCanon572 (c : Chaplaincy) : Prop :=
  c.removalForJustCause → c.localOrdinaryRemoves

theorem chaplain_is_priest_with_stable_pastoral_care
    (c : Chaplaincy) (h : ChaplainDefinitionByCanon564 c) : c.priest ∧ c.stablePastoralCareOfCommunity := h

theorem canon565_local_ordinary_appoints_chaplain
    (c : Chaplaincy) (h : ChaplainAppointmentByCanon565 c)
    (noException : ¬ c.contraryLawOnAppointment ∧ ¬ c.legitimateSpecialAppointmentRights) :
    c.appointedByLocalOrdinary := h.1 noException

theorem canon566p1_chaplain_receives_faculties_needed_for_pastoral_care
    (c : Chaplaincy) (h : ChaplainFacultiesByCanon566p1 c) :
    c.facultiesNeededForPastoralCare ∧ c.facultyToHearConfessionsOfEntrustedFaithful ∧
      c.facultyToPreachWordOfGodToEntrustedFaithful ∧ c.facultyToAdministerViaticum ∧
      c.facultyToAnointSick ∧ c.facultyToConfirmInDangerOfDeath := h

theorem canon566p2_special_faculties_are_limited_to_the_relevant_institution
    (c : Chaplaincy) (h : ContextualChaplainFacultiesByCanon566p2 c)
    (context : c.hospitalPrisonOrSeaContext) : c.expandedFacultyLimitedToPeopleInContext := h context

theorem canon567p1_lay_religious_house_superior_is_consulted_before_appointment
    (c : Chaplaincy) (h : ReligiousHouseChaplainByCanon567p1 c)
    (house : c.chaplainOfLayReligiousHouse) : c.localOrdinaryConsultsSuperiorBeforeAppointment := h house

theorem canon568_special_pastoral_community_receives_chaplain
    (c : Chaplaincy) (h : SpecialCommunityChaplainByCanon568 c)
    (community : c.communityCannotReceiveOrdinaryParishCare) : c.chaplainAppointedForSpecialCommunity := h community

theorem canon569_military_chaplaincy_follows_special_laws
    (c : Chaplaincy) (h : MilitaryChaplainByCanon569 c)
    (military : c.militaryChaplain) : c.militaryChaplainGovernedBySpecialLaws := h military

theorem canon570_attached_community_chaplain_is_church_rector
    (c : Chaplaincy) (h : CommunityChurchRectorByCanon570 c)
    (attached : c.churchAttachedToCommunity) : c.chaplainIsChurchRector := h attached

theorem chaplain_presides_over_liturgy_without_internal_governance_interference
    (c : Chaplaincy) (h : ChaplainBoundaryByCanon567p2 c) :
    c.directsLiturgicalFunctions ∧ ¬ c.interferesInInternalInstituteGovernance := h

theorem chaplain_preserves_proper_relationship_with_parish_pastor
    (c : Chaplaincy) (h : ChaplainRelationshipByCanon571 c) : c.preservesRelationshipWithPastor := h

theorem just_cause_allows_local_ordinary_to_remove_chaplain
    (c : Chaplaincy) (h : ChaplainRemovalByCanon572 c)
    (cause : c.removalForJustCause) : c.localOrdinaryRemoves := h cause

structure ParishPastoralDuties where
  wordOfGodProclaimedInItsEntirety : Prop
  eucharistCenterOfParishAssembly : Prop
  faithfulNourishedByDevoutSacramentalCelebration : Prop
  faithfulFrequentlyApproachEucharistAndPenance : Prop
  faithfulLedToPrayerInFamilies : Prop
  faithfulConsciouslyAndActivelyParticipateInLiturgy : Prop
  pastorModeratesParishLiturgyUnderBishopAuthority : Prop
  pastorWatchesAgainstLiturgicalAbuses : Prop
  pastorKnowsFaithfulEntrusted : Prop
  pastorVisitsFaithful : Prop
  layRoleRecognizedAndPromoted : Prop
  baptismAdministered : Prop
  confirmationInDangerOfDeath : Prop
  viaticumAndAnointingProvided : Prop
  marriagesAssistedAndBlessed : Prop
  funeralsPerformed : Prop
  fontBlessedAndProcessionsLed : Prop
  solemnSundayEucharistCelebrated : Prop
  rectoryResidence : Prop
  justCauseForResidenceException : Prop
  peopleMassAfterTakingPossession : Prop
  sundayAndHolyDayMassApplied : Prop
  multipleParishes : Prop
  oneMassForCombinedPeople : Prop
  parishRegistersKept : Prop
  baptismMarriageDeathRegisters : Prop
  parishArchiveMaintained : Prop
  administratorAvoidsPrejudiceToRights : Prop
  administratorAvoidsHarmToGoods : Prop
  pastorMustResideInParochialHouse : Prop
  particularCausePermitsResidenceException : Prop
  pastorAnnualAbsenceWithinMonth : Prop
  absenceExceedsMonth : Prop
  graveReasonForLongerAbsence : Prop
  diocesanNormProvidesCareDuringAbsence : Prop

def WordAndEucharistByCanon528 (d : ParishPastoralDuties) : Prop :=
  d.wordOfGodProclaimedInItsEntirety ∧ d.eucharistCenterOfParishAssembly

def ParishEucharisticPastoralCareByCanon528p2 (d : ParishPastoralDuties) : Prop :=
  d.eucharistCenterOfParishAssembly ∧ d.faithfulNourishedByDevoutSacramentalCelebration ∧
    d.faithfulFrequentlyApproachEucharistAndPenance ∧ d.faithfulLedToPrayerInFamilies ∧
    d.faithfulConsciouslyAndActivelyParticipateInLiturgy ∧
    d.pastorModeratesParishLiturgyUnderBishopAuthority ∧ d.pastorWatchesAgainstLiturgicalAbuses

def PastoralKnowledgeByCanon529p1 (d : ParishPastoralDuties) : Prop :=
  d.pastorKnowsFaithfulEntrusted ∧ d.pastorVisitsFaithful

def LayParticipationByCanon529p2 (d : ParishPastoralDuties) : Prop :=
  d.layRoleRecognizedAndPromoted

def PastorFunctionsByCanon530 (d : ParishPastoralDuties) : Prop :=
  d.baptismAdministered ∧ d.confirmationInDangerOfDeath ∧ d.viaticumAndAnointingProvided ∧
    d.marriagesAssistedAndBlessed ∧ d.funeralsPerformed ∧ d.fontBlessedAndProcessionsLed ∧
    d.solemnSundayEucharistCelebrated

def PastorResidenceByCanon533p1 (d : ParishPastoralDuties) : Prop :=
  d.pastorMustResideInParochialHouse ∧
    (d.justCauseForResidenceException → d.particularCausePermitsResidenceException)

def PastorAnnualAbsenceByCanon533p2 (d : ParishPastoralDuties) : Prop :=
  d.pastorAnnualAbsenceWithinMonth ∧
    (d.absenceExceedsMonth →
      (d.graveReasonForLongerAbsence ∧ d.diocesanNormProvidesCareDuringAbsence))

def PeopleMassByCanon534p1 (d : ParishPastoralDuties) : Prop :=
  (d.peopleMassAfterTakingPossession) → d.sundayAndHolyDayMassApplied

def MultipleParishMassByCanon534p2 (d : ParishPastoralDuties) : Prop :=
  d.multipleParishes → d.oneMassForCombinedPeople

def ParishRegistersByCanon535p1 (d : ParishPastoralDuties) : Prop :=
  d.parishRegistersKept ∧ d.baptismMarriageDeathRegisters

def ParishArchiveByCanon535p4 (d : ParishPastoralDuties) : Prop :=
  d.parishArchiveMaintained

def AdministratorRestraintByCanon540p2 (d : ParishPastoralDuties) : Prop :=
  d.administratorAvoidsPrejudiceToRights ∧ d.administratorAvoidsHarmToGoods

theorem pastor_proclaims_word_and_centers_parish_assembly_on_eucharist
    (d : ParishPastoralDuties) (h : WordAndEucharistByCanon528 d) :
    d.wordOfGodProclaimedInItsEntirety ∧ d.eucharistCenterOfParishAssembly := h

theorem canon528p2_pastor_promotes_devout_sacramental_and_active_liturgical_life
    (d : ParishPastoralDuties) (h : ParishEucharisticPastoralCareByCanon528p2 d) :
    d.eucharistCenterOfParishAssembly ∧ d.faithfulNourishedByDevoutSacramentalCelebration ∧
      d.faithfulFrequentlyApproachEucharistAndPenance ∧ d.faithfulLedToPrayerInFamilies ∧
      d.faithfulConsciouslyAndActivelyParticipateInLiturgy ∧
      d.pastorModeratesParishLiturgyUnderBishopAuthority ∧ d.pastorWatchesAgainstLiturgicalAbuses := h

theorem canon528p2_missing_vigilance_against_abuses_blocks_complete_pastoral_duty
    (d : ParishPastoralDuties)
    (missing : Not d.pastorWatchesAgainstLiturgicalAbuses) :
    Not (ParishEucharisticPastoralCareByCanon528p2 d) := by
  intro duties
  exact missing duties.2.2.2.2.2.2

theorem pastor_knows_and_visits_faithful_entrusted_to_care
    (d : ParishPastoralDuties) (h : PastoralKnowledgeByCanon529p1 d) :
    d.pastorKnowsFaithfulEntrusted ∧ d.pastorVisitsFaithful := h

theorem canon529p2_pastor_recognizes_and_promotes_lay_mission
    (d : ParishPastoralDuties) (h : LayParticipationByCanon529p2 d) :
    d.layRoleRecognizedAndPromoted := h

theorem parish_pastoral_functions_include_sacraments_and_funeral_ministry
    (d : ParishPastoralDuties) (h : PastorFunctionsByCanon530 d) :
    d.baptismAdministered ∧ d.confirmationInDangerOfDeath ∧ d.viaticumAndAnointingProvided ∧
      d.marriagesAssistedAndBlessed ∧ d.funeralsPerformed ∧ d.fontBlessedAndProcessionsLed ∧
      d.solemnSundayEucharistCelebrated := h

theorem pastor_applies_people_mass_on_sunday_and_holy_days
    (d : ParishPastoralDuties) (h : PeopleMassByCanon534p1 d)
    (takesPossession : d.peopleMassAfterTakingPossession) : d.sundayAndHolyDayMassApplied :=
  h takesPossession

theorem canon533p1_pastor_resides_near_parish_unless_particular_cause
    (d : ParishPastoralDuties) (h : PastorResidenceByCanon533p1 d)
    (exception : d.justCauseForResidenceException) :
    d.pastorMustResideInParochialHouse ∧ d.particularCausePermitsResidenceException :=
  ⟨h.1, h.2 exception⟩

theorem canon533p2_annual_absence_is_limited_and_longer_absence_requires_care
    (d : ParishPastoralDuties) (h : PastorAnnualAbsenceByCanon533p2 d)
    (longer : d.absenceExceedsMonth) :
    d.pastorAnnualAbsenceWithinMonth ∧ d.diocesanNormProvidesCareDuringAbsence :=
  ⟨h.1, (h.2 longer).2⟩

theorem pastor_of_multiple_parishes_applies_one_mass_for_combined_people
    (d : ParishPastoralDuties) (h : MultipleParishMassByCanon534p2 d)
    (multiple : d.multipleParishes) : d.oneMassForCombinedPeople := h multiple

theorem parochial_registers_and_archive_are_kept
    (d : ParishPastoralDuties) (registers : ParishRegistersByCanon535p1 d)
    (archive : ParishArchiveByCanon535p4 d) :
    d.parishRegistersKept ∧ d.baptismMarriageDeathRegisters ∧ d.parishArchiveMaintained :=
  ⟨registers.1, registers.2, archive⟩

theorem parochial_administrator_preserves_pastor_rights_and_parish_goods
    (d : ParishPastoralDuties) (h : AdministratorRestraintByCanon540p2 d) :
    d.administratorAvoidsPrejudiceToRights ∧ d.administratorAvoidsHarmToGoods := h

structure ParishAdministration where
  parochialFunctionPerformedByAnother : Prop
  offeringReceivedForFunction : Prop
  contraryOffererIntentionClear : Prop
  offeringCarriedIntoParishFund : Prop
  diocesanBishopCompetentToSetOfferingAndRemunerationNorms : Prop
  diocesanBishopSetsOfferingAndRemunerationNorms : Prop
  presbyteralCouncilHeardBeforeNorms : Prop
  normsProvideForOfferingDestination : Prop
  normsProvideForClericRemuneration : Prop
  baptismRegisterAnnotationsComplete : Prop
  parishSealMaintained : Prop
  juridicStatusDocumentsRecorded : Prop
  parishFinanceCouncilEstablished : Prop
  bishopRequestsPastorResignationAtAgeSeventyFive : Prop
  pastorAgeAtLeastSeventyFive : Prop
  parishTemporarilyGoverned : Prop
  localOrdinaryInformedImmediately : Prop
  olderParishRegistersCarefullyPreserved : Prop

def ParishFundOfferingByCanon531 (a : ParishAdministration) : Prop :=
  (a.parochialFunctionPerformedByAnother ∧ a.offeringReceivedForFunction ∧
    ¬ a.contraryOffererIntentionClear) →
    a.offeringCarriedIntoParishFund

def DiocesanOfferingNormsByCanon531 (a : ParishAdministration) : Prop :=
  a.diocesanBishopCompetentToSetOfferingAndRemunerationNorms ∧
    (a.diocesanBishopSetsOfferingAndRemunerationNorms →
      (a.presbyteralCouncilHeardBeforeNorms ∧ a.normsProvideForOfferingDestination ∧
        a.normsProvideForClericRemuneration))

def OfferingDispositionByCanon531 (a : ParishAdministration) : Prop :=
  ParishFundOfferingByCanon531 a ∧ DiocesanOfferingNormsByCanon531 a

def BaptismRegisterByCanon535p2 (a : ParishAdministration) : Prop :=
  a.baptismRegisterAnnotationsComplete

def ParishSealByCanon535p3 (a : ParishAdministration) : Prop :=
  a.parishSealMaintained ∧ a.juridicStatusDocumentsRecorded

def OlderRegistersByCanon535p5 (a : ParishAdministration) : Prop :=
  a.olderParishRegistersCarefullyPreserved

def ParishFinanceCouncilByCanon537 (a : ParishAdministration) : Prop :=
  a.parishFinanceCouncilEstablished

def PastorResignationRequestByCanon538p3 (a : ParishAdministration) : Prop :=
  (a.pastorAgeAtLeastSeventyFive) → a.bishopRequestsPastorResignationAtAgeSeventyFive

def VacancyReportByCanon541p2 (a : ParishAdministration) : Prop :=
  a.parishTemporarilyGoverned → a.localOrdinaryInformedImmediately

theorem offerings_from_parochial_functions_follow_diocesan_disposition_norm
    (a : ParishAdministration) (h : OfferingDispositionByCanon531 a)
    (function : a.parochialFunctionPerformedByAnother)
    (offering : a.offeringReceivedForFunction)
    (noDonorException : ¬ a.contraryOffererIntentionClear) :
    a.offeringCarriedIntoParishFund := h.1 ⟨function, offering, noDonorException⟩

theorem canon531_diocesan_bishop_sets_norms_after_hearing_council
    (a : ParishAdministration) (h : OfferingDispositionByCanon531 a)
    (setsNorms : a.diocesanBishopSetsOfferingAndRemunerationNorms) :
    a.presbyteralCouncilHeardBeforeNorms ∧ a.normsProvideForOfferingDestination ∧
      a.normsProvideForClericRemuneration := h.2.2 setsNorms

theorem canon531_diocesan_bishop_has_competence_to_establish_offering_norms
    (a : ParishAdministration) (h : OfferingDispositionByCanon531 a) :
    a.diocesanBishopCompetentToSetOfferingAndRemunerationNorms := h.2.1

theorem parish_keeps_seal_and_records_juridic_status_documents
    (a : ParishAdministration) (h : ParishSealByCanon535p3 a) :
    a.parishSealMaintained ∧ a.juridicStatusDocumentsRecorded := h

theorem canon535p5_older_register_books_are_preserved
    (a : ParishAdministration) (h : OlderRegistersByCanon535p5 a) :
    a.olderParishRegistersCarefullyPreserved := h

theorem bishop_requests_pastor_resignation_at_seventy_five
    (a : ParishAdministration) (h : PastorResignationRequestByCanon538p3 a)
    (age : a.pastorAgeAtLeastSeventyFive) : a.bishopRequestsPastorResignationAtAgeSeventyFive := h age

theorem temporary_parish_governor_immediately_notifies_local_ordinary
    (a : ParishAdministration) (h : VacancyReportByCanon541p2 a)
    (governing : a.parishTemporarilyGoverned) : a.localOrdinaryInformedImmediately := h governing

structure ParishPastoralCouncilRules where
  diocesanBishopJudgesUseful : Prop
  presbyteralCouncilHeard : Prop
  parishPastoralCouncilEstablished : Prop
  consultativeOnly : Prop
  bishopStatutesGovernCouncil : Prop

def ParishPastoralCouncilEstablishmentByCanon536p1 (c : ParishPastoralCouncilRules) : Prop :=
  (c.diocesanBishopJudgesUseful ∧ c.presbyteralCouncilHeard) → c.parishPastoralCouncilEstablished

def ParishPastoralCouncilRoleByCanon536p2 (c : ParishPastoralCouncilRules) : Prop :=
  c.consultativeOnly ∧ c.bishopStatutesGovernCouncil

theorem canon536p1_parish_council_requires_bishops_judgment_and_presbyteral_hearing
    (c : ParishPastoralCouncilRules) (h : ParishPastoralCouncilEstablishmentByCanon536p1 c)
    (useful : c.diocesanBishopJudgesUseful) (heard : c.presbyteralCouncilHeard) :
    c.parishPastoralCouncilEstablished := h ⟨useful, heard⟩

theorem canon536p2_parish_council_is_consultative_under_bishop_statutes
    (c : ParishPastoralCouncilRules) (h : ParishPastoralCouncilRoleByCanon536p2 c) :
    c.consultativeOnly ∧ c.bishopStatutesGovernCouncil := h



structure PersonalParishGroundsByCanon518 where
  personalParishEstablished : Prop
  expedientInCircumstances : Prop
  riteIsGround : Prop
  languageIsGround : Prop
  nationalityIsGround : Prop
  otherDeterminedReasonIsGround : Prop
  personalBoundaryDefined : Prop

def PersonalParishCriteriaByCanon518 (p : PersonalParishGroundsByCanon518) : Prop :=
  (And p.personalParishEstablished p.expedientInCircumstances) ->
    (And (Or p.riteIsGround p.languageIsGround)
      (And (Or p.nationalityIsGround p.otherDeterminedReasonIsGround) p.personalBoundaryDefined))

theorem canon518_personal_parish_uses_rite_language_nationality_or_other_defined_reason
    (p : PersonalParishGroundsByCanon518) (h : PersonalParishCriteriaByCanon518 p)
    (established : And p.personalParishEstablished p.expedientInCircumstances) :
    And (Or p.riteIsGround p.languageIsGround)
      (And (Or p.nationalityIsGround p.otherDeterminedReasonIsGround) p.personalBoundaryDefined) := h established

theorem canon518_general_rule_includes_all_faithful_of_territory
    (p : ParishStatus) (h : ParishTerritoryByCanon518 p)
    (territorial : p.territorialAsRule) : p.includesFaithfulOfTerritory := h territorial



/-- Pastoral cover, Mass obligations, and registers preserve their distinct triggers. -/
structure ParishAbsenceAndRegisterRules where
  pastorAbsent : Prop
  diocesanBishopSetsCoverNorms : Prop
  priestWithNecessaryFacultiesCoversParish : Prop
  omittedPeopleMassCount : Nat
  omittedMassAppliedAsSoonAsPossible : Prop
  omittedMassCountApplied : Nat
  baptismalChurchOfSuiIurisRecorded : Prop
  transferToAnotherSuiIurisChurchRecorded : Prop
  confirmationRecorded : Prop
  marriageCanonicalStatusRecorded : Prop
  adoptionCanonicalStatusRecorded : Prop
  sacredOrderStatusRecorded : Prop
  perpetualProfessionRecorded : Prop
  annotationsTransferredToBaptismCertificate : Prop

def ParishCoverByCanon533p3 (r : ParishAbsenceAndRegisterRules) : Prop :=
  r.pastorAbsent -> (r.diocesanBishopSetsCoverNorms -> r.priestWithNecessaryFacultiesCoversParish)

def OmittedMassByCanon534p3 (r : ParishAbsenceAndRegisterRules) : Prop :=
  (r.omittedPeopleMassCount > 0) ->
    And (r.omittedPeopleMassCount = r.omittedMassCountApplied) r.omittedMassAppliedAsSoonAsPossible

def BaptismRegisterStatusByCanon535p2 (r : ParishAbsenceAndRegisterRules) : Prop :=
  And r.baptismalChurchOfSuiIurisRecorded
    (And r.transferToAnotherSuiIurisChurchRecorded
      (And r.confirmationRecorded
        (And r.marriageCanonicalStatusRecorded
          (And r.adoptionCanonicalStatusRecorded
            (And r.sacredOrderStatusRecorded
              (And r.perpetualProfessionRecorded r.annotationsTransferredToBaptismCertificate))))))

theorem canon533p3_bishop_provides_facultied_priest_during_pastor_absence
    (r : ParishAbsenceAndRegisterRules) (h : ParishCoverByCanon533p3 r)
    (absent : r.pastorAbsent) (norms : r.diocesanBishopSetsCoverNorms) :
    r.priestWithNecessaryFacultiesCoversParish := h absent norms

theorem canon534p3_omitted_people_masses_are_repaid_soon_in_equal_number
    (r : ParishAbsenceAndRegisterRules) (h : OmittedMassByCanon534p3 r)
    (omissions : r.omittedPeopleMassCount > 0) :
    And (r.omittedPeopleMassCount = r.omittedMassCountApplied) r.omittedMassAppliedAsSoonAsPossible := h omissions

theorem canon535p2_baptism_record_tracks_canonical_status_changes_and_certificate
    (r : ParishAbsenceAndRegisterRules) (h : BaptismRegisterStatusByCanon535p2 r) :
    And r.baptismalChurchOfSuiIurisRecorded
      (And r.transferToAnotherSuiIurisChurchRecorded
        (And r.confirmationRecorded
          (And r.marriageCanonicalStatusRecorded
            (And r.adoptionCanonicalStatusRecorded
              (And r.sacredOrderStatusRecorded
                (And r.perpetualProfessionRecorded r.annotationsTransferredToBaptismCertificate)))))) := h

structure ParishFinanceCouncilNorms where
  councilEstablishedInEveryParish : Prop
  universalLawApplies : Prop
  bishopIssuesSupplementaryNorms : Prop
  faithfulSelectedByThoseNorms : Prop
  faithfulAssistPastorInGoodsAdministration : Prop
  canon532RepresentationRulePreserved : Prop

def ParishFinanceCouncilByCanon537Exact (f : ParishFinanceCouncilNorms) : Prop :=
  And f.councilEstablishedInEveryParish
    (And f.universalLawApplies
      (And f.bishopIssuesSupplementaryNorms
        (And f.faithfulSelectedByThoseNorms
          (And f.faithfulAssistPastorInGoodsAdministration f.canon532RepresentationRulePreserved))))

theorem canon537_each_parish_has_norm_governed_finance_council_assisting_pastor
    (f : ParishFinanceCouncilNorms) (h : ParishFinanceCouncilByCanon537Exact f) :
    And f.councilEstablishedInEveryParish
      (And f.universalLawApplies
        (And f.bishopIssuesSupplementaryNorms
          (And f.faithfulSelectedByThoseNorms
            (And f.faithfulAssistPastorInGoodsAdministration f.canon532RepresentationRulePreserved)))) := h

structure PastorOfficeCessationRules where
  removedByBishopAccordingToLaw : Prop
  transferredByBishopAccordingToLaw : Prop
  pastorResignsForJustCause : Prop
  sameBishopAcceptsResignation : Prop
  appointedForDefiniteTerm : Prop
  particularLawAuthorizesTermUnderCanon522 : Prop
  definiteTermHasElapsed : Prop
  religiousOrSocietyPastor : Prop
  removedByCanon682p2Procedure : Prop

def PastorCessationByCanon538p1 (p : PastorOfficeCessationRules) : Prop :=
  Or (Or p.removedByBishopAccordingToLaw p.transferredByBishopAccordingToLaw)
    (Or (And p.pastorResignsForJustCause p.sameBishopAcceptsResignation)
      (And p.appointedForDefiniteTerm
        (And p.particularLawAuthorizesTermUnderCanon522 p.definiteTermHasElapsed)))

def ReligiousPastorRemovalByCanon538p2 (p : PastorOfficeCessationRules) : Prop :=
  p.religiousOrSocietyPastor -> p.removedByCanon682p2Procedure

theorem canon538p1_pastor_office_ends_by_lawful_removal_transfer_resignation_or_term
    (p : PastorOfficeCessationRules) (h : PastorCessationByCanon538p1 p) :
    Or (Or p.removedByBishopAccordingToLaw p.transferredByBishopAccordingToLaw)
      (Or (And p.pastorResignsForJustCause p.sameBishopAcceptsResignation)
        (And p.appointedForDefiniteTerm
          (And p.particularLawAuthorizesTermUnderCanon522 p.definiteTermHasElapsed))) := h

theorem canon538p2_religious_or_society_pastor_removal_follows_canon682p2
    (p : PastorOfficeCessationRules) (h : ReligiousPastorRemovalByCanon538p2 p)
    (religious : p.religiousOrSocietyPastor) : p.removedByCanon682p2Procedure := h religious

/-- Additional powers, duties, residence, and continuity of in-solidum parish care. -/
structure SolidumCareAdditionalRules where
  priestsEntrustedInSolidum : Prop
  appointedAccordingToCanons522And524 : Prop
  careBeginsOnlyAtPossession : Prop
  moderatorPlacedInPossessionUnderCanon527p2 : Prop
  otherPriestsMakeProfessionOfFaith : Prop
  everyPriestFulfillsPastorTasksByCommonArrangement : Prop
  marriageAssistanceFacultyEachPriest : Prop
  legalDispensingPowerEachPriest : Prop
  exerciseDirectedByModerator : Prop
  groupMembersResideInParish : Prop
  commonCounselSetsPeopleMassPlan : Prop
  oneGroupPriestCelebratesPeopleMass : Prop
  moderatorOrGroupPriestCeasesOrBecomesIncapable : Prop
  parishOrParishesRemainOccupied : Prop
  bishopAppointsNewModerator : Prop
  seniorByAppointmentActsUntilReplacement : Prop

def SolidumAppointmentAndPossessionByCanon542 (c : SolidumCareAdditionalRules) : Prop :=
  And c.appointedAccordingToCanons522And524
    (And c.careBeginsOnlyAtPossession
      (And c.moderatorPlacedInPossessionUnderCanon527p2 c.otherPriestsMakeProfessionOfFaith))

def SolidumMemberFunctionsByCanon543p1 (c : SolidumCareAdditionalRules) : Prop :=
  And c.everyPriestFulfillsPastorTasksByCommonArrangement
    (And c.marriageAssistanceFacultyEachPriest
      (And c.legalDispensingPowerEachPriest c.exerciseDirectedByModerator))

def SolidumResidenceAndMassByCanon543p2 (c : SolidumCareAdditionalRules) : Prop :=
  And c.groupMembersResideInParish
    (And c.commonCounselSetsPeopleMassPlan c.oneGroupPriestCelebratesPeopleMass)

def SolidumContinuityByCanon544 (c : SolidumCareAdditionalRules) : Prop :=
  c.moderatorOrGroupPriestCeasesOrBecomesIncapable ->
    And c.parishOrParishesRemainOccupied
      (And c.bishopAppointsNewModerator c.seniorByAppointmentActsUntilReplacement)

theorem canon542_solidum_moderator_and_colleagues_take_care_only_after_possession
    (c : SolidumCareAdditionalRules) (h : SolidumAppointmentAndPossessionByCanon542 c) :
    And c.appointedAccordingToCanons522And524
      (And c.careBeginsOnlyAtPossession
        (And c.moderatorPlacedInPossessionUnderCanon527p2 c.otherPriestsMakeProfessionOfFaith)) := h

theorem canon543p1_group_priests_share_pastor_tasks_and_moderator_directs_faculties
    (c : SolidumCareAdditionalRules) (h : SolidumMemberFunctionsByCanon543p1 c) :
    And c.everyPriestFulfillsPastorTasksByCommonArrangement
      (And c.marriageAssistanceFacultyEachPriest
        (And c.legalDispensingPowerEachPriest c.exerciseDirectedByModerator)) := h

theorem canon543p2_group_resides_and_assigns_one_people_mass_by_common_counsel
    (c : SolidumCareAdditionalRules) (h : SolidumResidenceAndMassByCanon543p2 c) :
    And c.groupMembersResideInParish
      (And c.commonCounselSetsPeopleMassPlan c.oneGroupPriestCelebratesPeopleMass) := h

theorem canon544_parishes_remain_nonvacant_and_senior_priest_covers_moderator_gap
    (c : SolidumCareAdditionalRules) (h : SolidumContinuityByCanon544 c)
    (event : c.moderatorOrGroupPriestCeasesOrBecomesIncapable) :
    And c.parishOrParishesRemainOccupied
      (And c.bishopAppointsNewModerator c.seniorByAppointmentActsUntilReplacement) := h event

/-- Rights and duties of a parochial vicar are not identical with the pastor's Mass duty. -/
structure ParochialVicarSupplement where
  canonsAndDiocesanStatutesDefineRightsDuties : Prop
  bishopLetterDefinesRightsDuties : Prop
  pastorMandateSpecifiesRightsDuties : Prop
  bishopLetterExpressException : Prop
  vicarAssistsEntireParochialMinistry : Prop
  applicationOfMassForPeopleExcluded : Prop
  pastorNeedsSubstitute : Prop
  lawfulSubstitution : Prop
  vicarResidesInOneServedParish : Prop
  justCauseForAlternativeResidence : Prop
  localOrdinaryPermitsAlternative : Prop
  commonPriestHouseResidence : Prop
  pastoralWorkNotHarmed : Prop
  ordinaryFostersCommonLifeWherePossible : Prop
  commonLifeWithPastor : Prop
  vacationRightEqualsPastor : Prop
  offeringsFollowCanon531 : Prop

def VicarRightsAndDutiesByCanon548p1 (v : ParochialVicarSupplement) : Prop :=
  And v.canonsAndDiocesanStatutesDefineRightsDuties
    (And v.bishopLetterDefinesRightsDuties v.pastorMandateSpecifiesRightsDuties)

def VicarAssistanceByCanon548p2 (v : ParochialVicarSupplement) : Prop :=
  Not v.bishopLetterExpressException ->
    And v.vicarAssistsEntireParochialMinistry
      (And v.applicationOfMassForPeopleExcluded (v.pastorNeedsSubstitute -> v.lawfulSubstitution))

def VicarResidenceSupplementByCanon550p1 (v : ParochialVicarSupplement) : Prop :=
  v.vicarResidesInOneServedParish ->
    ((And v.justCauseForAlternativeResidence v.localOrdinaryPermitsAlternative) ->
      (And (v.commonPriestHouseResidence -> v.localOrdinaryPermitsAlternative) v.pastoralWorkNotHarmed))

def VicarCommonLifeSupplementByCanon550p2 (v : ParochialVicarSupplement) : Prop :=
  v.ordinaryFostersCommonLifeWherePossible -> v.commonLifeWithPastor

def VicarVacationSupplementByCanon550p3 (v : ParochialVicarSupplement) : Prop :=
  v.vacationRightEqualsPastor

def VicarOfferingsSupplementByCanon551 (v : ParochialVicarSupplement) : Prop :=
  v.offeringsFollowCanon531

theorem canon548p1_vicar_rights_and_duties_are_set_by_law_bishop_letter_and_pastor_mandate
    (v : ParochialVicarSupplement) (h : VicarRightsAndDutiesByCanon548p1 v) :
    And v.canonsAndDiocesanStatutesDefineRightsDuties
      (And v.bishopLetterDefinesRightsDuties v.pastorMandateSpecifiesRightsDuties) := h

theorem canon548p2_vicar_assists_all_ministry_except_people_mass_and_substitutes_when_lawful
    (v : ParochialVicarSupplement) (h : VicarAssistanceByCanon548p2 v)
    (noExpressException : Not v.bishopLetterExpressException) :
    And v.vicarAssistsEntireParochialMinistry
      (And v.applicationOfMassForPeopleExcluded (v.pastorNeedsSubstitute -> v.lawfulSubstitution)) := h noExpressException

theorem canon550p1_vicar_residence_exception_requires_cause_permission_and_no_harm
    (v : ParochialVicarSupplement) (h : VicarResidenceSupplementByCanon550p1 v)
    (resides : v.vicarResidesInOneServedParish)
    (exception : And v.justCauseForAlternativeResidence v.localOrdinaryPermitsAlternative) :
    And (v.commonPriestHouseResidence -> v.localOrdinaryPermitsAlternative) v.pastoralWorkNotHarmed := h resides exception

theorem canon550p2_ordinary_fosters_common_life_between_pastor_and_vicar_where_possible
    (v : ParochialVicarSupplement) (h : VicarCommonLifeSupplementByCanon550p2 v)
    (fostered : v.ordinaryFostersCommonLifeWherePossible) : v.commonLifeWithPastor := h fostered

theorem canon550p3_vicar_has_pastors_vacation_right
    (v : ParochialVicarSupplement) (h : VicarVacationSupplementByCanon550p3 v) :
    v.vacationRightEqualsPastor := h

theorem canon551_vicar_offerings_follow_canon531
    (v : ParochialVicarSupplement) (h : VicarOfferingsSupplementByCanon551 v) :
    v.offeringsFollowCanon531 := h

end CanonLaw.Stage4.ParochialMinistry
