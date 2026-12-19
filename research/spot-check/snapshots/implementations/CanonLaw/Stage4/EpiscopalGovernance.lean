import CanonLaw.Stage4.ParticularChurches
import CanonLaw.Stage4.Offices
import CanonLaw.Stage4.Governance

/-! Book II, cc.381-430. Models diocesan governance, office possession,
territorial limits, episcopal residence, succession, and the temporary
governance of a vacant see. -/
namespace CanonLaw.Stage4.EpiscopalGovernance

structure DiocesanPower where
  diocesanBishop : Prop
  ordinaryPower : Prop
  properPower : Prop
  immediatePower : Prop
  pastoralFunctionRequiresPower : Prop
  legislativePower : Prop
  executivePower : Prop
  judicialPower : Prop
  bishopExercisesLegislativePersonally : Prop
  executiveByVicarOrPersonally : Prop
  judicialByTribunalOrPersonally : Prop
  representsDioceseInJuridicAffairs : Prop
  pontificalFunctionOutsideDiocese : Prop
  expressOrPresumedPermission : Prop

def PastoralPowerByCanon381p1 (c : DiocesanPower) : Prop :=
  c.diocesanBishop → (c.ordinaryPower ∧ c.properPower ∧ c.immediatePower)

def PowerKindsByCanon391p1 (c : DiocesanPower) : Prop :=
  c.diocesanBishop → (c.legislativePower ∧ c.executivePower ∧ c.judicialPower)

def PowerExerciseByCanon391p2 (c : DiocesanPower) : Prop :=
  c.bishopExercisesLegislativePersonally ∧ c.executiveByVicarOrPersonally ∧
    c.judicialByTribunalOrPersonally

def RepresentationByCanon393 (c : DiocesanPower) : Prop :=
  c.representsDioceseInJuridicAffairs

def OutsidePontificalsByCanon390 (c : DiocesanPower) : Prop :=
  c.pontificalFunctionOutsideDiocese → c.expressOrPresumedPermission

theorem diocesan_pastoral_function_has_ordinary_proper_immediate_power
    (c : DiocesanPower) (h : PastoralPowerByCanon381p1 c) (bishop : c.diocesanBishop) :
    c.ordinaryPower ∧ c.properPower ∧ c.immediatePower := h bishop

theorem canon391p2_legislative_personal_executive_and_judicial_routes
    (c : DiocesanPower) (h : PowerExerciseByCanon391p2 c) :
    And c.bishopExercisesLegislativePersonally
      (And c.executiveByVicarOrPersonally c.judicialByTribunalOrPersonally) := h

theorem diocesan_governance_uses_legislative_executive_and_judicial_power
    (c : DiocesanPower) (h : PowerKindsByCanon391p1 c) (bishop : c.diocesanBishop) :
    c.legislativePower ∧ c.executivePower ∧ c.judicialPower := h bishop

theorem canon391p2_bishop_exercises_legislative_executive_and_judicial_power_by_lawful_routes
    (c : DiocesanPower) (h : PowerExerciseByCanon391p2 c) :
    c.bishopExercisesLegislativePersonally ∧ c.executiveByVicarOrPersonally ∧
      c.judicialByTribunalOrPersonally := h

theorem bishop_represents_diocese_in_juridic_affairs
    (c : DiocesanPower) (h : RepresentationByCanon393 c) :
    c.representsDioceseInJuridicAffairs := h

theorem pontifical_functions_outside_diocese_require_permission
    (c : DiocesanPower) (h : OutsidePontificalsByCanon390 c)
    (outside : c.pontificalFunctionOutsideDiocese) : c.expressOrPresumedPermission := h outside

structure OfficePossession where
  promotedToDiocesanSee : Prop
  canonicalPossessionTaken : Prop
  exercisesOffice : Prop
  legitimateImpediment : Prop
  apostolicLetterShownInDiocese : Prop
  chapterOfCanonsReceivesLetter : Prop
  possessionWithinThreeMonths : Prop
  bishopAlreadyConsecrated : Prop
  possessionWithinTwoMonths : Prop
  possessionWithinFourMonths : Prop
  liturgicalActRecommended : Prop

def NoExerciseBeforePossessionByCanon382p1 (c : OfficePossession) : Prop :=
  ¬ (c.promotedToDiocesanSee ∧ ¬ c.canonicalPossessionTaken ∧ c.exercisesOffice)

def PossessionDeadlineByCanon382p2 (c : OfficePossession) : Prop :=
  (c.promotedToDiocesanSee ∧ ¬ c.legitimateImpediment) →
    ((c.bishopAlreadyConsecrated → c.possessionWithinTwoMonths) ∧
      (¬ c.bishopAlreadyConsecrated → c.possessionWithinFourMonths))

def PossessionActByCanon382p3 (c : OfficePossession) : Prop :=
  c.apostolicLetterShownInDiocese ∧ c.chapterOfCanonsReceivesLetter → c.canonicalPossessionTaken

def PossessionLiturgicalRecommendationByCanon382p4 (c : OfficePossession) : Prop :=
  c.liturgicalActRecommended

theorem promoted_bishop_cannot_exercise_before_canonical_possession
    (c : OfficePossession) (h : NoExerciseBeforePossessionByCanon382p1 c)
    (promoted : c.promotedToDiocesanSee) (notPossessed : ¬ c.canonicalPossessionTaken) :
    ¬ c.exercisesOffice := by
  intro exercises
  exact h ⟨promoted, notPossessed, exercises⟩

theorem possession_is_effected_by_presentation_and_chapter_receipt
    (c : OfficePossession) (h : PossessionActByCanon382p3 c)
    (letter : c.apostolicLetterShownInDiocese) (received : c.chapterOfCanonsReceivesLetter) :
    c.canonicalPossessionTaken := h ⟨letter, received⟩

theorem canon382p2_possession_deadline_depends_on_prior_consecration
    (c : OfficePossession) (h : PossessionDeadlineByCanon382p2 c)
    (promoted : c.promotedToDiocesanSee) (unimpeded : ¬ c.legitimateImpediment) :
    (c.bishopAlreadyConsecrated → c.possessionWithinTwoMonths) ∧
      (¬ c.bishopAlreadyConsecrated → c.possessionWithinFourMonths) := h ⟨promoted, unimpeded⟩

theorem canon382p4_liturgical_possession_act_is_recommended
    (c : OfficePossession) (h : PossessionLiturgicalRecommendationByCanon382p4 c) :
    c.liturgicalActRecommended := h

structure EpiscopalResidence where
  diocesanBishop : Prop
  residesInDiocese : Prop
  legitimateAbsence : Prop
  absentMoreThanSixMonths : Prop
  metropolitanInformsApostolicSee : Prop
  solemnDays : Prop
  absentOnSolemnDays : Prop
  graveCause : Prop
  apostolicSeePermission : Prop
  annualVisitEntireDioceseInFiveYears : Prop

def ResidenceByCanon395p1 (c : EpiscopalResidence) : Prop :=
  c.diocesanBishop → c.residesInDiocese

def LongAbsenceNoticeByCanon395p4 (c : EpiscopalResidence) : Prop :=
  (c.absentMoreThanSixMonths ∧ ¬ c.legitimateAbsence) → c.metropolitanInformsApostolicSee

def SolemnAbsenceByCanon395p3 (c : EpiscopalResidence) : Prop :=
  (c.solemnDays ∧ c.absentOnSolemnDays) → (c.graveCause ∧ c.apostolicSeePermission)

theorem diocesan_bishop_observes_residence_obligation
    (c : EpiscopalResidence) (h : ResidenceByCanon395p1 c) (bishop : c.diocesanBishop) :
    c.residesInDiocese := h bishop

theorem prolonged_illegitimate_absence_is_reported_to_apostolic_see
    (c : EpiscopalResidence) (h : LongAbsenceNoticeByCanon395p4 c)
    (duration : c.absentMoreThanSixMonths) (illegitimate : ¬ c.legitimateAbsence) :
    c.metropolitanInformsApostolicSee := h ⟨duration, illegitimate⟩

theorem canon395p3_sacred_day_absence_requires_grave_cause_and_see_permission
    (c : EpiscopalResidence) (h : SolemnAbsenceByCanon395p3 c)
    (day : c.solemnDays) (absent : c.absentOnSolemnDays) :
    c.graveCause ∧ c.apostolicSeePermission := h ⟨day, absent⟩

structure EpiscopalResignation where
  diocesanBishop : Prop
  ageAtLeastSeventyFive : Prop
  diminishedCapacityByIllHealthOrGraveCause : Prop
  requestedToSubmitResignationToPontiff : Prop
  resignationAccepted : Prop
  emeritusTitle : Prop
  decentRetirementSupport : Prop
  bishopsConferenceEnsuresSuitableSupport : Prop
  servedDiocesePrimarySupportObligation : Prop

def AgeResignationRequestByCanon401p1 (c : EpiscopalResignation) : Prop :=
  (c.diocesanBishop ∧ c.ageAtLeastSeventyFive) → c.requestedToSubmitResignationToPontiff

def IncapacityResignationRequestByCanon401p2 (c : EpiscopalResignation) : Prop :=
  (c.diocesanBishop ∧ c.diminishedCapacityByIllHealthOrGraveCause) →
    c.requestedToSubmitResignationToPontiff

def EmeritusByCanon402p1 (c : EpiscopalResignation) : Prop :=
  c.resignationAccepted → c.emeritusTitle

def RetiredBishopSupportByCanon402p2 (c : EpiscopalResignation) : Prop :=
  c.bishopsConferenceEnsuresSuitableSupport ∧ c.servedDiocesePrimarySupportObligation ∧ c.decentRetirementSupport

theorem age_seventy_five_triggers_request_to_submit_resignation
    (c : EpiscopalResignation) (h : AgeResignationRequestByCanon401p1 c)
    (bishop : c.diocesanBishop) (age : c.ageAtLeastSeventyFive) :
    c.requestedToSubmitResignationToPontiff := h ⟨bishop, age⟩

theorem accepted_resignation_retains_emeritus_title
    (c : EpiscopalResignation) (h : EmeritusByCanon402p1 c)
    (accepted : c.resignationAccepted) : c.emeritusTitle := h accepted

theorem canon401p2_health_or_grave_cause_prompts_resignation_request
    (c : EpiscopalResignation) (h : IncapacityResignationRequestByCanon401p2 c)
    (bishop : c.diocesanBishop) (cause : c.diminishedCapacityByIllHealthOrGraveCause) :
    c.requestedToSubmitResignationToPontiff := h ⟨bishop, cause⟩

theorem canon402p2_conference_secures_decent_retirement_with_diocesan_priority
    (c : EpiscopalResignation) (h : RetiredBishopSupportByCanon402p2 c) :
    c.bishopsConferenceEnsuresSuitableSupport ∧ c.servedDiocesePrimarySupportObligation ∧ c.decentRetirementSupport := h

structure CoadjutorSuccession where
  coadjutorAppointed : Prop
  seeVacant : Prop
  coadjutorTakesPossession : Prop
  becomesDiocesanBishop : Prop
  apostolicLetterShown : Prop
  diocesanChapterReceives : Prop

def CoadjutorPossessionByCanon404p1 (c : CoadjutorSuccession) : Prop :=
  (c.apostolicLetterShown ∧ c.diocesanChapterReceives) → c.coadjutorTakesPossession

def AutomaticSuccessionByCanon409p1 (c : CoadjutorSuccession) : Prop :=
  (c.coadjutorAppointed ∧ c.seeVacant ∧ c.coadjutorTakesPossession) → c.becomesDiocesanBishop

theorem coadjutor_succession_requires_vacancy_and_possession
    (c : CoadjutorSuccession) (h : AutomaticSuccessionByCanon409p1 c)
    (appointed : c.coadjutorAppointed) (vacant : c.seeVacant)
    (possessed : c.coadjutorTakesPossession) : c.becomesDiocesanBishop :=
  h ⟨appointed, vacant, possessed⟩

inductive VacancyCause where
  | death | resignationAccepted | transfer | privationNotified
  deriving DecidableEq, Repr

structure VacantSeeAdministration where
  cause : VacancyCause
  seeVacant : Prop
  vicarActs : Prop
  certainNoticeOfBishopDeath : Prop
  vicarActsHaveForce : Prop
  coadjutorAvailable : Prop
  temporaryFinanceOfficerElected : Prop
  interimRulerHasVicarGeneralPower : Prop
  auxiliaryAvailable : Prop
  collegeOfConsultorsActs : Prop
  administratorElectedWithinEightDays : Prop
  oneAdministratorOnly : Prop
  administratorAlsoFinanceOfficer : Prop
  minimumAgeThirtyFive : Prop
  priest : Prop
  suitableInDoctrineAndPrudence : Prop
  administratorAcceptedElection : Prop
  administratorHasLawfulPower : Prop
  nothingAltered : Prop
  harmfulActAvoided : Prop
  newBishopTakesPossession : Prop
  administratorFunctionCeased : Prop
  administratorRemovalOccurs : Prop
  holySeeRemovesAdministrator : Prop
  auxiliaryPreservesOnlyFormerVicarPower : Prop
  competentAuthorityProvidedOtherwise : Prop
  administratorAuthority : Prop
  auxiliaryExercisesUnderAdministrator : Prop
  seeImpedimentCauseEnumerated : Prop
  bishopCannotPastorallyGovernInPerson : Prop
  cannotCommunicateEvenByLetter : Prop
  listOfInterimGovernorsExists : Prop
  coadjutorImpeded : Prop
  listNamesNextEligiblePerson : Prop
  listCommunicatedToMetropolitan : Prop
  listRenewedEveryThreeYears : Prop
  listKeptSecretByChancellor : Prop
  consultorsSelectInterimPriest : Prop
  interimGovernorNotifiesHolySeePromptly : Prop
  interimPowerAndDutiesEqualAdministrator : Prop
  metropolitanMustSeekHolySeeProvision : Prop
  penalProhibitionConcernsMetropolitan : Prop
  seniorSuffraganMustSeekHolySeeProvision : Prop
  penalProhibitionOfBishopFunction : Prop
  deputyDesignationTimeElapsed : Prop
  administratorDesignationDevolvesToMetropolitan : Prop
  metropolitanAndSeeSuffraganBothVacant : Prop
  administratorDesignationDevolvesToSeniorSuffragan : Prop
  apostolicSeeInformedOfBishopDeath : Prop
  apostolicSeeInformedOfAdministratorElection : Prop
  electionByApplicableCanons165To178 : Prop
  administratorAgeAndDoctrineConditionsNeglected : Prop
  metropolitanAscertainsFactsAndDesignates : Prop
  invalidElectionActsAreNullByLaw : Prop
  administratorPowerExceptedByNatureOrLaw : Prop
  administratorResidesInDiocese : Prop
  administratorAppliesMassForPeople : Prop
  coadjutorOrAuxiliaryAbsentOrImpeded : Prop
  designatedProVicarOrProPrefect : Prop
  proVicarOnlyForVacancyPurpose : Prop
  appointmentMadeAfterPossession : Prop
  transferNoticeCertain : Prop
  newDiocesePossessionWithinTwoMonths : Prop
  oldDioceseVacantAtNewPossession : Prop
  transferredBishopHasAdministratorPower : Prop
  transferredBishopHasAdministratorDuties : Prop
  vicarPowerCeased : Prop
  transferredBishopReceivesFullRemuneration : Prop
  interimGovernanceConvokesConsultorsWithoutDelay : Prop

def SeeVacancyByCanon416 (c : VacantSeeAdministration) : Prop :=
  c.cause = .death ∨ c.cause = .resignationAccepted ∨ c.cause = .transfer ∨
    c.cause = .privationNotified

def VicarContinuityByCanon417 (c : VacantSeeAdministration) : Prop :=
  (c.vicarActs ∧ ¬ c.certainNoticeOfBishopDeath) → c.vicarActsHaveForce

def InterimGovernanceByCanon419 (c : VacantSeeAdministration) : Prop :=
  c.seeVacant → (c.coadjutorAvailable ∨ c.auxiliaryAvailable ∨ c.collegeOfConsultorsActs)

def AdministratorElectionByCanon421 (c : VacantSeeAdministration) : Prop :=
  c.seeVacant → c.administratorElectedWithinEightDays

def AdministratorUniquenessByCanon423p1 (c : VacantSeeAdministration) : Prop :=
  c.oneAdministratorOnly

def AdministratorFinanceSeparationByCanon423p2 (c : VacantSeeAdministration) : Prop :=
  c.administratorAlsoFinanceOfficer -> c.temporaryFinanceOfficerElected

def AdministratorSuitabilityByCanon425p2 (c : VacantSeeAdministration) : Prop :=
  And c.priest c.suitableInDoctrineAndPrudence

def AdministratorEligibilityByCanon425 (c : VacantSeeAdministration) : Prop :=
  c.priest ∧ c.minimumAgeThirtyFive ∧ c.suitableInDoctrineAndPrudence

def AdministratorPowerByCanon427p2 (c : VacantSeeAdministration) : Prop :=
  c.administratorAcceptedElection → c.administratorHasLawfulPower

def CaretakerPowerByCanon426 (c : VacantSeeAdministration) : Prop :=
  c.interimRulerHasVicarGeneralPower

def CaretakerRestraintByCanon428 (c : VacantSeeAdministration) : Prop :=
  c.seeVacant → (c.nothingAltered ∧ c.harmfulActAvoided)

def AdministratorCessationByCanon430p1 (c : VacantSeeAdministration) : Prop :=
  c.newBishopTakesPossession → c.administratorFunctionCeased

def AdministratorRemovalByCanon430p2 (c : VacantSeeAdministration) : Prop :=
  c.administratorRemovalOccurs → c.holySeeRemovesAdministrator

def AuxiliaryContinuityByCanon409p2 (c : VacantSeeAdministration) : Prop :=
  And c.auxiliaryPreservesOnlyFormerVicarPower
    (c.auxiliaryExercisesUnderAdministrator -> c.administratorAuthority)

def SeeImpedimentByCanon412 (c : VacantSeeAdministration) : Prop :=
  And c.seeImpedimentCauseEnumerated
    (And c.bishopCannotPastorallyGovernInPerson c.cannotCommunicateEvenByLetter)

def ImpededGovernanceByCanon413p1 (c : VacantSeeAdministration) : Prop :=
  And c.listOfInterimGovernorsExists
    (And c.listNamesNextEligiblePerson
      (And c.listCommunicatedToMetropolitan
        (And c.listRenewedEveryThreeYears c.listKeptSecretByChancellor)))

def ImpededGovernanceFallbackByCanon413p2 (c : VacantSeeAdministration) : Prop :=
  (Or (Not c.coadjutorAvailable) c.coadjutorImpeded) ->
    (Not c.listOfInterimGovernorsExists -> c.consultorsSelectInterimPriest)

def ImpededGovernorNoticeByCanon413p3 (c : VacantSeeAdministration) : Prop :=
  c.interimGovernorNotifiesHolySeePromptly

def InterimAdministratorLawByCanon414 (c : VacantSeeAdministration) : Prop :=
  c.interimPowerAndDutiesEqualAdministrator

def PenalImpedimentByCanon415 (c : VacantSeeAdministration) : Prop :=
  c.penalProhibitionOfBishopFunction ->
    (c.penalProhibitionConcernsMetropolitan -> c.seniorSuffraganMustSeekHolySeeProvision)

def AdministratorFallbackByCanon421p2 (c : VacantSeeAdministration) : Prop :=
  c.deputyDesignationTimeElapsed ->
    (c.administratorDesignationDevolvesToMetropolitan ->
      (c.metropolitanAndSeeSuffraganBothVacant -> c.administratorDesignationDevolvesToSeniorSuffragan))

def NoticeByCanon422 (c : VacantSeeAdministration) : Prop :=
  And c.apostolicSeeInformedOfBishopDeath c.apostolicSeeInformedOfAdministratorElection

def AdministratorElectionNormsByCanon424 (c : VacantSeeAdministration) : Prop :=
  c.electionByApplicableCanons165To178

def InvalidAdministratorRemedyByCanon425p3 (c : VacantSeeAdministration) : Prop :=
  c.administratorAgeAndDoctrineConditionsNeglected ->
    (c.metropolitanAscertainsFactsAndDesignates -> c.invalidElectionActsAreNullByLaw)

def AdministratorPowerLimitsByCanon427p1 (c : VacantSeeAdministration) : Prop :=
  c.administratorPowerExceptedByNatureOrLaw

def ProVicarVacancyByCanon420 (c : VacantSeeAdministration) : Prop :=
  c.seeVacant -> And c.designatedProVicarOrProPrefect
    (And c.proVicarOnlyForVacancyPurpose c.appointmentMadeAfterPossession)

def InterimGovernanceSummonsByCanon419 (c : VacantSeeAdministration) : Prop :=
  c.interimGovernanceConvokesConsultorsWithoutDelay

def AdministratorResidenceAndMassByCanon429 (c : VacantSeeAdministration) : Prop :=
  And c.administratorResidesInDiocese c.administratorAppliesMassForPeople

def TransferPossessionByCanon418p1 (c : VacantSeeAdministration) : Prop :=
  c.transferNoticeCertain -> And c.newDiocesePossessionWithinTwoMonths c.oldDioceseVacantAtNewPossession

def TransferInterimStatusByCanon418p2i1 (c : VacantSeeAdministration) : Prop :=
  And c.transferredBishopHasAdministratorPower
    (And c.transferredBishopHasAdministratorDuties c.vicarPowerCeased)

def TransferRemunerationByCanon418p2i2 (c : VacantSeeAdministration) : Prop :=
  c.transferredBishopReceivesFullRemuneration

theorem canon423p1_single_administrator_is_required_for_valid_election
    (c : VacantSeeAdministration) (h : AdministratorUniquenessByCanon423p1 c) :
    c.oneAdministratorOnly := h

theorem canon423p2_finance_officer_cannot_concurrently_be_administrator
    (c : VacantSeeAdministration) (h : AdministratorFinanceSeparationByCanon423p2 c)
    (financeOfficerElected : c.administratorAlsoFinanceOfficer) :
    c.temporaryFinanceOfficerElected := h financeOfficerElected

theorem canon425p2_administrator_is_priest_outstanding_in_doctrine_and_prudence
    (c : VacantSeeAdministration) (h : AdministratorSuitabilityByCanon425p2 c) :
    And c.priest c.suitableInDoctrineAndPrudence := h

theorem canon426_pre_administrator_governor_has_vicar_general_power
    (c : VacantSeeAdministration) (h : CaretakerPowerByCanon426 c) :
    c.interimRulerHasVicarGeneralPower := h

theorem canon409p2_auxiliary_keeps_only_former_vicar_power_under_administrator
    (c : VacantSeeAdministration) (h : AuxiliaryContinuityByCanon409p2 c) :
    And c.auxiliaryPreservesOnlyFormerVicarPower
      (c.auxiliaryExercisesUnderAdministrator -> c.administratorAuthority) := h

theorem canon412_impeded_see_requires_canonical_cause_and_inability_even_to_write
    (c : VacantSeeAdministration) (h : SeeImpedimentByCanon412 c) :
    And c.seeImpedimentCauseEnumerated
      (And c.bishopCannotPastorallyGovernInPerson c.cannotCommunicateEvenByLetter) := h

theorem canon413p1_interim_governance_list_is_ordered_communicated_renewed_and_secret
    (c : VacantSeeAdministration) (h : ImpededGovernanceByCanon413p1 c)
    : And c.listOfInterimGovernorsExists
      (And c.listNamesNextEligiblePerson
        (And c.listCommunicatedToMetropolitan (And c.listRenewedEveryThreeYears c.listKeptSecretByChancellor))) := h

theorem canon413p2_without_coadjutor_or_list_consultors_choose_priest
    (c : VacantSeeAdministration) (h : ImpededGovernanceFallbackByCanon413p2 c)
    (noCoadjutor : Or (Not c.coadjutorAvailable) c.coadjutorImpeded)
    (noList : Not c.listOfInterimGovernorsExists) : c.consultorsSelectInterimPriest := h noCoadjutor noList

theorem canon413p3_interim_governor_promptly_notifies_holy_see
    (c : VacantSeeAdministration) (h : ImpededGovernorNoticeByCanon413p3 c) :
    c.interimGovernorNotifiesHolySeePromptly := h

theorem canon414_interim_pastoral_governor_has_administrator_power_and_duties
    (c : VacantSeeAdministration) (h : InterimAdministratorLawByCanon414 c) :
    c.interimPowerAndDutiesEqualAdministrator := h

theorem canon415_penal_bar_to_bishop_function_is_referred_to_holy_see
    (c : VacantSeeAdministration) (h : PenalImpedimentByCanon415 c)
    (penalty : c.penalProhibitionOfBishopFunction)
    (concernsMetropolitan : c.penalProhibitionConcernsMetropolitan) :
    c.seniorSuffraganMustSeekHolySeeProvision := h penalty concernsMetropolitan

theorem canon419_interim_governor_convokes_consultors_without_delay
    (c : VacantSeeAdministration) (h : InterimGovernanceSummonsByCanon419 c) :
    c.interimGovernanceConvokesConsultorsWithoutDelay := h

theorem canon420_vicar_or_prefect_designates_limited_pro_vicar_for_vacancy
    (c : VacantSeeAdministration) (h : ProVicarVacancyByCanon420 c)
    (vacant : c.seeVacant) : And c.designatedProVicarOrProPrefect
      (And c.proVicarOnlyForVacancyPurpose c.appointmentMadeAfterPossession) := h vacant

theorem canon421p2_missed_election_deadline_devolves_designation
    (c : VacantSeeAdministration) (h : AdministratorFallbackByCanon421p2 c)
    (elapsed : c.deputyDesignationTimeElapsed)
    (metropolitanRoute : c.administratorDesignationDevolvesToMetropolitan)
    (bothVacant : c.metropolitanAndSeeSuffraganBothVacant) :
    c.administratorDesignationDevolvesToSeniorSuffragan := h elapsed metropolitanRoute bothVacant

theorem canon422_death_and_election_are_reported_to_apostolic_see
    (c : VacantSeeAdministration) (h : NoticeByCanon422 c) :
    And c.apostolicSeeInformedOfBishopDeath c.apostolicSeeInformedOfAdministratorElection := h

theorem canon424_administrator_election_uses_canons_165_through_178
    (c : VacantSeeAdministration) (h : AdministratorElectionNormsByCanon424 c) :
    c.electionByApplicableCanons165To178 := h

theorem canon425p3_invalid_candidate_conditions_cause_designation_and_null_acts
    (c : VacantSeeAdministration) (h : InvalidAdministratorRemedyByCanon425p3 c)
    (neglected : c.administratorAgeAndDoctrineConditionsNeglected)
    (verifiedAndDesignated : c.metropolitanAscertainsFactsAndDesignates) :
    c.invalidElectionActsAreNullByLaw := h neglected verifiedAndDesignated

theorem canon427p1_administrator_power_excludes_natural_and_legal_exceptions
    (c : VacantSeeAdministration) (h : AdministratorPowerLimitsByCanon427p1 c) :
    c.administratorPowerExceptedByNatureOrLaw := h

theorem canon429_administrator_resides_and_applies_mass_for_people
    (c : VacantSeeAdministration) (h : AdministratorResidenceAndMassByCanon429 c) :
    And c.administratorResidesInDiocese c.administratorAppliesMassForPeople := h

theorem canon418p1_transferred_bishop_takes_new_see_within_two_months_and_old_see_vacates
    (c : VacantSeeAdministration) (h : TransferPossessionByCanon418p1 c)
    (notice : c.transferNoticeCertain) :
    And c.newDiocesePossessionWithinTwoMonths c.oldDioceseVacantAtNewPossession := h notice

theorem canon418p2i1_transferred_bishop_has_administrator_status_and_vicar_power_ends
    (c : VacantSeeAdministration) (h : TransferInterimStatusByCanon418p2i1 c) :
    And c.transferredBishopHasAdministratorPower
      (And c.transferredBishopHasAdministratorDuties c.vicarPowerCeased) := h

theorem canon418p2i2_transferred_bishop_receives_entire_office_remuneration
    (c : VacantSeeAdministration) (h : TransferRemunerationByCanon418p2i2 c) :
    c.transferredBishopReceivesFullRemuneration := h

theorem see_vacancy_is_limited_to_listed_legal_causes
    (c : VacantSeeAdministration) (h : SeeVacancyByCanon416 c) :
    c.cause = .death ∨ c.cause = .resignationAccepted ∨ c.cause = .transfer ∨
      c.cause = .privationNotified := h

theorem vicar_acts_remain_effective_before_certain_notice
    (c : VacantSeeAdministration) (h : VicarContinuityByCanon417 c)
    (acts : c.vicarActs) (noNotice : ¬ c.certainNoticeOfBishopDeath) :
    c.vicarActsHaveForce := h ⟨acts, noNotice⟩

theorem diocesan_administrator_election_has_eight_day_deadline
    (c : VacantSeeAdministration) (h : AdministratorElectionByCanon421 c)
    (vacant : c.seeVacant) : c.administratorElectedWithinEightDays := h vacant

theorem administrator_must_be_priest_at_least_thirty_five_and_suitable
    (c : VacantSeeAdministration) (h : AdministratorEligibilityByCanon425 c) :
    c.priest ∧ c.minimumAgeThirtyFive ∧ c.suitableInDoctrineAndPrudence := h

theorem accepted_administrator_election_confers_lawful_power
    (c : VacantSeeAdministration) (h : AdministratorPowerByCanon427p2 c)
    (accepted : c.administratorAcceptedElection) : c.administratorHasLawfulPower := h accepted

theorem caretaker_preserves_vacant_diocese_and_avoids_prejudicial_acts
    (c : VacantSeeAdministration) (h : CaretakerRestraintByCanon428 c)
    (vacant : c.seeVacant) : c.nothingAltered ∧ c.harmfulActAvoided := h vacant

theorem administrator_ceases_when_successor_takes_possession
    (c : VacantSeeAdministration) (h : AdministratorCessationByCanon430p1 c)
    (successor : c.newBishopTakesPossession) : c.administratorFunctionCeased := h successor

theorem administrator_removal_is_reserved_to_holy_see
    (c : VacantSeeAdministration) (h : AdministratorRemovalByCanon430p2 c)
    (removed : c.administratorRemovalOccurs) : c.holySeeRemovesAdministrator := h removed

structure EquivalentCommunityGovernance where
  presidesOverCommunityMentionedInCanon368 : Prop
  equivalentToDiocesanBishopInLaw : Prop
  natureOfMatterOrLawShowsException : Prop

def OtherCommunityEquivalentByCanon381p2 (c : EquivalentCommunityGovernance) : Prop :=
  (c.presidesOverCommunityMentionedInCanon368 ∧ ¬ c.natureOfMatterOrLawShowsException) →
    c.equivalentToDiocesanBishopInLaw

theorem canon381p2_other_particular_church_pastor_is_equivalent_unless_exception
    (c : EquivalentCommunityGovernance) (h : OtherCommunityEquivalentByCanon381p2 c)
    (pastor : c.presidesOverCommunityMentionedInCanon368) (noException : ¬ c.natureOfMatterOrLawShowsException) :
    c.equivalentToDiocesanBishopInLaw := h ⟨pastor, noException⟩

structure EpiscopalPastoralCare where
  entrustedToBishop : Prop
  faithfulOfEveryAgeConditionAndNationality : Prop
  residentsAndTemporaryVisitors : Prop
  specialLifeConditionLimitsOrdinaryPastoralCare : Prop
  apostolicSpiritExtendedToLimitedAccessFaithful : Prop
  differentRiteFaithfulInDiocese : Prop
  sameRitePriestsOrParishesProvided : Prop
  episcopalVicarForRiteProvided : Prop
  nonCatholicNotInFullCommunion : Prop
  charityAndHumanityShown : Prop
  ecclesialEcumenismFostered : Prop
  nonbaptizedCommittedInLord : Prop
  charityOfChristWitnessedToAll : Prop
  presbytersHeardAsAssistantsAndCounselors : Prop
  presbyterRightsProtected : Prop
  presbyterObligationsFulfilled : Prop
  spiritualAndIntellectualMeansAvailable : Prop
  decentSupportAndSocialAssistanceProvided : Prop
  vocationsAcrossMinistriesAndConsecratedLifeFostered : Prop
  priestlyAndMissionaryVocationsEspeciallyFostered : Prop
  bishopFrequentlyPreachesPersonally : Prop
  truthsOfFaithAndMoralsExplained : Prop
  wordHomilyAndCatechesisNormsObserved : Prop
  wholeDoctrineHandedOnToAll : Prop
  faithUnityAndIntegrityProtected : Prop
  justFreedomInFurtherInquiryAcknowledged : Prop
  bishopExemplifiesCharityHumilitySimplicity : Prop
  holinessPromotedAccordingToEachVocation : Prop
  sacramentsNourishFaithfulInGrace : Prop
  paschalMysteryUnderstoodAndLived : Prop
  bishopShowsHolinessAndAdministersMysteries : Prop

def EpiscopalPastoralInclusivityByCanon383p1 (p : EpiscopalPastoralCare) : Prop :=
  p.entrustedToBishop → (p.faithfulOfEveryAgeConditionAndNationality ∧ p.residentsAndTemporaryVisitors)

def EpiscopalPastoralOutreachByCanon383p1 (p : EpiscopalPastoralCare) : Prop :=
  p.specialLifeConditionLimitsOrdinaryPastoralCare → p.apostolicSpiritExtendedToLimitedAccessFaithful

def DifferentRitePastoralProvisionByCanon383p2 (p : EpiscopalPastoralCare) : Prop :=
  p.differentRiteFaithfulInDiocese → (p.sameRitePriestsOrParishesProvided ∨ p.episcopalVicarForRiteProvided)

def EcumenicalPastoralCareByCanon383p3 (p : EpiscopalPastoralCare) : Prop :=
  p.nonCatholicNotInFullCommunion → (p.charityAndHumanityShown ∧ p.ecclesialEcumenismFostered)

def NonBaptizedPastoralCareByCanon383p4 (p : EpiscopalPastoralCare) : Prop :=
  p.nonbaptizedCommittedInLord → p.charityOfChristWitnessedToAll

def PresbytersCareByCanon384 (p : EpiscopalPastoralCare) : Prop :=
  p.presbytersHeardAsAssistantsAndCounselors ∧ p.presbyterRightsProtected ∧
    p.presbyterObligationsFulfilled ∧ p.spiritualAndIntellectualMeansAvailable ∧
    p.decentSupportAndSocialAssistanceProvided

def VocationsByCanon385 (p : EpiscopalPastoralCare) : Prop :=
  p.vocationsAcrossMinistriesAndConsecratedLifeFostered ∧ p.priestlyAndMissionaryVocationsEspeciallyFostered

def TeachingByCanon386p1 (p : EpiscopalPastoralCare) : Prop :=
  p.bishopFrequentlyPreachesPersonally ∧ p.truthsOfFaithAndMoralsExplained ∧
    p.wordHomilyAndCatechesisNormsObserved ∧ p.wholeDoctrineHandedOnToAll

def FaithIntegrityByCanon386p2 (p : EpiscopalPastoralCare) : Prop :=
  p.faithUnityAndIntegrityProtected ∧ p.justFreedomInFurtherInquiryAcknowledged

def HolinessAndSacramentsByCanon387 (p : EpiscopalPastoralCare) : Prop :=
  p.bishopExemplifiesCharityHumilitySimplicity ∧ p.holinessPromotedAccordingToEachVocation ∧
    p.sacramentsNourishFaithfulInGrace ∧ p.paschalMysteryUnderstoodAndLived ∧ p.bishopShowsHolinessAndAdministersMysteries

theorem canon383p1_bishop_cares_for_all_faithful_including_temporary_residents
    (p : EpiscopalPastoralCare) (h : EpiscopalPastoralInclusivityByCanon383p1 p)
    (entrusted : p.entrustedToBishop) : p.faithfulOfEveryAgeConditionAndNationality ∧ p.residentsAndTemporaryVisitors :=
  h entrusted

theorem canon383p1_bishop_extends_apostolic_care_to_faithful_limited_in_ordinary_access
    (p : EpiscopalPastoralCare) (h : EpiscopalPastoralOutreachByCanon383p1 p)
    (condition : p.specialLifeConditionLimitsOrdinaryPastoralCare) :
    p.apostolicSpiritExtendedToLimitedAccessFaithful := h condition

theorem canon383p2_different_rite_faithful_receive_rite_appropriate_pastoral_care
    (p : EpiscopalPastoralCare) (h : DifferentRitePastoralProvisionByCanon383p2 p)
    (differentRite : p.differentRiteFaithfulInDiocese) :
    p.sameRitePriestsOrParishesProvided ∨ p.episcopalVicarForRiteProvided := h differentRite

theorem canon383p3_non_catholic_siblings_receive_charity_and_ecumenical_care
    (p : EpiscopalPastoralCare) (h : EcumenicalPastoralCareByCanon383p3 p)
    (nonCatholic : p.nonCatholicNotInFullCommunion) : p.charityAndHumanityShown ∧ p.ecclesialEcumenismFostered :=
  h nonCatholic

theorem canon383p4_bishop_witnesses_christian_charity_to_nonbaptized
    (p : EpiscopalPastoralCare) (h : NonBaptizedPastoralCareByCanon383p4 p)
    (nonbaptized : p.nonbaptizedCommittedInLord) : p.charityOfChristWitnessedToAll := h nonbaptized

theorem canon384_bishop_protects_presbyters_and_provides_for_ministry_and_support
    (p : EpiscopalPastoralCare) (h : PresbytersCareByCanon384 p) :
    p.presbytersHeardAsAssistantsAndCounselors ∧ p.presbyterRightsProtected ∧
      p.presbyterObligationsFulfilled ∧ p.spiritualAndIntellectualMeansAvailable ∧
      p.decentSupportAndSocialAssistanceProvided := h

theorem canon385_bishop_fosters_vocations_with_special_priestly_and_missionary_care
    (p : EpiscopalPastoralCare) (h : VocationsByCanon385 p) :
    p.vocationsAcrossMinistriesAndConsecratedLifeFostered ∧ p.priestlyAndMissionaryVocationsEspeciallyFostered := h

theorem canon386p1_bishop_teaches_faith_and_morals_and_ensures_catechetical_observance
    (p : EpiscopalPastoralCare) (h : TeachingByCanon386p1 p) :
    p.bishopFrequentlyPreachesPersonally ∧ p.truthsOfFaithAndMoralsExplained ∧
      p.wordHomilyAndCatechesisNormsObserved ∧ p.wholeDoctrineHandedOnToAll := h

theorem canon386p2_bishop_protects_faith_integrity_while_acknowledging_just_inquiry
    (p : EpiscopalPastoralCare) (h : FaithIntegrityByCanon386p2 p) :
    p.faithUnityAndIntegrityProtected ∧ p.justFreedomInFurtherInquiryAcknowledged := h

theorem canon387_bishop_models_holiness_and_nourishes_people_through_sacraments
    (p : EpiscopalPastoralCare) (h : HolinessAndSacramentsByCanon387 p) :
    p.bishopExemplifiesCharityHumilitySimplicity ∧ p.holinessPromotedAccordingToEachVocation ∧
      p.sacramentsNourishFaithfulInGrace ∧ p.paschalMysteryUnderstoodAndLived ∧ p.bishopShowsHolinessAndAdministersMysteries := h

structure EpiscopalMassApplication where
  diocesanBishopPossessionTaken : Prop
  peopleEntrusted : Prop
  sundayOrHolyDay : Prop
  bishopAppliesMassForPeople : Prop
  bishopPersonallyCelebrates : Prop
  legitimateImpediment : Prop
  anotherCelebratesSameDay : Prop
  bishopAppliesOnAnotherDay : Prop
  bishopEntrustedAdditionalDioceses : Prop
  oneMassForAllPeopleApplied : Prop
  omittedMassesRemain : Prop
  omittedMassesAppliedAsSoonAsPossible : Prop
  bishopFrequentlyPresidesEucharist : Prop
  cathedralOrDiocesanChurch : Prop
  solemnityOrHolyDay : Prop

def PeopleMassByCanon388p1 (m : EpiscopalMassApplication) : Prop :=
  (m.diocesanBishopPossessionTaken ∧ m.peopleEntrusted ∧ m.sundayOrHolyDay) → m.bishopAppliesMassForPeople

def PersonalPeopleMassByCanon388p2 (m : EpiscopalMassApplication) : Prop :=
  m.bishopAppliesMassForPeople →
    (m.legitimateImpediment → (m.anotherCelebratesSameDay ∨ m.bishopAppliesOnAnotherDay)) ∧
    (¬ m.legitimateImpediment → m.bishopPersonallyCelebrates)

def MultipleDioceseMassByCanon388p3 (m : EpiscopalMassApplication) : Prop :=
  m.bishopEntrustedAdditionalDioceses → m.oneMassForAllPeopleApplied

def OmittedPeopleMassByCanon388p4 (m : EpiscopalMassApplication) : Prop :=
  m.omittedMassesRemain → m.omittedMassesAppliedAsSoonAsPossible

def EpiscopalEucharisticPresidencyByCanon389 (m : EpiscopalMassApplication) : Prop :=
  m.bishopFrequentlyPresidesEucharist ∧ m.cathedralOrDiocesanChurch ∧ m.solemnityOrHolyDay

theorem canon388p1_bishop_applies_mass_for_people_on_sundays_and_holy_days
    (m : EpiscopalMassApplication) (h : PeopleMassByCanon388p1 m)
    (possessed : m.diocesanBishopPossessionTaken) (people : m.peopleEntrusted) (day : m.sundayOrHolyDay) :
    m.bishopAppliesMassForPeople := h ⟨possessed, people, day⟩

theorem canon388p2_personal_mass_yields_only_to_legitimate_impediment
    (m : EpiscopalMassApplication) (h : PersonalPeopleMassByCanon388p2 m)
    (applies : m.bishopAppliesMassForPeople) :
    (m.legitimateImpediment → (m.anotherCelebratesSameDay ∨ m.bishopAppliesOnAnotherDay)) ∧
      (¬ m.legitimateImpediment → m.bishopPersonallyCelebrates) := h applies

theorem canon388p3_one_mass_suffices_for_multiple_entrusted_dioceses
    (m : EpiscopalMassApplication) (h : MultipleDioceseMassByCanon388p3 m)
    (multiple : m.bishopEntrustedAdditionalDioceses) : m.oneMassForAllPeopleApplied := h multiple

theorem canon388p4_omitted_people_masses_are_applied_as_soon_as_possible
    (m : EpiscopalMassApplication) (h : OmittedPeopleMassByCanon388p4 m)
    (omitted : m.omittedMassesRemain) : m.omittedMassesAppliedAsSoonAsPossible := h omitted

theorem canon389_bishop_frequently_presides_at_diocesan_eucharist
    (m : EpiscopalMassApplication) (h : EpiscopalEucharisticPresidencyByCanon389 m) :
    m.bishopFrequentlyPresidesEucharist ∧ m.cathedralOrDiocesanChurch ∧ m.solemnityOrHolyDay := h



/-- Typed obligations of the diocesan bishop concerning ecclesiastical discipline,
    apostolic coordination, pastoral visitation, and reports to the Apostolic See. -/
structure BishopDisciplineAndVisitation where
  bishop : Prop
  commonDisciplinePromoted : Prop
  ecclesiasticalLawsUrged : Prop
  abusesPrevented : Prop
  wordAndSacramentAbusesMonitored : Prop
  worshipAndGoodsAbusesMonitored : Prop
  apostolateWorksFostered : Prop
  apostolateCoordinatedUnderBishop : Prop
  properCharismRespected : Prop
  faithfulApostolateDutyUrged : Prop
  participationAccordingToPlaceAndTime : Prop
  reasonableCauseForAbsence : Prop
  monthAbsenceLimitObserved : Prop
  dioceseProtectedFromDetriment : Prop
  annualPartialVisit : Prop
  entireDioceseVisitedWithinFiveYears : Prop
  legitimateImpediment : Prop
  visitByPermittedDelegate : Prop
  bishopChoosesClericalAssistants : Prop
  ordinaryVisitSubjectPersonsInstitutionsSacredThingsPlaces : Prop
  pontificalInstituteVisitCaseExpresslyInLaw : Prop
  visitationDueDiligence : Prop
  unnecessaryExpenseAvoided : Prop
  reportDueYear : Prop
  reportWithinFiveYearCycle : Prop
  reportFormAndTimeSetBySee : Prop
  reportSubmittedToPontiff : Prop
  firstTwoYearsOfGovernance : Prop
  reportYearFallsWithinFirstTwoYears : Prop
  reportOmittedForThisOccasion : Prop
  annualReportTripToRome : Prop
  seeEstablishedAlternative : Prop
  visitsApostolicTombs : Prop
  presentsToPontiff : Prop
  bishopPersonallyPerformsReportVisit : Prop
  legitimateImpedimentToVisit : Prop
  coadjutorOrAuxiliaryAvailable : Prop
  suitableResidentPresbyterAvailable : Prop
  substitutePerformsVisitDuty : Prop
  apostolicVicar : Prop
  apostolicPrefect : Prop
  vicarUsesProxy : Prop
  prefectExemptFromVisitDuty : Prop

def CommonDisciplineByCanon392p1 (b : BishopDisciplineAndVisitation) : Prop :=
  b.bishop -> And b.commonDisciplinePromoted b.ecclesiasticalLawsUrged

def AbuseVigilanceByCanon392p2 (b : BishopDisciplineAndVisitation) : Prop :=
  b.bishop -> And b.abusesPrevented
    (And b.wordAndSacramentAbusesMonitored b.worshipAndGoodsAbusesMonitored)

def ApostolateCoordinationByCanon394p1 (b : BishopDisciplineAndVisitation) : Prop :=
  b.bishop -> And b.apostolateWorksFostered
    (And b.apostolateCoordinatedUnderBishop b.properCharismRespected)

def FaithfulApostolateByCanon394p2 (b : BishopDisciplineAndVisitation) : Prop :=
  b.bishop -> And b.faithfulApostolateDutyUrged b.participationAccordingToPlaceAndTime

def AbsenceLimitByCanon395p2 (b : BishopDisciplineAndVisitation) : Prop :=
  b.reasonableCauseForAbsence -> And b.monthAbsenceLimitObserved b.dioceseProtectedFromDetriment

def VisitationDutyByCanon396p1 (b : BishopDisciplineAndVisitation) : Prop :=
  And b.annualPartialVisit (And b.entireDioceseVisitedWithinFiveYears
    (b.legitimateImpediment -> b.visitByPermittedDelegate))

def VisitationAssistantsByCanon396p2 (b : BishopDisciplineAndVisitation) : Prop :=
  b.bishopChoosesClericalAssistants

def VisitScopeByCanon397p1 (b : BishopDisciplineAndVisitation) : Prop :=
  b.ordinaryVisitSubjectPersonsInstitutionsSacredThingsPlaces

def RestrictedReligiousVisitByCanon397p2 (b : BishopDisciplineAndVisitation) : Prop :=
  b.pontificalInstituteVisitCaseExpresslyInLaw

def VisitationMannerByCanon398 (b : BishopDisciplineAndVisitation) : Prop :=
  And b.visitationDueDiligence b.unnecessaryExpenseAvoided

def ReportByCanon399p1 (b : BishopDisciplineAndVisitation) : Prop :=
  b.reportDueYear -> And b.reportWithinFiveYearCycle
    (And b.reportFormAndTimeSetBySee b.reportSubmittedToPontiff)

def EarlyReportExceptionByCanon399p2 (b : BishopDisciplineAndVisitation) : Prop :=
  (b.firstTwoYearsOfGovernance -> b.reportYearFallsWithinFirstTwoYears) ->
    b.reportOmittedForThisOccasion

def RomanVisitByCanon400p1 (b : BishopDisciplineAndVisitation) : Prop :=
  (b.reportDueYear -> (Not b.seeEstablishedAlternative ->
    And b.annualReportTripToRome (And b.visitsApostolicTombs b.presentsToPontiff)))

def RomanVisitMethodByCanon400p2 (b : BishopDisciplineAndVisitation) : Prop :=
  b.legitimateImpedimentToVisit -> And b.substitutePerformsVisitDuty
    (Or b.coadjutorOrAuxiliaryAvailable b.suitableResidentPresbyterAvailable)

def RomanVisitExceptionByCanon400p3 (b : BishopDisciplineAndVisitation) : Prop :=
  And (b.apostolicVicar -> b.vicarUsesProxy)
    (b.apostolicPrefect -> b.prefectExemptFromVisitDuty)

theorem canon392p1_bishop_promotes_common_discipline_and_urges_law
    (b : BishopDisciplineAndVisitation) (h : CommonDisciplineByCanon392p1 b)
    (bishop : b.bishop) : And b.commonDisciplinePromoted b.ecclesiasticalLawsUrged := h bishop

theorem canon392p2_bishop_monitors_discipline_abuses_across_named_fields
    (b : BishopDisciplineAndVisitation) (h : AbuseVigilanceByCanon392p2 b)
    (bishop : b.bishop) : And b.abusesPrevented
      (And b.wordAndSacramentAbusesMonitored b.worshipAndGoodsAbusesMonitored) := h bishop

theorem canon394p1_apostolic_works_are_fostered_coordinated_and_respected
    (b : BishopDisciplineAndVisitation) (h : ApostolateCoordinationByCanon394p1 b)
    (bishop : b.bishop) : And b.apostolateWorksFostered
      (And b.apostolateCoordinatedUnderBishop b.properCharismRespected) := h bishop

theorem canon394p2_faithful_are_urged_to_apostolate_according_to_context
    (b : BishopDisciplineAndVisitation) (h : FaithfulApostolateByCanon394p2 b)
    (bishop : b.bishop) : And b.faithfulApostolateDutyUrged b.participationAccordingToPlaceAndTime := h bishop

theorem canon395p2_absence_is_time_limited_and_diocese_protected
    (b : BishopDisciplineAndVisitation) (h : AbsenceLimitByCanon395p2 b)
    (cause : b.reasonableCauseForAbsence) : And b.monthAbsenceLimitObserved b.dioceseProtectedFromDetriment := h cause

theorem canon396p1_visit_is_annual_and_entire_diocese_is_covered_in_five_years
    (b : BishopDisciplineAndVisitation) (h : VisitationDutyByCanon396p1 b) :
    And b.annualPartialVisit (And b.entireDioceseVisitedWithinFiveYears
      (b.legitimateImpediment -> b.visitByPermittedDelegate)) := h

theorem canon396p2_bishop_may_choose_clerical_visitation_assistants
    (b : BishopDisciplineAndVisitation) (h : VisitationAssistantsByCanon396p2 b) :
    b.bishopChoosesClericalAssistants := h

theorem canon397p1_diocesan_persons_institutions_and_sacred_things_are_visit_subjects
    (b : BishopDisciplineAndVisitation) (h : VisitScopeByCanon397p1 b) :
    b.ordinaryVisitSubjectPersonsInstitutionsSacredThingsPlaces := h

theorem canon397p2_pontifical_religious_visitation_requires_express_legal_case
    (b : BishopDisciplineAndVisitation) (h : RestrictedReligiousVisitByCanon397p2 b) :
    b.pontificalInstituteVisitCaseExpresslyInLaw := h

theorem canon398_visitation_requires_due_diligence_without_unnecessary_cost
    (b : BishopDisciplineAndVisitation) (h : VisitationMannerByCanon398 b) :
    And b.visitationDueDiligence b.unnecessaryExpenseAvoided := h

theorem canon399p1_report_is_due_on_five_year_cycle_in_see_defined_form
    (b : BishopDisciplineAndVisitation) (h : ReportByCanon399p1 b)
    (due : b.reportDueYear) : And b.reportWithinFiveYearCycle
      (And b.reportFormAndTimeSetBySee b.reportSubmittedToPontiff) := h due

theorem canon399p2_early_governance_permits_one_occurrence_report_omission
    (b : BishopDisciplineAndVisitation) (h : EarlyReportExceptionByCanon399p2 b)
    (early : b.firstTwoYearsOfGovernance -> b.reportYearFallsWithinFirstTwoYears) :
    b.reportOmittedForThisOccasion := h early

theorem canon400p1_report_year_visit_to_rome_and_pontiff_subject_to_exception
    (b : BishopDisciplineAndVisitation) (h : RomanVisitByCanon400p1 b)
    (due : b.reportDueYear) (noAlternative : Not b.seeEstablishedAlternative) :
    And b.annualReportTripToRome (And b.visitsApostolicTombs b.presentsToPontiff) := h due noAlternative

theorem canon400p2_legitimate_impediment_allows_defined_substitute
    (b : BishopDisciplineAndVisitation) (h : RomanVisitMethodByCanon400p2 b)
    (impeded : b.legitimateImpedimentToVisit) : And b.substitutePerformsVisitDuty
      (Or b.coadjutorOrAuxiliaryAvailable b.suitableResidentPresbyterAvailable) := h impeded

theorem canon400p3_vicar_may_use_proxy_and_prefect_is_not_bound
    (b : BishopDisciplineAndVisitation) (h : RomanVisitExceptionByCanon400p3 b) :
    And (b.apostolicVicar -> b.vicarUsesProxy)
      (b.apostolicPrefect -> b.prefectExemptFromVisitDuty) := h



/-- Appointment, office-taking, and cooperative duties of coadjutor and auxiliary bishops. -/
structure AuxiliaryBishopGovernance where
  pastoralNeed : Prop
  diocesanBishopRequestsAuxiliary : Prop
  auxiliaryAppointed : Prop
  auxiliaryHasRightOfSuccession : Prop
  seriousCircumstances : Prop
  specialFacultiesGiven : Prop
  specialFacultiesMayBeConferred : Prop
  holySeeJudgesCoadjutorOpportune : Prop
  coadjutorMayBeAppointedByHolySee : Prop
  coadjutorAppointedByHolySee : Prop
  coadjutorHasRightOfSuccession : Prop
  apostolicAppointmentLettersShown : Prop
  diocesanBishopReceivesLetters : Prop
  consultorsReceiveLetters : Prop
  chancellorPresent : Prop
  eventRecordedInActs : Prop
  diocesanBishopCompletelyImpeded : Prop
  coadjutorOrAuxiliaryTakesPossession : Prop
  rightsAndObligationsDefinedByLawAndLetters : Prop
  coadjutorAssistsGovernance : Prop
  specialAuxiliaryAssistsGovernance : Prop
  diocesanBishopAbsentOrImpeded : Prop
  substituteTakesPlaceInGovernance : Prop
  appointedAsVicarGeneral : Prop
  specialMandateMattersEntrusted : Prop
  apostolicLetterProvidesOtherwise : Prop
  ordinaryAuxiliaryAppointedVicarGeneralOrEpiscopal : Prop
  dependsOnCompetentBishopAuthority : Prop
  majorMatter : Prop
  mutualConsultation : Prop
  pastoralMajorMatter : Prop
  auxiliaryConsultedBeforeOthers : Prop
  coadjutorAndAuxiliaryDutyExercised : Prop
  harmoniousCooperation : Prop
  diocesanBishopRequiresFunction : Prop
  justImpediment : Prop
  pontificalsOrOtherEpiscopalFunctionPerformed : Prop
  competentCoOrAuxiliaryCanPerform : Prop
  functionHabituallyEntrustedToOther : Prop
  auxiliaryResidesInDiocese : Prop
  absenceForExternalOfficeOrVacation : Prop
  vacationAtMostOneMonth : Prop
  auxiliaryResignationUses401And402p2 : Prop

def AuxiliaryAppointmentByCanon403p1 (a : AuxiliaryBishopGovernance) : Prop :=
  (And a.pastoralNeed a.diocesanBishopRequestsAuxiliary) -> a.auxiliaryAppointed

def AuxiliaryFacultyByCanon403p2 (a : AuxiliaryBishopGovernance) : Prop :=
  a.seriousCircumstances -> a.specialFacultiesMayBeConferred

def CoadjutorAppointmentByCanon403p3 (a : AuxiliaryBishopGovernance) : Prop :=
  a.holySeeJudgesCoadjutorOpportune -> a.coadjutorMayBeAppointedByHolySee

def AuxiliaryNoSuccessionByCanon403p1 (a : AuxiliaryBishopGovernance) : Prop :=
  Not a.auxiliaryHasRightOfSuccession

def CoadjutorSuccessionRightByCanon403p3 (a : AuxiliaryBishopGovernance) : Prop :=
  a.coadjutorAppointedByHolySee -> a.coadjutorHasRightOfSuccession

def CoadjutorPossessionByCanon404p1New (a : AuxiliaryBishopGovernance) : Prop :=
  (And a.apostolicAppointmentLettersShown
    (And a.diocesanBishopReceivesLetters
      (And a.consultorsReceiveLetters (And a.chancellorPresent a.eventRecordedInActs)))) ->
    a.coadjutorOrAuxiliaryTakesPossession

def AuxiliaryPossessionByCanon404p2 (a : AuxiliaryBishopGovernance) : Prop :=
  (And a.apostolicAppointmentLettersShown
    (And a.diocesanBishopReceivesLetters (And a.chancellorPresent a.eventRecordedInActs))) ->
    a.coadjutorOrAuxiliaryTakesPossession

def PossessionUnderImpedimentByCanon404p3 (a : AuxiliaryBishopGovernance) : Prop :=
  a.diocesanBishopCompletelyImpeded ->
    ((And a.consultorsReceiveLetters (And a.chancellorPresent a.eventRecordedInActs)) ->
      a.coadjutorOrAuxiliaryTakesPossession)

def CoadjutorRightsDutiesByCanon405p1 (a : AuxiliaryBishopGovernance) : Prop :=
  a.rightsAndObligationsDefinedByLawAndLetters

def AssistanceByCanon405p2 (a : AuxiliaryBishopGovernance) : Prop :=
  And a.coadjutorAssistsGovernance
    (And a.specialAuxiliaryAssistsGovernance
      (a.diocesanBishopAbsentOrImpeded -> a.substituteTakesPlaceInGovernance))

def CoadjutorVicarGeneralByCanon406p1 (a : AuxiliaryBishopGovernance) : Prop :=
  And a.appointedAsVicarGeneral a.specialMandateMattersEntrusted

def AuxiliaryVicarAppointmentByCanon406p2 (a : AuxiliaryBishopGovernance) : Prop :=
  (Not a.apostolicLetterProvidesOtherwise) ->
    And a.ordinaryAuxiliaryAppointedVicarGeneralOrEpiscopal a.dependsOnCompetentBishopAuthority

def MutualConsultationByCanon407p1 (a : AuxiliaryBishopGovernance) : Prop :=
  a.majorMatter -> a.mutualConsultation

def PreferredConsultationByCanon407p2 (a : AuxiliaryBishopGovernance) : Prop :=
  a.pastoralMajorMatter -> a.auxiliaryConsultedBeforeOthers

def HarmoniousServiceByCanon407p3 (a : AuxiliaryBishopGovernance) : Prop :=
  a.coadjutorAndAuxiliaryDutyExercised -> a.harmoniousCooperation

def RequiredEpiscopalFunctionsByCanon408p1 (a : AuxiliaryBishopGovernance) : Prop :=
  (a.diocesanBishopRequiresFunction -> a.competentCoOrAuxiliaryCanPerform) ->
    (Not a.justImpediment -> a.pontificalsOrOtherEpiscopalFunctionPerformed)

def NoHabitualReassignmentByCanon408p2 (a : AuxiliaryBishopGovernance) : Prop :=
  a.competentCoOrAuxiliaryCanPerform -> Not a.functionHabituallyEntrustedToOther

def AuxiliaryResidenceByCanon410 (a : AuxiliaryBishopGovernance) : Prop :=
  And a.auxiliaryResidesInDiocese
    (a.absenceForExternalOfficeOrVacation -> a.vacationAtMostOneMonth)

def AuxiliaryResignationByCanon411 (a : AuxiliaryBishopGovernance) : Prop :=
  a.auxiliaryResignationUses401And402p2

theorem canon403p1_auxiliary_appointment_responds_to_pastoral_need_and_bishop_request
    (a : AuxiliaryBishopGovernance) (h : AuxiliaryAppointmentByCanon403p1 a)
    (need : a.pastoralNeed) (request : a.diocesanBishopRequestsAuxiliary) :
    a.auxiliaryAppointed := h (And.intro need request)

theorem canon403p2_serious_circumstances_condition_special_auxiliary_faculties
    (a : AuxiliaryBishopGovernance) (h : AuxiliaryFacultyByCanon403p2 a)
    (serious : a.seriousCircumstances) : a.specialFacultiesMayBeConferred := h serious

theorem canon403p3_holy_see_may_appoint_coadjutor_when_opportune
    (a : AuxiliaryBishopGovernance) (h : CoadjutorAppointmentByCanon403p3 a)
    (opportune : a.holySeeJudgesCoadjutorOpportune) : a.coadjutorMayBeAppointedByHolySee := h opportune

theorem canon403p3_holy_see_coadjutor_appointment_carries_succession_right
    (a : AuxiliaryBishopGovernance) (h : CoadjutorSuccessionRightByCanon403p3 a)
    (appointed : a.coadjutorAppointedByHolySee) : a.coadjutorHasRightOfSuccession := h appointed

theorem canon404p1_coadjutor_possession_requires_letters_consultors_and_record
    (a : AuxiliaryBishopGovernance) (h : CoadjutorPossessionByCanon404p1New a)
    (shown : a.apostolicAppointmentLettersShown) (bishop : a.diocesanBishopReceivesLetters)
    (consultors : a.consultorsReceiveLetters) (chancellor : a.chancellorPresent)
    (recorded : a.eventRecordedInActs) : a.coadjutorOrAuxiliaryTakesPossession :=
  h (And.intro shown (And.intro bishop (And.intro consultors (And.intro chancellor recorded))))

theorem canon404p2_auxiliary_possession_requires_letters_and_chancellor_record
    (a : AuxiliaryBishopGovernance) (h : AuxiliaryPossessionByCanon404p2 a)
    (shown : a.apostolicAppointmentLettersShown) (bishop : a.diocesanBishopReceivesLetters)
    (chancellor : a.chancellorPresent) (recorded : a.eventRecordedInActs) :
    a.coadjutorOrAuxiliaryTakesPossession := h (And.intro shown (And.intro bishop (And.intro chancellor recorded)))

theorem canon404p3_complete_impediment_routes_letters_to_consultors
    (a : AuxiliaryBishopGovernance) (h : PossessionUnderImpedimentByCanon404p3 a)
    (impeded : a.diocesanBishopCompletelyImpeded) (consultors : a.consultorsReceiveLetters)
    (chancellor : a.chancellorPresent) (recorded : a.eventRecordedInActs) :
    a.coadjutorOrAuxiliaryTakesPossession := h impeded (And.intro consultors (And.intro chancellor recorded))

theorem canon405p1_auxiliary_rights_and_obligations_follow_law_and_appointment_letters
    (a : AuxiliaryBishopGovernance) (h : CoadjutorRightsDutiesByCanon405p1 a) :
    a.rightsAndObligationsDefinedByLawAndLetters := h

theorem canon405p2_coadjutor_and_special_auxiliary_assist_and_substitute
    (a : AuxiliaryBishopGovernance) (h : AssistanceByCanon405p2 a) :
    And a.coadjutorAssistsGovernance
      (And a.specialAuxiliaryAssistsGovernance (a.diocesanBishopAbsentOrImpeded -> a.substituteTakesPlaceInGovernance)) := h

theorem canon406p1_coadjutor_is_vicar_general_and_receives_special_mandate_matters
    (a : AuxiliaryBishopGovernance) (h : CoadjutorVicarGeneralByCanon406p1 a) :
    And a.appointedAsVicarGeneral a.specialMandateMattersEntrusted := h

theorem canon406p2_other_auxiliaries_receive_vicar_office_unless_letters_provide_otherwise
    (a : AuxiliaryBishopGovernance) (h : AuxiliaryVicarAppointmentByCanon406p2 a)
    (noException : Not a.apostolicLetterProvidesOtherwise) :
    And a.ordinaryAuxiliaryAppointedVicarGeneralOrEpiscopal a.dependsOnCompetentBishopAuthority := h noException

theorem canon407p1_major_matters_require_mutual_consultation
    (a : AuxiliaryBishopGovernance) (h : MutualConsultationByCanon407p1 a)
    (major : a.majorMatter) : a.mutualConsultation := h major

theorem canon407p2_auxiliaries_are_preferred_for_major_pastoral_consultation
    (a : AuxiliaryBishopGovernance) (h : PreferredConsultationByCanon407p2 a)
    (major : a.pastoralMajorMatter) : a.auxiliaryConsultedBeforeOthers := h major

theorem canon407p3_auxiliary_service_requires_harmonious_cooperation
    (a : AuxiliaryBishopGovernance) (h : HarmoniousServiceByCanon407p3 a)
    (service : a.coadjutorAndAuxiliaryDutyExercised) : a.harmoniousCooperation := h service

theorem canon408p1_required_episcopal_functions_are_performed_absent_just_impediment
    (a : AuxiliaryBishopGovernance) (h : RequiredEpiscopalFunctionsByCanon408p1 a)
    (condition : a.diocesanBishopRequiresFunction -> a.competentCoOrAuxiliaryCanPerform)
    (noImpediment : Not a.justImpediment) : a.pontificalsOrOtherEpiscopalFunctionPerformed := h condition noImpediment

theorem canon408p2_competent_coadjutor_or_auxiliary_functions_not_habitually_reassigned
    (a : AuxiliaryBishopGovernance) (h : NoHabitualReassignmentByCanon408p2 a)
    (competent : a.competentCoOrAuxiliaryCanPerform) : Not a.functionHabituallyEntrustedToOther := h competent

theorem canon410_coadjutor_and_auxiliaries_reside_in_diocese_with_limited_vacation
    (a : AuxiliaryBishopGovernance) (h : AuxiliaryResidenceByCanon410 a) :
    And a.auxiliaryResidesInDiocese
      (a.absenceForExternalOfficeOrVacation -> a.vacationAtMostOneMonth) := h

theorem canon411_coadjutor_and_auxiliary_resignation_uses_canons_401_and_402p2
    (a : AuxiliaryBishopGovernance) (h : AuxiliaryResignationByCanon411 a) :
    a.auxiliaryResignationUses401And402p2 := h

end CanonLaw.Stage4.EpiscopalGovernance

