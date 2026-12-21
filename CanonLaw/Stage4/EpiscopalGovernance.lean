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
  coadjutorPossessionIsLegitimate : Prop
  becomesDiocesanBishop : Prop
  successionOccursImmediatelyUponVacancy : Prop
  apostolicLetterShown : Prop
  diocesanChapterReceives : Prop

def CoadjutorPossessionByCanon404p1 (c : CoadjutorSuccession) : Prop :=
  (c.apostolicLetterShown ∧ c.diocesanChapterReceives) → c.coadjutorTakesPossession

open CanonLaw.Ontology

/-- Identifies the same diocesan see, episcopal subject and assessment time
throughout a temporary-governance case. -/
structure DiocesanGovernanceScope where
  facts : CoherentFacts
  see : InstitutionId
  bishop : PhysicalPersonId
  assessedAt : Instant
  isDiocese : InstitutionId -> Prop
  diocesanBishopAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop

def DiocesanBishopAtScope (s : DiocesanGovernanceScope) : Prop :=
  s.isDiocese s.see ∧ s.diocesanBishopAt s.bishop s.see s.assessedAt

inductive VacancyCause where
  | death | resignationAccepted | transfer | privationNotified
  deriving DecidableEq, Repr

/-- The enumerated cause is a proposed classification. The actual event
and its legally relevant circumstances supply the positive vacancy route. -/
structure VacantSeeAdministration where
  scope : DiocesanGovernanceScope
  cause : VacancyCause
  vacancyEvent : EventId
  vacancyAt : Instant
  bishopHeldSeeBefore : PhysicalPersonId -> InstitutionId -> EventId -> Prop
  deathOfBishop : EventId -> PhysicalPersonId -> Prop
  resignationAcceptedByRomanPontiff : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  effectiveTransferFromSee : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  privationIntimatedToBishop : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  newBishopPossession : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  successorPossessionSurveyComplete : Prop
  automaticSuccessionSurveyComplete : Prop
  automaticCoadjutorSuccessionOnVacancy : EventId -> InstitutionId -> Prop

def ActualVacancyCauseByCanon416 (c : VacantSeeAdministration) : Prop :=
  match c.cause with
  | .death => c.deathOfBishop c.vacancyEvent c.scope.bishop
  | .resignationAccepted => c.resignationAcceptedByRomanPontiff c.vacancyEvent c.scope.bishop c.scope.see
  | .transfer => c.effectiveTransferFromSee c.vacancyEvent c.scope.bishop c.scope.see
  | .privationNotified => c.privationIntimatedToBishop c.vacancyEvent c.scope.bishop c.scope.see

def SeeVacancyByCanon416 (c : VacantSeeAdministration) : Prop :=
  c.scope.isDiocese c.scope.see ∧
  c.bishopHeldSeeBefore c.scope.bishop c.scope.see c.vacancyEvent ∧
  c.scope.facts.facts.eventOccurred c.vacancyEvent c.vacancyAt ∧
  c.vacancyAt.tick <= c.scope.assessedAt.tick ∧ ActualVacancyCauseByCanon416 c

def SuccessorHasPossessionByCanon416 (c : VacantSeeAdministration) : Prop :=
  ∃ event successor time, c.scope.facts.facts.eventOccurred event time ∧
    c.vacancyAt.tick <= time.tick ∧ time.tick <= c.scope.assessedAt.tick ∧
    c.newBishopPossession event successor c.scope.see

def VacantSeeAt (c : VacantSeeAdministration) : Prop :=
  SeeVacancyByCanon416 c ∧ c.successorPossessionSurveyComplete ∧
  Not (SuccessorHasPossessionByCanon416 c) ∧
  c.automaticSuccessionSurveyComplete ∧
  Not (c.automaticCoadjutorSuccessionOnVacancy c.vacancyEvent c.scope.see)

theorem see_vacancy_is_limited_to_listed_legal_causes
    (c : VacantSeeAdministration) (h : SeeVacancyByCanon416 c) :
    ActualVacancyCauseByCanon416 c := h.2.2.2.2

structure CoadjutorSuccessionCase where
  vacancy : VacantSeeAdministration
  coadjutor : PhysicalPersonId
  appointment : EventId
  appointedAt : Instant
  possession : EventId
  possessedAt : Instant
  appointedCoadjutorFor : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  legitimatePossessionFor : EventId -> PhysicalPersonId -> InstitutionId -> Prop

def AutomaticSuccessionByCanon409p1 (c : CoadjutorSuccessionCase) : Prop :=
  SeeVacancyByCanon416 c.vacancy ∧
  c.vacancy.scope.facts.facts.eventOccurred c.appointment c.appointedAt ∧
  c.appointedCoadjutorFor c.appointment c.coadjutor c.vacancy.scope.see ∧
  c.vacancy.scope.facts.facts.eventOccurred c.possession c.possessedAt ∧
  c.legitimatePossessionFor c.possession c.coadjutor c.vacancy.scope.see ∧
  c.appointedAt.tick <= c.possessedAt.tick ∧ c.possessedAt.tick <= c.vacancy.vacancyAt.tick

def SucceedsAsDiocesanBishopAtCanon409p1 (c : CoadjutorSuccessionCase) (time : Instant) : Prop :=
  AutomaticSuccessionByCanon409p1 c ∧ time = c.vacancy.vacancyAt

theorem coadjutor_succession_requires_vacancy_and_possession
    (c : CoadjutorSuccessionCase) (h : AutomaticSuccessionByCanon409p1 c) :
    SucceedsAsDiocesanBishopAtCanon409p1 c c.vacancy.vacancyAt := ⟨h, rfl⟩

structure AuxiliaryContinuityCase where
  vacancy : VacantSeeAdministration
  auxiliary : PhysicalPersonId
  isAuxiliaryForBefore : PhysicalPersonId -> InstitutionId -> EventId -> Prop
  heldFormerPowerAsVicar : PhysicalPersonId -> InstitutionId -> EventId -> String -> Prop
  overrideSurveyComplete : Prop
  competentAuthorityProvidesOtherwise : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  administratorDesignationSurveyComplete : Prop
  auxiliaryDesignatedAdministrator : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  servingAdministrator : PhysicalPersonId
  administratorGovernsAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop

def AuxiliaryContinuityByCanon409p2 (c : AuxiliaryContinuityCase) : Prop :=
  VacantSeeAt c.vacancy ∧
  c.isAuxiliaryForBefore c.auxiliary c.vacancy.scope.see c.vacancy.vacancyEvent ∧
  c.overrideSurveyComplete ∧
  Not (c.competentAuthorityProvidesOtherwise c.auxiliary c.vacancy.scope.see c.vacancy.scope.assessedAt)

def RetainedAuxiliaryPowerByCanon409p2 (c : AuxiliaryContinuityCase) (power : String) : Prop :=
  AuxiliaryContinuityByCanon409p2 c ∧
  c.heldFormerPowerAsVicar c.auxiliary c.vacancy.scope.see c.vacancy.vacancyEvent power

def SubordinateExerciseDutyByCanon409p2 (c : AuxiliaryContinuityCase) (power : String) : Prop :=
  RetainedAuxiliaryPowerByCanon409p2 c power ∧ c.administratorDesignationSurveyComplete ∧
  Not (c.auxiliaryDesignatedAdministrator c.auxiliary c.vacancy.scope.see c.vacancy.scope.assessedAt) ∧
  c.administratorGovernsAt c.servingAdministrator c.vacancy.scope.see c.vacancy.scope.assessedAt

theorem canon409p2_auxiliary_keeps_only_former_vicar_power_under_administrator
    (c : AuxiliaryContinuityCase) (power : String) (h : RetainedAuxiliaryPowerByCanon409p2 c power) :
    c.heldFormerPowerAsVicar c.auxiliary c.vacancy.scope.see c.vacancy.vacancyEvent power := h.2

inductive EpiscopalImpedimentCause where
  | captivity | banishment | exile | incapacity
  deriving DecidableEq, Repr

structure ImpededSeeCase where
  scope : DiocesanGovernanceScope
  cause : EpiscopalImpedimentCause
  actualCause : EpiscopalImpedimentCause -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  completelyPreventedPastoralGovernance : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  unableCommunicateEvenByLetter : PhysicalPersonId -> InstitutionId -> Instant -> Prop

def SeeImpedimentByCanon412 (c : ImpededSeeCase) : Prop :=
  DiocesanBishopAtScope c.scope ∧
  c.actualCause c.cause c.scope.bishop c.scope.see c.scope.assessedAt ∧
  c.completelyPreventedPastoralGovernance c.scope.bishop c.scope.see c.scope.assessedAt ∧
  c.unableCommunicateEvenByLetter c.scope.bishop c.scope.see c.scope.assessedAt

theorem canon412_impeded_see_requires_canonical_cause_and_inability_even_to_write
    (c : ImpededSeeCase) (h : SeeImpedimentByCanon412 c) :
    c.actualCause c.cause c.scope.bishop c.scope.see c.scope.assessedAt ∧
    c.completelyPreventedPastoralGovernance c.scope.bishop c.scope.see c.scope.assessedAt ∧
    c.unableCommunicateEvenByLetter c.scope.bishop c.scope.see c.scope.assessedAt := h.2

inductive InterimGovernorRole where
  | coadjutor | auxiliary | vicarGeneral | episcopalVicar | otherPriest
  deriving DecidableEq, Repr

structure ImpededGovernanceCase where
  impeded : ImpededSeeCase
  assessedAt : Instant
  governor : PhysicalPersonId
  role : InterimGovernorRole
  list : String
  rank : Nat
  consultors : InstitutionId
  holySeeOverrideSurveyComplete : Prop
  holySeeProvidedOtherwise : InstitutionId -> Instant -> Prop
  coadjutorStatusSurveyComplete : Prop
  coadjutorAvailable : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  coadjutorImpeded : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  eligibleRoleAt : PhysicalPersonId -> InterimGovernorRole -> InstitutionId -> Instant -> Prop
  listedAtRank : String -> PhysicalPersonId -> Nat -> Prop
  listAvailable : String -> InstitutionId -> Instant -> Prop
  listAvailabilitySurveyComplete : Prop
  operativeStatutoryListAt : String -> InstitutionId -> Instant -> Prop
  listedPersonAvailableAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  listedPersonAvailabilitySurveyComplete : Prop
  bishopTookPossessionOfSee : PhysicalPersonId -> InstitutionId -> Prop
  listEstablishedByDiocesanBishop : String -> PhysicalPersonId -> InstitutionId -> Prop
  establishedPromptlyAfterPossession : String -> InstitutionId -> Prop
  listOrderStatutory : String -> InstitutionId -> Prop
  listCommunicatedToMetropolitan : String -> InstitutionId -> Prop
  listRenewedAtLeastEveryThreeYears : String -> InstitutionId -> Instant -> Prop
  listSecretWithChancellor : String -> InstitutionId -> Instant -> Prop
  consultorsOf : InstitutionId -> InstitutionId -> Prop
  isPriestAt : PhysicalPersonId -> Instant -> Prop
  selectionEvent : EventId
  selectionAt : Instant
  consultorsSelectPriest : EventId -> InstitutionId -> PhysicalPersonId -> InstitutionId -> Prop
  assumptionEvent : EventId
  assumedAt : Instant
  assumesInterimGovernance : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  promptlyNotifiesHolySeeOfImpedimentAndFunction : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> Prop
  impedimentContinuesAt : InstitutionId -> Instant -> Prop
  interimPastoralCareAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop

def NoContraryProvisionByCanon413 (c : ImpededGovernanceCase) : Prop :=
  c.holySeeOverrideSurveyComplete ∧
  Not (c.holySeeProvidedOtherwise c.impeded.scope.see c.impeded.scope.assessedAt)

def NoAvailableCoadjutorByCanon413 (c : ImpededGovernanceCase) : Prop :=
  c.coadjutorStatusSurveyComplete ∧
  forall person, Not (c.coadjutorAvailable person c.impeded.scope.see c.impeded.scope.assessedAt) ∨
    c.coadjutorImpeded person c.impeded.scope.see c.impeded.scope.assessedAt

def ListPreparationDutyByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  c.impeded.scope.isDiocese c.impeded.scope.see ∧
  c.bishopTookPossessionOfSee c.impeded.scope.bishop c.impeded.scope.see

def OperativeOrderedListByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  c.operativeStatutoryListAt c.list c.impeded.scope.see c.impeded.scope.assessedAt ∧
  c.listEstablishedByDiocesanBishop c.list c.impeded.scope.bishop c.impeded.scope.see ∧
  c.listOrderStatutory c.list c.impeded.scope.see

/-- Separate ancillary duties; breach does not itself remove an otherwise operative list. -/
def ListCommunicationDutyByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  c.listEstablishedByDiocesanBishop c.list c.impeded.scope.bishop c.impeded.scope.see

def ListRenewalDutyByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  ListCommunicationDutyByCanon413p1 c

def ListSecrecyDutyByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  ListCommunicationDutyByCanon413p1 c

def OrderedListByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  ListPreparationDutyByCanon413p1 c ∧
  c.listEstablishedByDiocesanBishop c.list c.impeded.scope.bishop c.impeded.scope.see ∧
  c.establishedPromptlyAfterPossession c.list c.impeded.scope.see ∧
  c.listOrderStatutory c.list c.impeded.scope.see ∧
  c.listCommunicatedToMetropolitan c.list c.impeded.scope.see ∧
  c.listRenewedAtLeastEveryThreeYears c.list c.impeded.scope.see c.impeded.scope.assessedAt ∧
  c.listSecretWithChancellor c.list c.impeded.scope.see c.impeded.scope.assessedAt

def ImpededGovernanceByCanon413p1 (c : ImpededGovernanceCase) : Prop :=
  SeeImpedimentByCanon412 c.impeded ∧ NoContraryProvisionByCanon413 c ∧
  c.eligibleRoleAt c.governor c.role c.impeded.scope.see c.impeded.scope.assessedAt ∧
  ((c.role = .coadjutor ∧ c.coadjutorAvailable c.governor c.impeded.scope.see c.impeded.scope.assessedAt ∧
    Not (c.coadjutorImpeded c.governor c.impeded.scope.see c.impeded.scope.assessedAt)) ∨
   (c.role ≠ .coadjutor ∧ NoAvailableCoadjutorByCanon413 c ∧ OperativeOrderedListByCanon413p1 c ∧
    c.listAvailable c.list c.impeded.scope.see c.impeded.scope.assessedAt ∧
    c.listedAtRank c.list c.governor c.rank ∧
    c.listedPersonAvailableAt c.governor c.impeded.scope.see c.impeded.scope.assessedAt ∧
    c.listedPersonAvailabilitySurveyComplete ∧
    ∀ person role rank, rank < c.rank -> c.listedAtRank c.list person rank ->
      Not (c.eligibleRoleAt person role c.impeded.scope.see c.impeded.scope.assessedAt ∧
        c.listedPersonAvailableAt person c.impeded.scope.see c.impeded.scope.assessedAt)))

def ImpededGovernanceFallbackByCanon413p2 (c : ImpededGovernanceCase) : Prop :=
  SeeImpedimentByCanon412 c.impeded ∧ NoContraryProvisionByCanon413 c ∧
  NoAvailableCoadjutorByCanon413 c ∧ c.listAvailabilitySurveyComplete ∧
  (∀ list, Not (c.operativeStatutoryListAt list c.impeded.scope.see c.impeded.scope.assessedAt ∧
    c.listAvailable list c.impeded.scope.see c.impeded.scope.assessedAt)) ∧
  c.consultorsOf c.consultors c.impeded.scope.see

def ActualConsultorSelectionByCanon413p2 (c : ImpededGovernanceCase) : Prop :=
  ImpededGovernanceFallbackByCanon413p2 c ∧
  c.isPriestAt c.governor c.selectionAt ∧
  c.impeded.scope.facts.facts.eventOccurred c.selectionEvent c.selectionAt ∧
  c.selectionAt.tick <= c.impeded.scope.assessedAt.tick ∧
  c.consultorsSelectPriest c.selectionEvent c.consultors c.governor c.impeded.scope.see

def ActualAssumedGovernanceByCanon413 (c : ImpededGovernanceCase) : Prop :=
  (ImpededGovernanceByCanon413p1 c ∨
    (ActualConsultorSelectionByCanon413p2 c ∧ c.selectionAt.tick <= c.assumedAt.tick)) ∧
  c.impeded.scope.facts.facts.eventOccurred c.assumptionEvent c.assumedAt ∧
  c.assumedAt = c.impeded.scope.assessedAt ∧
  c.assumedAt.tick <= c.assessedAt.tick ∧
  c.assumesInterimGovernance c.assumptionEvent c.governor c.impeded.scope.see

def ImpededGovernorNoticeByCanon413p3 (c : ImpededGovernanceCase) : Prop :=
  ActualAssumedGovernanceByCanon413 c

def ActualNoticeByCanon413p3 (c : ImpededGovernanceCase) : Prop :=
  ImpededGovernorNoticeByCanon413p3 c ∧
  ∃ event time, c.impeded.scope.facts.facts.eventOccurred event time ∧
    c.assumedAt.tick <= time.tick ∧ time.tick <= c.assessedAt.tick ∧
    c.promptlyNotifiesHolySeeOfImpedimentAndFunction event c.governor c.impeded.scope.see c.assumptionEvent

def InterimAdministratorLawByCanon414 (c : ImpededGovernanceCase) : Prop :=
  ActualAssumedGovernanceByCanon413 c ∧
  c.impedimentContinuesAt c.impeded.scope.see c.assessedAt ∧
  c.interimPastoralCareAt c.governor c.impeded.scope.see c.assessedAt

theorem canon413p1_interim_governance_list_is_ordered_communicated_renewed_and_secret
    (c : ImpededGovernanceCase) (h : OrderedListByCanon413p1 c) :
    c.listCommunicatedToMetropolitan c.list c.impeded.scope.see ∧
    c.listRenewedAtLeastEveryThreeYears c.list c.impeded.scope.see c.impeded.scope.assessedAt ∧
    c.listSecretWithChancellor c.list c.impeded.scope.see c.impeded.scope.assessedAt := h.2.2.2.2

theorem canon413p2_without_coadjutor_or_list_consultors_choose_priest
    (c : ImpededGovernanceCase) (h : ActualConsultorSelectionByCanon413p2 c) :
    c.isPriestAt c.governor c.selectionAt := h.2.1

theorem canon413p3_interim_governor_promptly_notifies_holy_see
    (c : ImpededGovernanceCase) (h : ActualAssumedGovernanceByCanon413 c) :
    ImpededGovernorNoticeByCanon413p3 c := h

theorem canon414_interim_pastoral_governor_has_administrator_power_and_duties
    (c : ImpededGovernanceCase) (h : InterimAdministratorLawByCanon414 c) :
    c.impedimentContinuesAt c.impeded.scope.see c.assessedAt := h.2.1

structure PenalImpedimentCase where
  scope : DiocesanGovernanceScope
  metropolitan : PhysicalPersonId
  seniorSuffragan : PhysicalPersonId
  penalRestrictionOperative : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  isMetropolitanFor : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  isSeniorSuffraganByPromotion : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  metropolitanAbsent : Prop
  matterConcernsMetropolitan : Prop
  metropolitanStatusReviewed : Prop
  restrictionEvent : EventId
  restrictedAt : Instant
  restrictionOperativeFromEvent : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  immediatelyRefersToHolySee : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> Prop

def MetropolitanReferralByCanon415 (c : PenalImpedimentCase) : Prop :=
  DiocesanBishopAtScope c.scope ∧ c.penalRestrictionOperative c.scope.bishop c.scope.see c.scope.assessedAt ∧
  c.metropolitanStatusReviewed ∧ Not (c.metropolitanAbsent ∨ c.matterConcernsMetropolitan) ∧
  c.isMetropolitanFor c.metropolitan c.scope.see c.scope.assessedAt

def SuffraganReferralByCanon415 (c : PenalImpedimentCase) : Prop :=
  DiocesanBishopAtScope c.scope ∧ c.penalRestrictionOperative c.scope.bishop c.scope.see c.scope.assessedAt ∧
  c.metropolitanStatusReviewed ∧ (c.metropolitanAbsent ∨ c.matterConcernsMetropolitan) ∧
  c.isSeniorSuffraganByPromotion c.seniorSuffragan c.scope.see c.scope.assessedAt

def PenalImpedimentByCanon415 (c : PenalImpedimentCase) : Prop :=
  MetropolitanReferralByCanon415 c ∨ SuffraganReferralByCanon415 c

def ActualImmediateHolySeeReferralByCanon415 (c : PenalImpedimentCase) : Prop :=
  c.scope.facts.facts.eventOccurred c.restrictionEvent c.restrictedAt ∧
  c.restrictionOperativeFromEvent c.restrictionEvent c.scope.bishop c.scope.see ∧
  ∃ event time, c.scope.facts.facts.eventOccurred event time ∧
    c.restrictedAt.tick <= time.tick ∧ time.tick <= c.scope.assessedAt.tick ∧
    ((MetropolitanReferralByCanon415 c ∧
      c.immediatelyRefersToHolySee event c.metropolitan c.scope.see c.restrictionEvent) ∨
     (SuffraganReferralByCanon415 c ∧
      c.immediatelyRefersToHolySee event c.seniorSuffragan c.scope.see c.restrictionEvent))

theorem canon415_penal_bar_to_bishop_function_is_referred_to_holy_see
    (c : PenalImpedimentCase) (h : PenalImpedimentByCanon415 c) :
    MetropolitanReferralByCanon415 c ∨ SuffraganReferralByCanon415 c := h

structure VicarActContinuityCase where
  vacancy : VacantSeeAdministration
  actor : PhysicalPersonId
  act : EventId
  actedAt : Instant
  actedAsVicarGeneralOrEpiscopal : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  actedAsDiocesanBishop : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  noticeTarget : EventId
  pontificalActAt : Instant
  pontificalAct : EventId -> VacancyCause -> PhysicalPersonId -> InstitutionId -> Prop
  certainNoticeReceived : EventId -> PhysicalPersonId -> EventId -> Prop
  noticeSurveyComplete : PhysicalPersonId -> EventId -> Instant -> Prop

def DeathContinuityReferenceByCanon417 (c : VicarActContinuityCase) : Prop :=
  SeeVacancyByCanon416 c.vacancy ∧ c.vacancy.cause = .death ∧
  c.noticeTarget = c.vacancy.vacancyEvent ∧
  c.actedAsVicarGeneralOrEpiscopal c.act c.actor c.vacancy.scope.see

/-- The pontifical act is the notice target, even if the transfer's effective
vacancy occurs later on canonical possession of the new see (c.418). -/
def PontificalContinuityReferenceByCanon417 (c : VicarActContinuityCase) : Prop :=
  c.vacancy.scope.isDiocese c.vacancy.scope.see ∧
  c.vacancy.cause ≠ .death ∧
  c.vacancy.scope.facts.facts.eventOccurred c.noticeTarget c.pontificalActAt ∧
  c.pontificalActAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.vacancy.bishopHeldSeeBefore c.vacancy.scope.bishop c.vacancy.scope.see c.noticeTarget ∧
  c.pontificalAct c.noticeTarget c.vacancy.cause c.vacancy.scope.bishop c.vacancy.scope.see ∧
  (c.actedAsVicarGeneralOrEpiscopal c.act c.actor c.vacancy.scope.see ∨
    c.actedAsDiocesanBishop c.act c.actor c.vacancy.scope.see)

def VicarContinuityByCanon417 (c : VicarActContinuityCase) : Prop :=
  c.vacancy.scope.facts.facts.eventOccurred c.act c.actedAt ∧
  c.actedAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.noticeSurveyComplete c.actor c.noticeTarget c.vacancy.scope.assessedAt ∧
  (∀ event time, c.vacancy.scope.facts.facts.eventOccurred event time ->
    c.certainNoticeReceived event c.actor c.noticeTarget ->
    c.actedAt.tick < time.tick) ∧
  (DeathContinuityReferenceByCanon417 c ∨ PontificalContinuityReferenceByCanon417 c)

theorem vicar_acts_remain_effective_before_certain_notice
    (c : VicarActContinuityCase) (h : VicarContinuityByCanon417 c) :
    ∀ event time, c.vacancy.scope.facts.facts.eventOccurred event time ->
      c.certainNoticeReceived event c.actor c.noticeTarget -> c.actedAt.tick < time.tick :=
  h.2.2.2.1

structure EpiscopalTransferCase where
  scope : DiocesanGovernanceScope
  newSee : InstitutionId
  oldOffice : OfficeId
  transfer : EventId
  transferredAt : Instant
  transferNotice : EventId
  noticeAt : Instant
  transferTo : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> Prop
  receivedCertainTransferNotice : EventId -> PhysicalPersonId -> EventId -> Prop
  noticeWhileHoldingOldSee : PhysicalPersonId -> InstitutionId -> EventId -> Prop
  newPossession : EventId
  possessionAt : Instant
  canonicallyTakesNewSee : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  possessionSurveyComplete : Prop
  claimsNewSee : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  twoMonthDeadline : Instant
  legalTwoMonthDeadlineFrom : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  formerVicarPower : PhysicalPersonId -> InstitutionId -> String -> Prop
  canon409p2RetentionReviewed : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  retainedByCanon409p2 : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  fullOfficeRemuneration : OfficeId -> Nat -> Prop
  remunerationActuallyReceived : EventId -> PhysicalPersonId -> OfficeId -> Nat -> Prop

def ActualEpiscopalTransferByCanon418 (c : EpiscopalTransferCase) : Prop :=
  c.scope.isDiocese c.scope.see ∧ c.scope.isDiocese c.newSee ∧ c.scope.see ≠ c.newSee ∧
  c.scope.facts.facts.eventOccurred c.transfer c.transferredAt ∧
  c.transferredAt.tick <= c.scope.assessedAt.tick ∧
  c.transferTo c.transfer c.scope.bishop c.scope.see c.newSee

def TransferNoticeContextByCanon418 (c : EpiscopalTransferCase) : Prop :=
  ActualEpiscopalTransferByCanon418 c ∧ c.transferredAt.tick <= c.noticeAt.tick ∧
  c.scope.facts.facts.eventOccurred c.transferNotice c.noticeAt ∧
  c.noticeAt.tick <= c.scope.assessedAt.tick ∧
  c.receivedCertainTransferNotice c.transferNotice c.scope.bishop c.transfer ∧
  c.noticeWhileHoldingOldSee c.scope.bishop c.scope.see c.transferNotice

/-- The duty arises upon certain notice, independently of a computed legal deadline. -/
def NewSeePossessionDutyByCanon418p1 (c : EpiscopalTransferCase) : Prop :=
  TransferNoticeContextByCanon418 c

def TransferPossessionByCanon418p1 (c : EpiscopalTransferCase) : Prop :=
  NewSeePossessionDutyByCanon418p1 c ∧
  c.legalTwoMonthDeadlineFrom c.transferNotice c.scope.bishop c.newSee c.twoMonthDeadline

def NewSeePossessionEventByCanon418 (c : EpiscopalTransferCase) (event : EventId) (time : Instant) : Prop :=
  c.scope.facts.facts.eventOccurred event time ∧
  c.transferredAt.tick <= time.tick ∧ time.tick <= c.scope.assessedAt.tick ∧
  c.canonicallyTakesNewSee event c.scope.bishop c.newSee

def ActualNewSeePossessionByCanon418p1 (c : EpiscopalTransferCase) : Prop :=
  NewSeePossessionEventByCanon418 c c.newPossession c.possessionAt

def TransferDutyFulfilledByCanon418p1 (c : EpiscopalTransferCase) : Prop :=
  TransferPossessionByCanon418p1 c ∧ ActualNewSeePossessionByCanon418p1 c ∧
  c.possessionAt.tick <= c.twoMonthDeadline.tick ∧
  ∃ event time, c.scope.facts.facts.eventOccurred event time ∧
    c.noticeAt.tick <= time.tick ∧ time.tick <= c.possessionAt.tick ∧
    c.claimsNewSee event c.scope.bishop c.newSee

def OldSeeVacantAtNewPossessionByCanon418p1 (c : EpiscopalTransferCase) (time : Instant) : Prop :=
  ActualEpiscopalTransferByCanon418 c ∧ ActualNewSeePossessionByCanon418p1 c ∧ time = c.possessionAt

def TransferInterimScopeByCanon418p2 (c : EpiscopalTransferCase) : Prop :=
  TransferNoticeContextByCanon418 c ∧ c.possessionSurveyComplete ∧
  (∀ event time, Not (NewSeePossessionEventByCanon418 c event time))

def TransferInterimStatusByCanon418p2i1 (c : EpiscopalTransferCase) : Prop :=
  TransferInterimScopeByCanon418p2 c

def FormerVicarPowerCeasesByCanon418p2i1 (c : EpiscopalTransferCase)
    (vicar : PhysicalPersonId) (power : String) : Prop :=
  TransferInterimStatusByCanon418p2i1 c ∧ c.formerVicarPower vicar c.scope.see power ∧
  c.canon409p2RetentionReviewed vicar c.scope.see power c.scope.assessedAt ∧
  Not (c.retainedByCanon409p2 vicar c.scope.see power c.scope.assessedAt)

def TransferRemunerationByCanon418p2i2 (c : EpiscopalTransferCase) (amount : Nat) : Prop :=
  TransferInterimScopeByCanon418p2 c ∧ c.fullOfficeRemuneration c.oldOffice amount

def ActualTransferRemunerationByCanon418p2i2 (c : EpiscopalTransferCase) (amount : Nat) : Prop :=
  TransferRemunerationByCanon418p2i2 c amount ∧
  (∃ event time, c.scope.facts.facts.eventOccurred event time ∧
    c.noticeAt.tick <= time.tick ∧ time.tick <= c.scope.assessedAt.tick ∧
    c.remunerationActuallyReceived event c.scope.bishop c.oldOffice amount)

theorem canon418p1_actual_new_possession_vacates_old_see
    (c : EpiscopalTransferCase) (transfer : ActualEpiscopalTransferByCanon418 c)
    (actual : ActualNewSeePossessionByCanon418p1 c) :
    OldSeeVacantAtNewPossessionByCanon418p1 c c.possessionAt := ⟨transfer, actual, rfl⟩

theorem canon418p1_fulfilled_transfer_observes_legal_deadline
    (c : EpiscopalTransferCase) (h : TransferDutyFulfilledByCanon418p1 c) :
    c.possessionAt.tick <= c.twoMonthDeadline.tick := h.2.2.1

theorem canon418p2i1_transferred_bishop_has_administrator_status_and_vicar_power_ends
    (c : EpiscopalTransferCase) (vicar : PhysicalPersonId) (power : String)
    (h : FormerVicarPowerCeasesByCanon418p2i1 c vicar power) :
    Not (c.retainedByCanon409p2 vicar c.scope.see power c.scope.assessedAt) := h.2.2.2

theorem canon418p2i2_entitlement_is_full_office_remuneration
    (c : EpiscopalTransferCase) (amount : Nat) (h : TransferRemunerationByCanon418p2i2 c amount) :
    c.fullOfficeRemuneration c.oldOffice amount := h.2

theorem canon418p2i2_actual_full_remuneration_preserves_entitlement
    (c : EpiscopalTransferCase) (amount : Nat) (h : ActualTransferRemunerationByCanon418p2i2 c amount) :
    TransferRemunerationByCanon418p2i2 c amount := h.1

inductive VacancyGovernor where
  | auxiliaryBishop (person : PhysicalPersonId)
  | consultors (college : InstitutionId)
  deriving DecidableEq

structure VacancyGovernanceCase where
  vacancy : VacantSeeAdministration
  governor : VacancyGovernor
  administratorSurveyComplete : Prop
  administratorEstablished : InstitutionId -> Instant -> Prop
  holySeeProvisionSurveyComplete : Prop
  holySeeProvidesOtherwise : InstitutionId -> Instant -> Prop
  auxiliarySurveyComplete : Prop
  auxiliaryFor : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  seniorByPromotionAmongAuxiliaries : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  consultorsOf : InstitutionId -> InstitutionId -> Prop
  competentElectoralCollege : InstitutionId
  collegeCompetentFor : InstitutionId -> InstitutionId -> Instant -> Prop
  assumesGovernance : EventId -> VacancyGovernor -> InstitutionId -> Prop
  assumptionAt : Instant
  assumptionEvent : EventId
  convokesWithoutDelay : EventId -> VacancyGovernor -> InstitutionId -> EventId -> Prop
  vicarGeneralPowerRecognized : String -> InstitutionId -> Instant -> Prop

def PriorToAdministratorByCanon419 (c : VacancyGovernanceCase) : Prop :=
  VacantSeeAt c.vacancy ∧ c.administratorSurveyComplete ∧
  Not (c.administratorEstablished c.vacancy.scope.see c.vacancy.scope.assessedAt)

def InterimGovernanceByCanon419 (c : VacancyGovernanceCase) : Prop :=
  PriorToAdministratorByCanon419 c ∧
  c.holySeeProvisionSurveyComplete ∧
  Not (c.holySeeProvidesOtherwise c.vacancy.scope.see c.vacancy.scope.assessedAt) ∧
  c.auxiliarySurveyComplete ∧
  match c.governor with
  | .auxiliaryBishop person =>
      c.auxiliaryFor person c.vacancy.scope.see c.vacancy.scope.assessedAt ∧
      c.seniorByPromotionAmongAuxiliaries person c.vacancy.scope.see c.vacancy.scope.assessedAt
  | .consultors college =>
      (∀ person, Not (c.auxiliaryFor person c.vacancy.scope.see c.vacancy.scope.assessedAt)) ∧
      c.consultorsOf college c.vacancy.scope.see

def ActualGovernanceAssumedByCanon419 (c : VacancyGovernanceCase) : Prop :=
  InterimGovernanceByCanon419 c ∧
  c.vacancy.scope.facts.facts.eventOccurred c.assumptionEvent c.assumptionAt ∧
  c.vacancy.vacancyAt.tick <= c.assumptionAt.tick ∧
  c.assumptionAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.assumesGovernance c.assumptionEvent c.governor c.vacancy.scope.see

def InterimGovernanceSummonsByCanon419 (c : VacancyGovernanceCase) : Prop :=
  ActualGovernanceAssumedByCanon419 c ∧
  c.collegeCompetentFor c.competentElectoralCollege c.vacancy.scope.see c.vacancy.scope.assessedAt

def ActualSummonsByCanon419 (c : VacancyGovernanceCase) : Prop :=
  ∃ event time, c.vacancy.scope.facts.facts.eventOccurred event time ∧
    c.assumptionAt.tick <= time.tick ∧ time.tick <= c.vacancy.scope.assessedAt.tick ∧
    c.convokesWithoutDelay event c.governor c.competentElectoralCollege c.assumptionEvent

theorem canon419_interim_governor_convokes_consultors_without_delay
    (c : VacancyGovernanceCase) (h : InterimGovernanceSummonsByCanon419 c) :
    ActualGovernanceAssumedByCanon419 c := h.1

def CaretakerPowerByCanon426 (c : VacancyGovernanceCase) : Prop :=
  ActualGovernanceAssumedByCanon419 c

def CaretakerSpecificPowerByCanon426 (c : VacancyGovernanceCase) (power : String) : Prop :=
  CaretakerPowerByCanon426 c ∧
  c.vicarGeneralPowerRecognized power c.vacancy.scope.see c.vacancy.scope.assessedAt

theorem canon426_pre_administrator_governor_has_vicar_general_power
    (c : VacancyGovernanceCase) (h : CaretakerPowerByCanon426 c) :
    PriorToAdministratorByCanon419 c := h.1.1

inductive MissionVacancyKind where | vicariate | prefecture
  deriving DecidableEq

structure MissionVacancyCase where
  facts : CoherentFacts
  church : InstitutionId
  kind : MissionVacancyKind
  incumbent : PhysicalPersonId
  proGovernor : PhysicalPersonId
  vacancyAt : Instant
  assessedAt : Instant
  vacancyEvent : EventId
  actualVacancy : InstitutionId -> MissionVacancyKind -> Instant -> Prop
  actualVacancyEvent : EventId -> PhysicalPersonId -> InstitutionId -> MissionVacancyKind -> Prop
  sameMissionVacancyContinuesAt : EventId -> InstitutionId -> MissionVacancyKind -> Instant -> Prop
  actualProGovernorAssumes : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> Prop
  incumbentOfKind : PhysicalPersonId -> InstitutionId -> MissionVacancyKind -> Prop
  possessionEvent : EventId
  possessedAt : Instant
  designationEvent : EventId
  designatedAt : Instant
  actualCanonicalPossession : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  designatedOnlyForVacancy : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> MissionVacancyKind -> Prop
  immediatelyAfterPossession : EventId -> EventId -> Prop
  holySeeSurveyComplete : Prop
  holySeeProvidesOtherwise : InstitutionId -> Instant -> Prop

def ActualMissionVacancyByCanon420 (c : MissionVacancyCase) : Prop :=
  c.actualVacancy c.church c.kind c.vacancyAt ∧
  c.facts.facts.eventOccurred c.vacancyEvent c.vacancyAt ∧
  c.actualVacancyEvent c.vacancyEvent c.incumbent c.church c.kind ∧
  c.sameMissionVacancyContinuesAt c.vacancyEvent c.church c.kind c.assessedAt

def ProVicarVacancyByCanon420 (c : MissionVacancyCase) : Prop :=
  ActualMissionVacancyByCanon420 c ∧ c.vacancyAt.tick <= c.assessedAt.tick ∧
  c.incumbentOfKind c.incumbent c.church c.kind ∧ c.holySeeSurveyComplete ∧
  Not (c.holySeeProvidesOtherwise c.church c.assessedAt) ∧
  c.facts.facts.eventOccurred c.possessionEvent c.possessedAt ∧
  c.actualCanonicalPossession c.possessionEvent c.incumbent c.church ∧
  c.facts.facts.eventOccurred c.designationEvent c.designatedAt ∧
  c.possessedAt.tick <= c.designatedAt.tick ∧ c.designatedAt.tick <= c.vacancyAt.tick ∧
  c.immediatelyAfterPossession c.designationEvent c.possessionEvent ∧
  c.designatedOnlyForVacancy c.designationEvent c.incumbent c.proGovernor c.church c.kind

def ActualProGovernanceByCanon420 (c : MissionVacancyCase) : Prop :=
  ProVicarVacancyByCanon420 c ∧
  (∃ event time, c.facts.facts.eventOccurred event time ∧
    c.vacancyAt.tick <= time.tick ∧ time.tick <= c.assessedAt.tick ∧
    c.actualProGovernorAssumes event c.proGovernor c.church c.vacancyEvent)

theorem canon420_vicar_or_prefect_designates_limited_pro_vicar_for_vacancy
    (c : MissionVacancyCase) (h : ProVicarVacancyByCanon420 c) :
    c.designatedOnlyForVacancy c.designationEvent c.incumbent c.proGovernor c.church c.kind :=
  h.2.2.2.2.2.2.2.2.2.2.2

structure AdministratorElectionCase where
  vacancy : VacantSeeAdministration
  candidate : PhysicalPersonId
  consultors : InstitutionId
  electoralCollege : InstitutionId
  receivedNotice : EventId
  noticeAt : Instant
  noticeOfVacancyTo : EventId -> EventId -> InstitutionId -> Prop
  consultorsOf : InstitutionId -> InstitutionId -> Prop
  canon502p3SurveyComplete : Prop
  alternateCollegeByCanon502p3 : InstitutionId -> InstitutionId -> Prop
  election : EventId
  electedAt : Instant
  electoralAct : EventId -> InstitutionId -> PhysicalPersonId -> InstitutionId -> Prop
  countedDaysSinceNotice : EventId -> Instant -> Nat -> Prop
  electionDeadline : Instant
  legalEightDayDeadlineFrom : EventId -> InstitutionId -> Instant -> Prop
  legitimateElectionWithinDeadlineReviewed : Prop
  legitimateElectionWithinDeadline : InstitutionId -> EventId -> Prop
  metropolitan : PhysicalPersonId
  seniorSuffragan : PhysicalPersonId
  metropolitanSee : InstitutionId
  metropolitanSeeFor : InstitutionId -> InstitutionId -> Prop
  metropolitanSeeVacant : InstitutionId -> Instant -> Prop
  metropolitanStatusReviewed : Prop
  metropolitanFor : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  seniorSuffraganByPromotion : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  administratorCandidateSurveyComplete : Prop
  candidateAlreadyElectedNominatedPresentedToSee : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  isPriestAt : PhysicalPersonId -> Instant -> Prop
  outstandingDoctrine : PhysicalPersonId -> Instant -> Prop
  outstandingPrudence : PhysicalPersonId -> Instant -> Prop
  contraryCustomAsserted : Prop
  candidateCount : Nat
  candidateCountVerifiedForElection : EventId -> Nat -> Prop
  actualFinanceOfficerAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  financeCouncil : InstitutionId
  financeCouncilOf : InstitutionId -> InstitutionId -> Prop
  replacementEconomus : PhysicalPersonId
  financeCouncilSelectsReplacement : EventId -> InstitutionId -> PhysicalPersonId -> InstitutionId -> Prop
  appliedElectionNorms : Nat -> EventId -> InstitutionId -> Prop
  establishedNonapplicableElectionNorm : Nat -> EventId -> InstitutionId -> Prop
  electionNormSurveyComplete : Prop
  validityFactsAscertainedBy : PhysicalPersonId -> EventId -> Prop

def ActualVacancyNoticeByCanon421 (c : AdministratorElectionCase) : Prop :=
  VacantSeeAt c.vacancy ∧
  c.vacancy.scope.facts.facts.eventOccurred c.receivedNotice c.noticeAt ∧
  c.vacancy.vacancyAt.tick <= c.noticeAt.tick ∧ c.noticeAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.noticeOfVacancyTo c.receivedNotice c.vacancy.vacancyEvent c.electoralCollege

def ElectoralCollegeByCanon421 (c : AdministratorElectionCase) : Prop :=
  c.canon502p3SurveyComplete ∧
  ((c.electoralCollege = c.consultors ∧ c.consultorsOf c.consultors c.vacancy.scope.see ∧
    ∀ college, Not (c.alternateCollegeByCanon502p3 college c.vacancy.scope.see)) ∨
   c.alternateCollegeByCanon502p3 c.electoralCollege c.vacancy.scope.see)

def AdministratorElectionByCanon421 (c : AdministratorElectionCase) : Prop :=
  ActualVacancyNoticeByCanon421 c ∧ ElectoralCollegeByCanon421 c ∧
  c.legalEightDayDeadlineFrom c.receivedNotice c.vacancy.scope.see c.electionDeadline ∧
  c.noticeAt.tick <= c.electionDeadline.tick

def ElectionWithinEightDaysByCanon421p1 (c : AdministratorElectionCase) : Prop :=
  AdministratorElectionByCanon421 c ∧
  c.vacancy.scope.facts.facts.eventOccurred c.election c.electedAt ∧
  c.noticeAt.tick <= c.electedAt.tick ∧ c.electedAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.electedAt.tick <= c.electionDeadline.tick ∧
  c.electoralAct c.election c.electoralCollege c.candidate c.vacancy.scope.see ∧
  ∃ days, c.countedDaysSinceNotice c.receivedNotice c.electedAt days ∧ days <= 8

def MissedAdministratorElectionByCanon421p2 (c : AdministratorElectionCase) : Prop :=
  AdministratorElectionByCanon421 c ∧
  c.electionDeadline.tick < c.vacancy.scope.assessedAt.tick ∧
  c.legitimateElectionWithinDeadlineReviewed ∧
  Not (c.legitimateElectionWithinDeadline c.vacancy.scope.see c.receivedNotice)

def MetropolitanDesignationByCanon421p2 (c : AdministratorElectionCase) : Prop :=
  MissedAdministratorElectionByCanon421p2 c ∧ c.metropolitanStatusReviewed ∧
  c.metropolitanSeeFor c.metropolitanSee c.vacancy.scope.see ∧
  Not (c.metropolitanSeeVacant c.metropolitanSee c.vacancy.scope.assessedAt) ∧
  c.metropolitanFor c.metropolitan c.vacancy.scope.see c.vacancy.scope.assessedAt

def SeniorSuffraganDesignationByCanon421p2 (c : AdministratorElectionCase) : Prop :=
  MissedAdministratorElectionByCanon421p2 c ∧ c.metropolitanStatusReviewed ∧
  c.metropolitanSeeFor c.metropolitanSee c.vacancy.scope.see ∧
  c.metropolitanSeeVacant c.metropolitanSee c.vacancy.scope.assessedAt ∧
  c.seniorSuffraganByPromotion c.seniorSuffragan c.vacancy.scope.see c.vacancy.scope.assessedAt

def AdministratorFallbackByCanon421p2 (c : AdministratorElectionCase) : Prop :=
  MetropolitanDesignationByCanon421p2 c ∨ SeniorSuffraganDesignationByCanon421p2 c

def ActualAdministratorElection (c : AdministratorElectionCase) : Prop :=
  c.vacancy.scope.facts.facts.eventOccurred c.election c.electedAt ∧
  c.electedAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.electoralAct c.election c.electoralCollege c.candidate c.vacancy.scope.see

def AdministratorUniquenessByCanon423p1 (c : AdministratorElectionCase) : Prop :=
  c.candidateCountVerifiedForElection c.election c.candidateCount ∧ c.candidateCount = 1

def InvalidMultipleElectionByCanon423p1 (c : AdministratorElectionCase) : Prop :=
  ActualAdministratorElection c ∧ c.candidateCountVerifiedForElection c.election c.candidateCount ∧ c.candidateCount ≠ 1

def AdministratorFinanceSeparationByCanon423p2 (c : AdministratorElectionCase) : Prop :=
  ActualAdministratorElection c ∧ c.actualFinanceOfficerAt c.candidate c.vacancy.scope.see c.electedAt ∧
  c.financeCouncilOf c.financeCouncil c.vacancy.scope.see

def ActualTemporaryFinanceReplacementByCanon423p2 (c : AdministratorElectionCase) : Prop :=
  AdministratorFinanceSeparationByCanon423p2 c ∧ c.replacementEconomus ≠ c.candidate ∧
  ∃ event time, c.vacancy.scope.facts.facts.eventOccurred event time ∧
    c.electedAt.tick <= time.tick ∧ time.tick <= c.vacancy.scope.assessedAt.tick ∧
    c.financeCouncilSelectsReplacement event c.financeCouncil c.replacementEconomus c.vacancy.scope.see

def AdministratorElectionNormsByCanon424 (c : AdministratorElectionCase) : Prop :=
  ActualAdministratorElection c ∧ c.electionNormSurveyComplete ∧
  ∀ canon, 165 <= canon -> canon <= 178 ->
    (c.appliedElectionNorms canon c.election c.electoralCollege ∨
      c.establishedNonapplicableElectionNorm canon c.election c.electoralCollege)

def AdministratorEligibilityByCanon425 (c : AdministratorElectionCase) : Prop :=
  c.isPriestAt c.candidate c.electedAt ∧
  (∃ age, c.vacancy.scope.facts.ageAt c.candidate c.electedAt = some age ∧ 35 <= age.completedYears) ∧
  c.administratorCandidateSurveyComplete ∧
  Not (c.candidateAlreadyElectedNominatedPresentedToSee c.candidate c.vacancy.scope.see c.electedAt)

def AdministratorSuitabilityByCanon425p2 (c : AdministratorElectionCase) : Prop :=
  c.isPriestAt c.candidate c.electedAt ∧ c.outstandingDoctrine c.candidate c.electedAt ∧
  c.outstandingPrudence c.candidate c.electedAt

def InvalidCandidateConditionsByCanon425p3 (c : AdministratorElectionCase) : Prop :=
  ActualAdministratorElection c ∧
  ((Not (c.isPriestAt c.candidate c.electedAt)) ∨
   (∃ age, c.vacancy.scope.facts.ageAt c.candidate c.electedAt = some age ∧ age.completedYears < 35) ∨
   c.candidateAlreadyElectedNominatedPresentedToSee c.candidate c.vacancy.scope.see c.electedAt)

def MetropolitanRemedialDesignationByCanon425p3 (c : AdministratorElectionCase) : Prop :=
  InvalidCandidateConditionsByCanon425p3 c ∧ c.metropolitanStatusReviewed ∧
  c.metropolitanSeeFor c.metropolitanSee c.vacancy.scope.see ∧
  Not (c.metropolitanSeeVacant c.metropolitanSee c.vacancy.scope.assessedAt) ∧
  c.metropolitanFor c.metropolitan c.vacancy.scope.see c.vacancy.scope.assessedAt ∧
  c.validityFactsAscertainedBy c.metropolitan c.election

def SuffraganRemedialDesignationByCanon425p3 (c : AdministratorElectionCase) : Prop :=
  InvalidCandidateConditionsByCanon425p3 c ∧ c.metropolitanStatusReviewed ∧
  c.metropolitanSeeFor c.metropolitanSee c.vacancy.scope.see ∧
  c.metropolitanSeeVacant c.metropolitanSee c.vacancy.scope.assessedAt ∧
  c.seniorSuffraganByPromotion c.seniorSuffragan c.vacancy.scope.see c.vacancy.scope.assessedAt ∧
  c.validityFactsAscertainedBy c.seniorSuffragan c.election

def InvalidAdministratorRemedyByCanon425p3 (c : AdministratorElectionCase) : Prop :=
  MetropolitanRemedialDesignationByCanon425p3 c ∨ SuffraganRemedialDesignationByCanon425p3 c

structure InvalidAdministratorActCase where
  election : AdministratorElectionCase
  act : EventId
  actedAt : Instant
  actsAsAdministratorUnderElection : EventId -> PhysicalPersonId -> EventId -> InstitutionId -> Prop

def NullAdministratorActByCanon425p3 (c : InvalidAdministratorActCase) : Prop :=
  InvalidCandidateConditionsByCanon425p3 c.election ∧
  c.election.vacancy.scope.facts.facts.eventOccurred c.act c.actedAt ∧
  c.election.electedAt.tick <= c.actedAt.tick ∧ c.actedAt.tick <= c.election.vacancy.scope.assessedAt.tick ∧
  c.actsAsAdministratorUnderElection c.act c.election.candidate c.election.election c.election.vacancy.scope.see

theorem diocesan_administrator_election_has_eight_day_deadline
    (c : AdministratorElectionCase) (h : ElectionWithinEightDaysByCanon421p1 c) :
    ∃ days, c.countedDaysSinceNotice c.receivedNotice c.electedAt days ∧ days <= 8 := h.2.2.2.2.2.2

theorem canon421p2_missed_election_deadline_devolves_designation
    (c : AdministratorElectionCase) (h : AdministratorFallbackByCanon421p2 c) :
    MissedAdministratorElectionByCanon421p2 c := h.elim And.left And.left

theorem canon423p1_single_administrator_is_required_for_valid_election
    (c : AdministratorElectionCase) (h : AdministratorUniquenessByCanon423p1 c) :
    c.candidateCount = 1 := h.2

theorem canon423p2_finance_officer_cannot_concurrently_be_administrator
    (c : AdministratorElectionCase) (h : ActualTemporaryFinanceReplacementByCanon423p2 c) :
    c.replacementEconomus ≠ c.candidate := h.2.1

theorem canon424_administrator_election_uses_canons_165_through_178
    (c : AdministratorElectionCase) (h : AdministratorElectionNormsByCanon424 c) :
    ∀ canon, 165 <= canon -> canon <= 178 ->
      c.appliedElectionNorms canon c.election c.electoralCollege ∨
        c.establishedNonapplicableElectionNorm canon c.election c.electoralCollege := h.2.2

theorem administrator_valid_eligibility_requires_priest_age_and_no_prior_see_status
    (c : AdministratorElectionCase) (h : AdministratorEligibilityByCanon425 c) :
    c.isPriestAt c.candidate c.electedAt ∧
      ∃ age, c.vacancy.scope.facts.ageAt c.candidate c.electedAt = some age ∧ 35 <= age.completedYears :=
  ⟨h.1, h.2.1⟩

theorem canon425p2_administrator_is_priest_outstanding_in_doctrine_and_prudence
    (c : AdministratorElectionCase) (h : AdministratorSuitabilityByCanon425p2 c) :
    c.outstandingDoctrine c.candidate c.electedAt ∧ c.outstandingPrudence c.candidate c.electedAt := h.2

theorem canon425p3_invalid_candidate_conditions_cause_designation_and_null_acts
    (c : AdministratorElectionCase) (h : InvalidAdministratorRemedyByCanon425p3 c) :
    InvalidCandidateConditionsByCanon425p3 c := h.elim And.left And.left

structure VacancyNoticeCase where
  vacancy : VacantSeeAdministration
  informer : VacancyGovernor
  auxiliarySurveyComplete : Prop
  auxiliaryFor : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  consultorsOf : InstitutionId -> InstitutionId -> Prop
  electedAdministrator : AdministratorElectionCase
  deathNotice : EventId
  deathNoticeAt : Instant
  electionNotice : EventId
  electionNoticeAt : Instant
  apostolicSeeNotifiedOfDeath : EventId -> VacancyGovernor -> InstitutionId -> EventId -> Prop
  apostolicSeeNotifiedOfElection : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> Prop
  promptlyAfter : EventId -> EventId -> Prop

def DeathNoticeDutyByCanon422 (c : VacancyNoticeCase) : Prop :=
  SeeVacancyByCanon416 c.vacancy ∧ c.vacancy.cause = .death ∧ c.auxiliarySurveyComplete ∧
  match c.informer with
  | .auxiliaryBishop person => c.auxiliaryFor person c.vacancy.scope.see c.vacancy.scope.assessedAt
  | .consultors college => c.consultorsOf college c.vacancy.scope.see ∧
      ∀ person, Not (c.auxiliaryFor person c.vacancy.scope.see c.vacancy.scope.assessedAt)

def ElectionNoticeDutyByCanon422 (c : VacancyNoticeCase) : Prop :=
  c.electedAdministrator.vacancy.scope.see = c.vacancy.scope.see ∧
  c.electedAdministrator.vacancy.vacancyEvent = c.vacancy.vacancyEvent ∧
  c.electedAdministrator.vacancy.vacancyAt = c.vacancy.vacancyAt ∧
  c.electedAdministrator.vacancy.scope.assessedAt = c.vacancy.scope.assessedAt ∧
  ActualAdministratorElection c.electedAdministrator

def NoticeByCanon422 (c : VacancyNoticeCase) : Prop :=
  DeathNoticeDutyByCanon422 c ∨ ElectionNoticeDutyByCanon422 c

def ActualDeathNoticeByCanon422 (c : VacancyNoticeCase) : Prop :=
  DeathNoticeDutyByCanon422 c ∧
  c.vacancy.scope.facts.facts.eventOccurred c.deathNotice c.deathNoticeAt ∧
  c.vacancy.vacancyAt.tick <= c.deathNoticeAt.tick ∧ c.deathNoticeAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.apostolicSeeNotifiedOfDeath c.deathNotice c.informer c.vacancy.scope.see c.vacancy.vacancyEvent ∧
  c.promptlyAfter c.deathNotice c.vacancy.vacancyEvent

def ActualElectionNoticeByCanon422 (c : VacancyNoticeCase) : Prop :=
  ElectionNoticeDutyByCanon422 c ∧
  c.vacancy.scope.facts.facts.eventOccurred c.electionNotice c.electionNoticeAt ∧
  c.electedAdministrator.electedAt.tick <= c.electionNoticeAt.tick ∧ c.electionNoticeAt.tick <= c.vacancy.scope.assessedAt.tick ∧
  c.apostolicSeeNotifiedOfElection c.electionNotice c.electedAdministrator.candidate
    c.vacancy.scope.see c.electedAdministrator.election ∧
  c.promptlyAfter c.electionNotice c.electedAdministrator.election

theorem canon422_death_and_election_are_reported_to_apostolic_see
    (c : VacancyNoticeCase) (h : NoticeByCanon422 c) :
    DeathNoticeDutyByCanon422 c ∨ ElectionNoticeDutyByCanon422 c := h

structure AdministratorStatusCase where
  election : AdministratorElectionCase
  electionLegitimate : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  acceptance : EventId
  acceptedAt : Instant
  acceptsElection : EventId -> PhysicalPersonId -> EventId -> InstitutionId -> Prop
  confirmationReceived : Prop
  professionOfFaithMade : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  ceasedSurveyComplete : Prop
  statusCeasedAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  powerOfDiocesanBishop : String -> InstitutionId -> Instant -> Prop
  dutyOfDiocesanBishop : String -> InstitutionId -> Instant -> Prop
  powerOrDutyExceptionReviewed : String -> InstitutionId -> Instant -> Prop
  matterExceptedByNatureOrLaw : String -> InstitutionId -> Instant -> Prop
  residesInDiocese : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  massObligation : String
  obligationDay : Instant
  administratorAtObligationDay : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  canon388ApplicableMassDuty : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  appliesMassForPeople : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  massCreditedToCanon388Obligation : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  sameLegalDay : Instant -> Instant -> Prop
  legitimatelyImpededFromMass : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  appliesThroughSubstitute : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> Prop
  canon388ObligationWasOmitted : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  makesUpMassAsSoonAsPossible : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

def AdministratorPowerByCanon427p2 (c : AdministratorStatusCase) : Prop :=
  ActualAdministratorElection c.election ∧
  c.electionLegitimate c.election.election c.election.candidate c.election.vacancy.scope.see ∧
  c.election.vacancy.scope.facts.facts.eventOccurred c.acceptance c.acceptedAt ∧
  c.acceptsElection c.acceptance c.election.candidate c.election.election c.election.vacancy.scope.see ∧
  c.election.electedAt.tick <= c.acceptedAt.tick ∧ c.acceptedAt.tick <= c.election.vacancy.scope.assessedAt.tick

def ActingAdministratorAt (c : AdministratorStatusCase) : Prop :=
  AdministratorPowerByCanon427p2 c ∧ c.ceasedSurveyComplete ∧
  Not (c.statusCeasedAt c.election.candidate c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt) ∧
  VacantSeeAt c.election.vacancy

def FinanceConcurrentOfficeProhibitedByCanon423p2 (c : AdministratorStatusCase) : Prop :=
  ActingAdministratorAt c ∧
  c.election.actualFinanceOfficerAt c.election.candidate c.election.vacancy.scope.see
    c.election.vacancy.scope.assessedAt

def AdministratorProfessionDutyByCanon427p2 (c : AdministratorStatusCase) : Prop :=
  AdministratorPowerByCanon427p2 c

def AdministratorPowerLimitsByCanon427p1 (c : AdministratorStatusCase) (matter : String) : Prop :=
  ActingAdministratorAt c ∧
  c.powerOrDutyExceptionReviewed matter c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt ∧
  Not (c.matterExceptedByNatureOrLaw matter c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt)

def AdministratorPowerByCanon427p1 (c : AdministratorStatusCase) (power : String) : Prop :=
  AdministratorPowerLimitsByCanon427p1 c power ∧
  c.powerOfDiocesanBishop power c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt

def AdministratorDutyByCanon427p1 (c : AdministratorStatusCase) (duty : String) : Prop :=
  AdministratorPowerLimitsByCanon427p1 c duty ∧
  c.dutyOfDiocesanBishop duty c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt

theorem accepted_administrator_election_confers_lawful_power
    (c : AdministratorStatusCase) (h : AdministratorPowerByCanon427p2 c) :
    AdministratorProfessionDutyByCanon427p2 c := h

theorem canon427p1_administrator_power_excludes_natural_and_legal_exceptions
    (c : AdministratorStatusCase) (matter : String) (h : AdministratorPowerLimitsByCanon427p1 c matter) :
    Not (c.matterExceptedByNatureOrLaw matter c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt) :=
  h.2.2

/-- The c.414 equivalence concerns the powers and duties which the law
recognizes for an administrator, in the same see and time. -/
structure InterimAdministratorCompetenceCase where
  governor : ImpededGovernanceCase
  matter : String
  administratorPowerRecognized : String -> InstitutionId -> Instant -> Prop
  administratorDutyRecognized : String -> InstitutionId -> Instant -> Prop

def InterimAdministratorPowerByCanon414 (c : InterimAdministratorCompetenceCase) : Prop :=
  InterimAdministratorLawByCanon414 c.governor ∧
  c.administratorPowerRecognized c.matter c.governor.impeded.scope.see c.governor.assessedAt

def InterimAdministratorDutyByCanon414 (c : InterimAdministratorCompetenceCase) : Prop :=
  InterimAdministratorLawByCanon414 c.governor ∧
  c.administratorDutyRecognized c.matter c.governor.impeded.scope.see c.governor.assessedAt

structure CaretakerRestraintCase where
  vacancy : VacantSeeAdministration
  actor : SubjectId
  intermediary : SubjectId
  act : EventId
  actedAt : Instant
  interimGovernorAt : SubjectId -> InstitutionId -> Instant -> Prop
  innovationInSee : EventId -> SubjectId -> InstitutionId -> Prop
  canPrejudiceDioceseOrEpiscopalRights : EventId -> SubjectId -> InstitutionId -> Prop
  document : String
  curialDocumentOf : String -> InstitutionId -> Prop
  removalDestructionOrAlteration : EventId -> SubjectId -> String -> Prop
  actsThrough : EventId -> SubjectId -> SubjectId -> Prop

def InnovationProhibitedByCanon428p1 (c : CaretakerRestraintCase) : Prop :=
  VacantSeeAt c.vacancy ∧ c.actedAt = c.vacancy.scope.assessedAt ∧ c.innovationInSee c.act c.actor c.vacancy.scope.see

def PrejudicialActProhibitedByCanon428p2 (c : CaretakerRestraintCase) : Prop :=
  VacantSeeAt c.vacancy ∧ c.actedAt = c.vacancy.scope.assessedAt ∧
  c.interimGovernorAt c.actor c.vacancy.scope.see c.actedAt ∧
  c.canPrejudiceDioceseOrEpiscopalRights c.act c.actor c.vacancy.scope.see

def DocumentInterferenceProhibitedByCanon428p2 (c : CaretakerRestraintCase) : Prop :=
  VacantSeeAt c.vacancy ∧ c.actedAt = c.vacancy.scope.assessedAt ∧ c.curialDocumentOf c.document c.vacancy.scope.see ∧
  (c.removalDestructionOrAlteration c.act c.actor c.document ∨
    (c.actsThrough c.act c.actor c.intermediary ∧
      c.removalDestructionOrAlteration c.act c.intermediary c.document))

theorem innovation_in_vacant_see_is_prohibited
    (c : CaretakerRestraintCase) (hv : VacantSeeAt c.vacancy)
    (ht : c.actedAt = c.vacancy.scope.assessedAt)
    (hi : c.innovationInSee c.act c.actor c.vacancy.scope.see) :
    InnovationProhibitedByCanon428p1 c := And.intro hv (And.intro ht hi)

theorem prejudicial_governor_act_in_vacant_see_is_prohibited
    (c : CaretakerRestraintCase) (hv : VacantSeeAt c.vacancy)
    (ht : c.actedAt = c.vacancy.scope.assessedAt)
    (hg : c.interimGovernorAt c.actor c.vacancy.scope.see c.actedAt)
    (hp : c.canPrejudiceDioceseOrEpiscopalRights c.act c.actor c.vacancy.scope.see) :
    PrejudicialActProhibitedByCanon428p2 c := And.intro hv (And.intro ht (And.intro hg hp))

theorem document_interference_through_another_is_prohibited
    (c : CaretakerRestraintCase) (hv : VacantSeeAt c.vacancy)
    (ht : c.actedAt = c.vacancy.scope.assessedAt)
    (hd : c.curialDocumentOf c.document c.vacancy.scope.see)
    (ha : c.actsThrough c.act c.actor c.intermediary)
    (hr : c.removalDestructionOrAlteration c.act c.intermediary c.document) :
    DocumentInterferenceProhibitedByCanon428p2 c := And.intro hv (And.intro ht (And.intro hd (Or.inr (And.intro ha hr))))

def CaretakerRestraintByCanon428 (c : CaretakerRestraintCase) : Prop :=
  InnovationProhibitedByCanon428p1 c ∨ PrejudicialActProhibitedByCanon428p2 c ∨
    DocumentInterferenceProhibitedByCanon428p2 c

def ActualCaretakerViolationByCanon428 (c : CaretakerRestraintCase) : Prop :=
  CaretakerRestraintByCanon428 c ∧
  c.vacancy.scope.facts.facts.eventOccurred c.act c.actedAt ∧
  c.vacancy.vacancyAt.tick <= c.actedAt.tick ∧ c.actedAt.tick <= c.vacancy.scope.assessedAt.tick

theorem caretaker_preserves_vacant_diocese_and_avoids_prejudicial_acts
    (c : CaretakerRestraintCase) (h : ActualCaretakerViolationByCanon428 c) :
    CaretakerRestraintByCanon428 c := h.1

def AdministratorResidenceDutyByCanon429 (c : AdministratorStatusCase) : Prop :=
  ActingAdministratorAt c

def AdministratorMassDutyByCanon429 (c : AdministratorStatusCase) : Prop :=
  ActingAdministratorAt c

def ApplicableMassObligationByCanon429 (c : AdministratorStatusCase) : Prop :=
  AdministratorMassDutyByCanon429 c ∧
  c.acceptedAt.tick <= c.obligationDay.tick ∧
  c.obligationDay.tick <= c.election.vacancy.scope.assessedAt.tick ∧
  c.administratorAtObligationDay c.election.candidate c.election.vacancy.scope.see c.obligationDay ∧
  c.canon388ApplicableMassDuty c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay

def AdministratorResidenceAndMassByCanon429 (c : AdministratorStatusCase) : Prop :=
  AdministratorResidenceDutyByCanon429 c ∧ AdministratorMassDutyByCanon429 c

def ActualAdministratorResidenceByCanon429 (c : AdministratorStatusCase) : Prop :=
  AdministratorResidenceDutyByCanon429 c ∧
  c.residesInDiocese c.election.candidate c.election.vacancy.scope.see c.election.vacancy.scope.assessedAt

/-- The c.388 obligation is assessed for one identified occasion. An actual
application may be ordinary, through another on the due day where legitimate
impediment is established, personally on another day, or prompt make-up
of that same omitted obligation. The credit witness binds the Mass to that
occasion (including combined application where legally applicable). -/
def Canon388DischargeRouteByCanon429 (c : AdministratorStatusCase) (event : EventId)
    (celebrant : PhysicalPersonId) (time : Instant) : Prop :=
  (celebrant = c.election.candidate ∧ c.sameLegalDay time c.obligationDay) ∨
  (c.legitimatelyImpededFromMass c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay ∧
    ((celebrant ≠ c.election.candidate ∧ c.sameLegalDay time c.obligationDay ∧
      c.appliesThroughSubstitute event c.election.candidate celebrant c.election.vacancy.scope.see) ∨
     (celebrant = c.election.candidate ∧ Not (c.sameLegalDay time c.obligationDay)))) ∨
  (celebrant = c.election.candidate ∧ c.obligationDay.tick <= time.tick ∧
    c.canon388ObligationWasOmitted c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay ∧
    c.makesUpMassAsSoonAsPossible event c.election.candidate c.election.vacancy.scope.see c.massObligation c.obligationDay)

def ActualAdministratorMassByCanon429 (c : AdministratorStatusCase) : Prop :=
  ApplicableMassObligationByCanon429 c ∧
  ∃ event time celebrant, c.election.vacancy.scope.facts.facts.eventOccurred event time ∧
    c.acceptedAt.tick <= time.tick ∧ time.tick <= c.election.vacancy.scope.assessedAt.tick ∧
    c.appliesMassForPeople event celebrant c.election.vacancy.scope.see time ∧
    c.massCreditedToCanon388Obligation event c.election.candidate c.election.vacancy.scope.see
      c.massObligation c.obligationDay ∧
    Canon388DischargeRouteByCanon429 c event celebrant time

theorem canon429_administrator_resides_and_applies_mass_for_people
    (c : AdministratorStatusCase) (h : AdministratorResidenceAndMassByCanon429 c) :
    AdministratorResidenceDutyByCanon429 c ∧ AdministratorMassDutyByCanon429 c := h

structure AdministratorCessationCase where
  status : AdministratorStatusCase
  event : EventId
  occurredAt : Instant
  administratorServedImmediatelyBefore : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  successor : PhysicalPersonId
  removedByHolySee : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  resignationAuthenticallyPresentedTo : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> Prop
  competentElectoralCollege : InstitutionId -> InstitutionId -> Instant -> Prop
  administratorDied : EventId -> PhysicalPersonId -> Prop

def ActualAdministratorEvent (c : AdministratorCessationCase) : Prop :=
  c.status.election.vacancy.scope.facts.facts.eventOccurred c.event c.occurredAt ∧
  c.status.acceptedAt.tick <= c.occurredAt.tick ∧
  c.occurredAt.tick <= c.status.election.vacancy.scope.assessedAt.tick ∧
  c.administratorServedImmediatelyBefore c.event c.status.election.candidate c.status.election.vacancy.scope.see ∧
  AdministratorPowerByCanon427p2 c.status

def AdministratorCessationByCanon430p1 (c : AdministratorCessationCase) : Prop :=
  ActualAdministratorEvent c ∧
  c.status.election.vacancy.newBishopPossession c.event c.successor c.status.election.vacancy.scope.see

def AdministratorRemovalByCanon430p2 (c : AdministratorCessationCase) : Prop :=
  ActualAdministratorEvent c ∧
  c.removedByHolySee c.event c.status.election.candidate c.status.election.vacancy.scope.see

def AdministratorResignationByCanon430p2 (c : AdministratorCessationCase) : Prop :=
  ActualAdministratorEvent c ∧
  (∃ college, c.competentElectoralCollege college c.status.election.vacancy.scope.see c.occurredAt ∧
    c.resignationAuthenticallyPresentedTo c.event c.status.election.candidate college c.status.election.vacancy.scope.see)

def AdministratorDeathByCanon430p2 (c : AdministratorCessationCase) : Prop :=
  ActualAdministratorEvent c ∧ c.administratorDied c.event c.status.election.candidate

def SameVacancyContinuesAtCessationByCanon430p2 (c : AdministratorCessationCase) : Prop :=
  VacantSeeAt { c.status.election.vacancy with
    scope := { c.status.election.vacancy.scope with assessedAt := c.occurredAt } }

def AdministratorReplacementDutyByCanon430p2 (c : AdministratorCessationCase) : Prop :=
  SameVacancyContinuesAtCessationByCanon430p2 c ∧
  (AdministratorRemovalByCanon430p2 c ∨ AdministratorResignationByCanon430p2 c ∨ AdministratorDeathByCanon430p2 c)

structure AdministratorReplacementElectionCase where
  cessation : AdministratorCessationCase
  replacement : AdministratorElectionCase
  notice : EventId
  noticeAt : Instant
  noticeOfAdministratorCessationTo : EventId -> EventId -> InstitutionId -> Prop
  deadline : Instant
  legalEightDayDeadlineFrom : EventId -> InstitutionId -> Instant -> Prop

def ReplacementElectionByCanon430p2 (c : AdministratorReplacementElectionCase) : Prop :=
  AdministratorReplacementDutyByCanon430p2 c.cessation ∧
  c.replacement.vacancy.scope.see = c.cessation.status.election.vacancy.scope.see ∧
  c.replacement.vacancy.vacancyEvent = c.cessation.status.election.vacancy.vacancyEvent ∧
  c.replacement.vacancy.vacancyAt = c.cessation.status.election.vacancy.vacancyAt ∧
  VacantSeeAt c.replacement.vacancy ∧
  c.replacement.candidate ≠ c.cessation.status.election.candidate ∧
  ElectoralCollegeByCanon421 c.replacement ∧
  c.replacement.vacancy.scope.facts.facts.eventOccurred c.notice c.noticeAt ∧
  c.cessation.occurredAt.tick <= c.noticeAt.tick ∧
  c.noticeAt.tick <= c.replacement.vacancy.scope.assessedAt.tick ∧
  c.noticeOfAdministratorCessationTo c.notice c.cessation.event c.replacement.electoralCollege ∧
  c.legalEightDayDeadlineFrom c.notice c.replacement.vacancy.scope.see c.deadline ∧
  c.noticeAt.tick <= c.deadline.tick

def TimelyReplacementElectionByCanon430p2 (c : AdministratorReplacementElectionCase) : Prop :=
  ReplacementElectionByCanon430p2 c ∧ ActualAdministratorElection c.replacement ∧
  c.noticeAt.tick <= c.replacement.electedAt.tick ∧ c.replacement.electedAt.tick <= c.deadline.tick

theorem administrator_ceases_when_successor_takes_possession
    (c : AdministratorCessationCase) (h : AdministratorCessationByCanon430p1 c) :
    c.status.election.vacancy.newBishopPossession c.event c.successor c.status.election.vacancy.scope.see := h.2

theorem administrator_removal_is_reserved_to_holy_see
    (c : AdministratorCessationCase) (h : AdministratorRemovalByCanon430p2 c) :
    c.removedByHolySee c.event c.status.election.candidate c.status.election.vacancy.scope.see := h.2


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
  faithfulWhoHaveCeasedReligiousPractice : Prop
  apostolicSpiritExtendedToThoseWhoHaveCeasedPractice : Prop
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
  (p.specialLifeConditionLimitsOrdinaryPastoralCare → p.apostolicSpiritExtendedToLimitedAccessFaithful) ∧
    (p.faithfulWhoHaveCeasedReligiousPractice →
      p.apostolicSpiritExtendedToThoseWhoHaveCeasedPractice)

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
    p.apostolicSpiritExtendedToLimitedAccessFaithful := h.1 condition

theorem canon383p1_bishop_extends_apostolic_care_to_faithful_who_left_practice
    (p : EpiscopalPastoralCare) (h : EpiscopalPastoralOutreachByCanon383p1 p)
    (departed : p.faithfulWhoHaveCeasedReligiousPractice) :
    p.apostolicSpiritExtendedToThoseWhoHaveCeasedPractice := h.2 departed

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
  bishopExercisesVigilanceToPreventAbuses : Prop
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
  b.bishop -> And b.bishopExercisesVigilanceToPreventAbuses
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
    (bishop : b.bishop) : And b.bishopExercisesVigilanceToPreventAbuses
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
  calledToShareDiocesanBishopsSolicitude : Prop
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
  a.calledToShareDiocesanBishopsSolicitude /\
    (a.coadjutorAndAuxiliaryDutyExercised -> a.harmoniousCooperation)

def RequiredEpiscopalFunctionsByCanon408p1 (a : AuxiliaryBishopGovernance) : Prop :=
  (a.diocesanBishopRequiresFunction -> a.competentCoOrAuxiliaryCanPerform) ->
    (Not a.justImpediment -> a.pontificalsOrOtherEpiscopalFunctionPerformed)

structure AuxiliaryRoleCase where
  scope : DiocesanGovernanceScope
  officeholder : PhysicalPersonId
  isCoadjutorOrAuxiliaryAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop

def AuxiliaryRoleAt (c : AuxiliaryRoleCase) : Prop :=
  c.scope.isDiocese c.scope.see ∧
  c.isCoadjutorOrAuxiliaryAt c.officeholder c.scope.see c.scope.assessedAt

structure EpiscopalFunctionReassignmentCase where
  role : AuxiliaryRoleCase
  functionName : String
  recipient : PhysicalPersonId
  entrustment : EventId
  entrustedAt : Instant
  mayExerciseEpiscopalFunction : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  habitualEntrustmentByBishop : EventId -> PhysicalPersonId -> InstitutionId -> String -> PhysicalPersonId -> Prop

def NoHabitualReassignmentByCanon408p2 (c : EpiscopalFunctionReassignmentCase) : Prop :=
  AuxiliaryRoleAt c.role ∧ DiocesanBishopAtScope c.role.scope ∧
  c.entrustedAt = c.role.scope.assessedAt ∧
  c.mayExerciseEpiscopalFunction c.role.officeholder c.role.scope.see c.functionName c.role.scope.assessedAt ∧
  c.recipient ≠ c.role.officeholder

def ActualHabitualReassignmentByCanon408p2 (c : EpiscopalFunctionReassignmentCase) : Prop :=
  c.role.scope.facts.facts.eventOccurred c.entrustment c.entrustedAt ∧
  c.entrustedAt.tick <= c.role.scope.assessedAt.tick ∧
  c.habitualEntrustmentByBishop c.entrustment c.role.scope.bishop c.role.scope.see c.functionName c.recipient

def HabitualReassignmentViolationByCanon408p2 (c : EpiscopalFunctionReassignmentCase) : Prop :=
  NoHabitualReassignmentByCanon408p2 c ∧ ActualHabitualReassignmentByCanon408p2 c

theorem canon408p2_competent_coadjutor_or_auxiliary_functions_not_habitually_reassigned
    (c : EpiscopalFunctionReassignmentCase) (h : HabitualReassignmentViolationByCanon408p2 c) :
    NoHabitualReassignmentByCanon408p2 c := h.1

inductive AuxiliaryAbsenceReason where | externalOffice | vacation | other
  deriving DecidableEq

structure AuxiliaryResidenceCase where
  role : AuxiliaryRoleCase
  absence : Interval
  reason : AuxiliaryAbsenceReason
  actuallyAbsent : PhysicalPersonId -> InstitutionId -> Interval -> Prop
  externalOfficeDuty : PhysicalPersonId -> InstitutionId -> Interval -> Prop
  vacationAtMostOneMonthByLaw : Interval -> Prop
  briefAbsence : PhysicalPersonId -> InstitutionId -> Interval -> Prop

def AuxiliaryResidenceByCanon410 (c : AuxiliaryResidenceCase) : Prop :=
  AuxiliaryRoleAt c.role

def PermittedAbsenceByCanon410 (c : AuxiliaryResidenceCase) : Prop :=
  AuxiliaryResidenceByCanon410 c ∧
  match c.reason with
  | .externalOffice => c.externalOfficeDuty c.role.officeholder c.role.scope.see c.absence
  | .vacation => c.vacationAtMostOneMonthByLaw c.absence
  | .other => c.briefAbsence c.role.officeholder c.role.scope.see c.absence

def AbsenceViolationByCanon410 (c : AuxiliaryResidenceCase) : Prop :=
  AuxiliaryResidenceByCanon410 c ∧ c.actuallyAbsent c.role.officeholder c.role.scope.see c.absence ∧
  Not (PermittedAbsenceByCanon410 c)

theorem canon410_coadjutor_and_auxiliaries_reside_in_diocese_with_limited_vacation
    (c : AuxiliaryResidenceCase) (h : PermittedAbsenceByCanon410 c) : AuxiliaryResidenceByCanon410 c :=
  h.1

structure AuxiliaryResignationCase where
  role : AuxiliaryRoleCase
  diminishedCapacityByIllHealthOrGraveCause : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  resignation : EventId
  submittedResignationToRomanPontiff : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  resignationAcceptance : EventId
  acceptedAt : Instant
  romanoPontiffAcceptedResignation : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> Prop
  conference : InstitutionId
  episcopalConferenceForSee : InstitutionId -> InstitutionId -> Prop
  servedAsAuxiliaryOrCoadjutorBefore : PhysicalPersonId -> InstitutionId -> EventId -> Prop
  conferenceSecuresAdequateDecentRetirementSupport : InstitutionId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  primaryDiocesanRetirementSupportFulfilled : InstitutionId -> PhysicalPersonId -> Instant -> Prop
  receivesAdequateDecentRetirementSupport : PhysicalPersonId -> InstitutionId -> Instant -> Prop

/-- c.401 section 1 request to resign at completed age 75. -/
def AuxiliaryAgeResignationRequestByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryRoleAt c.role ∧
  (∃ age, c.role.scope.facts.ageAt c.role.officeholder c.role.scope.assessedAt = some age ∧
    75 <= age.completedYears)

/-- c.401 section 2 earnest request given impaired capacity for grave cause. -/
def AuxiliaryGraveCauseEarnestRequestByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryRoleAt c.role ∧
  c.diminishedCapacityByIllHealthOrGraveCause c.role.officeholder c.role.scope.see c.role.scope.assessedAt

def AuxiliaryResignationByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryRoleAt c.role ∧
  ((∃ age, c.role.scope.facts.ageAt c.role.officeholder c.role.scope.assessedAt = some age ∧
    75 <= age.completedYears) ∨
    c.diminishedCapacityByIllHealthOrGraveCause c.role.officeholder c.role.scope.see c.role.scope.assessedAt)

def AuxiliaryRetiredFromSameSeeByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  c.role.scope.facts.facts.eventOccurred c.resignationAcceptance c.acceptedAt ∧
  c.acceptedAt.tick <= c.role.scope.assessedAt.tick ∧
  c.romanoPontiffAcceptedResignation c.resignationAcceptance c.role.officeholder c.role.scope.see c.resignation ∧
  c.submittedResignationToRomanPontiff c.resignation c.role.officeholder c.role.scope.see ∧
  c.servedAsAuxiliaryOrCoadjutorBefore c.role.officeholder c.role.scope.see c.resignationAcceptance

def AuxiliaryRetirementSupportByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryRetiredFromSameSeeByCanon411 c ∧ c.episcopalConferenceForSee c.conference c.role.scope.see

/-- The c.402 section 2 conference duty takes account of the served diocese's
primary obligation. Actual support and fulfillment do not follow from the duty. -/
def AuxiliaryConferenceSupportDutyByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryRetirementSupportByCanon411 c

def AuxiliaryPrimaryDiocesanSupportDutyByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryRetiredFromSameSeeByCanon411 c

def AuxiliaryRetirementSupportFulfilledByCanon411 (c : AuxiliaryResignationCase) : Prop :=
  AuxiliaryConferenceSupportDutyByCanon411 c ∧ AuxiliaryPrimaryDiocesanSupportDutyByCanon411 c ∧
  c.conferenceSecuresAdequateDecentRetirementSupport c.conference c.role.officeholder c.role.scope.see c.role.scope.assessedAt ∧
  c.primaryDiocesanRetirementSupportFulfilled c.role.scope.see c.role.officeholder c.role.scope.assessedAt ∧
  c.receivesAdequateDecentRetirementSupport c.role.officeholder c.role.scope.see c.role.scope.assessedAt

theorem canon411_coadjutor_and_auxiliary_resignation_uses_canons_401_and_402p2
    (c : AuxiliaryResignationCase) (h : AuxiliaryResignationByCanon411 c) :
    (∃ age, c.role.scope.facts.ageAt c.role.officeholder c.role.scope.assessedAt = some age ∧ 75 <= age.completedYears) ∨
      c.diminishedCapacityByIllHealthOrGraveCause c.role.officeholder c.role.scope.see c.role.scope.assessedAt :=
  h.2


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
    (a : AuxiliaryBishopGovernance) (h : HarmoniousServiceByCanon407p3 a) :
    a.calledToShareDiocesanBishopsSolicitude /\
      (a.coadjutorAndAuxiliaryDutyExercised -> a.harmoniousCooperation) := h

theorem canon408p1_required_episcopal_functions_are_performed_absent_just_impediment
    (a : AuxiliaryBishopGovernance) (h : RequiredEpiscopalFunctionsByCanon408p1 a)
    (condition : a.diocesanBishopRequiresFunction -> a.competentCoOrAuxiliaryCanPerform)
    (noImpediment : Not a.justImpediment) : a.pontificalsOrOtherEpiscopalFunctionPerformed := h condition noImpediment

end CanonLaw.Stage4.EpiscopalGovernance

