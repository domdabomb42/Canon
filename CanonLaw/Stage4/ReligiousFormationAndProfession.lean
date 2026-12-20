import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.Governance

/-! Book II, cc.641-661. Admission, invalid impediments, novitiate validity,
formation and profession conditions are modeled as separate legal gates. -/
namespace CanonLaw.Stage4.ReligiousFormationAndProfession

structure NovitiateAdmission where
  majorSuperiorAdmits : Prop
  admissionActorIsMajorSuperior : Prop
  properLawAdmissionAuthorityConditionsMet : Prop
  properLawAdmissionNormObserved : Prop
  candidateSuitable : Prop
  candidateHealthAdequate : Prop
  candidateCharacterSuitable : Prop
  candidateMatureEnough : Prop
  candidateMeetsRequiredAdmissionAge : Prop
  superiorUsesVigilantCare : Prop
  candidateHealthCharacterMaturityVerified : Prop
  expertAssessmentNeeded : Prop
  expertAssessmentUsed : Prop
  canon220ProtectionObserved : Prop
  completedAgeYears : Nat
  marriageContinues : Prop
  boundBySacredBondToConsecratedLifeInstitute : Prop
  incorporatedInSocietyOfApostolicLife : Prop
  transferExceptionUnderCanon684 : Prop
  candidateInducedToEnterByForce : Prop
  candidateInducedToEnterByGraveFear : Prop
  candidateInducedToEnterByDolus : Prop
  superiorInducedToReceiveByForce : Prop
  superiorInducedToReceiveByGraveFear : Prop
  superiorInducedToReceiveByDolus : Prop
  candidateConcealedIncorporationInConsecratedLifeInstitute : Prop
  candidateConcealedIncorporationInApostolicLifeSociety : Prop
  extraProperLawImpediment : Prop
  extraProperLawImpedimentAffectsValidity : Prop
  secularCleric : Prop
  properOrdinaryConsultedBeforeAdmission : Prop
  candidateBurdenedByDebt : Prop
  candidateCanRepayDebt : Prop
  freeAdmission : Prop
  validlyAdmitted : Prop
  baptismProofPresentedBeforeAdmission : Prop
  confirmationProofPresentedBeforeAdmission : Prop
  freeStatusProofPresentedBeforeAdmission : Prop
  nonSecularCleric : Prop
  priorOtherInstituteAdmission : Prop
  priorApostolicSocietyAdmission : Prop
  priorSeminaryAdmission : Prop
  localOrdinaryTestimonialPresented : Prop
  instituteMajorSuperiorTestimonialPresented : Prop
  societyMajorSuperiorTestimonialPresented : Prop
  seminaryRectorTestimonialPresented : Prop
  properLawRequiresAdditionalSuitabilityDocumentation : Prop
  additionalSuitabilityDocumentationPresented : Prop
  properLawRequiresAdditionalImpedimentFreedomDocumentation : Prop
  additionalImpedimentFreedomDocumentationPresented : Prop
  informationRequestActorIsSuperior : Prop
  superiorJudgesAdditionalInformationNecessary : Prop
  superiorRequestsAdditionalInformation : Prop

-- The caller supplies completed years, with calendar reckoning separate.
def NovitiateAdmission.ageAtLeastSeventeen (c : NovitiateAdmission) : Prop :=
  17 ≤ c.completedAgeYears

-- Both the candidate's entry and the superior's reception are addressed
-- by canon 643 paragraph 1, item 4. Legal qualification of dolus and grave
-- fear remains supplied evidence.
def NovitiateAdmission.forceOrGraveFearOrMalice (c : NovitiateAdmission) : Prop :=
  (c.candidateInducedToEnterByForce ∨ c.candidateInducedToEnterByGraveFear ∨
    c.candidateInducedToEnterByDolus) ∨
  (c.superiorInducedToReceiveByForce ∨ c.superiorInducedToReceiveByGraveFear ∨
    c.superiorInducedToReceiveByDolus)

-- Canon 643 paragraph 1, item 5 addresses concealed incorporation,
-- not concealment of an unrelated material fact.
def NovitiateAdmission.incorporationConcealed (c : NovitiateAdmission) : Prop :=
  c.candidateConcealedIncorporationInConsecratedLifeInstitute ∨
  c.candidateConcealedIncorporationInApostolicLifeSociety

def AdmissionAuthorityByCanon641 (c : NovitiateAdmission) : Prop :=
  c.admissionActorIsMajorSuperior ∧ c.properLawAdmissionAuthorityConditionsMet

def AdmissionQualityByCanon642 (c : NovitiateAdmission) : Prop :=
  c.majorSuperiorAdmits →
    c.candidateMeetsRequiredAdmissionAge ∧ c.candidateHealthAdequate ∧
    c.candidateCharacterSuitable ∧ c.candidateMatureEnough ∧
    c.superiorUsesVigilantCare ∧ c.candidateHealthCharacterMaturityVerified ∧
    (c.expertAssessmentNeeded → c.expertAssessmentUsed) ∧ c.canon220ProtectionObserved

def InvalidAdmissionByCanon643p1 (c : NovitiateAdmission) : Prop :=
  (¬ c.ageAtLeastSeventeen ∨ c.marriageContinues ∨
    ((c.boundBySacredBondToConsecratedLifeInstitute ∨ c.incorporatedInSocietyOfApostolicLife) ∧
      ¬ c.transferExceptionUnderCanon684) ∨
    c.forceOrGraveFearOrMalice ∨ c.incorporationConcealed) →
    ¬ c.validlyAdmitted

def Canon643BondImpedimentByCanon643p1i3 (c : NovitiateAdmission) : Prop :=
  (c.boundBySacredBondToConsecratedLifeInstitute ∨ c.incorporatedInSocietyOfApostolicLife) ∧
    ¬ c.transferExceptionUnderCanon684

/-- Types of proper-law provision expressly contemplated by canon 643
paragraph 2, classified independently from a decision to enact a norm. -/
inductive ProperLawAdmissionProvisionKind
  | additionalNonInvalidatingImpediment
  | additionalInvalidatingImpediment
  | attachedCondition
  | unrelatedProvision

/-- Authority under this paragraph concerns these three types of provision.
Other sources of proper-law authority are outside this classification. -/
def ProperLawAdmissionProvisionAuthorizedByCanon643p2
    (kind : ProperLawAdmissionProvisionKind) : Prop :=
  kind = .additionalNonInvalidatingImpediment ∨
  kind = .additionalInvalidatingImpediment ∨ kind = .attachedCondition

theorem canon643p2_proper_law_may_establish_impediments_or_conditions :
    ProperLawAdmissionProvisionAuthorizedByCanon643p2 .additionalNonInvalidatingImpediment ∧
    ProperLawAdmissionProvisionAuthorizedByCanon643p2 .additionalInvalidatingImpediment ∧
    ProperLawAdmissionProvisionAuthorizedByCanon643p2 .attachedCondition :=
  ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

/-- The legal classification and applicability of a particular additional
impediment are supplied by the caller; only an invalidating one triggers
invalidity under this rule. -/
def InvalidAdmissionFromProperLawByCanon643p2 (c : NovitiateAdmission) : Prop :=
  (c.extraProperLawImpediment ∧ c.extraProperLawImpedimentAffectsValidity) →
    ¬ c.validlyAdmitted

theorem canon643p2_invalidating_proper_law_impediment_precludes_valid_admission
    (c : NovitiateAdmission) (h : InvalidAdmissionFromProperLawByCanon643p2 c)
    (impediment : c.extraProperLawImpediment)
    (affectsValidity : c.extraProperLawImpedimentAffectsValidity) : ¬ c.validlyAdmitted :=
  h ⟨impediment, affectsValidity⟩

def ClericConsultationByCanon644 (c : NovitiateAdmission) : Prop :=
  (c.secularCleric ∧ c.majorSuperiorAdmits) → c.properOrdinaryConsultedBeforeAdmission

/-- A candidate burdened by debt who cannot repay it is not to be
admitted. This prohibition is distinct from an invalidating impediment. -/
def DebtAdmissionProhibitionByCanon644 (c : NovitiateAdmission) : Prop :=
  c.majorSuperiorAdmits → (c.candidateBurdenedByDebt → c.candidateCanRepayDebt)

theorem canon644_admission_of_indebted_candidate_requires_ability_to_repay
    (c : NovitiateAdmission) (h : DebtAdmissionProhibitionByCanon644 c)
    (admitted : c.majorSuperiorAdmits) (indebted : c.candidateBurdenedByDebt) :
    c.candidateCanRepayDebt :=
  h admitted indebted

/-- Documentation is required before admission. This rule concerns the
candidate's production of proof, without declaring validity. -/
def AdmissionDocumentsByCanon645p1 (c : NovitiateAdmission) : Prop :=
  c.majorSuperiorAdmits →
    c.baptismProofPresentedBeforeAdmission ∧
    c.confirmationProofPresentedBeforeAdmission ∧ c.freeStatusProofPresentedBeforeAdmission

def PriorAdmissionTestimonialByCanon645p2 (c : NovitiateAdmission) : Prop :=
  c.majorSuperiorAdmits →
    ((c.secularCleric ∨ c.nonSecularCleric) → c.localOrdinaryTestimonialPresented) ∧
    (c.priorOtherInstituteAdmission → c.instituteMajorSuperiorTestimonialPresented) ∧
    (c.priorApostolicSocietyAdmission → c.societyMajorSuperiorTestimonialPresented) ∧
    (c.priorSeminaryAdmission → c.seminaryRectorTestimonialPresented)

inductive AdditionalAdmissionProofTopic
  | requisiteSuitability
  | freedomFromImpediments
  | unrelated

/-- Scope of the proper-law power under canon 645 paragraph 3. This gate
classifies the proposed subject of proof independently of its enactment. -/
def AdditionalProofAuthorizedByCanon645p3 (topic : AdditionalAdmissionProofTopic) : Prop :=
  topic = .requisiteSuitability ∨ topic = .freedomFromImpediments

theorem canon645p3_proper_law_may_require_proof_of_suitability_and_freedom_from_impediments :
    AdditionalProofAuthorizedByCanon645p3 .requisiteSuitability ∧
    AdditionalProofAuthorizedByCanon645p3 .freedomFromImpediments :=
  ⟨Or.inl rfl, Or.inr rfl⟩

def AdditionalSuitabilityEvidenceByCanon645p3 (c : NovitiateAdmission) : Prop :=
  (c.properLawRequiresAdditionalSuitabilityDocumentation → c.additionalSuitabilityDocumentationPresented) ∧
  (c.properLawRequiresAdditionalImpedimentFreedomDocumentation →
    c.additionalImpedimentFreedomDocumentationPresented)

inductive AdmissionInformationRequestMode
  | ordinary
  | confidential

/-- The same authorization condition governs requests with or without
secrecy. It does not require that a request actually be made. -/
def ConfidentialAdmissionInformationByCanon645p4 (c : NovitiateAdmission)
    (_mode : AdmissionInformationRequestMode) : Prop :=
  c.informationRequestActorIsSuperior ∧ c.superiorJudgesAdditionalInformationNecessary

theorem canon645p1_candidate_presents_sacramental_and_free_status_certificates
    (c : NovitiateAdmission) (h : AdmissionDocumentsByCanon645p1 c)
    (admitted : c.majorSuperiorAdmits) :
    c.baptismProofPresentedBeforeAdmission ∧
    c.confirmationProofPresentedBeforeAdmission ∧ c.freeStatusProofPresentedBeforeAdmission :=
  h admitted

theorem canon645p2_prior_admission_requires_ordinary_or_superior_testimonial
    (c : NovitiateAdmission) (h : PriorAdmissionTestimonialByCanon645p2 c)
    (admitted : c.majorSuperiorAdmits) :
    ((c.secularCleric ∨ c.nonSecularCleric) → c.localOrdinaryTestimonialPresented) ∧
    (c.priorOtherInstituteAdmission → c.instituteMajorSuperiorTestimonialPresented) ∧
    (c.priorApostolicSocietyAdmission → c.societyMajorSuperiorTestimonialPresented) ∧
    (c.priorSeminaryAdmission → c.seminaryRectorTestimonialPresented) :=
  h admitted

theorem canon645p3_proper_law_may_require_additional_suitability_evidence
    (c : NovitiateAdmission) (h : AdditionalSuitabilityEvidenceByCanon645p3 c)
    (required : c.properLawRequiresAdditionalSuitabilityDocumentation) :
    c.additionalSuitabilityDocumentationPresented := h.1 required

theorem canon645p3_required_impediment_freedom_proof_must_be_provided
    (c : NovitiateAdmission) (h : AdditionalSuitabilityEvidenceByCanon645p3 c)
    (required : c.properLawRequiresAdditionalImpedimentFreedomDocumentation) :
    c.additionalImpedimentFreedomDocumentationPresented := h.2 required

theorem canon645p4_superior_may_request_necessary_confidential_information
    (c : NovitiateAdmission) (superior : c.informationRequestActorIsSuperior)
    (necessary : c.superiorJudgesAdditionalInformationNecessary) :
    ConfidentialAdmissionInformationByCanon645p4 c .ordinary ∧
    ConfidentialAdmissionInformationByCanon645p4 c .confidential :=
  ⟨⟨superior, necessary⟩, ⟨superior, necessary⟩⟩

theorem invalid_novitiate_impediment_precludes_valid_admission
    (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (impediment : ¬ c.ageAtLeastSeventeen ∨ c.marriageContinues ∨
      ((c.boundBySacredBondToConsecratedLifeInstitute ∨ c.incorporatedInSocietyOfApostolicLife) ∧
        ¬ c.transferExceptionUnderCanon684) ∨
      c.forceOrGraveFearOrMalice ∨ c.incorporationConcealed) :
    ¬ c.validlyAdmitted := h impediment

theorem canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684
    (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (bondOrIncorporation : c.boundBySacredBondToConsecratedLifeInstitute ∨ c.incorporatedInSocietyOfApostolicLife)
    (notTransfer : ¬ c.transferExceptionUnderCanon684) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inl ⟨bondOrIncorporation, notTransfer⟩)))

theorem secular_cleric_admission_consults_proper_ordinary
    (c : NovitiateAdmission) (h : ClericConsultationByCanon644 c)
    (cleric : c.secularCleric) (majorSuperiorAdmission : c.majorSuperiorAdmits) : c.properOrdinaryConsultedBeforeAdmission :=
  h ⟨cleric, majorSuperiorAdmission⟩

inductive NovitiateHouseChangeKind
  | erection
  | transfer
  | suppression

/-- Explicit conditional readings of the fifteen-day makeup threshold.
The invalidating three-month threshold always aggregates absences. -/
inductive MakeupAbsenceScope
  | combinedAbsences
  | eachUninterruptedAbsence
  deriving DecidableEq

structure NovitiateValidity where
  novitiateValid : Prop
  novitiatePerformedInProperlyDesignatedHouse : Prop
  validlyErectedByWrittenDecree : Prop
  particularExceptionalCase : Prop
  supremeModeratorGrantsAlternateHouseException : Prop
  councilConsentsToAlternateHouseException : Prop
  proposedAlternateHouseOfSameInstitute : Prop
  approvedReligiousDirectsAlternateNovitiate : Prop
  religiousActsInPlaceOfNoviceDirector : Prop
  novitiatePerformedInAuthorizedAlternateHouse : Prop
  creditedNovitiateCommunityMonths : Nat
  canon647p3PreservedInCommunityTimeAssessment : Prop
  additionalFormationTime : Prop
  totalDurationCompletedYears : Nat
  totalDurationHasRemainderBeyondCompletedYears : Prop
  assessedTotalAbsenceCompletedMonths : Nat
  assessedTotalAbsenceHasRemainderBeyondCompletedMonths : Prop
  countedAbsencesInDays : List Nat
  makeupAbsenceScope : MakeupAbsenceScope
  absenceAccountingPreservesCanon647p3 : Prop
  absenceAccountingPreservesCanon648p2 : Prop
  requiredAbsenceMadeUp : Prop
  firstProfessionAnticipated : Prop
  firstProfessionAnticipationDays : Nat
  competentMajorSuperiorPermitsAnticipation : Prop
  novitiateHouseChangeOccurs : NovitiateHouseChangeKind → Prop
  houseChangeWrittenDecree : NovitiateHouseChangeKind → Prop
  houseChangeDecreeBySupremeModerator : NovitiateHouseChangeKind → Prop
  houseChangeCouncilConsent : NovitiateHouseChangeKind → Prop
  temporaryStayGrantorIsMajorSuperior : Prop
  temporaryStayConcernsNoviceGroup : Prop
  temporaryStayPeriodSpecified : Prop
  temporaryStayOtherHouseOfInstitute : Prop
  temporaryStayHouseDesignatedByGrantor : Prop
  noviceGroupTemporarilyLivesInAlternateHouse : Prop
  apostolicExercisePlanProposedUnderConstitutions : Prop
  proposedApostolicExercisePeriodCount : Nat
  proposedApostolicExercisePeriodsForFormationCompletion : Prop
  proposedApostolicExercisePeriodsOutsideCommunity : Prop
  proposedApostolicExercisePeriodsAdditionalToCommunityRequirement : Prop
  apostolicPracticePeriodSetByConstitutions : Prop
  apostolicPracticeOutsideNovitiateCommunity : Prop
  apostolicPracticeAdditionalToCommunityRequirement : Prop

/-- Conditions of the expressly stated alternate-house authorization.
Classification of a particular exceptional case remains supplied evidence. -/
def AlternateHouseAuthorizationByCanon647p2 (n : NovitiateValidity) : Prop :=
  n.particularExceptionalCase ∧ n.supremeModeratorGrantsAlternateHouseException ∧
  n.councilConsentsToAlternateHouseException ∧ n.proposedAlternateHouseOfSameInstitute ∧
  n.approvedReligiousDirectsAlternateNovitiate ∧ n.religiousActsInPlaceOfNoviceDirector

/-- Valid novitiate requires an ordinarily designated house or the
authorized exceptional alternative. The condition is necessary, not a
sufficient determination of validity. -/
def HouseDesignationByCanon647p2 (n : NovitiateValidity) : Prop :=
  n.novitiateValid →
    n.novitiatePerformedInProperlyDesignatedHouse ∨
      (n.novitiatePerformedInAuthorizedAlternateHouse ∧ AlternateHouseAuthorizationByCanon647p2 n)

/-- The caller supplies completed months credited to the novitiate
community and evidence that canon 647 paragraph 3's authorized temporary
group stays have been preserved in the accounting. -/
def MinimumNovitiateByCanon648p1 (n : NovitiateValidity) : Prop :=
  n.novitiateValid →
    12 ≤ n.creditedNovitiateCommunityMonths ∧ n.canon647p3PreservedInCommunityTimeAssessment

/-- Completed years and the existence of residual time are supplied by
the applicable calendrical reckoning. Exactly two years is allowed; any
time after two completed years is beyond the maximum. -/
def NovitiateValidity.totalDurationAtMostTwoYears (n : NovitiateValidity) : Prop :=
  n.totalDurationCompletedYears < 2 ∨
    (n.totalDurationCompletedYears = 2 ∧ ¬ n.totalDurationHasRemainderBeyondCompletedYears)

def MaximumNovitiateByCanon648p3 (n : NovitiateValidity) : Prop :=
  n.totalDurationAtMostTwoYears

/-- Inputs are assessed for cumulative absence, continuous or interrupted,
with the two expressly preserved provisions considered. No fixed number of
days is substituted for a legal month. -/
def AbsenceBeyondThreeMonthsByCanon649p1 (n : NovitiateValidity) : Prop :=
  3 < n.assessedTotalAbsenceCompletedMonths ∨
    (n.assessedTotalAbsenceCompletedMonths = 3 ∧
      n.assessedTotalAbsenceHasRemainderBeyondCompletedMonths)

/-- The list contains assessed counted absences after preserving canons
647(3) and 648(2). The scope parameter makes the two possible readings
of the second sentence distinguishable without a default interpretation. -/
def NovitiateValidity.assessedAbsenceDaysForMakeup (n : NovitiateValidity) : Nat :=
  match n.makeupAbsenceScope with
  | .combinedAbsences => n.countedAbsencesInDays.foldl Nat.add 0
  | .eachUninterruptedAbsence => n.countedAbsencesInDays.foldl max 0

def AbsenceNeedsMakeupByCanon649p1 (n : NovitiateValidity) : Prop :=
  15 < n.assessedAbsenceDaysForMakeup

def NovitiateAbsenceByCanon649p1 (n : NovitiateValidity) : Prop :=
  n.absenceAccountingPreservesCanon647p3 ∧ n.absenceAccountingPreservesCanon648p2 ∧
  (AbsenceBeyondThreeMonthsByCanon649p1 n → ¬ n.novitiateValid) ∧
  (AbsenceNeedsMakeupByCanon649p1 n → n.requiredAbsenceMadeUp)

def FirstProfessionAnticipationAuthorizedByCanon649p2 (n : NovitiateValidity) : Prop :=
  n.competentMajorSuperiorPermitsAnticipation ∧ n.firstProfessionAnticipationDays ≤ 15

def AnticipatedProfessionByCanon649p2 (n : NovitiateValidity) : Prop :=
  n.firstProfessionAnticipated → FirstProfessionAnticipationAuthorizedByCanon649p2 n

/-- Every actual erection, transfer or suppression requires its own
written decree of the supreme moderator with council consent. -/
def NovitiateHouseDecreeByCanon647p1 (n : NovitiateValidity) : Prop :=
  ∀ change : NovitiateHouseChangeKind, n.novitiateHouseChangeOccurs change →
    n.houseChangeWrittenDecree change ∧ n.houseChangeDecreeBySupremeModerator change ∧
      n.houseChangeCouncilConsent change

/-- Conditions for the major superior's power to permit a specified
temporary group stay in another house designated by that superior. -/
def TemporaryAlternateHouseByCanon647p3 (n : NovitiateValidity) : Prop :=
  n.temporaryStayGrantorIsMajorSuperior ∧ n.temporaryStayConcernsNoviceGroup ∧
  n.temporaryStayPeriodSpecified ∧ n.temporaryStayOtherHouseOfInstitute ∧
  n.temporaryStayHouseDesignatedByGrantor

/-- Authorization for constitutions to prescribe a proposed apostolic
exercise plan, without requiring its enactment. -/
def ApostolicPracticeByCanon648p2 (n : NovitiateValidity) : Prop :=
  n.apostolicExercisePlanProposedUnderConstitutions ∧
  1 ≤ n.proposedApostolicExercisePeriodCount ∧
  n.proposedApostolicExercisePeriodsForFormationCompletion ∧
  n.proposedApostolicExercisePeriodsOutsideCommunity ∧
  n.proposedApostolicExercisePeriodsAdditionalToCommunityRequirement

/-- When the constitutions establish these periods, their location and
additional character are preserved. -/
def ApostolicPracticeLocationByCanon648p2 (n : NovitiateValidity) : Prop :=
  n.apostolicPracticePeriodSetByConstitutions →
    n.apostolicPracticeOutsideNovitiateCommunity ∧ n.apostolicPracticeAdditionalToCommunityRequirement

theorem valid_novitiate_requires_properly_designated_house
    (n : NovitiateValidity) (h : HouseDesignationByCanon647p2 n)
    (valid : n.novitiateValid) :
    n.novitiatePerformedInProperlyDesignatedHouse ∨
      (n.novitiatePerformedInAuthorizedAlternateHouse ∧ AlternateHouseAuthorizationByCanon647p2 n) :=
  h valid

theorem canon647p2_exceptional_house_route_requires_grant_consent_and_approved_direction
    (n : NovitiateValidity) (h : AlternateHouseAuthorizationByCanon647p2 n) :
    n.supremeModeratorGrantsAlternateHouseException ∧
    n.councilConsentsToAlternateHouseException ∧ n.approvedReligiousDirectsAlternateNovitiate ∧
    n.religiousActsInPlaceOfNoviceDirector :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem novitiate_period_has_twelve_month_minimum
    (n : NovitiateValidity) (h : MinimumNovitiateByCanon648p1 n)
    (valid : n.novitiateValid) :
    12 ≤ n.creditedNovitiateCommunityMonths ∧ n.canon647p3PreservedInCommunityTimeAssessment :=
  h valid

theorem novitiate_period_cannot_exceed_two_years
    (n : NovitiateValidity) (h : MaximumNovitiateByCanon648p3 n) :
    n.totalDurationAtMostTwoYears := h

theorem permitted_anticipated_first_profession_is_limited_to_fifteen_days
    (n : NovitiateValidity) (h : AnticipatedProfessionByCanon649p2 n)
    (firstProfession : n.firstProfessionAnticipated) :
    n.competentMajorSuperiorPermitsAnticipation ∧ n.firstProfessionAnticipationDays ≤ 15 :=
  h firstProfession

theorem canon647p1_novitiate_house_changes_use_written_decree_and_consent
    (n : NovitiateValidity) (h : NovitiateHouseDecreeByCanon647p1 n)
    (change : NovitiateHouseChangeKind) (occurred : n.novitiateHouseChangeOccurs change) :
    n.houseChangeWrittenDecree change ∧ n.houseChangeDecreeBySupremeModerator change ∧
      n.houseChangeCouncilConsent change :=
  h change occurred

theorem canon647p3_major_superior_can_permit_specified_group_stay
    (n : NovitiateValidity)
    (major : n.temporaryStayGrantorIsMajorSuperior)
    (group : n.temporaryStayConcernsNoviceGroup)
    (period : n.temporaryStayPeriodSpecified)
    (house : n.temporaryStayOtherHouseOfInstitute)
    (designation : n.temporaryStayHouseDesignatedByGrantor) :
    TemporaryAlternateHouseByCanon647p3 n :=
  ⟨major, group, period, house, designation⟩

theorem canon648p2_constitutions_set_apostolic_exercise_period
    (n : NovitiateValidity)
    (constitution : n.apostolicExercisePlanProposedUnderConstitutions)
    (positive : 1 ≤ n.proposedApostolicExercisePeriodCount)
    (purpose : n.proposedApostolicExercisePeriodsForFormationCompletion)
    (outside : n.proposedApostolicExercisePeriodsOutsideCommunity)
    (additional : n.proposedApostolicExercisePeriodsAdditionalToCommunityRequirement) :
    ApostolicPracticeByCanon648p2 n :=
  ⟨constitution, positive, purpose, outside, additional⟩

theorem canon648p2_established_practice_period_is_outside_and_additional
    (n : NovitiateValidity) (h : ApostolicPracticeLocationByCanon648p2 n)
    (period : n.apostolicPracticePeriodSetByConstitutions) :
    n.apostolicPracticeOutsideNovitiateCommunity ∧ n.apostolicPracticeAdditionalToCommunityRequirement :=
  h period

theorem canon649p1_absence_over_three_months_renders_novitiate_invalid
    (n : NovitiateValidity) (h : NovitiateAbsenceByCanon649p1 n)
    (overThreeMonths : AbsenceBeyondThreeMonthsByCanon649p1 n) : ¬ n.novitiateValid :=
  h.2.2.1 overThreeMonths

theorem canon649p1_absence_over_fifteen_days_requires_makeup
    (n : NovitiateValidity) (h : NovitiateAbsenceByCanon649p1 n)
    (overFifteenDays : AbsenceNeedsMakeupByCanon649p1 n) : n.requiredAbsenceMadeUp :=
  h.2.2.2 overFifteenDays

inductive NoviceSuitabilityAssessment
  | suitable
  | unsuitable
  | doubtful

/-- Whether extended probation after a completed novitiate remains counted
as novitiate duration under canon 648 paragraph 3 is explicit. -/
inductive ExtendedProbationNovitiateScope
  | includedInNovitiate
  | separatePostNovitiateProbation
  deriving DecidableEq

structure NoviceFormation where
  novitiateBeginsLifeInInstitute : Prop
  novitiateAimsAtUnderstandingInstituteSpecificDivineVocation : Prop
  novitiateAimsAtExperiencingInstituteLife : Prop
  novitiateAimsAtFormingMindAndHeartInInstituteSpirit : Prop
  novitiateAimsAtTestingIntention : Prop
  novitiateAimsAtTestingSuitability : Prop
  directorGuidesNovices : Prop
  formationAccordingToConstitutions : Prop
  governanceReservedToDirectorRole : Prop
  noviceGovernanceDirectorCount : Nat
  noviceGovernanceUnderMajorSuperiorAuthority : Prop
  directorPerpetualVows : Prop
  directorMemberOfSameInstitute : Prop
  directorLegitimatelyDesignated : Prop
  vocationTestedAndDiscerned : Prop
  directorDiscernsNoviceVocation : Prop
  directorTestsNoviceVocation : Prop
  directorGraduallyFormsNovicesForInstituteLifeOfPerfection : Prop
  cooperatorParticipatesInVocationDiscernment : Prop
  cooperatorParticipatesInVocationTesting : Prop
  cooperatorParticipatesInGradualFormationForInstituteLife : Prop
  noviceActivelyCollaborates : Prop
  novitiateUsedSolelyForFormation : Prop
  departureSubjectIsNovice : Prop
  dismissalActorIsCompetentInstituteAuthority : Prop
  noviceFreelyLeaves : Prop
  noviceActuallyDismissed : Prop
  novitiateCompleted : Prop
  suitabilityAssessment : NoviceSuitabilityAssessment
  temporaryProfessionAdmissionGranted : Prop
  probationExtensionGranted : Prop
  extensionGrantorIsMajorSuperior : Prop
  extensionProperLawObserved : Prop
  extensionCompletedMonths : Nat
  extensionHasRemainderBeyondCompletedMonths : Prop
  extendedProbationNovitiateScope : ExtendedProbationNovitiateScope
  novitiateDurationBeforeExtension : NovitiateValidity
  novitiateDurationIfIncludingExtension : NovitiateValidity
  novicesFormedUnderDirector : Prop
  formationMethodSetByProperLaw : Prop
  formationFollowsProperLawProgram : Prop
  cooperatorNeeded : Prop
  cooperatorAssignedToDirector : Prop
  cooperatorSubordinateInNovitiateGovernance : Prop
  cooperatorSubordinateInFormationProgram : Prop
  formationPersonnelPlacedInCharge : Prop
  formationPersonnelMembersOfInstitute : Prop
  formationPersonnelCarefullyPrepared : Prop
  formationPersonnelUnimpededByOtherDuties : Prop
  formationPersonnelCanServeFruitfully : Prop
  formationPersonnelCanServeStably : Prop
  novicesLedToCultivateHumanVirtues : Prop
  novicesLedToCultivateChristianVirtues : Prop
  novicesIntroducedToMorePerfectLifeThroughPrayer : Prop
  novicesIntroducedToMorePerfectLifeThroughSelfDenial : Prop
  novicesTaughtToContemplateMysteryOfSalvation : Prop
  novicesTaughtToReadSacredScripture : Prop
  novicesTaughtToMeditateOnSacredScripture : Prop
  novicesPreparedForWorshipOfGodInSacredLiturgy : Prop
  novicesLearnConsecratedLifeForGodAndHumanityInChristThroughEvangelicalCounsels : Prop
  novicesTaughtInstituteCharacter : Prop
  novicesTaughtInstituteSpirit : Prop
  novicesTaughtInstitutePurpose : Prop
  novicesTaughtInstituteDiscipline : Prop
  novicesTaughtInstituteHistory : Prop
  novicesTaughtInstituteLife : Prop
  novicesFormedInLoveForChurch : Prop
  novicesFormedInLoveForSacredPastors : Prop
  noviceConsciousOfOwnFormationResponsibility : Prop
  noviceActivelyCooperatesWithDirector : Prop
  noviceCollaborationOrientedToFaithfulResponseToDivineVocation : Prop
  formationSupportActorIsInstituteMember : Prop
  memberTakesCareToSupportFormationThroughLifeExampleForTheirPart : Prop
  memberTakesCareToSupportFormationThroughPrayerForTheirPart : Prop
  withinCanon648p1NovitiatePeriod : Prop
  novitiatePeriodDevotedExclusivelyToFormation : Prop
  noviceOccupiedWithStudyNotDirectlyServingFormation : Prop
  noviceOccupiedWithFunctionNotDirectlyServingFormation : Prop

/-- Only directors with reserved governance count here; cooperators and
the authorizing major superiors are not additional novice directors. -/
def NoviceFormation.governanceReservedToOneDirector (n : NoviceFormation) : Prop :=
  n.governanceReservedToDirectorRole ∧ n.noviceGovernanceDirectorCount = 1

def NoviceGovernanceByCanon650p2 (n : NoviceFormation) : Prop :=
  n.governanceReservedToOneDirector ∧ n.noviceGovernanceUnderMajorSuperiorAuthority

def NoviceDirectorQualificationByCanon651p1 (n : NoviceFormation) : Prop :=
  n.directorMemberOfSameInstitute ∧ n.directorPerpetualVows ∧ n.directorLegitimatelyDesignated

def NoviceFormationByCanon652p1 (n : NoviceFormation) : Prop :=
  n.directorDiscernsNoviceVocation ∧ n.directorTestsNoviceVocation ∧
    n.directorGraduallyFormsNovicesForInstituteLifeOfPerfection ∧
    (n.cooperatorAssignedToDirector →
      n.cooperatorParticipatesInVocationDiscernment ∧ n.cooperatorParticipatesInVocationTesting ∧
      n.cooperatorParticipatesInGradualFormationForInstituteLife)

/-- The purposes of the novitiate are distinct from guaranteed individual
formation outcomes. -/
def NoviceFormationPurposeByCanon646 (n : NoviceFormation) : Prop :=
  n.novitiateBeginsLifeInInstitute ∧
  n.novitiateAimsAtUnderstandingInstituteSpecificDivineVocation ∧
  n.novitiateAimsAtExperiencingInstituteLife ∧
  n.novitiateAimsAtFormingMindAndHeartInInstituteSpirit ∧
  n.novitiateAimsAtTestingIntention ∧ n.novitiateAimsAtTestingSuitability

def NoviceDirectionByCanon650p1 (n : NoviceFormation) : Prop :=
  n.novicesFormedUnderDirector ∧ n.formationMethodSetByProperLaw ∧
      n.formationFollowsProperLawProgram

def CooperatorAssignmentAuthorizedByCanon651p2 (n : NoviceFormation) : Prop :=
  n.cooperatorNeeded ∧ n.cooperatorSubordinateInNovitiateGovernance ∧
  n.cooperatorSubordinateInFormationProgram

def NoviceCooperatorsByCanon651p2 (n : NoviceFormation) : Prop :=
  n.cooperatorAssignedToDirector → CooperatorAssignmentAuthorizedByCanon651p2 n

def NoviceFormationStaffByCanon651p3 (n : NoviceFormation) : Prop :=
  n.formationPersonnelPlacedInCharge ∧ n.formationPersonnelMembersOfInstitute ∧
  n.formationPersonnelCarefullyPrepared ∧ n.formationPersonnelUnimpededByOtherDuties ∧
  n.formationPersonnelCanServeFruitfully ∧ n.formationPersonnelCanServeStably

def NoviceVirtueFormationByCanon652p2 (n : NoviceFormation) : Prop :=
  n.novicesLedToCultivateHumanVirtues ∧
    n.novicesLedToCultivateChristianVirtues ∧
    n.novicesIntroducedToMorePerfectLifeThroughPrayer ∧
    n.novicesIntroducedToMorePerfectLifeThroughSelfDenial ∧
    n.novicesTaughtToContemplateMysteryOfSalvation ∧
    n.novicesTaughtToReadSacredScripture ∧
    n.novicesTaughtToMeditateOnSacredScripture ∧
    n.novicesPreparedForWorshipOfGodInSacredLiturgy ∧
    n.novicesLearnConsecratedLifeForGodAndHumanityInChristThroughEvangelicalCounsels ∧
    n.novicesTaughtInstituteCharacter ∧
    n.novicesTaughtInstituteSpirit ∧
    n.novicesTaughtInstitutePurpose ∧
    n.novicesTaughtInstituteDiscipline ∧
    n.novicesTaughtInstituteHistory ∧
    n.novicesTaughtInstituteLife ∧
    n.novicesFormedInLoveForChurch ∧
    n.novicesFormedInLoveForSacredPastors

def NoviceCollaborationByCanon652p3 (n : NoviceFormation) : Prop :=
  n.noviceConsciousOfOwnFormationResponsibility ∧ n.noviceActivelyCooperatesWithDirector ∧
  n.noviceCollaborationOrientedToFaithfulResponseToDivineVocation

def CommunityFormationSupportByCanon652p4 (n : NoviceFormation) : Prop :=
  n.formationSupportActorIsInstituteMember →
    n.memberTakesCareToSupportFormationThroughLifeExampleForTheirPart ∧
    n.memberTakesCareToSupportFormationThroughPrayerForTheirPart

def FormationFocusByCanon652p5 (n : NoviceFormation) : Prop :=
  n.withinCanon648p1NovitiatePeriod →
    n.novitiatePeriodDevotedExclusivelyToFormation ∧
    ¬ n.noviceOccupiedWithStudyNotDirectlyServingFormation ∧
    ¬ n.noviceOccupiedWithFunctionNotDirectlyServingFormation

/-- A doubtful judgment permits, but does not mandate, a bounded probation
extension by the major superior according to proper law. -/
def ExtensionPreservesNovitiateCapByCanon648p3 (n : NoviceFormation) : Prop :=
  MaximumNovitiateByCanon648p3 n.novitiateDurationBeforeExtension ∧
  (n.extendedProbationNovitiateScope = .includedInNovitiate →
    MaximumNovitiateByCanon648p3 n.novitiateDurationIfIncludingExtension)

/-- The canon 653 paragraph 2 faculty is conditioned by its own six-month
cap; cross-canon assessment of the extension also preserves canon 648
paragraph 3 according to the stated scope. -/
def ProbationExtensionAuthorizedByCanon653p2 (n : NoviceFormation) : Prop :=
  n.novitiateCompleted ∧ n.suitabilityAssessment = .doubtful ∧
  n.extensionGrantorIsMajorSuperior ∧ n.extensionProperLawObserved ∧
  (n.extensionCompletedMonths < 6 ∨
    (n.extensionCompletedMonths = 6 ∧ ¬ n.extensionHasRemainderBeyondCompletedMonths)) ∧
  ExtensionPreservesNovitiateCapByCanon648p3 n

def NoviceDispositionByCanon653p2 (n : NoviceFormation) : Prop :=
  n.novitiateCompleted →
    match n.suitabilityAssessment with
    | .suitable => n.temporaryProfessionAdmissionGranted
    | .unsuitable => n.noviceActuallyDismissed
    | .doubtful => n.noviceActuallyDismissed ∨
        (n.probationExtensionGranted ∧ ProbationExtensionAuthorizedByCanon653p2 n)

inductive NoviceDepartureRoute
  | voluntaryDeparture
  | dismissal

/-- The two permissions are independent and do not assert actual
departure or dismissal. Other law governing particular cases is external. -/
def NoviceDepartureByCanon653p1 (n : NoviceFormation) (route : NoviceDepartureRoute) : Prop :=
  n.departureSubjectIsNovice ∧
    match route with
    | .voluntaryDeparture => True
    | .dismissal => n.dismissalActorIsCompetentInstituteAuthority

theorem novice_governance_is_reserved_to_one_director
    (n : NoviceFormation) (h : NoviceGovernanceByCanon650p2 n) :
    n.governanceReservedToOneDirector ∧ n.noviceGovernanceUnderMajorSuperiorAuthority := h

theorem canon646_novitiate_discerns_vocation_and_institute_life
    (n : NoviceFormation) (h : NoviceFormationPurposeByCanon646 n) :
    n.novitiateBeginsLifeInInstitute ∧
    n.novitiateAimsAtUnderstandingInstituteSpecificDivineVocation ∧
    n.novitiateAimsAtExperiencingInstituteLife ∧
    n.novitiateAimsAtFormingMindAndHeartInInstituteSpirit ∧
    n.novitiateAimsAtTestingIntention ∧ n.novitiateAimsAtTestingSuitability := h

theorem canon650p1_novices_are_formed_under_director_by_proper_law
    (n : NoviceFormation) (h : NoviceDirectionByCanon650p1 n) :
    n.novicesFormedUnderDirector ∧ n.formationMethodSetByProperLaw ∧
      n.formationFollowsProperLawProgram := h

theorem canon651p2_formation_cooperator_is_subordinate_to_director
    (n : NoviceFormation) (h : NoviceCooperatorsByCanon651p2 n)
    (assigned : n.cooperatorAssignedToDirector) :
    n.cooperatorNeeded ∧ n.cooperatorSubordinateInNovitiateGovernance ∧
    n.cooperatorSubordinateInFormationProgram :=
  h assigned

theorem canon651p3_formation_staff_are_prepared_stable_and_unimpeded
    (n : NoviceFormation) (h : NoviceFormationStaffByCanon651p3 n) :
    n.formationPersonnelPlacedInCharge ∧ n.formationPersonnelMembersOfInstitute ∧
  n.formationPersonnelCarefullyPrepared ∧ n.formationPersonnelUnimpededByOtherDuties ∧
  n.formationPersonnelCanServeFruitfully ∧ n.formationPersonnelCanServeStably := h

theorem novice_director_is_member_perpetually_professed_and_legitimately_designated
    (n : NoviceFormation) (h : NoviceDirectorQualificationByCanon651p1 n) :
    n.directorMemberOfSameInstitute ∧ n.directorPerpetualVows ∧ n.directorLegitimatelyDesignated := h

theorem canon652p1_vocation_discernment_and_formation_are_directors_duty
    (n : NoviceFormation) (h : NoviceFormationByCanon652p1 n) :
    n.directorDiscernsNoviceVocation ∧ n.directorTestsNoviceVocation ∧
    n.directorGraduallyFormsNovicesForInstituteLifeOfPerfection ∧
    (n.cooperatorAssignedToDirector →
      n.cooperatorParticipatesInVocationDiscernment ∧ n.cooperatorParticipatesInVocationTesting ∧
      n.cooperatorParticipatesInGradualFormationForInstituteLife) := h

theorem canon652p2_novice_formation_develops_virtues_and_contemplation
    (n : NoviceFormation) (h : NoviceVirtueFormationByCanon652p2 n) :
    n.novicesLedToCultivateHumanVirtues ∧
    n.novicesLedToCultivateChristianVirtues ∧
    n.novicesIntroducedToMorePerfectLifeThroughPrayer ∧
    n.novicesIntroducedToMorePerfectLifeThroughSelfDenial ∧
    n.novicesTaughtToContemplateMysteryOfSalvation ∧
    n.novicesTaughtToReadSacredScripture ∧
    n.novicesTaughtToMeditateOnSacredScripture ∧
    n.novicesPreparedForWorshipOfGodInSacredLiturgy ∧
    n.novicesLearnConsecratedLifeForGodAndHumanityInChristThroughEvangelicalCounsels ∧
    n.novicesTaughtInstituteCharacter ∧
    n.novicesTaughtInstituteSpirit ∧
    n.novicesTaughtInstitutePurpose ∧
    n.novicesTaughtInstituteDiscipline ∧
    n.novicesTaughtInstituteHistory ∧
    n.novicesTaughtInstituteLife ∧
    n.novicesFormedInLoveForChurch ∧
    n.novicesFormedInLoveForSacredPastors := h

theorem canon652p3_novice_actively_cooperates_with_director
    (n : NoviceFormation) (h : NoviceCollaborationByCanon652p3 n) :
    n.noviceConsciousOfOwnFormationResponsibility ∧ n.noviceActivelyCooperatesWithDirector ∧
    n.noviceCollaborationOrientedToFaithfulResponseToDivineVocation := h

theorem canon652p4_institute_members_support_formation_by_example_and_prayer
    (n : NoviceFormation) (h : CommunityFormationSupportByCanon652p4 n)
    (member : n.formationSupportActorIsInstituteMember) :
    n.memberTakesCareToSupportFormationThroughLifeExampleForTheirPart ∧
    n.memberTakesCareToSupportFormationThroughPrayerForTheirPart :=
  h member

theorem canon652p5_novitiate_time_is_reserved_for_formation
    (n : NoviceFormation) (h : FormationFocusByCanon652p5 n)
    (period : n.withinCanon648p1NovitiatePeriod) :
    n.novitiatePeriodDevotedExclusivelyToFormation ∧
    ¬ n.noviceOccupiedWithStudyNotDirectlyServingFormation ∧
    ¬ n.noviceOccupiedWithFunctionNotDirectlyServingFormation :=
  h period

theorem suitable_novice_is_admitted_to_temporary_profession
    (n : NoviceFormation) (h : NoviceDispositionByCanon653p2 n)
    (endReached : n.novitiateCompleted)
    (suitable : n.suitabilityAssessment = .suitable) :
    n.temporaryProfessionAdmissionGranted := by
  simpa [suitable] using h endReached

theorem canon653p2_unsuitable_novice_at_end_is_dismissed
    (n : NoviceFormation) (h : NoviceDispositionByCanon653p2 n)
    (endReached : n.novitiateCompleted)
    (unsuitable : n.suitabilityAssessment = .unsuitable) :
    n.noviceActuallyDismissed := by
  simpa [unsuitable] using h endReached

theorem canon653p2_doubtful_novice_may_receive_authorized_extension
    (n : NoviceFormation) (h : NoviceDispositionByCanon653p2 n)
    (endReached : n.novitiateCompleted) (doubtful : n.suitabilityAssessment = .doubtful) :
    n.noviceActuallyDismissed ∨
      (n.probationExtensionGranted ∧ ProbationExtensionAuthorizedByCanon653p2 n) := by
  simpa [doubtful] using h endReached

theorem canon653p1_novice_may_depart_and_competent_authority_may_dismiss
    (n : NoviceFormation) (novice : n.departureSubjectIsNovice) :
    NoviceDepartureByCanon653p1 n .voluntaryDeparture ∧
      (n.dismissalActorIsCompetentInstituteAuthority → NoviceDepartureByCanon653p1 n .dismissal) :=
  ⟨⟨novice, trivial⟩, fun competent => ⟨novice, competent⟩⟩

structure ReligiousProfession where
  completedProfessionAgeYears : Nat
  novitiateValidlyCompleted : Prop
  admissionFreelyGiven : Prop
  admissionGivenByCompetentSuperior : Prop
  admissionCouncilVoteBySuperiorsOwnCouncil : Prop
  admissionCouncilVoteAccordingToLaw : Prop
  professionExpressed : Prop
  professionEmittedUnderForce : Prop
  professionEmittedUnderGraveFear : Prop
  professionEmittedUnderDolus : Prop
  professionReceivedPersonallyByLegitimateSuperior : Prop
  professionReceivedThroughAnotherOnBehalfOfLegitimateSuperior : Prop
  temporaryProfessionValid : Prop
  temporaryProfessionPeriodCompletedYears : Nat
  temporaryProfessionPeriodHasResidualTime : Prop
  properLawPeriodObserved : Prop
  temporaryProfessionExpired : Prop
  perpetualProfessionValid : Prop
  perpetualProfessionAdditionalProperLawPrerequisitesMet : Prop
  previousTemporaryProfessionCompletedYears : Nat
  previousTemporaryProfessionWouldMeetThreeYearMinimumAtOrdinaryDate : Prop
  continuedProfessionRequestedFreely : Prop
  judgedSuitableForContinuedProfession : Prop
  admittedToRenewalAfterExpiry : Prop
  admittedToPerpetualProfessionAfterExpiry : Prop
  religiousDepartedAfterExpiry : Prop
  temporaryProfessionPeriodExtended : Prop
  temporaryProfessionExtensionJudgedOpportune : Prop
  temporaryProfessionExtensionGrantorCompetentSuperior : Prop
  temporaryProfessionExtensionProperLawObserved : Prop
  totalTemporaryVowsCompletedYears : Nat
  totalTemporaryVowsHaveResidualTime : Prop
  justCauseForAnticipatingPerpetualProfession : Prop
  perpetualProfessionActuallyAnticipated : Prop
  perpetualProfessionAnticipationCompletedMonths : Nat
  perpetualProfessionAnticipationHasResidualTime : Prop
  religiousProfessionRecognized : Prop
  publicVowAssumesObservanceOfChastityCounsel : Prop
  publicVowAssumesObservanceOfPovertyCounsel : Prop
  publicVowAssumesObservanceOfObedienceCounsel : Prop
  consecratedToGodThroughChurchMinistry : Prop
  incorporatedIntoInstitute : Prop
  incorporatedWithRightsDefinedByLaw : Prop
  incorporatedWithDutiesDefinedByLaw : Prop

def ReligiousProfession.freeAdmissionByCompetentSuperior (p : ReligiousProfession) : Prop :=
  p.admissionFreelyGiven ∧ p.admissionGivenByCompetentSuperior

/-- The source requires the competent superior's own council vote as
prescribed by law; the exact legal type and sufficiency of the vote are
not inferred here. -/
def ReligiousProfession.councilVoteObserved (p : ReligiousProfession) : Prop :=
  p.admissionCouncilVoteBySuperiorsOwnCouncil ∧ p.admissionCouncilVoteAccordingToLaw

def ReligiousProfession.professionWithoutForceFearOrMalice (p : ReligiousProfession) : Prop :=
  ¬ (p.professionEmittedUnderForce ∨ p.professionEmittedUnderGraveFear ∨
    p.professionEmittedUnderDolus)

def ReligiousProfession.legitimateSuperiorReceivesProfession (p : ReligiousProfession) : Prop :=
  p.professionReceivedPersonallyByLegitimateSuperior ∨
    p.professionReceivedThroughAnotherOnBehalfOfLegitimateSuperior

def ReligiousProfession.ageAtLeastEighteen (p : ReligiousProfession) : Prop :=
  18 ≤ p.completedProfessionAgeYears

/-- The enumerated prerequisites are necessary for valid temporary
profession; their satisfaction does not by itself establish validity. -/
def TemporaryProfessionValidityByCanon656 (p : ReligiousProfession) : Prop :=
  p.temporaryProfessionValid →
    p.ageAtLeastEighteen ∧ p.novitiateValidlyCompleted ∧ p.freeAdmissionByCompetentSuperior ∧
    p.councilVoteObserved ∧ p.professionExpressed ∧ p.professionWithoutForceFearOrMalice ∧
    p.legitimateSuperiorReceivesProfession

def TemporaryProfessionDurationByCanon655 (p : ReligiousProfession) : Prop :=
  3 ≤ p.temporaryProfessionPeriodCompletedYears ∧
  (p.temporaryProfessionPeriodCompletedYears < 6 ∨
    (p.temporaryProfessionPeriodCompletedYears = 6 ∧ ¬ p.temporaryProfessionPeriodHasResidualTime)) ∧
  p.properLawPeriodObserved

def RenewalByCanon657p1Exact (p : ReligiousProfession) : Prop :=
  p.temporaryProfessionExpired →
    ((p.continuedProfessionRequestedFreely ∧ p.judgedSuitableForContinuedProfession) →
      p.admittedToRenewalAfterExpiry ∨ p.admittedToPerpetualProfessionAfterExpiry) ∧
    (¬ (p.continuedProfessionRequestedFreely ∧ p.judgedSuitableForContinuedProfession) →
      p.religiousDepartedAfterExpiry)

def ReligiousProfession.totalTemporaryProfessionYearsAtMostNine (p : ReligiousProfession) : Prop :=
  p.totalTemporaryVowsCompletedYears < 9 ∨
  (p.totalTemporaryVowsCompletedYears = 9 ∧ ¬ p.totalTemporaryVowsHaveResidualTime)

def ProfessionExtensionAuthorizedByCanon657p2 (p : ReligiousProfession) : Prop :=
  p.temporaryProfessionExtensionJudgedOpportune ∧
  p.temporaryProfessionExtensionGrantorCompetentSuperior ∧
  p.temporaryProfessionExtensionProperLawObserved ∧ p.totalTemporaryProfessionYearsAtMostNine

def ProfessionExtensionByCanon657p2 (p : ReligiousProfession) : Prop :=
  p.temporaryProfessionPeriodExtended → ProfessionExtensionAuthorizedByCanon657p2 p

def ReligiousProfession.perpetualProfessionAnticipatedAtMostThreeMonths (p : ReligiousProfession) : Prop :=
  p.perpetualProfessionAnticipationCompletedMonths < 3 ∨
    (p.perpetualProfessionAnticipationCompletedMonths = 3 ∧
      ¬ p.perpetualProfessionAnticipationHasResidualTime)

def PerpetualProfessionAnticipationAuthorizedByCanon657p3 (p : ReligiousProfession) : Prop :=
  p.justCauseForAnticipatingPerpetualProfession ∧
    p.perpetualProfessionAnticipatedAtMostThreeMonths

def AnticipatedPerpetualProfessionByCanon657p3 (p : ReligiousProfession) : Prop :=
  p.perpetualProfessionActuallyAnticipated → PerpetualProfessionAnticipationAuthorizedByCanon657p3 p

def ReligiousProfession.ageAtLeastTwentyOne (p : ReligiousProfession) : Prop :=
  21 ≤ p.completedProfessionAgeYears

def ReligiousProfession.previousTemporaryProfessionAtLeastThreeYears (p : ReligiousProfession) : Prop :=
  3 ≤ p.previousTemporaryProfessionCompletedYears

/-- The ordinary three-year prerequisite preserves the explicit canon 657
paragraph 3 anticipation route. The caller supplies the assessment of the
ordinary profession date and the duration of the same temporary profession
period at that date. -/
def PriorTemporaryProfessionRequirementByCanon658i2 (p : ReligiousProfession) : Prop :=
  (p.previousTemporaryProfessionAtLeastThreeYears ∨
    (p.perpetualProfessionActuallyAnticipated ∧
      p.previousTemporaryProfessionWouldMeetThreeYearMinimumAtOrdinaryDate)) ∧
  AnticipatedPerpetualProfessionByCanon657p3 p

/-- The explicitly referenced numbered conditions of canon 656 are
prerequisites for the same profession under review, as is proper law.
The conclusion does not infer the overall validity of a profession. -/
def PerpetualProfessionByCanon658 (p : ReligiousProfession) : Prop :=
  p.perpetualProfessionValid →
    p.freeAdmissionByCompetentSuperior ∧ p.councilVoteObserved ∧
    p.professionExpressed ∧ p.professionWithoutForceFearOrMalice ∧
    p.legitimateSuperiorReceivesProfession ∧
    p.perpetualProfessionAdditionalProperLawPrerequisitesMet ∧
    p.ageAtLeastTwentyOne ∧ PriorTemporaryProfessionRequirementByCanon658i2 p

/-- The salvific and juridical effects of recognized religious profession.
Determination that a particular profession is recognized remains external. -/
def ConsecrationAndIncorporationByCanon654 (p : ReligiousProfession) : Prop :=
  p.religiousProfessionRecognized →
    p.publicVowAssumesObservanceOfChastityCounsel ∧
    p.publicVowAssumesObservanceOfPovertyCounsel ∧
    p.publicVowAssumesObservanceOfObedienceCounsel ∧
    p.consecratedToGodThroughChurchMinistry ∧ p.incorporatedIntoInstitute ∧
    p.incorporatedWithRightsDefinedByLaw ∧ p.incorporatedWithDutiesDefinedByLaw

theorem canon641_admission_to_novitiate_belongs_to_major_superior_under_proper_law
    (c : NovitiateAdmission) (h : AdmissionAuthorityByCanon641 c) :
    c.admissionActorIsMajorSuperior ∧ c.properLawAdmissionAuthorityConditionsMet := h

theorem canon642_admission_requires_health_character_and_maturity_review
    (c : NovitiateAdmission) (h : AdmissionQualityByCanon642 c)
    (admission : c.majorSuperiorAdmits) :
    c.candidateMeetsRequiredAdmissionAge ∧ c.candidateHealthAdequate ∧
    c.candidateCharacterSuitable ∧ c.candidateMatureEnough ∧
    c.superiorUsesVigilantCare ∧ c.candidateHealthCharacterMaturityVerified ∧
    (c.expertAssessmentNeeded → c.expertAssessmentUsed) ∧ c.canon220ProtectionObserved :=
  h admission

theorem temporary_profession_validity_requires_all_statutory_conditions
    (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (valid : p.temporaryProfessionValid) :
    p.ageAtLeastEighteen ∧ p.novitiateValidlyCompleted ∧ p.freeAdmissionByCompetentSuperior ∧
    p.councilVoteObserved ∧ p.professionExpressed ∧ p.professionWithoutForceFearOrMalice ∧
    p.legitimateSuperiorReceivesProfession :=
  h valid

theorem temporary_profession_observes_three_to_six_year_range_and_proper_law
    (p : ReligiousProfession) (h : TemporaryProfessionDurationByCanon655 p) :
    3 ≤ p.temporaryProfessionPeriodCompletedYears ∧
    (p.temporaryProfessionPeriodCompletedYears < 6 ∨
      (p.temporaryProfessionPeriodCompletedYears = 6 ∧ ¬ p.temporaryProfessionPeriodHasResidualTime)) ∧
    p.properLawPeriodObserved := h

theorem canon654_profession_consecrates_and_incorporates_with_legal_effects
    (p : ReligiousProfession) (h : ConsecrationAndIncorporationByCanon654 p)
    (profession : p.religiousProfessionRecognized) :
    p.publicVowAssumesObservanceOfChastityCounsel ∧
    p.publicVowAssumesObservanceOfPovertyCounsel ∧
    p.publicVowAssumesObservanceOfObedienceCounsel ∧
    p.consecratedToGodThroughChurchMinistry ∧ p.incorporatedIntoInstitute ∧
    p.incorporatedWithRightsDefinedByLaw ∧ p.incorporatedWithDutiesDefinedByLaw :=
  h profession

theorem perpetual_profession_requires_age_and_prior_temporary_profession
    (p : ReligiousProfession) (h : PerpetualProfessionByCanon658 p)
    (valid : p.perpetualProfessionValid) :
    p.freeAdmissionByCompetentSuperior ∧ p.councilVoteObserved ∧
    p.professionExpressed ∧ p.professionWithoutForceFearOrMalice ∧
    p.legitimateSuperiorReceivesProfession ∧
    p.perpetualProfessionAdditionalProperLawPrerequisitesMet ∧
    p.ageAtLeastTwentyOne ∧ PriorTemporaryProfessionRequirementByCanon658i2 p :=
  h valid

theorem canon657p1_renewal_requires_free_request_and_suitability
    (p : ReligiousProfession) (h : RenewalByCanon657p1Exact p)
    (expired : p.temporaryProfessionExpired) (requested : p.continuedProfessionRequestedFreely)
    (suitable : p.judgedSuitableForContinuedProfession) :
    p.admittedToRenewalAfterExpiry ∨ p.admittedToPerpetualProfessionAfterExpiry :=
  (h expired).1 ⟨requested, suitable⟩

theorem canon657p1_departure_when_free_request_or_suitability_missing
    (p : ReligiousProfession) (h : RenewalByCanon657p1Exact p)
    (expired : p.temporaryProfessionExpired)
    (missing : ¬ (p.continuedProfessionRequestedFreely ∧ p.judgedSuitableForContinuedProfession)) :
    p.religiousDepartedAfterExpiry :=
  (h expired).2 missing

theorem canon657p2_extension_cannot_exceed_nine_years_of_temporary_profession
    (p : ReligiousProfession) (h : ProfessionExtensionByCanon657p2 p)
    (extended : p.temporaryProfessionPeriodExtended) :
    p.temporaryProfessionExtensionJudgedOpportune ∧
    p.temporaryProfessionExtensionGrantorCompetentSuperior ∧
    p.temporaryProfessionExtensionProperLawObserved ∧ p.totalTemporaryProfessionYearsAtMostNine :=
  h extended

theorem canon657p3_anticipated_perpetual_profession_is_limited_to_three_months
    (p : ReligiousProfession) (h : AnticipatedPerpetualProfessionByCanon657p3 p)
    (anticipated : p.perpetualProfessionActuallyAnticipated) :
    p.justCauseForAnticipatingPerpetualProfession ∧ p.perpetualProfessionAnticipatedAtMostThreeMonths :=
  h anticipated

structure ContinuingFormation where
  formationSubjectIsInstituteMember : Prop
  formationSubjectAfterFirstProfession : Prop
  formationContinuesAfterFirstProfession : Prop
  formationAimsAtFullerLifeProperToInstitute : Prop
  formationAimsAtMoreSuitableInstituteMission : Prop
  properLawDefinesFormationProgram : Prop
  properLawDefinesFormationDuration : Prop
  programAndDurationAttendToChurchNeeds : Prop
  programAndDurationAttendToConditionsOfPeople : Prop
  programAndDurationAttendToConditionsOfTimes : Prop
  programAndDurationReflectRequirementsOfInstitutePurpose : Prop
  programAndDurationReflectRequirementsOfInstituteCharacter : Prop
  formationSystematic : Prop
  formationAdaptedToMembersCapacity : Prop
  formationSpiritual : Prop
  formationApostolic : Prop
  formationDoctrinal : Prop
  formationPractical : Prop
  suitableEcclesiasticalCredentialAppropriate : Prop
  suitableEcclesiasticalCredentialObtained : Prop
  suitableCivilCredentialAppropriate : Prop
  suitableCivilCredentialObtained : Prop
  officeWouldImpedeFormation : Prop
  officeAssignedDuringFormation : Prop
  taskWouldImpedeFormation : Prop
  taskAssignedDuringFormation : Prop
  formationSubjectPreparingForSacredOrders : Prop
  formationForSacredOrdersFollowsUniversalLaw : Prop
  formationForSacredOrdersFollowsInstituteStudyPlan : Prop
  formationSubjectIsReligious : Prop
  religiousDiligentlyPursuesSpiritualFormationThroughLife : Prop
  religiousDiligentlyPursuesDoctrinalFormationThroughLife : Prop
  religiousDiligentlyPursuesPracticalFormationThroughLife : Prop
  superiorProvidesFormationResourcesForReligious : Prop
  superiorProvidesFormationTimeForReligious : Prop

/-- Applied to each member of each institute after first profession.
The formation program must continue with both stated purposes. -/
def ContinuingFormationByCanon659p1 (f : ContinuingFormation) : Prop :=
  (f.formationSubjectIsInstituteMember ∧ f.formationSubjectAfterFirstProfession) →
    f.formationContinuesAfterFirstProfession ∧ f.formationAimsAtFullerLifeProperToInstitute ∧
    f.formationAimsAtMoreSuitableInstituteMission

theorem canon659p1_all_members_continue_formation_after_first_profession
    (f : ContinuingFormation) (h : ContinuingFormationByCanon659p1 f)
    (member : f.formationSubjectIsInstituteMember) (afterFirst : f.formationSubjectAfterFirstProfession) :
    f.formationContinuesAfterFirstProfession ∧ f.formationAimsAtFullerLifeProperToInstitute ∧
    f.formationAimsAtMoreSuitableInstituteMission :=
  h ⟨member, afterFirst⟩

def ContinuingFormationProgramByCanon659p2 (f : ContinuingFormation) : Prop :=
  f.properLawDefinesFormationProgram ∧ f.properLawDefinesFormationDuration ∧
  f.programAndDurationAttendToChurchNeeds ∧
  f.programAndDurationAttendToConditionsOfPeople ∧
  f.programAndDurationAttendToConditionsOfTimes ∧
  f.programAndDurationReflectRequirementsOfInstitutePurpose ∧
  f.programAndDurationReflectRequirementsOfInstituteCharacter

def FormationProtectionByCanon660p2 (f : ContinuingFormation) : Prop :=
  f.formationSubjectIsInstituteMember →
    (f.officeWouldImpedeFormation → ¬ f.officeAssignedDuringFormation) ∧
    (f.taskWouldImpedeFormation → ¬ f.taskAssignedDuringFormation)

def OrdersFormationByCanon659p3 (f : ContinuingFormation) : Prop :=
  (f.formationSubjectIsInstituteMember ∧ f.formationSubjectPreparingForSacredOrders) →
    f.formationForSacredOrdersFollowsUniversalLaw ∧ f.formationForSacredOrdersFollowsInstituteStudyPlan

def SystematicFormationByCanon660p1 (f : ContinuingFormation) : Prop :=
  f.formationSystematic ∧ f.formationAdaptedToMembersCapacity ∧
  f.formationSpiritual ∧ f.formationApostolic ∧ f.formationDoctrinal ∧ f.formationPractical ∧
  (f.suitableEcclesiasticalCredentialAppropriate → f.suitableEcclesiasticalCredentialObtained) ∧
  (f.suitableCivilCredentialAppropriate → f.suitableCivilCredentialObtained)

def LifelongFormationByCanon661 (f : ContinuingFormation) : Prop :=
  f.formationSubjectIsReligious →
    f.religiousDiligentlyPursuesSpiritualFormationThroughLife ∧
    f.religiousDiligentlyPursuesDoctrinalFormationThroughLife ∧
    f.religiousDiligentlyPursuesPracticalFormationThroughLife ∧
    f.superiorProvidesFormationResourcesForReligious ∧ f.superiorProvidesFormationTimeForReligious

theorem canon659p2_proper_law_defines_program_and_duration_with_stated_considerations
    (f : ContinuingFormation) (h : ContinuingFormationProgramByCanon659p2 f) :
    f.properLawDefinesFormationProgram ∧ f.properLawDefinesFormationDuration ∧
    f.programAndDurationAttendToChurchNeeds ∧
    f.programAndDurationAttendToConditionsOfPeople ∧
    f.programAndDurationAttendToConditionsOfTimes ∧
    f.programAndDurationReflectRequirementsOfInstitutePurpose ∧
    f.programAndDurationReflectRequirementsOfInstituteCharacter := h

theorem formation_impeding_office_is_excluded_during_formation
    (f : ContinuingFormation) (h : FormationProtectionByCanon660p2 f)
    (member : f.formationSubjectIsInstituteMember)
    (impedes : f.officeWouldImpedeFormation) : ¬ f.officeAssignedDuringFormation :=
  (h member).1 impedes

theorem formation_impeding_task_is_excluded_during_formation
    (f : ContinuingFormation) (h : FormationProtectionByCanon660p2 f)
    (member : f.formationSubjectIsInstituteMember)
    (impedes : f.taskWouldImpedeFormation) : ¬ f.taskAssignedDuringFormation :=
  (h member).2 impedes

theorem canon659p3_order_candidates_follow_universal_and_institute_study_plan
    (f : ContinuingFormation) (h : OrdersFormationByCanon659p3 f)
    (member : f.formationSubjectIsInstituteMember)
    (preparing : f.formationSubjectPreparingForSacredOrders) :
    f.formationForSacredOrdersFollowsUniversalLaw ∧ f.formationForSacredOrdersFollowsInstituteStudyPlan :=
  h ⟨member, preparing⟩

theorem canon660p1_formation_is_systematic_and_integral
    (f : ContinuingFormation) (h : SystematicFormationByCanon660p1 f) :
    f.formationSystematic ∧ f.formationAdaptedToMembersCapacity ∧
  f.formationSpiritual ∧ f.formationApostolic ∧ f.formationDoctrinal ∧ f.formationPractical ∧
  (f.suitableEcclesiasticalCredentialAppropriate → f.suitableEcclesiasticalCredentialObtained) ∧
  (f.suitableCivilCredentialAppropriate → f.suitableCivilCredentialObtained) := h

theorem canon661_religious_continue_formation_with_superiors_assistance
    (f : ContinuingFormation) (h : LifelongFormationByCanon661 f)
    (religious : f.formationSubjectIsReligious) :
    f.religiousDiligentlyPursuesSpiritualFormationThroughLife ∧
    f.religiousDiligentlyPursuesDoctrinalFormationThroughLife ∧
    f.religiousDiligentlyPursuesPracticalFormationThroughLife ∧
    f.superiorProvidesFormationResourcesForReligious ∧ f.superiorProvidesFormationTimeForReligious :=
  h religious

end CanonLaw.Stage4.ReligiousFormationAndProfession
