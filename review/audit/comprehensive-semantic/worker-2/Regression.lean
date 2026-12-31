import CanonLaw.Stage4.ReligiousFormationAndProfession
import CanonLaw.Stage4.ReligiousGovernanceAndTransfer
import CanonLaw.Stage4.ReligiousSeparation
import CanonLaw.Stage4.ReligiousDismissal
import CanonLaw.Stage4.SecularInstitutesAndSocieties
import CanonLaw.Stage4.TeachingAuthority
import CanonLaw.Stage4.EducationAndPublication
import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.BookIVSubstantive

open CanonLaw.Stage4.ReligiousFormationAndProfession

-- Canon 641 assigns a right independently of its exercise.
example (c : NovitiateAdmission)
    (major : c.admissionActorIsMajorSuperior)
    (properLaw : c.properLawAdmissionAuthorityConditionsMet)
    (_noAdmission : ¬ c.majorSuperiorAdmits) :
    AdmissionAuthorityByCanon641 c := ⟨major, properLaw⟩

example (c : NovitiateAdmission)
    (_admission : c.majorSuperiorAdmits)
    (noRight : ¬ c.properLawAdmissionAuthorityConditionsMet) :
    ¬ AdmissionAuthorityByCanon641 c :=
  fun h => noRight h.2

example (c : NovitiateAdmission)
    (notMajor : ¬ c.admissionActorIsMajorSuperior) :
    ¬ AdmissionAuthorityByCanon641 c :=
  fun h => notMajor h.1

-- Canon 642 requires age as well as qualities and review.
example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (tooYoung : ¬ c.candidateMeetsRequiredAdmissionAge) :
    ¬ AdmissionQualityByCanon642 c :=
  fun h => tooYoung (h admitted).1

-- Expert help is conditional on need.
example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (needed : c.expertAssessmentNeeded) (notUsed : ¬ c.expertAssessmentUsed) :
    ¬ AdmissionQualityByCanon642 c :=
  fun h => notUsed ((h admitted).2.2.2.2.2.2.1 needed)

example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (privacyNotObserved : ¬ c.canon220ProtectionObserved) :
    ¬ AdmissionQualityByCanon642 c :=
  fun h => privacyNotObserved (h admitted).2.2.2.2.2.2.2

example (c : NovitiateAdmission) (notAdmitted : ¬ c.majorSuperiorAdmits) :
    AdmissionQualityByCanon642 c := fun h => False.elim (notAdmitted h)

-- Canon 643 paragraph 1 concerns its enumerated impediments to validity.
-- Other proper-law impediments belong to paragraph 2; they are not treated as
-- invalidating by paragraph 1 alone.
example (c : NovitiateAdmission)
    (age : c.ageAtLeastSeventeen) (unmarried : ¬ c.marriageContinues)
    (noBond : ¬ (c.boundBySacredBondToConsecratedLifeInstitute ∨ c.incorporatedInSocietyOfApostolicLife))
    (noCoercion : ¬ c.forceOrGraveFearOrMalice)
    (noConcealment : ¬ c.incorporationConcealed)
    (_extraProperLawImpediment : c.extraProperLawImpediment) :
    InvalidAdmissionByCanon643p1 c := by
  intro h
  rcases h with underage | married | bond | coercion | concealment
  · exact False.elim (underage age)
  · exact False.elim (unmarried married)
  · exact False.elim (noBond bond.1)
  · exact False.elim (noCoercion coercion)
  · exact False.elim (noConcealment concealment)

-- Canon 643 paragraph 1, item 1: 16 completed years is below the boundary.
example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (age : c.completedAgeYears = 16) : ¬ c.validlyAdmitted := by
  apply h
  left
  unfold NovitiateAdmission.ageAtLeastSeventeen
  rw [age]
  decide

-- Exactly 17 completed years clears this specific impediment.
example (c : NovitiateAdmission) (age : c.completedAgeYears = 17) :
    c.ageAtLeastSeventeen := by
  unfold NovitiateAdmission.ageAtLeastSeventeen
  rw [age]
  decide

-- Canon 643 paragraph 1, item 2: an ongoing marriage suffices to invalidate.
example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (married : c.marriageContinues) : ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inl married))

-- Canon 643 paragraph 1, item 3: each present status suffices in the
-- absence of a supplied Canon 684 exception.
example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (bond : c.boundBySacredBondToConsecratedLifeInstitute) (notTransfer : ¬ c.transferExceptionUnderCanon684) :
    ¬ c.validlyAdmitted :=
  canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684
    c h (Or.inl bond) notTransfer

example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (society : c.incorporatedInSocietyOfApostolicLife)
    (notTransfer : ¬ c.transferExceptionUnderCanon684) :
    ¬ c.validlyAdmitted :=
  canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684
    c h (Or.inr society) notTransfer

example (c : NovitiateAdmission) (transfer : c.transferExceptionUnderCanon684) :
    ¬ Canon643BondImpedimentByCanon643p1i3 c :=
  fun h => h.2 transfer

-- Canon 643 paragraph 1, item 4 separately covers influence on entry and
-- influence on reception by the superior.
example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (candidateForce : c.candidateInducedToEnterByForce) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl candidateForce))))))

example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (superiorFear : c.superiorInducedToReceiveByGraveFear)
    (_noCandidateForce : ¬ c.candidateInducedToEnterByForce) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl superiorFear)))))))

example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (superiorDolus : c.superiorInducedToReceiveByDolus) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr superiorDolus)))))))

-- Canon 643 paragraph 1, item 5: concealment must concern incorporation
-- into an institute of consecrated life or a society of apostolic life.
example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (concealed : c.candidateConcealedIncorporationInConsecratedLifeInstitute) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl concealed)))))

example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (concealed : c.candidateConcealedIncorporationInApostolicLifeSociety) :
    ¬ c.validlyAdmitted :=
  h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr concealed)))))

example (c : NovitiateAdmission) (unrelatedFactConcealed : Prop)
    (_concealed : unrelatedFactConcealed)
    (noInstitute : ¬ c.candidateConcealedIncorporationInConsecratedLifeInstitute)
    (noSociety : ¬ c.candidateConcealedIncorporationInApostolicLifeSociety) :
    ¬ c.incorporationConcealed :=
  fun h => h.elim noInstitute noSociety

-- Canon 643 paragraph 2 conveys power, without requiring enactment.
example :
    ProperLawAdmissionProvisionAuthorizedByCanon643p2 .attachedCondition :=
  Or.inr (Or.inr rfl)

example :
    ¬ ProperLawAdmissionProvisionAuthorizedByCanon643p2 .unrelatedProvision := by
  intro h
  rcases h with h | h | h <;> cases h

example (c : NovitiateAdmission) (h : InvalidAdmissionFromProperLawByCanon643p2 c)
    (impediment : c.extraProperLawImpediment)
    (affectsValidity : c.extraProperLawImpedimentAffectsValidity) :
    ¬ c.validlyAdmitted :=
  h ⟨impediment, affectsValidity⟩

-- A non-invalidating proper-law impediment does not trigger invalidity.
example (c : NovitiateAdmission) (_impediment : c.extraProperLawImpediment)
    (notInvalidating : ¬ c.extraProperLawImpedimentAffectsValidity) :
    InvalidAdmissionFromProperLawByCanon643p2 c :=
  fun h => False.elim (notInvalidating h.2)

-- Canon 644 requires consultation before admitting a secular cleric.
example (c : NovitiateAdmission) (cleric : c.secularCleric)
    (admitted : c.majorSuperiorAdmits)
    (notConsultedBefore : ¬ c.properOrdinaryConsultedBeforeAdmission) :
    ¬ ClericConsultationByCanon644 c :=
  fun h => notConsultedBefore (h ⟨cleric, admitted⟩)

-- The independent debt rule prohibits admission of someone who cannot repay.
example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (indebted : c.candidateBurdenedByDebt)
    (cannotRepay : ¬ c.candidateCanRepayDebt) :
    ¬ DebtAdmissionProhibitionByCanon644 c :=
  fun h => cannotRepay (h admitted indebted)

-- The canon does not prohibit every candidate with debt.
example (c : NovitiateAdmission) (canRepay : c.candidateCanRepayDebt) :
    DebtAdmissionProhibitionByCanon644 c :=
  fun _ _ => canRepay

-- Canon 645 paragraph 1 requires each type of proof before admission.
example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (missingPriorConfirmationProof : ¬ c.confirmationProofPresentedBeforeAdmission) :
    ¬ AdmissionDocumentsByCanon645p1 c :=
  fun h => missingPriorConfirmationProof (h admitted).2.1

example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (missingPriorFreeStatusProof : ¬ c.freeStatusProofPresentedBeforeAdmission) :
    ¬ AdmissionDocumentsByCanon645p1 c :=
  fun h => missingPriorFreeStatusProof (h admitted).2.2

-- Production of proof and valid admission are distinct.
example (c : NovitiateAdmission)
    (documents : AdmissionDocumentsByCanon645p1 c)
    (invalidityRule : InvalidAdmissionByCanon643p1 c)
    (underage : ¬ c.ageAtLeastSeventeen) :
    AdmissionDocumentsByCanon645p1 c ∧ ¬ c.validlyAdmitted :=
  ⟨documents, invalidityRule (Or.inl underage)⟩

-- Canon 645 paragraph 2 is not limited to secular clerics.
example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (cleric : c.nonSecularCleric) (missing : ¬ c.localOrdinaryTestimonialPresented) :
    ¬ PriorAdmissionTestimonialByCanon645p2 c :=
  fun h => missing ((h admitted).1 (Or.inr cleric))

-- A testimony from the ordinary does not substitute for the seminary rector.
example (c : NovitiateAdmission) (admitted : c.majorSuperiorAdmits)
    (priorSeminary : c.priorSeminaryAdmission) (_ordinary : c.localOrdinaryTestimonialPresented)
    (missingRector : ¬ c.seminaryRectorTestimonialPresented) :
    ¬ PriorAdmissionTestimonialByCanon645p2 c :=
  fun h => missingRector ((h admitted).2.2.2 priorSeminary)

-- When two statuses apply, both respective testimonial gates remain.
example (c : NovitiateAdmission) (h : PriorAdmissionTestimonialByCanon645p2 c)
    (admitted : c.majorSuperiorAdmits) (institute : c.priorOtherInstituteAdmission)
    (society : c.priorApostolicSocietyAdmission) :
    c.instituteMajorSuperiorTestimonialPresented ∧ c.societyMajorSuperiorTestimonialPresented :=
  ⟨(h admitted).2.1 institute, (h admitted).2.2.1 society⟩

-- Canon 645 paragraph 3 permits proper-law requirements on both topics.
example : AdditionalProofAuthorizedByCanon645p3 .freedomFromImpediments :=
  Or.inr rfl

-- Suitability evidence alone cannot satisfy a distinct enacted impediment-proof requirement.
example (c : NovitiateAdmission)
    (_suitabilityProof : c.additionalSuitabilityDocumentationPresented)
    (required : c.properLawRequiresAdditionalImpedimentFreedomDocumentation)
    (missing : ¬ c.additionalImpedimentFreedomDocumentationPresented) :
    ¬ AdditionalSuitabilityEvidenceByCanon645p3 c :=
  fun h => missing (h.2 required)

-- If no additional requirement was enacted, production is not compelled by this model.
example (c : NovitiateAdmission)
    (noSuitabilityRequirement : ¬ c.properLawRequiresAdditionalSuitabilityDocumentation)
    (noImpedimentRequirement : ¬ c.properLawRequiresAdditionalImpedimentFreedomDocumentation) :
    AdditionalSuitabilityEvidenceByCanon645p3 c :=
  ⟨fun h => False.elim (noSuitabilityRequirement h),
    fun h => False.elim (noImpedimentRequirement h)⟩

-- Canon 645 paragraph 4 is permission based on the superior's judgment,
-- including both request modes; permission need not be exercised.
example (c : NovitiateAdmission) (superior : c.informationRequestActorIsSuperior)
    (necessary : c.superiorJudgesAdditionalInformationNecessary)
    (_noRequest : ¬ c.superiorRequestsAdditionalInformation) :
    ConfidentialAdmissionInformationByCanon645p4 c .ordinary ∧
    ConfidentialAdmissionInformationByCanon645p4 c .confidential :=
  canon645p4_superior_may_request_necessary_confidential_information c superior necessary

example (c : NovitiateAdmission) (noJudgment : ¬ c.superiorJudgesAdditionalInformationNecessary) :
    ¬ ConfidentialAdmissionInformationByCanon645p4 c .confidential :=
  fun h => noJudgment h.2

-- Canon 646 concerns the design and purposes of a novitiate.
example (n : NoviceFormation)
    (_discerned : n.vocationTestedAndDiscerned)
    (_accordingToConstitutions : n.formationAccordingToConstitutions)
    (noIntentionTestingAim : ¬ n.novitiateAimsAtTestingIntention) :
    ¬ NoviceFormationPurposeByCanon646 n :=
  fun h => noIntentionTestingAim h.2.2.2.2.1

example (n : NoviceFormation)
    (begins : n.novitiateBeginsLifeInInstitute)
    (vocation : n.novitiateAimsAtUnderstandingInstituteSpecificDivineVocation)
    (experience : n.novitiateAimsAtExperiencingInstituteLife)
    (formation : n.novitiateAimsAtFormingMindAndHeartInInstituteSpirit)
    (intention : n.novitiateAimsAtTestingIntention)
    (suitable : n.novitiateAimsAtTestingSuitability)
    (_notDiscernedYet : ¬ n.vocationTestedAndDiscerned) :
    NoviceFormationPurposeByCanon646 n :=
  ⟨begins, vocation, experience, formation, intention, suitable⟩

-- Canon 647 paragraph 1: each change triggers requirements even where
-- an officer acted without satisfying those requirements.
example (n : NovitiateValidity) (transfer : n.novitiateHouseChangeOccurs .transfer)
    (noConsent : ¬ n.houseChangeCouncilConsent .transfer) :
    ¬ NovitiateHouseDecreeByCanon647p1 n :=
  fun h => noConsent (h .transfer transfer).2.2

example (n : NovitiateValidity) (suppression : n.novitiateHouseChangeOccurs .suppression)
    (noWrittenDecree : ¬ n.houseChangeWrittenDecree .suppression) :
    ¬ NovitiateHouseDecreeByCanon647p1 n :=
  fun h => noWrittenDecree (h .suppression suppression).1

-- An erection alone does not compel a subsequent transfer or suppression.
example (n : NovitiateValidity)
    (written : n.houseChangeWrittenDecree .erection)
    (supreme : n.houseChangeDecreeBySupremeModerator .erection)
    (consent : n.houseChangeCouncilConsent .erection)
    (noTransfer : ¬ n.novitiateHouseChangeOccurs .transfer)
    (noSuppression : ¬ n.novitiateHouseChangeOccurs .suppression) :
    NovitiateHouseDecreeByCanon647p1 n := by
  intro change occurred
  cases change
  · exact ⟨written, supreme, consent⟩
  · exact False.elim (noTransfer occurred)
  · exact False.elim (noSuppression occurred)

-- Canon 647 paragraph 2: validity requires an authorized location.
example (n : NovitiateValidity) (valid : n.novitiateValid)
    (notOrdinary : ¬ n.novitiatePerformedInProperlyDesignatedHouse)
    (noConsent : ¬ n.councilConsentsToAlternateHouseException) :
    ¬ HouseDesignationByCanon647p2 n := by
  intro h
  rcases h valid with ordinary | alternate
  · exact notOrdinary ordinary
  · exact noConsent alternate.2.2.2.1

-- A supplied authorized exceptional route clears the location requirement
-- without proving the novitiate valid.
example (n : NovitiateValidity)
    (alternate : n.novitiatePerformedInAuthorizedAlternateHouse)
    (authorized : AlternateHouseAuthorizationByCanon647p2 n)
    (_notOrdinary : ¬ n.novitiatePerformedInProperlyDesignatedHouse) :
    HouseDesignationByCanon647p2 n :=
  fun _ => Or.inr ⟨alternate, authorized⟩

example (n : NovitiateValidity) (notApproved : ¬ n.approvedReligiousDirectsAlternateNovitiate) :
    ¬ AlternateHouseAuthorizationByCanon647p2 n :=
  fun h => notApproved h.2.2.2.2.1

-- Canon 647 paragraph 3 grants a distinct power to a major superior.
example (n : NovitiateValidity)
    (major : n.temporaryStayGrantorIsMajorSuperior)
    (group : n.temporaryStayConcernsNoviceGroup)
    (period : n.temporaryStayPeriodSpecified)
    (house : n.temporaryStayOtherHouseOfInstitute)
    (designation : n.temporaryStayHouseDesignatedByGrantor)
    (_noStayYet : ¬ n.noviceGroupTemporarilyLivesInAlternateHouse) :
    TemporaryAlternateHouseByCanon647p3 n :=
  canon647p3_major_superior_can_permit_specified_group_stay n major group period house designation

example (n : NovitiateValidity)
    (noPeriodSpecified : ¬ n.temporaryStayPeriodSpecified) :
    ¬ TemporaryAlternateHouseByCanon647p3 n :=
  fun h => noPeriodSpecified h.2.2.1

example (n : NovitiateValidity)
    (outsideInstitute : ¬ n.temporaryStayOtherHouseOfInstitute) :
    ¬ TemporaryAlternateHouseByCanon647p3 n :=
  fun h => outsideInstitute h.2.2.2.1

-- Canon 648 paragraph 1: 11 credited months cannot satisfy the validity gate.
example (n : NovitiateValidity) (valid : n.novitiateValid)
    (eleven : n.creditedNovitiateCommunityMonths = 11) :
    ¬ MinimumNovitiateByCanon648p1 n := by
  intro h
  have months := (h valid).1
  rw [eleven] at months
  exact (by decide : ¬ (12 ≤ 11)) months

-- Exactly 12 credited months and a preserved paragraph 3 fulfill this
-- prerequisite; this says nothing about other validity conditions.
example (n : NovitiateValidity) (twelve : n.creditedNovitiateCommunityMonths = 12)
    (preserved : n.canon647p3PreservedInCommunityTimeAssessment) :
    MinimumNovitiateByCanon648p1 n := by
  intro _
  constructor
  · rw [twelve]
    decide
  · exact preserved

example (n : NovitiateValidity) (valid : n.novitiateValid)
    (notPreserved : ¬ n.canon647p3PreservedInCommunityTimeAssessment) :
    ¬ MinimumNovitiateByCanon648p1 n :=
  fun h => notPreserved (h valid).2

-- Canon 648 paragraph 2 permits constitutions to set additional periods,
-- but does not require that they actually do so.
example (n : NovitiateValidity)
    (constitution : n.apostolicExercisePlanProposedUnderConstitutions)
    (count : n.proposedApostolicExercisePeriodCount = 2)
    (purpose : n.proposedApostolicExercisePeriodsForFormationCompletion)
    (outside : n.proposedApostolicExercisePeriodsOutsideCommunity)
    (additional : n.proposedApostolicExercisePeriodsAdditionalToCommunityRequirement)
    (_notEnacted : ¬ n.apostolicPracticePeriodSetByConstitutions) :
    ApostolicPracticeByCanon648p2 n := by
  apply canon648p2_constitutions_set_apostolic_exercise_period n constitution _ purpose outside additional
  rw [count]
  decide

example (n : NovitiateValidity)
    (zero : n.proposedApostolicExercisePeriodCount = 0) :
    ¬ ApostolicPracticeByCanon648p2 n := by
  intro h
  have count := h.2.1
  rw [zero] at count
  exact (by decide : ¬ (1 ≤ 0)) count

example (n : NovitiateValidity) (set : n.apostolicPracticePeriodSetByConstitutions)
    (_outside : n.apostolicPracticeOutsideNovitiateCommunity)
    (substitute : ¬ n.apostolicPracticeAdditionalToCommunityRequirement) :
    ¬ ApostolicPracticeLocationByCanon648p2 n :=
  fun h => substitute (h set).2

-- Canon 648 paragraph 3 allows exactly two years, but no residual time.
example (n : NovitiateValidity) (two : n.totalDurationCompletedYears = 2)
    (noRemainder : ¬ n.totalDurationHasRemainderBeyondCompletedYears) :
    MaximumNovitiateByCanon648p3 n :=
  Or.inr ⟨two, noRemainder⟩

example (n : NovitiateValidity) (two : n.totalDurationCompletedYears = 2)
    (remainder : n.totalDurationHasRemainderBeyondCompletedYears) :
    ¬ MaximumNovitiateByCanon648p3 n := by
  intro h
  rcases h with shorter | equal
  · rw [two] at shorter
    exact (by decide : ¬ (2 < 2)) shorter
  · exact equal.2 remainder

example (n : NovitiateValidity) (three : n.totalDurationCompletedYears = 3) :
    ¬ MaximumNovitiateByCanon648p3 n := by
  intro h
  rcases h with shorter | equal
  · rw [three] at shorter
    exact (by decide : ¬ (3 < 2)) shorter
  · have h := equal.1
    rw [three] at h
    exact (by decide : ¬ (3 = 2)) h

-- Canon 649 paragraph 1 distinguishes the strict 3-month invalidity
-- threshold from the strict 15-day makeup threshold.
example (n : NovitiateValidity) (three : n.assessedTotalAbsenceCompletedMonths = 3)
    (noRemainder : ¬ n.assessedTotalAbsenceHasRemainderBeyondCompletedMonths) :
    ¬ AbsenceBeyondThreeMonthsByCanon649p1 n := by
  intro h
  rcases h with longer | residual
  · rw [three] at longer
    exact (by decide : ¬ (3 < 3)) longer
  · exact noRemainder residual.2

example (n : NovitiateValidity) (h : NovitiateAbsenceByCanon649p1 n)
    (three : n.assessedTotalAbsenceCompletedMonths = 3)
    (residual : n.assessedTotalAbsenceHasRemainderBeyondCompletedMonths) :
    ¬ n.novitiateValid :=
  canon649p1_absence_over_three_months_renders_novitiate_invalid n h (Or.inr ⟨three, residual⟩)

example (n : NovitiateValidity) (fifteen : n.assessedAbsenceDaysForMakeup = 15) :
    ¬ AbsenceNeedsMakeupByCanon649p1 n := by
  unfold AbsenceNeedsMakeupByCanon649p1
  rw [fifteen]
  decide

example (n : NovitiateValidity) (h : NovitiateAbsenceByCanon649p1 n)
    (sixteen : n.assessedAbsenceDaysForMakeup = 16) : n.requiredAbsenceMadeUp := by
  apply canon649p1_absence_over_fifteen_days_requires_makeup n h
  unfold AbsenceNeedsMakeupByCanon649p1
  rw [sixteen]
  decide

example (n : NovitiateValidity)
    (notPreserved : ¬ n.absenceAccountingPreservesCanon648p2) :
    ¬ NovitiateAbsenceByCanon649p1 n :=
  fun h => notPreserved h.2.1

-- Canon 649 paragraph 2: lack of competent permission blocks anticipation
-- even when first profession has in fact been anticipated.
example (n : NovitiateValidity) (anticipated : n.firstProfessionAnticipated)
    (noPermission : ¬ n.competentMajorSuperiorPermitsAnticipation) :
    ¬ AnticipatedProfessionByCanon649p2 n :=
  fun h => noPermission (h anticipated).1

example (n : NovitiateValidity) (permission : n.competentMajorSuperiorPermitsAnticipation)
    (fifteen : n.firstProfessionAnticipationDays = 15)
    (_notYetAnticipated : ¬ n.firstProfessionAnticipated) :
    FirstProfessionAnticipationAuthorizedByCanon649p2 n := by
  constructor
  · exact permission
  · rw [fifteen]
    decide

example (n : NovitiateValidity) (anticipated : n.firstProfessionAnticipated)
    (sixteen : n.firstProfessionAnticipationDays = 16) :
    ¬ AnticipatedProfessionByCanon649p2 n := by
  intro h
  have duration := (h anticipated).2
  rw [sixteen] at duration
  exact (by decide : ¬ (16 ≤ 15)) duration

-- Canon 650 paragraph 1 demands both a program defined in proper law and
-- formation following that program under the novice director.
example (n : NoviceFormation)
    (_director : n.novicesFormedUnderDirector) (_program : n.formationMethodSetByProperLaw)
    (notFollowing : ¬ n.formationFollowsProperLawProgram) :
    ¬ NoviceDirectionByCanon650p1 n :=
  fun h => notFollowing h.2.2

example (n : NoviceFormation) (director : n.novicesFormedUnderDirector)
    (program : n.formationMethodSetByProperLaw) (follows : n.formationFollowsProperLawProgram) :
    NoviceDirectionByCanon650p1 n :=
  ⟨director, program, follows⟩

-- Canon 650 paragraph 2: exactly one governing novice director,
-- under the major superiors' authority.
example (n : NoviceFormation) (two : n.noviceGovernanceDirectorCount = 2) :
    ¬ NoviceGovernanceByCanon650p2 n := by
  intro h
  have count : n.noviceGovernanceDirectorCount = 1 := h.1.2
  rw [two] at count
  exact (by decide : ¬ (2 = 1)) count

example (n : NoviceFormation)
    (outsideAuthority : ¬ n.noviceGovernanceUnderMajorSuperiorAuthority) :
    ¬ NoviceGovernanceByCanon650p2 n :=
  fun h => outsideAuthority h.2

example (n : NoviceFormation)
    (reserved : n.governanceReservedToDirectorRole)
    (one : n.noviceGovernanceDirectorCount = 1)
    (authority : n.noviceGovernanceUnderMajorSuperiorAuthority) :
    NoviceGovernanceByCanon650p2 n :=
  ⟨⟨reserved, one⟩, authority⟩

-- Canon 651 paragraph 1: an appropriately designated, perpetually
-- professed outsider does not meet the membership requirement.
example (n : NoviceFormation) (_professed : n.directorPerpetualVows)
    (_designated : n.directorLegitimatelyDesignated)
    (outside : ¬ n.directorMemberOfSameInstitute) :
    ¬ NoviceDirectorQualificationByCanon651p1 n :=
  fun h => outside h.1

example (n : NoviceFormation) (member : n.directorMemberOfSameInstitute)
    (vowed : n.directorPerpetualVows) (designated : n.directorLegitimatelyDesignated) :
    NoviceDirectorQualificationByCanon651p1 n :=
  ⟨member, vowed, designated⟩

-- Canon 651 paragraph 2 permits assistants if necessary without imposing
-- appointment; both specified scopes of subordination are retained.
example (n : NoviceFormation) (needed : n.cooperatorNeeded)
    (governance : n.cooperatorSubordinateInNovitiateGovernance)
    (program : n.cooperatorSubordinateInFormationProgram)
    (_notAssigned : ¬ n.cooperatorAssignedToDirector) :
    CooperatorAssignmentAuthorizedByCanon651p2 n :=
  ⟨needed, governance, program⟩

example (n : NoviceFormation) (assigned : n.cooperatorAssignedToDirector)
    (notNeeded : ¬ n.cooperatorNeeded) :
    ¬ NoviceCooperatorsByCanon651p2 n :=
  fun h => notNeeded (h assigned).1

example (n : NoviceFormation) (assigned : n.cooperatorAssignedToDirector)
    (_subordinateInGovernance : n.cooperatorSubordinateInNovitiateGovernance)
    (notSubordinateInProgram : ¬ n.cooperatorSubordinateInFormationProgram) :
    ¬ NoviceCooperatorsByCanon651p2 n :=
  fun h => notSubordinateInProgram (h assigned).2.2

-- Canon 651 paragraph 3 requires members capable of fruitful and stable
-- service, rather than merely personnel with an established position.
example (n : NoviceFormation) (noFruitfulService : ¬ n.formationPersonnelCanServeFruitfully) :
    ¬ NoviceFormationStaffByCanon651p3 n :=
  fun h => noFruitfulService h.2.2.2.2.1

example (n : NoviceFormation) (outsiders : ¬ n.formationPersonnelMembersOfInstitute) :
    ¬ NoviceFormationStaffByCanon651p3 n :=
  fun h => outsiders h.2.1

example (n : NoviceFormation) (notPlaced : ¬ n.formationPersonnelPlacedInCharge) :
    ¬ NoviceFormationStaffByCanon651p3 n :=
  fun h => notPlaced h.1

-- Canon 652 paragraph 1 requires the director's formation activity
-- and participation of assigned assistants.
example (n : NoviceFormation)
    (noFormation : ¬ n.directorGraduallyFormsNovicesForInstituteLifeOfPerfection) :
    ¬ NoviceFormationByCanon652p1 n :=
  fun h => noFormation h.2.2.1

example (n : NoviceFormation) (assigned : n.cooperatorAssignedToDirector)
    (noTesting : ¬ n.cooperatorParticipatesInVocationTesting) :
    ¬ NoviceFormationByCanon652p1 n :=
  fun h => noTesting ((h.2.2.2 assigned).2.1)

example (n : NoviceFormation) (discern : n.directorDiscernsNoviceVocation)
    (test : n.directorTestsNoviceVocation)
    (form : n.directorGraduallyFormsNovicesForInstituteLifeOfPerfection)
    (noAssistant : ¬ n.cooperatorAssignedToDirector) :
    NoviceFormationByCanon652p1 n :=
  ⟨discern, test, form, fun h => False.elim (noAssistant h)⟩

-- Canon 652 paragraph 2 specifies several distinct formation topics.
example (n : NoviceFormation)
    (_virtues : n.novicesLedToCultivateHumanVirtues)
    (_contemplation : n.novicesTaughtToContemplateMysteryOfSalvation)
    (noScriptureMeditation : ¬ n.novicesTaughtToMeditateOnSacredScripture) :
    ¬ NoviceVirtueFormationByCanon652p2 n := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, meditation, _⟩
  exact noScriptureMeditation meditation

example (n : NoviceFormation) (noHistory : ¬ n.novicesTaughtInstituteHistory) :
    ¬ NoviceVirtueFormationByCanon652p2 n := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, history, _⟩
  exact noHistory history

example (n : NoviceFormation) (noLoveOfPastors : ¬ n.novicesFormedInLoveForSacredPastors) :
    ¬ NoviceVirtueFormationByCanon652p2 n := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pastors⟩
  exact noLoveOfPastors pastors

-- Canon 652 paragraph 3 concerns active cooperation in conscious response.
example (n : NoviceFormation) (_cooperation : n.noviceActivelyCooperatesWithDirector)
    (noResponsibility : ¬ n.noviceConsciousOfOwnFormationResponsibility) :
    ¬ NoviceCollaborationByCanon652p3 n :=
  fun h => noResponsibility h.1

example (n : NoviceFormation)
    (noPurpose : ¬ n.noviceCollaborationOrientedToFaithfulResponseToDivineVocation) :
    ¬ NoviceCollaborationByCanon652p3 n :=
  fun h => noPurpose h.2.2

-- Canon 652 paragraph 4 applies to institute members according to their
-- part, with both example and prayer distinct.
example (n : NoviceFormation) (member : n.formationSupportActorIsInstituteMember)
    (_prayer : n.memberTakesCareToSupportFormationThroughPrayerForTheirPart)
    (noExample : ¬ n.memberTakesCareToSupportFormationThroughLifeExampleForTheirPart) :
    ¬ CommunityFormationSupportByCanon652p4 n :=
  fun h => noExample (h member).1

example (n : NoviceFormation) (member : n.formationSupportActorIsInstituteMember)
    (_life : n.memberTakesCareToSupportFormationThroughLifeExampleForTheirPart)
    (noPrayer : ¬ n.memberTakesCareToSupportFormationThroughPrayerForTheirPart) :
    ¬ CommunityFormationSupportByCanon652p4 n :=
  fun h => noPrayer (h member).2

-- Canon 652 paragraph 5 excludes every study or function not directly
-- serving formation within the specified community novitiate period.
example (n : NoviceFormation) (period : n.withinCanon648p1NovitiatePeriod)
    (unrelatedStudy : n.noviceOccupiedWithStudyNotDirectlyServingFormation) :
    ¬ FormationFocusByCanon652p5 n :=
  fun h => (h period).2.1 unrelatedStudy

example (n : NoviceFormation) (period : n.withinCanon648p1NovitiatePeriod)
    (unrelatedFunction : n.noviceOccupiedWithFunctionNotDirectlyServingFormation) :
    ¬ FormationFocusByCanon652p5 n :=
  fun h => (h period).2.2 unrelatedFunction

example (n : NoviceFormation) (outside : ¬ n.withinCanon648p1NovitiatePeriod) :
    FormationFocusByCanon652p5 n :=
  fun h => False.elim (outside h)

-- Canon 653 paragraph 1: the novice's free departure permission does
-- not depend on actual departure or the authority's dismissal power.
example (n : NoviceFormation) (novice : n.departureSubjectIsNovice)
    (_noDeparture : ¬ n.noviceFreelyLeaves)
    (_notCompetent : ¬ n.dismissalActorIsCompetentInstituteAuthority) :
    NoviceDepartureByCanon653p1 n .voluntaryDeparture :=
  (canon653p1_novice_may_depart_and_competent_authority_may_dismiss n novice).1

example (n : NoviceFormation) (novice : n.departureSubjectIsNovice)
    (competent : n.dismissalActorIsCompetentInstituteAuthority)
    (_notActuallyDismissed : ¬ n.noviceActuallyDismissed) :
    NoviceDepartureByCanon653p1 n .dismissal :=
  (canon653p1_novice_may_depart_and_competent_authority_may_dismiss n novice).2 competent

example (n : NoviceFormation) (notCompetent : ¬ n.dismissalActorIsCompetentInstituteAuthority) :
    ¬ NoviceDepartureByCanon653p1 n .dismissal :=
  fun h => notCompetent h.2

-- Canon 653 paragraph 2 has three judgments at the end of novitiate.
example (n : NoviceFormation) (h : NoviceDispositionByCanon653p2 n)
    (ended : n.novitiateCompleted) (unsuitable : n.suitabilityAssessment = .unsuitable) :
    n.noviceActuallyDismissed :=
  canon653p2_unsuitable_novice_at_end_is_dismissed n h ended unsuitable

example (n : NoviceFormation) (ended : n.novitiateCompleted)
    (doubt : n.suitabilityAssessment = .doubtful)
    (major : n.extensionGrantorIsMajorSuperior) (properLaw : n.extensionProperLawObserved)
    (six : n.extensionCompletedMonths = 6)
    (noRemainder : ¬ n.extensionHasRemainderBeyondCompletedMonths)
    (cap : ExtensionPreservesNovitiateCapByCanon648p3 n) :
    ProbationExtensionAuthorizedByCanon653p2 n :=
  ⟨ended, doubt, major, properLaw, Or.inr ⟨six, noRemainder⟩, cap⟩

example (n : NoviceFormation) (six : n.extensionCompletedMonths = 6)
    (remainder : n.extensionHasRemainderBeyondCompletedMonths) :
    ¬ ProbationExtensionAuthorizedByCanon653p2 n := by
  intro h
  rcases h.2.2.2.2.1 with shorter | exactSix
  · rw [six] at shorter
    exact (by decide : ¬ (6 < 6)) shorter
  · exact exactSix.2 remainder

example (n : NoviceFormation) (dismissed : n.noviceActuallyDismissed)
    (doubt : n.suitabilityAssessment = .doubtful)
    (_notExtended : ¬ n.probationExtensionGranted) :
    NoviceDispositionByCanon653p2 n := by
  intro _
  rw [doubt]
  exact Or.inl dismissed

-- Canon 654: the three public-vow undertakings and resulting rights
-- and duties are distinct effects of recognized religious profession.
example (p : ReligiousProfession) (profession : p.religiousProfessionRecognized)
    (noObedienceVow : ¬ p.publicVowAssumesObservanceOfObedienceCounsel) :
    ¬ ConsecrationAndIncorporationByCanon654 p :=
  fun h => noObedienceVow (h profession).2.2.1

example (p : ReligiousProfession) (profession : p.religiousProfessionRecognized)
    (noIncorporation : ¬ p.incorporatedIntoInstitute) :
    ¬ ConsecrationAndIncorporationByCanon654 p :=
  fun h => noIncorporation (h profession).2.2.2.2.1

example (p : ReligiousProfession) (profession : p.religiousProfessionRecognized)
    (noDuties : ¬ p.incorporatedWithDutiesDefinedByLaw) :
    ¬ ConsecrationAndIncorporationByCanon654 p :=
  fun h => noDuties (h profession).2.2.2.2.2.2

-- Canon 655 specifies an inclusive three-to-six year range.
example (p : ReligiousProfession) (two : p.temporaryProfessionPeriodCompletedYears = 2) :
    ¬ TemporaryProfessionDurationByCanon655 p := by
  intro h
  have lower := h.1
  rw [two] at lower
  exact (by decide : ¬ (3 ≤ 2)) lower

example (p : ReligiousProfession) (six : p.temporaryProfessionPeriodCompletedYears = 6)
    (noResidual : ¬ p.temporaryProfessionPeriodHasResidualTime)
    (proper : p.properLawPeriodObserved) :
    TemporaryProfessionDurationByCanon655 p := by
  constructor
  · rw [six]
    decide
  · exact ⟨Or.inr ⟨six, noResidual⟩, proper⟩

example (p : ReligiousProfession) (six : p.temporaryProfessionPeriodCompletedYears = 6)
    (residual : p.temporaryProfessionPeriodHasResidualTime) :
    ¬ TemporaryProfessionDurationByCanon655 p := by
  intro h
  rcases h.2.1 with shorter | exactSix
  · rw [six] at shorter
    exact (by decide : ¬ (6 < 6)) shorter
  · exact exactSix.2 residual

example (p : ReligiousProfession) (three : p.temporaryProfessionPeriodCompletedYears = 3)
    (proper : p.properLawPeriodObserved) :
    TemporaryProfessionDurationByCanon655 p := by
  constructor
  · rw [three]
    decide
  · constructor
    · left
      rw [three]
      decide
    · exact proper

-- Canon 656 lists necessary prerequisites, not sufficient proof of validity.
example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (noValidNovitiate : ¬ p.novitiateValidlyCompleted) :
    ¬ p.temporaryProfessionValid :=
  fun valid => noValidNovitiate (h valid).2.1

example (p : ReligiousProfession) (notValid : ¬ p.temporaryProfessionValid)
    (age : p.ageAtLeastEighteen) (novitiate : p.novitiateValidlyCompleted)
    (admission : p.freeAdmissionByCompetentSuperior) (vote : p.councilVoteObserved)
    (expressed : p.professionExpressed) (free : p.professionWithoutForceFearOrMalice)
    (received : p.legitimateSuperiorReceivesProfession) :
    TemporaryProfessionValidityByCanon656 p ∧
    (p.ageAtLeastEighteen ∧ p.novitiateValidlyCompleted ∧ p.freeAdmissionByCompetentSuperior ∧
      p.councilVoteObserved ∧ p.professionExpressed ∧ p.professionWithoutForceFearOrMalice ∧
      p.legitimateSuperiorReceivesProfession) :=
  ⟨fun valid => False.elim (notValid valid), ⟨age, novitiate, admission, vote, expressed, free, received⟩⟩

-- Canon 656 item 1: below 18 completed years invalidates this profession.
example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (seventeen : p.completedProfessionAgeYears = 17) :
    ¬ p.temporaryProfessionValid := by
  intro valid
  have age : p.ageAtLeastEighteen := (h valid).1
  unfold ReligiousProfession.ageAtLeastEighteen at age
  rw [seventeen] at age
  exact (by decide : ¬ (18 ≤ 17)) age

example (p : ReligiousProfession) (eighteen : p.completedProfessionAgeYears = 18) :
    p.ageAtLeastEighteen := by
  unfold ReligiousProfession.ageAtLeastEighteen
  rw [eighteen]
  decide

-- Canon 656 item 2 independently requires valid completion of novitiate.
example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (valid : p.temporaryProfessionValid) :
    p.novitiateValidlyCompleted :=
  (temporary_profession_validity_requires_all_statutory_conditions p h valid).2.1

-- Canon 656 item 3: admission must be free, by the competent superior,
-- with the vote of that superior's own council under law.
example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (notFree : ¬ p.admissionFreelyGiven) :
    ¬ p.temporaryProfessionValid :=
  fun valid => notFree (h valid).2.2.1.1

example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (wrongCouncil : ¬ p.admissionCouncilVoteBySuperiorsOwnCouncil) :
    ¬ p.temporaryProfessionValid :=
  fun valid => wrongCouncil (h valid).2.2.2.1.1

example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (unlawfulVote : ¬ p.admissionCouncilVoteAccordingToLaw) :
    ¬ p.temporaryProfessionValid :=
  fun valid => unlawfulVote (h valid).2.2.2.1.2

-- Canon 656 item 4 independently requires expression and freedom from
-- each of the three disqualifying causes.
example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (notExpressed : ¬ p.professionExpressed) :
    ¬ p.temporaryProfessionValid :=
  fun valid => notExpressed (h valid).2.2.2.2.1

example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (graveFear : p.professionEmittedUnderGraveFear) :
    ¬ p.temporaryProfessionValid :=
  fun valid => (h valid).2.2.2.2.2.1 (Or.inr (Or.inl graveFear))

example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (dolus : p.professionEmittedUnderDolus) :
    ¬ p.temporaryProfessionValid :=
  fun valid => (h valid).2.2.2.2.2.1 (Or.inr (Or.inr dolus))

-- Canon 656 item 5 admits personal and represented reception as distinct routes.
example (p : ReligiousProfession) (represented : p.professionReceivedThroughAnotherOnBehalfOfLegitimateSuperior)
    (_notPersonal : ¬ p.professionReceivedPersonallyByLegitimateSuperior) :
    p.legitimateSuperiorReceivesProfession :=
  Or.inr represented

example (p : ReligiousProfession) (h : TemporaryProfessionValidityByCanon656 p)
    (noPersonal : ¬ p.professionReceivedPersonallyByLegitimateSuperior)
    (noRepresented : ¬ p.professionReceivedThroughAnotherOnBehalfOfLegitimateSuperior) :
    ¬ p.temporaryProfessionValid := by
  intro valid
  have received := (h valid).2.2.2.2.2.2
  exact received.elim noPersonal noRepresented

-- Canon 657 paragraph 1: the departure branch is independent of whether
-- the missing requirement is a free petition or a suitable judgment.
example (p : ReligiousProfession) (h : RenewalByCanon657p1Exact p)
    (expired : p.temporaryProfessionExpired)
    (noPetition : ¬ p.continuedProfessionRequestedFreely) :
    p.religiousDepartedAfterExpiry :=
  canon657p1_departure_when_free_request_or_suitability_missing p h expired
    (fun conditions => noPetition conditions.1)

example (p : ReligiousProfession) (h : RenewalByCanon657p1Exact p)
    (expired : p.temporaryProfessionExpired)
    (unsuitable : ¬ p.judgedSuitableForContinuedProfession) :
    p.religiousDepartedAfterExpiry :=
  canon657p1_departure_when_free_request_or_suitability_missing p h expired
    (fun conditions => unsuitable conditions.2)

example (p : ReligiousProfession) (h : RenewalByCanon657p1Exact p)
    (expired : p.temporaryProfessionExpired) (petition : p.continuedProfessionRequestedFreely)
    (suitable : p.judgedSuitableForContinuedProfession)
    (notRenewal : ¬ p.admittedToRenewalAfterExpiry) :
    p.admittedToPerpetualProfessionAfterExpiry := by
  rcases (h expired).1 ⟨petition, suitable⟩ with renewal | perpetual
  · exact False.elim (notRenewal renewal)
  · exact perpetual

-- Canon 657 paragraph 2: extension permission is discretionary and
-- bounded by the total period of temporary vows.
example (p : ReligiousProfession)
    (opportune : p.temporaryProfessionExtensionJudgedOpportune)
    (competent : p.temporaryProfessionExtensionGrantorCompetentSuperior)
    (properLaw : p.temporaryProfessionExtensionProperLawObserved)
    (nine : p.totalTemporaryVowsCompletedYears = 9)
    (noResidual : ¬ p.totalTemporaryVowsHaveResidualTime)
    (_notYetExtended : ¬ p.temporaryProfessionPeriodExtended) :
    ProfessionExtensionAuthorizedByCanon657p2 p :=
  ⟨opportune, competent, properLaw, Or.inr ⟨nine, noResidual⟩⟩

example (p : ReligiousProfession) (extended : p.temporaryProfessionPeriodExtended)
    (notCompetent : ¬ p.temporaryProfessionExtensionGrantorCompetentSuperior) :
    ¬ ProfessionExtensionByCanon657p2 p :=
  fun h => notCompetent (h extended).2.1

example (p : ReligiousProfession) (extended : p.temporaryProfessionPeriodExtended)
    (nine : p.totalTemporaryVowsCompletedYears = 9) (residual : p.totalTemporaryVowsHaveResidualTime) :
    ¬ ProfessionExtensionByCanon657p2 p := by
  intro h
  rcases (h extended).2.2.2 with shorter | exactNine
  · rw [nine] at shorter
    exact (by decide : ¬ (9 < 9)) shorter
  · exact exactNine.2 residual

-- Canon 657 paragraph 3: cause and three-month cap are joint conditions
-- of anticipation authorization.
example (p : ReligiousProfession) (anticipated : p.perpetualProfessionActuallyAnticipated)
    (noCause : ¬ p.justCauseForAnticipatingPerpetualProfession) :
    ¬ AnticipatedPerpetualProfessionByCanon657p3 p :=
  fun h => noCause (h anticipated).1

example (p : ReligiousProfession) (cause : p.justCauseForAnticipatingPerpetualProfession)
    (three : p.perpetualProfessionAnticipationCompletedMonths = 3)
    (noResidual : ¬ p.perpetualProfessionAnticipationHasResidualTime)
    (_notYetAnticipated : ¬ p.perpetualProfessionActuallyAnticipated) :
    PerpetualProfessionAnticipationAuthorizedByCanon657p3 p :=
  ⟨cause, Or.inr ⟨three, noResidual⟩⟩

example (p : ReligiousProfession) (three : p.perpetualProfessionAnticipationCompletedMonths = 3)
    (residual : p.perpetualProfessionAnticipationHasResidualTime) :
    ¬ PerpetualProfessionAnticipationAuthorizedByCanon657p3 p := by
  intro h
  rcases h.2 with shorter | exactThree
  · rw [three] at shorter
    exact (by decide : ¬ (3 < 3)) shorter
  · exact exactThree.2 residual

-- Canon 658 explicitly carries over canon 656 items 3, 4 and 5 as
-- necessary conditions of valid perpetual profession.
example (p : ReligiousProfession) (h : PerpetualProfessionByCanon658 p)
    (notExpressed : ¬ p.professionExpressed) :
    ¬ p.perpetualProfessionValid :=
  fun valid => notExpressed (h valid).2.2.1

example (p : ReligiousProfession) (h : PerpetualProfessionByCanon658 p)
    (missingProperLaw : ¬ p.perpetualProfessionAdditionalProperLawPrerequisitesMet) :
    ¬ p.perpetualProfessionValid :=
  fun valid => missingProperLaw (h valid).2.2.2.2.2.1

-- Canon 658 item 1: twenty completed years is below the stated age.
example (p : ReligiousProfession) (h : PerpetualProfessionByCanon658 p)
    (twenty : p.completedProfessionAgeYears = 20) :
    ¬ p.perpetualProfessionValid := by
  intro valid
  have age : p.ageAtLeastTwentyOne := (h valid).2.2.2.2.2.2.1
  unfold ReligiousProfession.ageAtLeastTwentyOne at age
  rw [twenty] at age
  exact (by decide : ¬ (21 ≤ 20)) age

example (p : ReligiousProfession) (twentyOne : p.completedProfessionAgeYears = 21) :
    p.ageAtLeastTwentyOne := by
  unfold ReligiousProfession.ageAtLeastTwentyOne
  rw [twentyOne]
  decide

-- Canon 658 item 2 preserves an actually authorized anticipation without
-- allowing any anticipation to erase the prior-profession requirement.
example (p : ReligiousProfession)
    (_twoCompleted : p.previousTemporaryProfessionCompletedYears = 2)
    (anticipated : p.perpetualProfessionActuallyAnticipated)
    (ordinaryWouldMeetMinimum : p.previousTemporaryProfessionWouldMeetThreeYearMinimumAtOrdinaryDate)
    (authorized : PerpetualProfessionAnticipationAuthorizedByCanon657p3 p) :
    PriorTemporaryProfessionRequirementByCanon658i2 p :=
  ⟨Or.inr ⟨anticipated, ordinaryWouldMeetMinimum⟩, fun _ => authorized⟩

example (p : ReligiousProfession) (two : p.previousTemporaryProfessionCompletedYears = 2)
    (notAnticipated : ¬ p.perpetualProfessionActuallyAnticipated) :
    ¬ PriorTemporaryProfessionRequirementByCanon658i2 p := by
  intro h
  rcases h.1 with ordinary | alternate
  · unfold ReligiousProfession.previousTemporaryProfessionAtLeastThreeYears at ordinary
    rw [two] at ordinary
    exact (by decide : ¬ (3 ≤ 2)) ordinary
  · exact notAnticipated alternate.1

example (p : ReligiousProfession) (anticipated : p.perpetualProfessionActuallyAnticipated)
    (noCause : ¬ p.justCauseForAnticipatingPerpetualProfession) :
    ¬ PriorTemporaryProfessionRequirementByCanon658i2 p :=
  fun h => noCause (h.2 anticipated).1

-- Canon 659 paragraph 1 applies to each member after first profession
-- and expressly retains both purposes of continued formation.
example (f : ContinuingFormation) (member : f.formationSubjectIsInstituteMember)
    (afterFirst : f.formationSubjectAfterFirstProfession)
    (_continued : f.formationContinuesAfterFirstProfession)
    (noMissionAim : ¬ f.formationAimsAtMoreSuitableInstituteMission) :
    ¬ ContinuingFormationByCanon659p1 f :=
  fun h => noMissionAim (h ⟨member, afterFirst⟩).2.2

example (f : ContinuingFormation) (member : f.formationSubjectIsInstituteMember)
    (afterFirst : f.formationSubjectAfterFirstProfession)
    (noContinuation : ¬ f.formationContinuesAfterFirstProfession) :
    ¬ ContinuingFormationByCanon659p1 f :=
  fun h => noContinuation (h ⟨member, afterFirst⟩).1

-- Canon 659 paragraph 2: program and duration under proper law must
-- reflect the specified circumstances and institute requirements.
example (f : ContinuingFormation)
    (_program : f.properLawDefinesFormationProgram) (_duration : f.properLawDefinesFormationDuration)
    (noChurchNeeds : ¬ f.programAndDurationAttendToChurchNeeds) :
    ¬ ContinuingFormationProgramByCanon659p2 f :=
  fun h => noChurchNeeds h.2.2.1

example (f : ContinuingFormation)
    (noCharacter : ¬ f.programAndDurationReflectRequirementsOfInstituteCharacter) :
    ¬ ContinuingFormationProgramByCanon659p2 f :=
  fun h => noCharacter h.2.2.2.2.2.2

example (f : ContinuingFormation) (noDuration : ¬ f.properLawDefinesFormationDuration) :
    ¬ ContinuingFormationProgramByCanon659p2 f :=
  fun h => noDuration h.2.1

-- Canon 659 paragraph 3 requires both normative sources for members
-- preparing for sacred orders.
example (f : ContinuingFormation) (member : f.formationSubjectIsInstituteMember)
    (preparing : f.formationSubjectPreparingForSacredOrders)
    (_universal : f.formationForSacredOrdersFollowsUniversalLaw)
    (missingPlan : ¬ f.formationForSacredOrdersFollowsInstituteStudyPlan) :
    ¬ OrdersFormationByCanon659p3 f :=
  fun h => missingPlan (h ⟨member, preparing⟩).2

example (f : ContinuingFormation) (notPreparing : ¬ f.formationSubjectPreparingForSacredOrders) :
    OrdersFormationByCanon659p3 f :=
  fun h => False.elim (notPreparing h.2)

-- Canon 660 paragraph 1 requires practical formation and both relevant
-- credential types when appropriate.
example (f : ContinuingFormation) (noPractical : ¬ f.formationPractical) :
    ¬ SystematicFormationByCanon660p1 f :=
  fun h => noPractical h.2.2.2.2.2.1

example (f : ContinuingFormation) (appropriate : f.suitableCivilCredentialAppropriate)
    (notObtained : ¬ f.suitableCivilCredentialObtained) :
    ¬ SystematicFormationByCanon660p1 f :=
  fun h => notObtained (h.2.2.2.2.2.2.2 appropriate)

example (f : ContinuingFormation) (appropriate : f.suitableEcclesiasticalCredentialAppropriate)
    (notObtained : ¬ f.suitableEcclesiasticalCredentialObtained) :
    ¬ SystematicFormationByCanon660p1 f :=
  fun h => notObtained (h.2.2.2.2.2.2.1 appropriate)

-- Canon 660 paragraph 2 separately excludes impeding offices and tasks.
example (f : ContinuingFormation) (member : f.formationSubjectIsInstituteMember)
    (impedes : f.taskWouldImpedeFormation) (assigned : f.taskAssignedDuringFormation)
    (_notOffice : ¬ f.officeAssignedDuringFormation) :
    ¬ FormationProtectionByCanon660p2 f :=
  fun h => (h member).2 impedes assigned

example (f : ContinuingFormation) (noOfficeImpediment : ¬ f.officeWouldImpedeFormation)
    (noTaskImpediment : ¬ f.taskWouldImpedeFormation) :
    FormationProtectionByCanon660p2 f :=
  fun _ => ⟨fun h => False.elim (noOfficeImpediment h),
    fun h => False.elim (noTaskImpediment h)⟩

-- Canon 661 requires all three lifelong formation topics and both
-- supporting resources from superiors.
example (f : ContinuingFormation) (religious : f.formationSubjectIsReligious)
    (noDoctrine : ¬ f.religiousDiligentlyPursuesDoctrinalFormationThroughLife) :
    ¬ LifelongFormationByCanon661 f :=
  fun h => noDoctrine (h religious).2.1

example (f : ContinuingFormation) (religious : f.formationSubjectIsReligious)
    (_time : f.superiorProvidesFormationTimeForReligious)
    (noResources : ¬ f.superiorProvidesFormationResourcesForReligious) :
    ¬ LifelongFormationByCanon661 f :=
  fun h => noResources (h religious).2.2.2.1

open CanonLaw.Stage4.ReligiousGovernanceAndTransfer

-- Canon 662 identifies the Gospel following of Christ as supreme rule
-- and locates its expression in the member's own institute constitutions.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (_follows : r.followsChristProposedInGospelAsSupremeRule)
    (notOwnConstitution : ¬ r.gospelFollowingExpressedInOwnInstituteConstitutions) :
    ¬ ReligiousSupremeRuleByCanon662 r :=
  fun h => notOwnConstitution (h religious).2

-- Canon 663 paragraph 1 attributes both contemplation and assiduous
-- prayer union to the foremost category and requires both for religious.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (_contemplation : r.contemplationOfDivineThings)
    (noUnion : ¬ r.assiduousUnionWithGodInPrayer) :
    ¬ ReligiousPrayerByCanon663p1 r :=
  fun h => noUnion (h religious).2

example : ForemostDutyIdentifiedByCanon663p1 .assiduousUnionWithGodInPrayer :=
  canon663p1_identifies_both_foremost_duties.2

example : ¬ ForemostDutyIdentifiedByCanon663p1 .otherDuty := by
  intro h
  rcases h with h | h <;> cases h

-- Canon 663 paragraph 2: all three efforts are required within ability.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (noDailyEffort : ¬ r.effortsTowardDailyEucharisticSacrificeWithinAbility) :
    ¬ ReligiousEucharisticLifeByCanon663p2 r :=
  fun h => noDailyEffort (h religious).1

example (r : ReligiousRuleAndPrayer) (_religious : r.subjectIsReligious)
    (sacrifice : r.effortsTowardDailyEucharisticSacrificeWithinAbility)
    (communion : r.effortsTowardReceivingBodyOfChristWithinAbility)
    (adoration : r.effortsTowardAdoringLordPresentInSacramentWithinAbility) :
    ReligiousEucharisticLifeByCanon663p2 r :=
  fun _ => ⟨sacrifice, communion, adoration⟩

-- Canon 663 paragraph 3 preserves the clerical obligation only for clerics.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (cleric : r.clericalMember) (notPreserved : ¬ r.clericalHoursObligationPreserved) :
    ¬ ReligiousPrayerPracticeByCanon663p3 r :=
  fun h => notPreserved ((h religious).2.2.2.2.1 cleric)

example (r : ReligiousRuleAndPrayer)
    (scripture : r.scriptureReading) (mental : r.mentalPrayer)
    (proper : r.liturgyOfHoursAccordingToProperLaw) (worthy : r.liturgyOfHoursCelebratedWorthily)
    (nonclerical : ¬ r.clericalMember) (pious : r.otherPiousExercises) :
    ReligiousPrayerPracticeByCanon663p3 r :=
  fun _ => ⟨scripture, mental, proper, worthy, fun h => False.elim (nonclerical h), pious⟩

example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (notWorthy : ¬ r.liturgyOfHoursCelebratedWorthily) :
    ¬ ReligiousPrayerPracticeByCanon663p3 r :=
  fun h => notWorthy (h religious).2.2.2.1

-- Canon 663 paragraph 4 identifies the rosary as a means of special Marian veneration.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (_veneration : r.specialVenerationOfVirginMotherOfGod)
    (noRosaryAsMeans : ¬ r.marianRosaryUsedAsMeansOfVeneration) :
    ¬ MarianDevotionByCanon663p4 r :=
  fun h => noRosaryAsMeans (h religious).2

-- Canon 663 paragraph 5 concerns the annual retreat faithfully observed.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (notObserved : ¬ r.annualSacredRetreatFaithfullyObserved) :
    ¬ AnnualRetreatByCanon663p5 r :=
  fun h => notObserved (h religious)

example (r : ReligiousRuleAndPrayer) (observed : r.annualSacredRetreatFaithfullyObserved) :
    AnnualRetreatByCanon663p5 r :=
  fun _ => observed

-- Canon 664 identifies the sacrament of penance, not generic penance.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (noFrequentSacrament : ¬ r.approachesSacramentOfPenanceFrequently) :
    ¬ ReligiousConversionAndPenanceByCanon664 r :=
  fun h => noFrequentSacrament (h religious).2.2

example (r : ReligiousRuleAndPrayer)
    (conversion : r.persistentlyStrivesForInteriorConversionTowardGod)
    (conscience : r.conscienceExaminedEvenDaily) (penance : r.approachesSacramentOfPenanceFrequently) :
    ReligiousConversionAndPenanceByCanon664 r :=
  fun _ => ⟨conversion, conscience, penance⟩

-- Canon 665 paragraph 1: common life and own-house absence are distinct.
example (r : ReligiousCommonLife) (member : r.member) (resides : r.livesInOwnHouse)
    (notCommonLife : ¬ r.observesCommonLifeInOwnHouse) :
    ¬ CommonResidenceByCanon665p1 r :=
  fun h => notCommonLife ((h member).2.1 resides)

-- A simple superior permission cannot bypass the special lengthy route.
example (r : ReligiousCommonLife) (member : r.member)
    (lengthy : r.lengthyAbsenceFromAssignedOwnHouse) (_ordinaryPermission : r.permissionOfOwnSuperiorForAbsence)
    (noCouncilConsent : ¬ r.consentOfMajorSuperiorsOwnCouncil) :
    ¬ CommonResidenceByCanon665p1 r :=
  fun h => noCouncilConsent ((h member).2.2.2 lengthy).2.2.2.2.1

example (r : ReligiousCommonLife) (one : r.proposedLengthyAbsenceCompletedYears = 1)
    (noResidual : ¬ r.proposedLengthyAbsenceHasResidualTime) :
    LongAbsenceDurationConditionByCanon665p1 r :=
  Or.inr (Or.inl ⟨one, noResidual⟩)

example (r : ReligiousCommonLife) (one : r.proposedLengthyAbsenceCompletedYears = 1)
    (residual : r.proposedLengthyAbsenceHasResidualTime)
    (noIllness : ¬ r.lengthyAbsenceForCaringForIllHealth)
    (noStudy : ¬ r.lengthyAbsenceForStudies)
    (noApostolate : ¬ r.lengthyAbsenceForInstituteNamedApostolate) :
    ¬ LongAbsenceDurationConditionByCanon665p1 r := by
  intro h
  rcases h with short | exactOne | illness | study | apostolate
  · rw [one] at short
    exact (by decide : ¬ (1 < 1)) short
  · exact exactOne.2 residual
  · exact noIllness illness
  · exact noStudy study
  · exact noApostolate apostolate

example (r : ReligiousCommonLife) (study : r.lengthyAbsenceForStudies)
    (noCouncilConsent : ¬ r.consentOfMajorSuperiorsOwnCouncil) :
    LongAbsenceDurationConditionByCanon665p1 r ∧ ¬ LongAbsenceAuthorizationByCanon665p1 r :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inl study))),
    fun h => noCouncilConsent h.2.2.2.1⟩

-- Canon 665 paragraph 2 requires prompt solicitous seeking and help,
-- with no twelve-month threshold.
example (r : ReligiousCommonLife) (member : r.member)
    (absence : r.illegitimatelyAbsentFromReligiousHouse) (intent : r.intentionToWithdrawFromAuthority)
    (notSought : ¬ r.sameSuperiorsSolicitouslySeekMember) :
    ¬ AbandonmentByCanon665p2 r :=
  fun h => notSought (h ⟨member, absence, intent⟩).1

example (r : ReligiousCommonLife) (h : AbandonmentByCanon665p2 r)
    (member : r.member) (absence : r.illegitimatelyAbsentFromReligiousHouse)
    (intent : r.intentionToWithdrawFromAuthority) :
    r.sameSuperiorsHelpMemberReturn ∧ r.sameSuperiorsHelpMemberPersevereInVocation :=
  (h ⟨member, absence, intent⟩).2

example (r : ReligiousCommonLife) (noIntent : ¬ r.intentionToWithdrawFromAuthority) :
    AbandonmentByCanon665p2 r :=
  fun h => False.elim (noIntent h.2.2)

-- Canon 666: both expressed concerns are retained, with their connective
-- explicit until qualified interpretation resolves the scope.
example (r : ReligiousCommonLife) (scope : CommunicationRiskScope)
    (member : r.member) (uses : r.usesMeansOfSocialCommunication)
    (harm : r.communicationHarmfulToOwnVocation)
    (danger : r.communicationDangerousToConsecratedChastity) :
    ¬ CommunicationByCanon666 r scope := by
  intro h
  have risk := (h ⟨member, uses⟩).2
  cases scope
  · exact risk ⟨harm, danger⟩
  · exact risk (Or.inr danger)

example (r : ReligiousCommonLife) (harm : r.communicationHarmfulToOwnVocation)
    (noDanger : ¬ r.communicationDangerousToConsecratedChastity) :
    CommunicationRiskByCanon666 r .independentCategories ∧
    ¬ CommunicationRiskByCanon666 r .jointDescriptors :=
  ⟨Or.inl harm, fun both => noDanger both.2⟩

-- Canon 667 paragraph 1 reserves some part at all times, while respecting
-- the house's own institute character, mission and proper law.
example (c : ReligiousCloisterAndGoods) (house : c.houseIsReligiousHouse)
    (notAlwaysReserved : ¬ c.someHousePartAlwaysReservedToMembersAlone) :
    ¬ HouseCloisterByCanon667p1 c :=
  fun h => notAlwaysReserved (h house).2.2.2

example (c : ReligiousCloisterAndGoods) (house : c.houseIsReligiousHouse)
    (_mission : c.houseCloisterAdaptedToMission)
    (wrongCharacter : ¬ c.houseCloisterAdaptedToInstituteCharacter) :
    ¬ HouseCloisterByCanon667p1 c :=
  fun h => wrongCharacter (h house).1

-- Canon 667 paragraph 2 requires stricter cloister for a monastery ordered
-- to contemplative life, without extending that specific requirement to all houses.
example (c : ReligiousCloisterAndGoods) (contemplative : c.monasteryContemplative)
    (notStrict : ¬ c.stricterCloisterObserved) :
    ¬ ContemplativeCloisterByCanon667p2 c :=
  fun h => notStrict (h contemplative)

example (c : ReligiousCloisterAndGoods) (notContemplative : ¬ c.monasteryContemplative) :
    ContemplativeCloisterByCanon667p2 c :=
  fun h => False.elim (notContemplative h)

-- Canon 667 paragraph 3 distinguishes entirely contemplative nun
-- monasteries from the remaining nun monasteries.
example (c : ReligiousCloisterAndGoods) (nuns : c.monasteryOfNuns)
    (entirely : c.entirelyContemplative) (wrongNorms : ¬ c.papalCloisterAccordingToApostolicSeeNorms) :
    ¬ NunsCloisterByCanon667p3 c :=
  fun h => wrongNorms (h ⟨nuns, entirely⟩).2

example (c : ReligiousCloisterAndGoods) (nuns : c.monasteryOfNuns)
    (notEntirely : ¬ c.entirelyContemplative)
    (_constitutions : c.constitutionsDefineAdaptedCloister)
    (_adapted : c.cloisterAdaptedToMonasteryCharacter)
    (notObserved : ¬ c.constitutionallyDefinedAdaptedCloisterObserved) :
    ¬ AdaptedNunsCloisterByCanon667p3 c :=
  fun h => notObserved (h ⟨nuns, notEntirely⟩).2.2

-- Canon 667 paragraph 4: the bishop's own faculty does not authorize
-- a bishop from another diocese or replace the special permissions.
example (c : ReligiousCloisterAndGoods) (entered : c.bishopPersonallyEntersCloister)
    (outsideDiocese : ¬ c.cloisterActorIsDiocesanBishopOfMonasteryDiocese) :
    ¬ EpiscopalCloisterPermissionByCanon667p4 c :=
  fun h => outsideDiocese (h.1 entered).2.1

example (c : ReligiousCloisterAndGoods) (permits : c.bishopPermitsOtherPersonsToEnter)
    (noAssent : ¬ c.superiorAssentsToOtherAdmission)
    (_exitAssent : c.superiorAssentsToNunsExit) :
    ¬ EpiscopalCloisterPermissionByCanon667p4 c :=
  fun h => noAssent (h.2.1 permits).2.2.2.1

example (c : ReligiousCloisterAndGoods) (permits : c.bishopPermitsNunsToLeave)
    (excessivePeriod : ¬ c.nunsExitPeriodTrulyNecessary) :
    ¬ EpiscopalCloisterPermissionByCanon667p4 c :=
  fun h => excessivePeriod (h.2.2 permits).2.2.2.2

example (c : ReligiousCloisterAndGoods) (nuns : c.monasteryOfNuns)
    (diocese : c.cloisterActorIsDiocesanBishopOfMonasteryDiocese)
    (cause : c.diocesanBishopHasJustCauseToEnter)
    (_notEntered : ¬ c.bishopPersonallyEntersCloister) :
    EpiscopalPersonalCloisterEntryAuthorizedByCanon667p4 c :=
  ⟨nuns, diocese, cause⟩

-- Canon 668 paragraph 1 has two deadlines and a limited constitutional exception.
example (g : ReligiousTemporalGoods) (first : g.firstProfession)
    (_otherwise : g.constitutionsProvideOtherwiseForUseAndUsufruct)
    (noCession : ¬ g.administrationCededBeforeProfession) :
    ¬ PreProfessionAdministrationByCanon668p1 g :=
  fun h => noCession (h.1 first).2.1

example (g : ReligiousTemporalGoods) (first : g.firstProfession)
    (defaultRule : ¬ g.constitutionsProvideOtherwiseForUseAndUsufruct)
    (noUsufruct : ¬ g.freelyDisposedUsufructBeforeFirstProfession) :
    ¬ PreProfessionAdministrationByCanon668p1 g :=
  fun h => noUsufruct ((h.1 first).2.2 defaultRule).2

example (g : ReligiousTemporalGoods) (perpetual : g.perpetualProfession)
    (notValidCivilly : ¬ g.testamentValidAlsoInCivilLaw) :
    ¬ PreProfessionAdministrationByCanon668p1 g :=
  fun h => notValidCivilly (h.2 perpetual).2

-- Canon 668 paragraph 2 reaches all temporal goods acts and identifies competent permission.
example (g : ReligiousTemporalGoods) (change : g.changesDisposition)
    (noCause : ¬ g.justCauseForDispositionChange) : ¬ ChangeGoodsDispositionByCanon668p2 g :=
  fun h => noCause (h.1 change).1

example (g : ReligiousTemporalGoods) (act : g.performsActRegardingTemporalGoods)
    (noPermission : ¬ g.superiorPermissionForTemporalGoodsAct) :
    ¬ ChangeGoodsDispositionByCanon668p2 g :=
  fun h => noPermission (h.2 act).1

example (g : ReligiousTemporalGoods) (act : g.performsActRegardingTemporalGoods)
    (notCompetent : ¬ g.permittingSuperiorCompetentUnderProperLaw) :
    ¬ ChangeGoodsDispositionByCanon668p2 g :=
  fun h => notCompetent (h.2 act).2

-- Canon 668 paragraph 3 includes all named benefits and limits the proper-law exception to those benefits.
example (g : ReligiousTemporalGoods) (member : g.member)
    (pension : g.acquisitionFromPension) (defaultRule : ¬ g.properLawProvidesOtherwiseForPensionSubsidyInsurance)
    (notInstitute : ¬ g.acquisitionBelongsToInstitute) :
    ¬ InstituteAcquisitionByCanon668p3 g :=
  fun h => notInstitute (h.2 ⟨member, Or.inl pension, defaultRule⟩)

example (g : ReligiousTemporalGoods) (member : g.member)
    (subsidy : g.acquisitionFromSubsidy) (defaultRule : ¬ g.properLawProvidesOtherwiseForPensionSubsidyInsurance)
    (notInstitute : ¬ g.acquisitionBelongsToInstitute) :
    ¬ InstituteAcquisitionByCanon668p3 g :=
  fun h => notInstitute (h.2 ⟨member, Or.inr (Or.inl subsidy), defaultRule⟩)

example (g : ReligiousTemporalGoods) (member : g.member)
    (insurance : g.acquisitionFromInsurance) (defaultRule : ¬ g.properLawProvidesOtherwiseForPensionSubsidyInsurance)
    (notInstitute : ¬ g.acquisitionBelongsToInstitute) :
    ¬ InstituteAcquisitionByCanon668p3 g :=
  fun h => notInstitute (h.2 ⟨member, Or.inr (Or.inr insurance), defaultRule⟩)

example (g : ReligiousTemporalGoods) (member : g.member)
    (effort : g.acquisitionFromPersonalEffort) (_exception : g.properLawProvidesOtherwiseForPensionSubsidyInsurance)
    (notInstitute : ¬ g.acquisitionBelongsToInstitute) :
    ¬ InstituteAcquisitionByCanon668p3 g :=
  fun h => notInstitute (h.1 ⟨member, Or.inl effort⟩)

-- Canon 668 paragraph 4 requires full pre-profession renunciation and the later act's civil form.
example (c : ReligiousCloisterAndGoods) (required : c.renunciationRequiredByInstituteNature)
    (notFull : ¬ c.requiredFullRenunciationMade) : ¬ RenunciationBeforeProfessionByCanon668p4 c :=
  fun h => notFull (h required).1

example (c : ReligiousCloisterAndGoods)
    (renounced : c.laterPartialOrFullRenunciationMadeByPerpetuallyProfessed)
    (badForm : ¬ c.laterRenunciationCivillyValidAsFarAsPossible) :
    ¬ LaterRenunciationByCanon668p4 c :=
  fun h => badForm (h renounced).2.2

example (c : ReligiousCloisterAndGoods)
    (renounced : c.laterPartialOrFullRenunciationMadeByPerpetuallyProfessed)
    (notPermitted : ¬ c.supremeModeratorPermitsLaterRenunciation) :
    ¬ LaterRenunciationByCanon668p4 c :=
  fun h => notPermitted (h renounced).2.1

-- Canon 668 paragraph 5 removes capacity, invalidates contrary acts, and allocates later accruals.
example (g : ReligiousTemporalGoods) (professed : g.professedReligious)
    (required : g.renunciationRequiredByInstituteNature) (renounced : g.fullRenunciationMade)
    (capacity : g.capacityToAcquire) : ¬ RenunciationEffectByCanon668p5 g :=
  fun h => (h ⟨professed, required, renounced⟩).1 capacity

example (g : ReligiousTemporalGoods) (professed : g.professedReligious)
    (required : g.renunciationRequiredByInstituteNature) (renounced : g.fullRenunciationMade)
    (capacity : g.capacityToPossess) : ¬ RenunciationEffectByCanon668p5 g :=
  fun h => (h ⟨professed, required, renounced⟩).2.1 capacity

example (g : ReligiousTemporalGoods) (professed : g.professedReligious)
    (required : g.renunciationRequiredByInstituteNature) (renounced : g.fullRenunciationMade)
    (contrary : g.actContraryToVowOfPoverty) (valid : g.actValid) :
    ¬ RenunciationEffectByCanon668p5 g :=
  fun h => (h ⟨professed, required, renounced⟩).2.2.1 contrary valid

example (g : ReligiousTemporalGoods) (professed : g.professedReligious)
    (required : g.renunciationRequiredByInstituteNature) (renounced : g.fullRenunciationMade)
    (accrues : g.accruesAfterRenunciation) (notCeded : ¬ g.accrualCededToInstituteAccordingToProperLaw) :
    ¬ RenunciationEffectByCanon668p5 g :=
  fun h => notCeded ((h ⟨professed, required, renounced⟩).2.2.2 accrues)

-- Canon 669 paragraph 1 governs the identifiable institute habit of the religious.
example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (hasHabit : ¬ r.instituteLacksProperHabit) (notWorn : ¬ r.memberWearsInstituteHabit) :
    ¬ ReligiousHabitByCanon669p1 r :=
  fun h => notWorn (h ⟨religious, hasHabit⟩).1

example (r : ReligiousRuleAndPrayer) (religious : r.subjectIsReligious)
    (hasHabit : ¬ r.instituteLacksProperHabit) (notWitness : ¬ r.habitWitnessOfPoverty) :
    ¬ ReligiousHabitByCanon669p1 r :=
  fun h => notWitness (h ⟨religious, hasHabit⟩).2.2.2

example (r : ReligiousRuleAndPrayer) (notReligious : ¬ r.subjectIsReligious) :
    ReligiousHabitByCanon669p1 r :=
  fun h => False.elim (notReligious h.1)

-- Canon 669 paragraph 2 is the dress rule for clerical religious of institutes without a proper habit.
example (r : ReligiousRuleAndPrayer) (cleric : r.clericalMember)
    (noHabit : r.instituteLacksProperHabit) (notCompliant : ¬ r.clericalDressAccordingToCanon284) :
    ¬ ClericalReligiousDressByCanon669p2 r :=
  fun h => notCompliant (h ⟨cleric, noHabit⟩)

example (r : ReligiousRuleAndPrayer) (notCleric : ¬ r.clericalMember) :
    ClericalReligiousDressByCanon669p2 r :=
  fun h => False.elim (notCleric h.1)

-- Canon 670 requires every necessary thing for each member, not an aggregate satisfaction flag.
example {Member Need : Type} (r : ReligiousVocationNeeds Member Need)
    (member : Member) (need : Need) (belongs : r.memberOfInstitute member)
    (necessary : r.necessaryForVocationUnderConstitutions member need)
    (notSupplied : ¬ r.instituteSupplies member need) :
    ¬ InstituteProvidesVocationNeedsByCanon670 r :=
  fun h => notSupplied (h member need belongs necessary)

example : InstituteProvidesVocationNeedsByCanon670
    ({ memberOfInstitute := fun n : Nat => n = 1,
       necessaryForVocationUnderConstitutions := fun _ k : Nat => k = 2,
       instituteSupplies := fun n k => n = 1 ∧ k = 2 } : ReligiousVocationNeeds Nat Nat) :=
  fun _ _ belongs necessary => ⟨belongs, necessary⟩

-- Canon 671 reaches functions as well as offices and requires the legitimate superior's permission.
example (r : ReligiousCommonLife) (member : r.member) (accepted : r.externalFunctionAccepted)
    (noPermission : ¬ r.legitimateSuperiorPermissionForAcceptance) :
    ¬ ExternalOfficeByCanon671 r :=
  fun h => noPermission (h ⟨member, Or.inr accepted⟩)

example (r : ReligiousCommonLife) (member : r.member) (accepted : r.externalOfficeAccepted)
    (noPermission : ¬ r.legitimateSuperiorPermissionForAcceptance) :
    ¬ ExternalOfficeByCanon671 r :=
  fun h => noPermission (h ⟨member, Or.inl accepted⟩)

example (r : ReligiousCommonLife) (notMember : ¬ r.member) : ExternalOfficeByCanon671 r :=
  fun h => False.elim (notMember h.1)

-- Canon 672 identifies five obligations, an additional clerical duty and a separate grant faculty.
example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (notObserved : ¬ r.canon286Observed) : ¬ ReligiousObligationsByCanon672 r :=
  fun h => notObserved (h member).2.2.1

example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (cleric : r.clericalReligiousMember) (notObserved : ¬ r.clericalCanon279p2Observed) :
    ¬ ReligiousObligationsByCanon672 r :=
  fun h => notObserved ((h member).2.2.2.2.2 cleric)

example (r : ReligiousApostolateRelations) (_pontificalLay : r.layInstituteOfPontificalRight)
    (a : r.canon277Observed) (b : r.canon285Observed) (c : r.canon286Observed)
    (d : r.canon287Observed) (e : r.canon289Observed)
    (clerical : r.clericalReligiousMember → r.clericalCanon279p2Observed) :
    ReligiousObligationsByCanon672 r :=
  fun _ => ⟨a, b, c, d, e, clerical⟩

example (r : ReligiousApostolateRelations) (lay : r.layInstituteOfPontificalRight)
    (major : r.permissionGrantorIsOwnMajorSuperior) : Canon285p4PermissionFacultyByCanon672 r :=
  ⟨lay, major⟩

example (r : ReligiousApostolateRelations) (notOwn : ¬ r.permissionGrantorIsOwnMajorSuperior) :
    ¬ Canon285p4PermissionFacultyByCanon672 r :=
  fun h => notOwn h.2

-- Canon 673 gives primacy to consecrated witness and requires both means of fostering it.
example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (notPrimary : ¬ r.apostolateConsistsPrimarilyInWitnessOfConsecratedLife) :
    ¬ ReligiousWitnessByCanon673 r :=
  fun h => notPrimary (h member).1

example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (noPenance : ¬ r.witnessFosteredByPenance) : ¬ ReligiousWitnessByCanon673 r :=
  fun h => noPenance (h member).2.2

example (r : ReligiousApostolateRelations) (notMember : ¬ r.religiousMember) : ReligiousWitnessByCanon673 r :=
  fun member => False.elim (notMember member)

-- Canon 674 protects contemplative members despite any urgency, and preserves the descriptive premises.
example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (contemplative : r.instituteEntirelyContemplative) (urgentNeed : Prop) (_urgent : urgentNeed)
    (summoned : r.summonedToAssistInPastoralMinistries) : ¬ ContemplativeMinistryProtectionByCanon674 r :=
  fun h => h ⟨member, contemplative⟩ summoned

example (r : ReligiousApostolateRelations) (notMember : ¬ r.religiousMember) :
    ContemplativeMinistryProtectionByCanon674 r :=
  fun h => False.elim (notMember h.1)

example (r : ReligiousApostolateRelations) (contemplative : r.instituteEntirelyContemplative)
    (notFruitful : ¬ r.extendsPeopleOfGodWithHiddenApostolicFruitfulness) :
    ¬ ContemplativeInstituteCharacterizationByCanon674 r :=
  fun h => notFruitful (h contemplative).2.2.2.2

-- Canon 675 paragraph 1 applies to apostolic institutes and states that action belongs to their nature.
example (r : ReligiousApostolateRelations) (dedicated : r.instituteDedicatedToApostolicWorks)
    (notNature : ¬ r.apostolicActionBelongsToInstituteNature) : ¬ ApostolicInstituteLifeByCanon675p1 r :=
  fun h => notNature (h dedicated).1

example (r : ReligiousApostolateRelations) (dedicated : r.instituteDedicatedToApostolicWorks)
    (member : r.religiousMember) (notSpirit : ¬ r.apostolicSpiritInWholeLife) :
    ¬ ApostolicInstituteLifeByCanon675p1 r :=
  fun h => notSpirit ((h dedicated).2.1 member)

example (r : ReligiousApostolateRelations) (notDedicated : ¬ r.instituteDedicatedToApostolicWorks) :
    ApostolicInstituteLifeByCanon675p1 r :=
  fun h => False.elim (notDedicated h)

-- Canon 675 paragraph 2 requires the same intimate union for every considered apostolic action.
example {Action Union : Type} (r : ApostolicUnionPractice Action Union) (action : Action)
    (apostolic : r.isApostolicAction action)
    (noIntimateUnion : ∀ union, ¬ r.intimateUnionWithGod union) :
    ¬ ApostolicUnionByCanon675p2 r := by
  intro h
  obtain ⟨union, intimate, _, _, _⟩ := h action apostolic
  exact noIntimateUnion union intimate

example : ¬ ApostolicUnionByCanon675p2
    ({ isApostolicAction := fun _ : Unit => True,
       intimateUnionWithGod := fun _ : Nat => True,
       proceedsFromUnion := fun _ n => n = 0,
       confirmsUnion := fun _ n => n = 1,
       fostersUnion := fun _ _ => True } : ApostolicUnionPractice Unit Nat) := by
  intro h
  obtain ⟨n, _, origin, confirmed, _⟩ := h () trivial
  exact Nat.zero_ne_one (origin.symm.trans confirmed)

-- Canon 675 paragraph 3 makes name, mandate and communion consequences of apostolic action.
example (a : ApostolicMission) (apostolic : a.isApostolicAction)
    (noMandate : ¬ a.actionExercisedByMandateOfChurch) : ¬ ChurchMandateByCanon675p3 a :=
  fun h => noMandate (h apostolic).2.1

example (a : ApostolicMission) (apostolic : a.isApostolicAction)
    (noCommunion : ¬ a.actionCarriedOutInCommunionOfChurch) : ¬ ChurchMandateByCanon675p3 a :=
  fun h => noCommunion (h apostolic).2.2

-- Canon 676 identifies participation through both kinds of mercy and service to people.
example (r : ReligiousApostolateRelations) (lay : r.layInstitute)
    (noCorporal : ¬ r.participatesChurchPastoralFunctionThroughCorporalWorksOfMercy) :
    ¬ LayInstituteMercyByCanon676 r :=
  fun h => noCorporal (h lay).2.1

example (r : ReligiousApostolateRelations) (lay : r.layInstitute)
    (noServices : ¬ r.rendersDiverseServicesToPeople) : ¬ LayInstituteMercyByCanon676 r :=
  fun h => noServices (h lay).2.2.1

example (r : ReligiousApostolateRelations) (lay : r.layInstitute)
    (notFaithful : ¬ r.faithfullyPerseveresInVocationGrace) : ¬ LayInstituteMercyByCanon676 r :=
  fun h => notFaithful (h lay).2.2.2

-- Canon 677 paragraph 1 binds superiors and members to retention and prudent adaptation, including new means.
example (r : ReligiousApostolateRelations) (superior : r.religiousSuperior)
    (notRetained : ¬ r.faithfullyRetainsInstituteProperMission) : ¬ MissionRetentionByCanon677p1 r :=
  fun h => notRetained (h (Or.inl superior)).1

example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (notAttentive : ¬ r.attentiveToNecessitiesOfPlaces) : ¬ MissionRetentionByCanon677p1 r :=
  fun h => notAttentive (h (Or.inr member)).2.2.2.1

example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (needed : r.prudentAdaptationCallsForNewAndOpportuneMeans)
    (notEmployed : ¬ r.newAndOpportuneMeansEmployed) : ¬ MissionRetentionByCanon677p1 r :=
  fun h => notEmployed ((h (Or.inr member)).2.2.2.2.2 needed)

-- Canon 677 paragraph 2 obliges special assistance directed to genuine spirit for every attached association.
example {Association : Type} (r : AssociatedFaithfulAssistance Association) (a : Association)
    (attached : r.associationOfChristianFaithfulAttachedToInstitute a)
    (noCare : ¬ r.instituteAssistsWithSpecialCare a) :
    ¬ AssociationAssistanceByCanon677p2 r :=
  fun h => noCare (h a attached).1

example {Association : Type} (r : AssociatedFaithfulAssistance Association) (a : Association)
    (attached : r.associationOfChristianFaithfulAttachedToInstitute a)
    (wrongPurpose : ¬ r.assistanceAimedAtImbuingGenuineSpiritOfOwnFamily a) :
    ¬ AssociationAssistanceByCanon677p2 r :=
  fun h => wrongPurpose (h a attached).2

example : AssociationAssistanceByCanon677p2
    ({ associationOfChristianFaithfulAttachedToInstitute := fun n : Nat => n = 1,
       instituteAssistsWithSpecialCare := fun n => n = 1,
       assistanceAimedAtImbuingGenuineSpiritOfOwnFamily := fun n => n = 1 } :
       AssociatedFaithfulAssistance Nat) :=
  fun _ attached => ⟨attached, attached⟩

-- Canon 678 paragraph 1 names three matters and both duties of devoted submission and reverence.
example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (care : r.matterRegardsCareOfSouls) (notSubject : ¬ r.religiousSubjectToBishopsPowerInMatter) :
    ¬ BishopAuthorityOverApostolateByCanon678p1 r :=
  fun h => notSubject (h ⟨member, Or.inl care⟩).1

example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (worship : r.matterRegardsPublicExerciseOfDivineWorship)
    (noSubmission : ¬ r.religiousShowsDevotedSubmissionToBishop) :
    ¬ BishopAuthorityOverApostolateByCanon678p1 r :=
  fun h => noSubmission (h ⟨member, Or.inr (Or.inl worship)⟩).2.1

example (r : ReligiousApostolateRelations) (member : r.religiousMember)
    (works : r.matterRegardsOtherApostolicWorks) (noReverence : ¬ r.religiousShowsReverenceToBishop) :
    ¬ BishopAuthorityOverApostolateByCanon678p1 r :=
  fun h => noReverence (h ⟨member, Or.inr (Or.inr works)⟩).2.2

-- Canon 678 paragraph 2 retains own-superior and discipline duties and gives bishops a conditional urging duty.
example (a : ApostolicMission) (external : a.religiousMemberExercisesExternalApostolate)
    (noDiscipline : ¬ a.religiousRemainsFaithfulToInstituteDiscipline) : ¬ DualObedienceByCanon678p2 a :=
  fun h => noDiscipline (h external).2.1

example (a : ApostolicMission) (external : a.religiousMemberExercisesExternalApostolate)
    (warranted : a.caseWarrantsBishopUrgingThisObligation) (noUrging : ¬ a.bishopUrgesThisObligation) :
    ¬ DualObedienceByCanon678p2 a :=
  fun h => noUrging ((h external).2.2 warranted)

example (a : ApostolicMission) (proper : a.religiousSubjectToOwnSuperiors)
    (faithful : a.religiousRemainsFaithfulToInstituteDiscipline)
    (notWarranted : ¬ a.caseWarrantsBishopUrgingThisObligation) : DualObedienceByCanon678p2 a :=
  fun _ => ⟨proper, faithful, fun h => False.elim (notWarranted h)⟩

-- Canon 678 paragraph 3 prevents unilateral organization by either side.
example (r : ReligiousApostolateRelations) (organizing : r.organizingWorksOfReligiousApostolate)
    (bishop : r.diocesanBishop)
    (noConsultation : ¬ r.diocesanBishopProceedsThroughConsultationWithReligiousSuperiors) :
    ¬ MutualConsultationByCanon678p3 r :=
  fun h => noConsultation ((h organizing).1 bishop)

example (r : ReligiousApostolateRelations) (organizing : r.organizingWorksOfReligiousApostolate)
    (superior : r.religiousSuperior)
    (noConsultation : ¬ r.religiousSuperiorProceedsThroughConsultationWithDiocesanBishops) :
    ¬ MutualConsultationByCanon678p3 r :=
  fun h => noConsultation ((h organizing).2 superior)

-- Canon 679 confers a faculty, requires grave urgent cause and warning/neglect, and requires referral upon exercise.
example (r : ReligiousApostolateRelations)
    (authorized : EpiscopalResidenceProhibitionAuthorizedByCanon679 r)
    (notProhibited : ¬ r.bishopProhibitsResidenceInDiocese) :
    EpiscopalResidenceProhibitionAuthorizedByCanon679 r ∧ EpiscopalResidenceProhibitionByCanon679 r :=
  ⟨authorized, fun prohibited => False.elim (notProhibited prohibited)⟩

example (r : ReligiousApostolateRelations) (prohibited : r.bishopProhibitsResidenceInDiocese)
    (notCause : ¬ r.urgentMostGraveCause) : ¬ EpiscopalResidenceProhibitionByCanon679 r :=
  fun h => notCause (h prohibited).1.2.2.2.1

example (r : ReligiousApostolateRelations) (prohibited : r.bishopProhibitsResidenceInDiocese)
    (notWarned : ¬ r.membersOwnMajorSuperiorWarned) : ¬ EpiscopalResidenceProhibitionByCanon679 r :=
  fun h => notWarned (h prohibited).1.2.2.2.2.1

example (r : ReligiousApostolateRelations) (prohibited : r.bishopProhibitsResidenceInDiocese)
    (noReferral : ¬ r.caseReferredImmediatelyToHolySee) : ¬ EpiscopalResidenceProhibitionByCanon679 r :=
  fun h => noReferral (h prohibited).2

-- Canon 680 requires both cooperation groups, coordination of all works, and preservation of each institute.
example {Institute Work : Type} (r : ApostolicCoordinationRequirements Institute Work)
    (work : Work) (included : r.apostolicWorkOrActivityInCoordinationContext work)
    (notCoordinated : ¬ r.coordinationFosteredUnderDiocesanBishop work) :
    ¬ ApostolicCoordinationByCanon680 r :=
  fun h => notCoordinated (h.2.2.1 work included)

example {Institute Work : Type} (r : ApostolicCoordinationRequirements Institute Work)
    (institute : Institute) (included : r.instituteInCoordinationContext institute)
    (notPreserved : ¬ r.lawsOfFoundationPreserved institute) : ¬ ApostolicCoordinationByCanon680 r :=
  fun h => notPreserved (h.2.2.2 institute included).2.2

example {Institute Work : Type} (r : ApostolicCoordinationRequirements Institute Work)
    (notFostered : ¬ r.orderedCooperationBetweenInstitutesAndSecularClergyFostered) :
    ¬ ApostolicCoordinationByCanon680 r :=
  fun h => notFostered h.2.1

-- Canon 681 paragraph 1 identifies the entrusting bishop's authority and direction and preserves superior rights.
example (r : ReligiousApostolateRelations) (entrusted : r.diocesanBishopEntrustsWorkToReligious)
    (notAuthority : ¬ r.entrustedWorkUnderSameBishopAuthority) : ¬ EntrustedWorkAuthorityByCanon681p1 r :=
  fun h => notAuthority (h entrusted).1

example (r : ReligiousApostolateRelations) (entrusted : r.diocesanBishopEntrustsWorkToReligious)
    (notDirection : ¬ r.entrustedWorkUnderSameBishopDirection) : ¬ EntrustedWorkAuthorityByCanon681p1 r :=
  fun h => notDirection (h entrusted).2.1

example (r : ReligiousApostolateRelations) (entrusted : r.diocesanBishopEntrustsWorkToReligious)
    (notPreserved : ¬ r.superiorRightsUnderCanon678p2p3Preserved) : ¬ EntrustedWorkAuthorityByCanon681p1 r :=
  fun h => notPreserved (h entrusted).2.2

-- Canon 681 paragraph 2 requires a written competent agreement defining each named subject expressly and accurately.
example (a : ApostolicMission) (entrusted : a.workEntrustedToReligiousByDiocesanBishop)
    (badAgreement : ¬ a.writtenAgreementBetweenDiocesanBishopAndCompetentInstituteSuperior) :
    ¬ WrittenWorkAgreementByCanon681p2 a :=
  fun h => badAgreement (h entrusted).1

example (a : ApostolicMission) (entrusted : a.workEntrustedToReligiousByDiocesanBishop)
    (badWork : ¬ a.agreementExpresslyAndAccuratelyDefinesWorkToBeAccomplished) :
    ¬ WrittenWorkAgreementByCanon681p2 a :=
  fun h => badWork (h entrusted).2.1

example (a : ApostolicMission) (entrusted : a.workEntrustedToReligiousByDiocesanBishop)
    (badMembers : ¬ a.agreementExpresslyAndAccuratelyDefinesMembersAssignedToWork) :
    ¬ WrittenWorkAgreementByCanon681p2 a :=
  fun h => badMembers (h entrusted).2.2.1

example (a : ApostolicMission) (entrusted : a.workEntrustedToReligiousByDiocesanBishop)
    (badEconomics : ¬ a.agreementExpresslyAndAccuratelyDefinesEconomicMatters) :
    ¬ WrittenWorkAgreementByCanon681p2 a :=
  fun h => badEconomics (h entrusted).2.2.2

-- Canon 682 paragraph 1 requires presentation or assent by the competent superior, not mere hearing.
example (a : ApostolicMission) (office : a.ecclesiasticalOfficeInDioceseConferredOnReligiousMember)
    (noPresentation : ¬ a.competentSuperiorPresentsReligiousMember)
    (noAssent : ¬ a.competentSuperiorAssentsToAppointment) : ¬ OfficeConferralByCanon682p1 a :=
  fun h => (h office).2.elim noPresentation noAssent

example (a : ApostolicMission) (office : a.ecclesiasticalOfficeInDioceseConferredOnReligiousMember)
    (notAppointed : ¬ a.diocesanBishopAppointsReligiousMember) : ¬ OfficeConferralByCanon682p1 a :=
  fun h => notAppointed (h office).1

example (a : ApostolicMission) (appointment : a.diocesanBishopAppointsReligiousMember)
    (assent : a.competentSuperiorAssentsToAppointment) : OfficeConferralByCanon682p1 a :=
  fun _ => ⟨appointment, Or.inr assent⟩

-- Canon 682 paragraph 2 gives two independent discretionary removal routes after notice.
example (r : ReligiousApostolateRelations) (office : r.officeEntrustedToReligious)
    (informed : r.entrustingAuthorityInformedReligiousSuperior)
    (notRemoved : ¬ r.religiousRemovedFromEntrustedOffice) :
    EntrustedOfficeRemovalAuthorizedByCanon682p2 r .entrustingAuthority ∧
      RemovalOfEntrustedOfficeByCanon682p2 r :=
  ⟨⟨office, Or.inl ⟨rfl, informed⟩⟩, fun h => False.elim (notRemoved h)⟩

example (r : ReligiousApostolateRelations) (office : r.officeEntrustedToReligious)
    (informed : r.religiousSuperiorInformedEntrustingAuthority) :
    EntrustedOfficeRemovalAuthorizedByCanon682p2 r .religiousSuperior :=
  ⟨office, Or.inr ⟨rfl, informed⟩⟩

example (r : ReligiousApostolateRelations) (removed : r.religiousRemovedFromEntrustedOffice)
    (actor : r.removalActor = .entrustingAuthority)
    (notInformed : ¬ r.entrustingAuthorityInformedReligiousSuperior) :
    ¬ RemovalOfEntrustedOfficeByCanon682p2 r := by
  intro h
  rcases (h removed).2 with good | wrong
  · exact notInformed good.2
  · exact EntrustedOfficeRemovalActor.noConfusion (actor.symm.trans wrong.1)

example (r : ReligiousApostolateRelations) (removed : r.religiousRemovedFromEntrustedOffice)
    (actor : r.removalActor = .other) : ¬ RemovalOfEntrustedOfficeByCanon682p2 r := by
  intro h
  rcases (h removed).2 with first | second
  · exact EntrustedOfficeRemovalActor.noConfusion (actor.symm.trans first.1)
  · exact EntrustedOfficeRemovalActor.noConfusion (actor.symm.trans second.1)

-- Canon 683 paragraph 1 has a discretionary faculty, alternate occasion/method and an exclusive-school exclusion.
example (r : ReligiousApostolateRelations) (school : r.visitationSite = .school)
    (exclusive : r.schoolOpenOnlyToInstituteStudents)
    (_otherReligion : r.otherWorkIsReligiousOrCharitable) :
    ¬ EligibleVisitationSiteByCanon683p1 r := by
  intro h
  have notExclusive := h.2
  rw [school] at notExclusive
  exact notExclusive exclusive

example (r : ReligiousApostolateRelations) (bishop : r.diocesanBishop)
    (necessary : r.caseOfNecessityForVisitation) (eligible : EligibleVisitationSiteByCanon683p1 r)
    (notVisited : ¬ r.bishopVisitsWorkUnderCanon683p1) :
    EpiscopalVisitationAuthorizedByCanon683p1 r .anotherPersonActingForDiocesanBishop ∧
      EpiscopalVisitationByCanon683p1 r :=
  ⟨⟨bishop, Or.inr necessary, eligible, Or.inr rfl⟩, fun h => False.elim (notVisited h)⟩

example (r : ReligiousApostolateRelations) (visited : r.bishopVisitsWorkUnderCanon683p1)
    (notEligible : ¬ EligibleVisitationSiteByCanon683p1 r) : ¬ EpiscopalVisitationByCanon683p1 r :=
  fun h => notEligible (h visited).2.2.1

example (r : ReligiousApostolateRelations) (visited : r.bishopVisitsWorkUnderCanon683p1)
    (method : r.visitationMethod = .other) : ¬ EpiscopalVisitationByCanon683p1 r := by
  intro h
  rcases (h visited).2.2.2 with personally | delegated
  · exact Canon683VisitationMethod.noConfusion (method.symm.trans personally)
  · exact Canon683VisitationMethod.noConfusion (method.symm.trans delegated)

-- Canon 683 paragraph 2 gives a discretionary personal remedy following discovery and futile warning.
example (r : ReligiousApostolateRelations) (authorized : EpiscopalRemedyAuthorizedByCanon683p2 r)
    (noRemedy : ¬ r.bishopPersonallyProvidesRemedyOnOwnAuthorityUnderCanon683p2) :
    EpiscopalRemedyAuthorizedByCanon683p2 r ∧ EpiscopalRemedyByCanon683p2 r :=
  ⟨authorized, fun actual => False.elim (noRemedy actual)⟩

example (r : ReligiousApostolateRelations) (remedy : r.bishopPersonallyProvidesRemedyOnOwnAuthorityUnderCanon683p2)
    (notWarned : ¬ r.religiousSuperiorWarnedInVain) : ¬ EpiscopalRemedyByCanon683p2 r :=
  fun h => notWarned (h remedy).2.2.2

example (r : ReligiousApostolateRelations) (remedy : r.bishopPersonallyProvidesRemedyOnOwnAuthorityUnderCanon683p2)
    (noAbuse : ¬ r.abuseDiscoveredInVisitation) : ¬ EpiscopalRemedyByCanon683p2 r :=
  fun h => noAbuse (h remedy).2.2.1

-- Canon 684 paragraph 1 requires both grants and both respective councils' consent for actual transfer.
example (t : InstituteTransfer) (grants : TransferGrantAndConsentRequirementsByCanon684p1 t)
    (notTransferred : ¬ t.transferredMember) :
    TransferGrantAndConsentRequirementsByCanon684p1 t ∧ TransferByCanon684p1 t :=
  ⟨grants, fun h => False.elim (notTransferred h.2.2)⟩

example (t : InstituteTransfer) (perpetual : t.perpetualProfessionInOrigin)
    (another : t.transferFromOwnInstituteToAnotherReligiousInstitute) (transfer : t.transferredMember)
    (noGrant : ¬ t.receivingSupremeModeratorGrantsTransfer) : ¬ TransferByCanon684p1 t :=
  fun h => noGrant (h ⟨perpetual, another, transfer⟩).2.1

example (t : InstituteTransfer) (perpetual : t.perpetualProfessionInOrigin)
    (another : t.transferFromOwnInstituteToAnotherReligiousInstitute) (transfer : t.transferredMember)
    (noConsent : ¬ t.originSupremeModeratorsOwnCouncilConsents) : ¬ TransferByCanon684p1 t :=
  fun h => noConsent (h ⟨perpetual, another, transfer⟩).2.2.1

example (t : InstituteTransfer) (perpetual : t.perpetualProfessionInOrigin)
    (another : t.transferFromOwnInstituteToAnotherReligiousInstitute) (transfer : t.transferredMember)
    (noConsent : ¬ t.receivingSupremeModeratorsOwnCouncilConsents) : ¬ TransferByCanon684p1 t :=
  fun h => noConsent (h ⟨perpetual, another, transfer⟩).2.2.2

-- Canon 684 paragraph 2 allows only admission after completed three-year probation;
-- refusal or denial triggers return except with an obtained secularization indult.
example (t : InstituteTransfer) (transferred : t.transferredMember)
    (admitted : t.admittedToPerpetualProfessionInReceiving) (short : t.probationCompletedYears < 3) :
    ¬ ProbationByCanon684p2 t :=
  fun h => Nat.not_lt_of_ge (h.1 ⟨transferred, admitted⟩).2 short

example (t : InstituteTransfer) (transferred : t.transferredMember)
    (admitted : t.admittedToPerpetualProfessionInReceiving) (notCompleted : ¬ t.probationCompleted) :
    ¬ ProbationByCanon684p2 t :=
  fun h => notCompleted (h.1 ⟨transferred, admitted⟩).1

example (t : InstituteTransfer) (transferred : t.transferredMember)
    (refused : t.memberRefusesNewPerpetualProfession) (noIndult : ¬ t.memberObtainedIndultOfSecularization)
    (notReturned : ¬ t.memberReturnsToOriginInstitute) : ¬ ProbationByCanon684p2 t :=
  fun h => notReturned (h.2 ⟨transferred, Or.inl refused, noIndult⟩)

example (t : InstituteTransfer) (transferred : t.transferredMember)
    (denied : t.competentSuperiorsDoNotAdmitToNewPerpetualProfession)
    (noIndult : ¬ t.memberObtainedIndultOfSecularization)
    (notReturned : ¬ t.memberReturnsToOriginInstitute) : ¬ ProbationByCanon684p2 t :=
  fun h => notReturned (h.2 ⟨transferred, Or.inr denied, noIndult⟩)

example (t : InstituteTransfer) (_probation : ProbationRequirementForAdmissionByCanon684p2 t)
    (notAdmitted : ¬ t.admittedToPerpetualProfessionInReceiving)
    (indult : t.memberObtainedIndultOfSecularization) : ProbationByCanon684p2 t :=
  ⟨fun h => False.elim (notAdmitted h.2), fun h => False.elim (h.2.2 indult)⟩

-- Canon 684 paragraph 3 names confederation as well as institute and federation, and separate transfer authority.
example (t : AutonomousMonasteryTransfer) (religious : t.transferSubjectIsReligious)
    (autonomous : t.originMonasteryIsSuiIuris) (another : t.receivingMonasteryIsAnotherMonastery)
    (confederation : t.sameConfederation) (origin : t.originMajorSuperiorConsents)
    (receiving : t.receivingMajorSuperiorConsents) (chapter : t.receivingChapterConsents)
    (proper : t.otherProperLawRequirementsObserved) : AutonomousMonasteryTransferAuthorizedByCanon684p3 t :=
  ⟨⟨religious, autonomous, another, Or.inr (Or.inr confederation)⟩, origin, receiving, chapter, proper⟩

example (t : AutonomousMonasteryTransfer) (occurs : t.autonomousMonasteryTransferOccurs)
    (noChapter : ¬ t.receivingChapterConsents) : ¬ AutonomousMonasteryTransferByCanon684p3 t :=
  fun h => noChapter (h.1 occurs).2.2.2.1

example (t : AutonomousMonasteryTransfer) (occurs : t.autonomousMonasteryTransferOccurs)
    (notProper : ¬ t.otherProperLawRequirementsObserved) : ¬ AutonomousMonasteryTransferByCanon684p3 t :=
  fun h => notProper (h.1 occurs).2.2.2.2

example (t : AutonomousMonasteryTransfer) (scope : AutonomousMonasteryTransferScopeByCanon684p3 t)
    (professionRequired : t.newProfessionRequiredForThisTransfer) : ¬ AutonomousMonasteryTransferByCanon684p3 t :=
  fun h => h.2 scope professionRequired

-- Canon 684 paragraph 4 defines proper-law time and manner before profession where a new profession is required.
example (t : AutonomousMonasteryTransfer) (route : t.transferRouteRequiresProfessionInNewInstitute)
    (noManner : ¬ t.properLawDefinesProbationManner) : ¬ TransferProbationByCanon684p4 t :=
  fun h => noManner (h route).2.1

example (t : AutonomousMonasteryTransfer) (route : t.transferRouteRequiresProfessionInNewInstitute)
    (profession : t.memberMakesProfessionInNewInstitute)
    (notBefore : ¬ t.probationPrecedesProfessionInNewInstitute) : ¬ TransferProbationByCanon684p4 t :=
  fun h => notBefore ((h route).2.2 profession)

example (t : AutonomousMonasteryTransfer) (noRoute : ¬ t.transferRouteRequiresProfessionInNewInstitute) :
    TransferProbationByCanon684p4 t :=
  fun h => False.elim (noRoute h)

-- Canon 684 paragraph 5 requires Holy See permission and observance of mandates in both directions,
-- including a society of apostolic life.
example (t : AutonomousMonasteryTransfer) (transfer : t.transferBetweenInstitutesOrSocietyOccurs)
    (origin : t.transferOriginForm = .religiousInstitute)
    (destination : t.transferDestinationForm = .societyOfApostolicLife)
    (noPermission : ¬ t.holySeePermissionGranted) : ¬ CrossFormTransferByCanon684p5 t :=
  fun h => noPermission (h ⟨transfer, Or.inl ⟨origin, Or.inr destination⟩⟩).1

example (t : AutonomousMonasteryTransfer) (transfer : t.transferBetweenInstitutesOrSocietyOccurs)
    (origin : t.transferOriginForm = .societyOfApostolicLife)
    (destination : t.transferDestinationForm = .religiousInstitute)
    (notObserved : ¬ t.holySeeMandatesObserved) : ¬ CrossFormTransferByCanon684p5 t :=
  fun h => notObserved (h ⟨transfer, Or.inr ⟨Or.inr origin, destination⟩⟩).2

example (t : AutonomousMonasteryTransfer) (origin : t.transferOriginForm = .religiousInstitute)
    (destination : t.transferDestinationForm = .secularInstitute) : CrossFormTransferScopeByCanon684p5 t :=
  Or.inl ⟨origin, Or.inl destination⟩

example (t : AutonomousMonasteryTransfer) (origin : t.transferOriginForm = .secularInstitute)
    (destination : t.transferDestinationForm = .religiousInstitute) : CrossFormTransferScopeByCanon684p5 t :=
  Or.inr ⟨Or.inl origin, destination⟩

-- Canon 685 paragraph 1 suspends former rights and obligations while vows remain,
-- and binds the member to receiving proper law from probation's beginning.
example (t : InstituteTransfer) (transferred : t.transferredMember)
    (before : ¬ t.newProfessionInReceivingEmitted) (notSuspended : ¬ t.originRightsSuspended) :
    ¬ InterimStatusByCanon685p1 t :=
  fun h => notSuspended (h.1 ⟨transferred, before⟩).2.1

example (t : InstituteTransfer) (transferred : t.transferredMember)
    (before : ¬ t.newProfessionInReceivingEmitted) (notSuspended : ¬ t.originObligationsSuspended) :
    ¬ InterimStatusByCanon685p1 t :=
  fun h => notSuspended (h.1 ⟨transferred, before⟩).2.2

example (t : InstituteTransfer) (transferred : t.transferredMember)
    (before : ¬ t.newProfessionInReceivingEmitted) (vowsDoNotRemain : ¬ t.originVowsRemain) :
    ¬ InterimStatusByCanon685p1 t :=
  fun h => vowsDoNotRemain (h.1 ⟨transferred, before⟩).1

example (t : InstituteTransfer) (transferred : t.transferredMember)
    (started : t.probationStarted) (notObserved : ¬ t.memberObservesProperLawOfReceivingInstitute) :
    ¬ InterimStatusByCanon685p1 t :=
  fun h => notObserved (h.2 ⟨transferred, started⟩)

-- Canon 685 paragraph 2 ties incorporation and all previous bonds' cessation to new profession.
example (t : InstituteTransfer) (transferred : t.transferredMember) (profession : t.newProfessionInReceivingEmitted)
    (rightsPersist : ¬ t.oldRightsCeaseOnNewProfession) : ¬ IncorporationByCanon685p2 t :=
  fun h => rightsPersist (h ⟨transferred, profession⟩).2.2.1

example (t : InstituteTransfer) (transferred : t.transferredMember) (profession : t.newProfessionInReceivingEmitted)
    (obligationsPersist : ¬ t.oldObligationsCeaseOnNewProfession) : ¬ IncorporationByCanon685p2 t :=
  fun h => obligationsPersist (h ⟨transferred, profession⟩).2.2.2

example (t : InstituteTransfer) (noProfession : ¬ t.newProfessionInReceivingEmitted) :
    IncorporationByCanon685p2 t :=
  fun h => False.elim (noProfession h.2)

open CanonLaw.Stage4.ReligiousSeparation

-- Canon 686 paragraph 1 revised witness: the five-year boundary is inclusive only without residual duration.
example (c : VoluntaryExclaustrationCase) (five : c.requestedYears = 5)
    (residual : c.requestedResidualTimeAfterCompletedYears) :
    ¬ OrdinaryExclaustrationByCanon686p1Revised2022 c :=
  revised_ordinary_exclaustration_excludes_five_years_with_residual_time c five residual

example (c : VoluntaryExclaustrationCase) (conditions : CommonOrdinaryExclaustrationConditions c)
    (five : c.requestedYears = 5) (noResidual : ¬ c.requestedResidualTimeAfterCompletedYears)
    (initial : ¬ c.isExtension) : OrdinaryExclaustrationByCanon686p1Revised2022 c :=
  ⟨conditions, ⟨by omega, fun _ => noResidual⟩, initial⟩

example (c : VoluntaryExclaustrationCase) (five : c.requestedYears = 5)
    (residual : c.requestedResidualTimeAfterCompletedYears)
    (see : c.holySeeActs) : RevisedExtensionOrOverlimitByCanon686p1 c :=
  ⟨Or.inr (Or.inr ⟨five, residual⟩), Or.inl see⟩

example (c : VoluntaryExclaustrationCase) (cleric : c.cleric)
    (noLocalConsent : ¬ c.ordinaryOfIntendedResidencePriorConsent) :
    ¬ OrdinaryExclaustrationByCanon686p1Revised2022 c :=
  (cleric_without_prior_consent_has_no_ordinary_exclaustration_route c cleric noLocalConsent).2

-- Canon 686 paragraph 1 archive witness: three-year boundary differs from the revised five-year rule.
example (c : VoluntaryExclaustrationCase) (three : c.requestedYears = 3)
    (residual : c.requestedResidualTimeAfterCompletedYears) :
    ¬ OrdinaryExclaustrationByCanon686p1Archive c :=
  archive_ordinary_exclaustration_excludes_three_years_with_residual_time c three residual

example (c : VoluntaryExclaustrationCase) (conditions : CommonOrdinaryExclaustrationConditions c)
    (three : c.requestedYears = 3) (noResidual : ¬ c.requestedResidualTimeAfterCompletedYears)
    (initial : ¬ c.isExtension) : OrdinaryExclaustrationByCanon686p1Archive c :=
  ⟨conditions, ⟨by omega, fun _ => noResidual⟩, initial⟩

example (c : VoluntaryExclaustrationCase) (three : c.requestedYears = 3)
    (residual : c.requestedResidualTimeAfterCompletedYears) (see : c.holySeeActs) :
    ArchiveExtensionOrOverlimitByCanon686p1 c :=
  ⟨Or.inr (Or.inr ⟨three, residual⟩), Or.inl see⟩

example (c : VoluntaryExclaustrationCase) (ordinary : OrdinaryExclaustrationByCanon686p1Archive c)
    (four : c.requestedYears = 4) : False := by
  have limit := archive_ordinary_exclaustration_has_three_year_limit c ordinary
  omega

-- Canon 686 paragraph 2 reserves actual nun exclaustration grant to Apostolic See, without mandating grant.
example (c : ExclaustrationCase) (nun : c.nun) (granted : c.indultOfExclaustrationGranted)
    (wrongGrantor : ¬ c.exclaustrationIndultGrantorIsApostolicSee) :
    ¬ NunExclaustrationByCanon686p2 c :=
  fun h => wrongGrantor (h ⟨nun, granted⟩)

example (c : ExclaustrationCase) (_nun : c.nun) (notGranted : ¬ c.indultOfExclaustrationGranted) :
    NunExclaustrationByCanon686p2 c :=
  fun h => False.elim (notGranted h.2)

-- Canon 686 paragraph 3 distinguishes petition/council from imposed action and the two competent authorities.
example (c : ExclaustrationCase) (member : c.subjectIsMemberOfInstitute)
    (petition : c.supremeModeratorPetitionsImposedExclaustration)
    (council : c.supremeModeratorsOwnCouncilConsentsToPetition) (cause : c.graveCausesForImposedExclaustration)
    (equity : c.equityObservedInImposition) (charity : c.charityObservedInImposition)
    (diocesan : c.subjectInstituteRight = .diocesan) :
    ImposedExclaustrationAuthorizedByCanon686p3 c .diocesanBishop :=
  ⟨member, petition, council, cause, equity, charity, Or.inr ⟨diocesan, rfl⟩⟩

example (c : ExclaustrationCase) (imposed : c.imposedExclaustrationOccurs)
    (pontifical : c.subjectInstituteRight = .pontifical) (bishop : c.imposingAuthority = .diocesanBishop) :
    ¬ ImposedExclaustrationByCanon686p3 c := by
  intro h
  rcases (h imposed).2.2.2.2.2.2 with see | diocesan
  · exact ExclaustrationImposingAuthority.noConfusion (bishop.symm.trans see.2)
  · exact ReligiousInstituteRight.noConfusion (pontifical.symm.trans diocesan.1)

example (c : ExclaustrationCase) (imposed : c.imposedExclaustrationOccurs)
    (noPetition : ¬ c.supremeModeratorPetitionsImposedExclaustration) :
    ¬ ImposedExclaustrationByCanon686p3 c :=
  fun h => noPetition (h imposed).2.1

example (c : ExclaustrationCase) (imposed : c.imposedExclaustrationOccurs)
    (noCharity : ¬ c.charityObservedInImposition) : ¬ ImposedExclaustrationByCanon686p3 c :=
  fun h => noCharity (h imposed).2.2.2.2.2.1

example (c : ExclaustrationCase) (_authorized : ImposedExclaustrationAuthorizedByCanon686p3 c c.imposingAuthority)
    (notImposed : ¬ c.imposedExclaustrationOccurs) : ImposedExclaustrationByCanon686p3 c :=
  fun h => False.elim (notImposed h)

-- Canon 687 releases each incompatible obligation, retains local ordinary dependency/care
-- for all exclaustrated members, and removes active and passive voice.
example {Obligation : Type} (c : ExclaustratedMemberStatus Obligation)
    (member : c.exclaustratedMember) (obligation : Obligation)
    (incompatible : c.obligationIncompatibleWithNewLife obligation)
    (notReleased : ¬ c.memberExoneratedFromObligation obligation) : ¬ ExclaustratedObligationsByCanon687 c :=
  fun h => notReleased ((h member).1 obligation incompatible)

example {Obligation : Type} (c : ExclaustratedMemberStatus Obligation)
    (member : c.exclaustratedMember) (noCare : ¬ c.memberRemainsUnderCareOfLocalOrdinary) :
    ¬ ExclaustratedObligationsByCanon687 c :=
  fun h => noCare (h member).2.2.2.2.1

example {Obligation : Type} (c : ExclaustratedMemberStatus Obligation)
    (member : c.exclaustratedMember) (active : c.memberHasActiveVoice) :
    ¬ ExclaustratedObligationsByCanon687 c :=
  fun h => (h member).2.2.2.2.2.2.1 active

example {Obligation : Type} (c : ExclaustratedMemberStatus Obligation)
    (member : c.exclaustratedMember) (passive : c.memberHasPassiveVoice) :
    ¬ ExclaustratedObligationsByCanon687 c :=
  fun h => (h member).2.2.2.2.2.2.2 passive

example {Obligation : Type} (c : ExclaustratedMemberStatus Obligation)
    (member : c.exclaustratedMember) (noException : ¬ c.indultProvidesOtherwiseForHabit)
    (notPermitted : ¬ c.memberMayWearInstituteHabit) : ¬ ExclaustratedObligationsByCanon687 c :=
  fun h => notPermitted ((h member).2.2.2.2.2.1 noException)

-- Canon 688 paragraph 1 permits voluntary post-expiry departure without a petition or compelled exercise.
example (d : DepartureCase) (expired : d.temporaryProfessionExpired) (wishes : d.memberWishesToLeaveAfterExpiry)
    (notLeft : ¬ d.memberLeavesUnderCanon688p1) :
    TemporaryProfessionDepartureAuthorizedByCanon688p1 d ∧ TemporaryProfessionDepartureByCanon688p1 d :=
  ⟨⟨expired, wishes⟩, fun leaves => False.elim (notLeft leaves)⟩

example (d : DepartureCase) (left : d.memberLeavesUnderCanon688p1) (notExpired : ¬ d.temporaryProfessionExpired) :
    ¬ TemporaryProfessionDepartureByCanon688p1 d :=
  fun h => notExpired (h left).1

-- Canon 688 paragraph 2 revised witness: a validity condition on an actual indult, rather than compulsory confirmation.
example (d : TemporaryDepartureIndultCase) (monastery : d.autonomousMonasteryCanon615)
    (granted : d.departureIndultGranted) (valid : d.grantedDepartureIndultValid)
    (notConfirmed : ¬ d.bishopOfHouseAssignmentConfirms) : ¬ RevisedConfirmationConditionByCanon688p2 d :=
  fun h => notConfirmed (h ⟨granted, valid, monastery⟩)

example (d : TemporaryDepartureIndultCase) (_monastery : d.autonomousMonasteryCanon615)
    (notGranted : ¬ d.departureIndultGranted) : RevisedConfirmationConditionByCanon688p2 d :=
  fun h => False.elim (notGranted h.1)

example (d : TemporaryDepartureIndultCase) (_granted : d.departureIndultGranted)
    (notValid : ¬ d.grantedDepartureIndultValid) : RevisedConfirmationConditionByCanon688p2 d :=
  fun h => False.elim (notValid h.2.1)

example (d : TemporaryDepartureIndultCase) (granted : d.departureIndultGranted)
    (noCouncil : ¬ d.supremeModeratorsOwnCouncilConsents) : ¬ RevisedDepartureGrantByCanon688p2 d :=
  fun h => noCouncil (h granted).2.2

-- Canon 688 paragraph 2 archive witness: confirmation for diocesan-right institutes or canon 615 monastery
-- is a condition on a granted indult asserted valid.
example (d : TemporaryDepartureIndultCase) (granted : d.departureIndultGranted)
    (valid : d.grantedDepartureIndultValid) (diocesan : d.instituteOfDiocesanRight)
    (notConfirmed : ¬ d.bishopOfHouseAssignmentConfirms) : ¬ ArchiveConfirmationConditionByCanon688p2 d :=
  fun h => notConfirmed (h ⟨granted, valid, Or.inl diocesan⟩)

example (d : TemporaryDepartureIndultCase) (granted : d.departureIndultGranted)
    (valid : d.grantedDepartureIndultValid) (monastery : d.autonomousMonasteryCanon615)
    (notConfirmed : ¬ d.bishopOfHouseAssignmentConfirms) : ¬ ArchiveConfirmationConditionByCanon688p2 d :=
  fun h => notConfirmed (h ⟨granted, valid, Or.inr monastery⟩)

example (d : TemporaryDepartureIndultCase) (notGranted : ¬ d.departureIndultGranted) :
    ArchiveConfirmationConditionByCanon688p2 d :=
  fun h => False.elim (notGranted h.1)

example (d : TemporaryDepartureIndultCase) (granted : d.departureIndultGranted)
    (pontifical : d.instituteOfPontificalRight) (noCouncil : ¬ d.supremeModeratorsOwnCouncilConsents) :
    ¬ ArchiveDepartureGrantByCanon688p2 d :=
  fun h => noCouncil ((h granted).2 pontifical).2.2.2

-- Canon 689 paragraph 1 permits exclusion from a subsequent profession after expiry, with just causes and own council hearing.
example (c : TemporaryProfessionContinuation) (authorized : ExclusionAuthorizedByCanon689p1 c)
    (notExcluded : ¬ c.excludedFromSubsequentProfession) :
    ExclusionAuthorizedByCanon689p1 c ∧ ExclusionByCanon689p1 c :=
  ⟨authorized, fun actual => False.elim (notExcluded actual)⟩

example (c : TemporaryProfessionContinuation) (excluded : c.excludedFromSubsequentProfession)
    (notHeard : ¬ c.competentMajorSuperiorsOwnCouncilHeard) : ¬ ExclusionByCanon689p1 c :=
  fun h => notHeard (h excluded).2.2.2

example (c : TemporaryProfessionContinuation) (excluded : c.excludedFromSubsequentProfession)
    (notCompleted : ¬ c.temporaryProfessionCompleted) : ¬ ExclusionByCanon689p1 c :=
  fun h => notCompleted (h excluded).1

-- Canon 689 paragraph 2 says qualifying illness constitutes a cause, not mandatory nonadmission;
-- the negligence and work exceptions constrain only the illness-specific ground.
example (c : TemporaryProfessionContinuation) (ground : IllnessGroundConstitutedByCanon689p2 c)
    (notExcluded : ¬ c.excludedFromSubsequentProfessionOnIllnessGround) :
    IllnessGroundConstitutedByCanon689p2 c ∧ IllnessExclusionByCanon689p2 c :=
  ⟨ground, fun h => False.elim (notExcluded h)⟩

example (c : TemporaryProfessionContinuation) (excluded : c.excludedFromSubsequentProfessionOnIllnessGround)
    (negligence : c.instituteNegligenceCausedIllness) : ¬ IllnessExclusionByCanon689p2 c :=
  fun h => (h excluded).2.2.2.1 negligence

example (c : TemporaryProfessionContinuation) (excluded : c.excludedFromSubsequentProfessionOnIllnessGround)
    (work : c.workPerformedInInstituteCausedIllness) : ¬ IllnessExclusionByCanon689p2 c :=
  fun h => (h excluded).2.2.2.2 work

example (c : TemporaryProfessionContinuation) (excluded : c.excludedFromSubsequentProfessionOnIllnessGround)
    (notExpert : ¬ c.expertJudgmentUnsuitableForInstituteLife) : ¬ IllnessExclusionByCanon689p2 c :=
  fun h => notExpert (h excluded).2.2.1

-- Canon 689 paragraph 3 protects the religious becoming amens during temporary vows,
-- without limiting the asserted bar to dismissal named as incapacity-based.
example (c : TemporaryProfessionContinuation) (amens : c.religiousBecameAmensDuringTemporaryVows)
    (dismissed : c.memberDismissedFromInstitute) : ¬ IncapacityProtectionByCanon689p3 c :=
  fun h => h amens dismissed

example (c : TemporaryProfessionContinuation) (amens : c.religiousBecameAmensDuringTemporaryVows)
    (h : IncapacityProtectionByCanon689p3 c) (canMakeProfession : Prop)
    (_cannot : ¬ canMakeProfession) : ¬ c.memberDismissedFromInstitute :=
  h amens

-- Canon 690 paragraph 1 identifies discretionary readmission without repeat novitiate and the same moderator's determinations.
example (c : TemporaryProfessionContinuation) (authorized : ReadmissionAuthorizedByCanon690p1 c)
    (notReadmitted : ¬ c.readmittedUnderCanon690p1) :
    ReadmissionAuthorizedByCanon690p1 c ∧ ReadmissionByCanon690p1 c :=
  ⟨authorized, fun h => False.elim (notReadmitted h)⟩

example (c : TemporaryProfessionContinuation) (actual : c.readmittedUnderCanon690p1)
    (noConsent : ¬ c.supremeModeratorsOwnCouncilConsentsToReadmission) :
    ¬ ReadmissionByCanon690p1 c :=
  fun h => noConsent (h actual).1.2.2.2

example (c : TemporaryProfessionContinuation) (actual : c.readmittedUnderCanon690p1)
    (repeatRequired : c.newNovitiateRequiredForThisReadmission) : ¬ ReadmissionByCanon690p1 c :=
  fun h => (h actual).2.1 repeatRequired

example (c : TemporaryProfessionContinuation) (actual : c.readmittedUnderCanon690p1)
    (notSet : ¬ c.sameModeratorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657) :
    ¬ ReadmissionByCanon690p1 c :=
  fun h => notSet (h actual).2.2.2

-- Canon 690 paragraph 2 extends the same faculty to autonomous monastery superior with own council consent.
example (c : TemporaryProfessionContinuation) (authorized : MonasteryReadmissionAuthorizedByCanon690p2 c)
    (notReadmitted : ¬ c.readmittedUnderCanon690p2) :
    MonasteryReadmissionAuthorizedByCanon690p2 c ∧ ReadmissionByCanon690p2 c :=
  ⟨authorized, fun h => False.elim (notReadmitted h)⟩

example (c : TemporaryProfessionContinuation) (actual : c.readmittedUnderCanon690p2)
    (noConsent : ¬ c.monasterySuperiorsOwnCouncilConsentsToReadmission) : ¬ ReadmissionByCanon690p2 c :=
  fun h => noConsent (h actual).1.2.2.2.2

example (c : TemporaryProfessionContinuation) (actual : c.readmittedUnderCanon690p2)
    (notLegitimate : ¬ c.legitimatelyDepartedFromInstitute) : ¬ ReadmissionByCanon690p2 c :=
  fun h => notLegitimate (h actual).1.2.1

example (c : TemporaryProfessionContinuation) (actual : c.readmittedUnderCanon690p2)
    (notSet : ¬ c.sameMonasterySuperiorSetsAppropriateProbationBeforeTemporaryProfession) :
    ¬ ReadmissionByCanon690p2 c :=
  fun h => notSet (h actual).2.2.1

-- Canon 691 paragraph 1 constrains member's petition and then moderator's transmission, with opinions not consent.
example (d : DepartureCase) (perpetual : d.perpetuallyProfessed)
    (petition : d.perpetuallyProfessedMemberPetitionsDepartureIndult)
    (notWeighed : ¬ d.causesWeighedBeforeLord) : ¬ PerpetualDeparturePetitionByCanon691p1 d :=
  fun h => notWeighed (h.1 ⟨perpetual, petition⟩).2.1

example (d : DepartureCase) (perpetual : d.perpetuallyProfessed)
    (petition : d.perpetuallyProfessedMemberPetitionsDepartureIndult)
    (notPresented : ¬ d.petitionPresentedToInstituteSupremeModerator) :
    ¬ PerpetualDeparturePetitionByCanon691p1 d :=
  fun h => notPresented (h.1 ⟨perpetual, petition⟩).2.2

example (d : DepartureCase) (perpetual : d.perpetuallyProfessed)
    (presented : d.petitionPresentedToInstituteSupremeModerator)
    (noCouncilOpinion : ¬ d.moderatorsOwnCouncilOpinionAccompaniesPetition) :
    ¬ PerpetualDeparturePetitionByCanon691p1 d :=
  fun h => noCouncilOpinion (h.2 ⟨perpetual, presented⟩).2.2

example (d : DepartureCase) (perpetual : d.perpetuallyProfessed)
    (presented : d.petitionPresentedToInstituteSupremeModerator)
    (h : PerpetualDeparturePetitionByCanon691p1 d) :
    d.sameModeratorTransmitsPetitionToCompetentAuthority :=
  (h.2 ⟨perpetual, presented⟩).1

-- Canon 691 paragraph 2 reserves authority for pontifical institutes and adds the assignment-house bishop for diocesan institutes.
example (d : DepartureCase) (diocesan : d.instituteRightForDeparture = .diocesan) :
    PerpetualDepartureGrantorAuthorizedByCanon691p2 d .apostolicSee ∧
      PerpetualDepartureGrantorAuthorizedByCanon691p2 d .bishopOfAssignmentHouseDiocese :=
  ⟨Or.inr ⟨diocesan, Or.inl rfl⟩, Or.inr ⟨diocesan, Or.inr rfl⟩⟩

example (d : DepartureCase) (perpetual : d.perpetuallyProfessed) (granted : d.indultGranted)
    (pontifical : d.instituteRightForDeparture = .pontifical)
    (bishop : d.perpetualDepartureGrantor = .bishopOfAssignmentHouseDiocese) :
    ¬ PerpetualDepartureAuthorityByCanon691p2 d := by
  intro h
  rcases h ⟨perpetual, granted⟩ with see | other
  · exact PerpetualDepartureGrantor.noConfusion (bishop.symm.trans see.2)
  · exact ReligiousInstituteRight.noConfusion (pontifical.symm.trans other.1)

example (d : DepartureCase) (notGranted : ¬ d.indultGranted) :
    PerpetualDepartureAuthorityByCanon691p2 d :=
  fun h => False.elim (notGranted h.2)

-- Canon 692 conditions automatic dispensation on legitimate grant and notification without rejection at that act.
example {Obligation : Type} (d : DepartureIndultNotificationCase Obligation)
    (notified : ¬ d.memberNotifiedOfIndult) : ¬ IndultDispensationConditionsByCanon692 d :=
  fun h => notified h.2.1

example {Obligation : Type} (d : DepartureIndultNotificationCase Obligation)
    (notGrantedLegitimately : ¬ d.departureIndultLegitimatelyGranted) :
    ¬ IndultDispensationConditionsByCanon692 d :=
  fun h => notGrantedLegitimately h.1

example {Obligation : Type} (d : DepartureIndultNotificationCase Obligation)
    (rejected : d.memberRejectsIndultInActOfNotification) : IndultEffectByCanon692 d :=
  fun h => False.elim (h.2.2 rejected)

example {Obligation : Type} (d : DepartureIndultNotificationCase Obligation)
    (conditions : IndultDispensationConditionsByCanon692 d)
    (notDispensed : ¬ d.memberDispensedFromVowsByOperationOfLaw) : ¬ IndultEffectByCanon692 d :=
  fun h => notDispensed (h conditions).1

example {Obligation : Type} (d : DepartureIndultNotificationCase Obligation)
    (conditions : IndultDispensationConditionsByCanon692 d) (obligation : Obligation)
    (arises : d.obligationArisesFromProfession obligation)
    (notDispensed : ¬ d.memberDispensedFromObligationByOperationOfLaw obligation) :
    ¬ IndultEffectByCanon692 d :=
  fun h => notDispensed ((h conditions).2 obligation arises)

-- Canon 693 requires a bishop found before grant and fixes five-year incorporation in the same receiving diocese.
example (d : DepartureCase) (cleric : d.memberIsCleric) (granted : d.indultGranted)
    (noPriorIncardination : ¬ d.bishopFoundBeforeGrantWhoIncardinatesMemberInHisDiocese)
    (noPriorAcceptance : ¬ d.bishopFoundBeforeGrantWhoReceivesMemberAdExperimentum) :
    ¬ ClericDepartureByCanon693 d :=
  fun h => (h ⟨cleric, granted⟩).elim noPriorIncardination noPriorAcceptance

example (d : DepartureCase) (cleric : d.memberIsCleric) (received : d.bishopReceivesMemberAdExperimentum)
    (fiveYears : 5 ≤ d.experimentCompletedYears)
    (notRefused : ¬ d.receivingBishopRefusedMemberByEndOfFiveYears)
    (notIncardinated : ¬ d.incardinatedByOperationOfLawInReceivingBishopsDioceseAtFiveYearMark) :
    ¬ AdExperimentumIncardinationByCanon693 d :=
  fun h => notIncardinated (h ⟨cleric, received, fiveYears, notRefused⟩)

example (d : DepartureCase) (short : d.experimentCompletedYears < 5) :
    AdExperimentumIncardinationByCanon693 d :=
  fun h => False.elim (Nat.not_lt_of_ge h.2.2.1 short)

example (d : DepartureCase) (refused : d.receivingBishopRefusedMemberByEndOfFiveYears) :
    AdExperimentumIncardinationByCanon693 d :=
  fun h => False.elim (h.2.2.2 refused)

open CanonLaw.Stage4.ReligiousDismissal

-- Canon 694 registered 2019 whole witness: three grounds, declaration of fact and confirmation of item 3 declaration.
example (c : C694Case) (member : c.memberOfInstitute)
    (defection : c.notoriouslyDefectedFromCatholicFaith) (notHeldDismissed : ¬ c.memberHeldDismissedIpsoFacto) :
    ¬ C694AutomaticDismissalBy2019Witness c :=
  fun h => notHeldDismissed (h ⟨member, Or.inl defection⟩)

example (c : C694Case) (marriage : c.contractedMarriage) : C694AutomaticGround c :=
  Or.inr (Or.inl (Or.inl marriage))

example (c : C694Case) (civilAttempt : c.attemptedMarriageOnlyCivilly) : C694AutomaticGround c :=
  Or.inr (Or.inl (Or.inr (Or.inr civilAttempt)))

example (c : C694Case) (short : c.continuousAbsenceCompletedMonths < 12) : ¬ C694AbsenceGround c :=
  fun h => Nat.not_lt_of_ge h.2.1 short

example (c : C694Case) (member : c.memberOfInstitute) (ground : C694AutomaticGround c)
    (delay : ¬ c.declarationIssuedWithoutDelay) : ¬ C694Declaration c :=
  fun h => delay (h ⟨member, ground⟩).2.2.1

example (c : C694Case) (member : c.memberOfInstitute) (absence : C694AbsenceGround c)
    (established : c.declarationJuridicallyEstablishedUnderAbsenceGround)
    (notConfirmed : ¬ c.declarationActuallyConfirmed) : ¬ C694p3Confirmation c :=
  fun h => notConfirmed (h ⟨member, absence, Or.inr established⟩).2.1

example (c : C694Case) (diocesan : c.instituteOfDiocesanRight)
    (see : c.declarationConfirmingAuthority = .holySee) : ¬ C694p3ConfirmationCompetence c := by
  intro h
  rcases h with first | second
  · exact first.1 diocesan
  · exact C694ConfirmationAuthority.noConfusion (see.symm.trans second.2)

-- Canon 694 paragraph 1 lead-in concerns members and the status they must be held to have.
example (c : C694Case) (notMember : ¬ c.memberOfInstitute) :
    C694AutomaticDismissalBy2019Witness c :=
  fun h => False.elim (notMember h.1)

example (c : C694Case) (member : c.memberOfInstitute) (h : C694AutomaticDismissalBy2019Witness c)
    (absence : C694AbsenceGround c) : c.memberHeldDismissedIpsoFacto :=
  h ⟨member, Or.inr (Or.inr absence)⟩

-- The pinned archive lead-in has the same three-ground context as the registered 2019 witness.
example (c : C694Case) (noGround : ¬ C694AutomaticGround c) :
    C694AutomaticDismissalBy2019Witness c :=
  fun h => False.elim (noGround h.2)

-- Canon 694 item 1 is the notorious Catholic-faith-defection ground.
example (c : C694Case) (defection : c.notoriouslyDefectedFromCatholicFaith) :
    C694AutomaticGround c :=
  canon694p1i1_notorious_defection_is_a_dismissal_ground c defection

example (c : C694Case) (notNotorious : ¬ c.notoriouslyDefectedFromCatholicFaith)
    (noMarriage : ¬ C694MarriageGround c) (noAbsence : ¬ C694AbsenceGround c) :
    ¬ C694AutomaticGround c :=
  fun h => h.elim notNotorious (fun other => other.elim noMarriage noAbsence)

-- Canon 694 item 2 is disjunctive: contracted marriage, attempted marriage, even civil-only attempt.
example (c : C694Case) (attempt : c.attemptedMarriage) : C694MarriageGround c :=
  Or.inr (Or.inl attempt)

example (c : C694Case) (noContract : ¬ c.contractedMarriage) (noAttempt : ¬ c.attemptedMarriage)
    (noCivilAttempt : ¬ c.attemptedMarriageOnlyCivilly) : ¬ C694MarriageGround c :=
  fun h => h.elim noContract (fun attempts => attempts.elim noAttempt noCivilAttempt)

-- Canon 694 item 3 uses twelve continuous completed months, the c665(2) absence and required unlocatability assessment.
example (c : C694Case) (absence : c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2)
    (exactlyTwelve : c.continuousAbsenceCompletedMonths = 12)
    (unlocatableCondition : c.sameMemberUnlocatableThroughoutRequiredContinuousPeriod)
    (timing : C694AbsenceTimingBy2019Circular c) : C694AbsenceGround c :=
  ⟨absence, by omega, unlocatableCondition, timing⟩

example (c : C694Case) (notIllegitimate : ¬ c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2) :
    ¬ C694AbsenceGround c :=
  fun h => notIllegitimate h.1

example (c : C694Case) (conditionNotEstablished : ¬ c.sameMemberUnlocatableThroughoutRequiredContinuousPeriod) :
    ¬ C694AbsenceGround c :=
  fun h => conditionNotEstablished h.2.2.1

-- Canon 694 paragraph 2 requires the fact declaration for juridical establishment after evidence, without delay.
example (c : C694Case) (member : c.memberOfInstitute) (ground : C694AutomaticGround c)
    (noProofs : ¬ c.proofsCollectedBeforeDeclaration) : ¬ C694Declaration c :=
  fun h => noProofs (h ⟨member, ground⟩).2.1

example (c : C694Case) (member : c.memberOfInstitute) (ground : C694AutomaticGround c)
    (noDeclaration : ¬ c.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil) : ¬ C694Declaration c :=
  fun h => noDeclaration (h ⟨member, ground⟩).1

example (c : C694Case) (member : c.memberOfInstitute) (ground : C694AutomaticGround c)
    (notJuridicalPurpose : ¬ c.declarationForJuridicalEstablishmentOfDismissal) : ¬ C694Declaration c :=
  fun h => notJuridicalPurpose (h ⟨member, ground⟩).2.2.2.1

-- Canon 694 paragraph 3 requires confirmation to juridically establish the item-3 declaration.
example (c : C694Case) (diocesan : c.instituteOfDiocesanRight)
    (bishop : c.declarationConfirmingAuthority = .bishopOfPrincipalSee) :
    C694p3ConfirmationCompetence c :=
  Or.inr ⟨diocesan, bishop⟩

example (c : C694Case) (notDiocesan : ¬ c.instituteOfDiocesanRight)
    (see : c.declarationConfirmingAuthority = .holySee) : C694p3ConfirmationCompetence c :=
  Or.inl ⟨notDiocesan, see⟩

example (c : C694Case) (notItem3 : ¬ C694AbsenceGround c) : C694p3Confirmation c :=
  fun h => False.elim (notItem3 h.2.1)

example (c : C694Case) (notIssued : ¬ c.declarationIssuedUnderAbsenceGround)
    (notEstablished : ¬ c.declarationJuridicallyEstablishedUnderAbsenceGround) : C694p3Confirmation c := by
  intro h
  rcases h.2.2 with issued | established
  · exact False.elim (notIssued issued)
  · exact False.elim (notEstablished established)

-- Canon 695 paragraph 1 revised source, individual delict grounds and delict-specific exception.
example {Delict : Type} (c : C695Case Delict) (excepted other : Delict)
    (_exception : C695NarrowException c excepted)
    (established : c.delictOfMemberEstablished other) (kind : c.delictKind other = .canon1397) :
    C695MandatoryDismissal c := by
  refine ⟨other, established, ?_, ?_⟩
  · simp [C695CitedDelict, kind]
  · intro exception
    have eligible := exception.1
    simp [C695ExceptionEligibleDelict, kind] at eligible

example {Delict : Type} (c : C695Case Delict) (delict : Delict)
    (noJustice : ¬ c.majorSuperiorJudgesOtherMeansSufficeForRestorationOfJustice delict) :
    ¬ C695NarrowException c delict :=
  fun h => noJustice h.2.2.2.1

example {Delict : Type} (c : C695Case Delict) (delict : Delict)
    (eligible : c.delictKind delict = .canon1398Paragraph1)
    (notNecessary : c.majorSuperiorJudgesDismissalNotAbsolutelyNecessary delict)
    (amendment : c.majorSuperiorJudgesOtherMeansSufficeForMembersAmendment delict)
    (justice : c.majorSuperiorJudgesOtherMeansSufficeForRestorationOfJustice delict)
    (scandal : c.majorSuperiorJudgesOtherMeansSufficeForRepairOfScandal delict) :
    C695NarrowException c delict :=
  ⟨Or.inr (Or.inr eligible), notNecessary, amendment, justice, scandal⟩

example {Delict : Type} (c : C695Case Delict) (delict : Delict)
    (kind : c.delictKind delict = .canon1398OtherParagraph) :
    ¬ C695NarrowException c delict := by
  intro exception
  have eligible := exception.1
  simp [C695ExceptionEligibleDelict, kind] at eligible

example {Delict : Type} (c : C695Case Delict) (member : c.memberOfInstitute)
    (ground : C695MandatoryDismissal c) (noDuty : ¬ c.memberRequiredToBeDismissedUnderCanon695p1) :
    ¬ C695DismissalDutyByCanon695p1 c :=
  fun h => noDuty (h ⟨member, ground⟩)

-- The later-worded pinned c695 paragraph 1 includes both paragraphs 2 and 3 of canon 1395.
example : C695ExceptionEligibleDelict .canon1395Paragraph2 := Or.inl rfl
example : C695ExceptionEligibleDelict .canon1395Paragraph3 := Or.inr (Or.inl rfl)
example : ¬ C695ExceptionEligibleDelict .canon1397 := by
  simp [C695ExceptionEligibleDelict]

-- Canon 695 paragraph 2 requires proofs of facts and imputability, communication and defense,
-- and every signed act and response transmitted in one packet.
example {Act Response : Type} (p : C695DefenseProceeding Act Response)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal)
    (noImputabilityProofs : ¬ p.majorSuperiorCollectedProofsRegardingImputability) :
    ¬ C695DefenseProcess p :=
  fun h => noImputabilityProofs (h inScope).2.1

example {Act Response : Type} (p : C695DefenseProceeding Act Response)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal)
    (noProofCommunication : ¬ p.majorSuperiorCommunicatesProofsToMemberAfterProofCollection) :
    ¬ C695DefenseProcess p :=
  fun h => noProofCommunication (h inScope).2.2.2.1

example {Act Response : Type} (p : C695DefenseProceeding Act Response)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal) (act : Act) (included : p.actOfProceeding act)
    (noNotarySignature : ¬ p.notarySignedAct act) : ¬ C695DefenseProcess p :=
  fun h => noNotarySignature ((h inScope).2.2.2.2.2.2.1 act included).2.1

example {Act Response : Type} (p : C695DefenseProceeding Act Response)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal) (response : Response)
    (included : p.responseOfMember response) (notSent : ¬ p.responseIncludedInSameTransmittedPacket response) :
    ¬ C695DefenseProcess p :=
  fun h => notSent ((h inScope).2.2.2.2.2.2.2 response included).2.2

-- Canon 696 paragraph 1 explicitly enumerates source causes with separate, same-cause qualification.
example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (neglect : c.habitualNeglectOfConsecratedLifeObligations cause) : C696p1ListedOrProperLawCause c cause :=
  Or.inl neglect

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (proper : c.otherCauseOfSimilarGravityDeterminedByInstituteProperLaw cause) :
    C696p1ListedOrProperLawCause c cause := by
  simp [C696p1ListedOrProperLawCause, proper]

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (notImputable : ¬ c.causeImputable cause) : ¬ C696p1Ground c cause :=
  fun h => notImputable h.2.2.1

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (notProven : ¬ c.causeJuridicallyProven cause) : ¬ C696p1Ground c cause :=
  fun h => notProven h.2.2.2.1

example {Cause : Type} (c : C696CauseCase Cause) (ground : C696p1OtherGroundForPermittedDismissal c)
    (notDismissed : ¬ c.dismissalUnderCanon696p1Occurred) :
    C696p1OtherGroundForPermittedDismissal c ∧ C696p1DismissalGroundRequirement c :=
  ⟨ground, fun h => False.elim (notDismissed h)⟩

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (short : c.absencePeriodCompletedMonths cause < 6) : ¬ C696p1AbsenceCause c cause :=
  fun h => Nat.not_lt_of_ge h.2 short

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (absence : c.illegitimateAbsenceUnderCanon665p2 cause)
    (six : c.absencePeriodCompletedMonths cause = 6) : C696p1AbsenceCause c cause :=
  ⟨absence, by omega⟩

-- Canon 696 paragraph 2 accepts lesser-gravity causes only on its temporary-vow proper-law route.
example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (member : c.memberOfInstitute) (temporary : c.memberInTemporaryVows)
    (lesser : c.causeOfLesserGravity cause) (proper : c.causeEstablishedInInstituteProperLaw cause) :
    C696p2TemporaryVowCause c cause :=
  ⟨member, temporary, lesser, proper⟩

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (notTemporary : ¬ c.memberInTemporaryVows) : ¬ C696p2TemporaryVowCause c cause :=
  fun h => notTemporary h.2.1

example {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (noProperLaw : ¬ c.causeEstablishedInInstituteProperLaw cause) : ¬ C696p2TemporaryVowCause c cause :=
  fun h => noProperLaw h.2.2.2

-- Canon 697 lead-in defines the c696 scope, preceding council hearing and major superior's decision.
example (c : C697Proceeding) (initiated : c.dismissalProcessInitiatedUnderCanon697)
    (notHeard : ¬ c.majorSuperiorsOwnCouncilHeardBeforeDecision) : ¬ C697ProcessInitiationByCanon697 c :=
  fun h => notHeard (h initiated).2.1

example (c : C697Proceeding) (initiated : c.dismissalProcessInitiatedUnderCanon697)
    (not696 : ¬ c.caseUnderCanon696) : ¬ C697ProcessInitiationByCanon697 c :=
  fun h => not696 (h initiated).1

example (c : C697Proceeding) (scope : C697ProcessScope c)
    (_notInitiated : ¬ c.dismissalProcessInitiatedUnderCanon697)
    (notCollected : ¬ c.majorSuperiorCollectedProofs)
    (notCompleted : ¬ c.majorSuperiorCompletedProofs) : ¬ C697p1ProofCollection c :=
  fun h => (h scope).elim notCollected notCompleted

-- Canon 697 item 1 permits either collection or completion of the proofs.
example (c : C697Proceeding) (collected : c.majorSuperiorCollectedProofs) : C697p1ProofCollection c :=
  fun _ => Or.inl collected

example (c : C697Proceeding) (completed : c.majorSuperiorCompletedProofs) : C697p1ProofCollection c :=
  fun _ => Or.inr completed

-- Canon 697 item 2 requires written or two-witness warning, explicit threat unless reform,
-- clear cause and full defense; futile first warning entails second after at least fifteen days.
example (w : C697WarningRecord) (notWritten : ¬ w.issuedInWriting)
    (oneWitness : w.witnessesPresent < 2) : ¬ C697WarningComplies w :=
  fun h => h.2.1.elim notWritten (fun many => Nat.not_lt_of_ge many oneWitness)

example (c : C697Proceeding) (scope : C697ProcessScope c)
    (noThreat : ¬ c.firstWarning.explicitlyThreatensSubsequentDismissalUnlessMemberReforms) :
    ¬ C697p2Warnings c :=
  fun h => noThreat (h scope).1.2.2.1

example (c : C697Proceeding) (scope : C697ProcessScope c)
    (futile : c.firstWarningProvesFutile) (short : c.completeDaysBetweenWarnings < 15) :
    ¬ C697p2Warnings c :=
  fun h => Nat.not_lt_of_ge ((h scope).2 futile).2 short

example (c : C697Proceeding) (first : C697WarningComplies c.firstWarning)
    (second : C697WarningComplies c.secondWarning) (exactlyFifteen : c.completeDaysBetweenWarnings = 15) :
    C697p2Warnings c :=
  fun _ => ⟨first, fun _ => ⟨second, by omega⟩⟩

-- Canon 697 item 3 referral needs both warnings futile, major superior with council judgments,
-- fifteen days elapsed after last warning and complete signed acts and responses sent together.
example {Act Response : Type} (p : C697ReferralProceeding Act Response)
    (sent : p.packetTransmittedByMajorSuperiorToSupremeModerator)
    (short : p.completeDaysElapsingFromLastFutileWarning < 15) : ¬ C697p3Referral p :=
  fun h => Nat.not_lt_of_ge (h.2 sent).2.2.2.2.2 short

example {Act Response : Type} (p : C697ReferralProceeding Act Response)
    (sent : p.packetTransmittedByMajorSuperiorToSupremeModerator)
    (noJudgment : ¬ p.majorSuperiorWithOwnCouncilJudgesMemberDefensesInsufficient) :
    ¬ C697p3Referral p :=
  fun h => noJudgment (h.2 sent).2.2.2.2.1

example {Act Response : Type} (p : C697ReferralProceeding Act Response)
    (conditions : C697ReferralConditions p) (act : Act) (included : p.actOfProceeding act)
    (noNotarySignature : ¬ p.notarySignedAct act) : ¬ C697p3Referral p :=
  fun h => noNotarySignature ((h.1 conditions).2.1 act included).2.1

example {Act Response : Type} (p : C697ReferralProceeding Act Response)
    (conditions : C697ReferralConditions p) (response : Response) (included : p.responseOfMember response)
    (missingResponse : ¬ p.responseIncludedInSameTransmittedPacket response) : ¬ C697p3Referral p :=
  fun h => missingResponse ((h.1 conditions).2.2 response included).2

example {Act Response : Type} (p : C697ReferralProceeding Act Response)
    (conditions : C697ReferralConditions p) (notSent : ¬ p.packetTransmittedByMajorSuperiorToSupremeModerator) :
    ¬ C697p3Referral p :=
  fun h => notSent (h.1 conditions).1

-- Canon 698 preserves both rights for every 695 or 696 case, without requiring actual exercise.
example (c : C698DefenseCase) (case695 : c.memberCaseUnderCanon695)
    (noDirectDefense : ¬ c.membersRightToPresentDefensesDirectlyToSupremeModeratorRemainsIntact) :
    ¬ C698DefenseRight c :=
  fun h => noDirectDefense (h (Or.inl case695)).2

example (c : C698DefenseCase) (case696 : c.memberCaseUnderCanon696)
    (noCommunication : ¬ c.membersRightToCommunicateWithSupremeModeratorRemainsIntact) :
    ¬ C698DefenseRight c :=
  fun h => noCommunication (h (Or.inr case696)).1

example (c : C698DefenseCase) (communication : c.membersRightToCommunicateWithSupremeModeratorRemainsIntact)
    (defense : c.membersRightToPresentDefensesDirectlyToSupremeModeratorRemainsIntact)
    (actuallyCommunicates : Prop) (_notExercised : ¬ actuallyCommunicates) : C698DefenseRight c :=
  fun _ => ⟨communication, defense⟩

-- Canon 699 paragraph 1 distinguishes council composition, collegial review, ballot decision and decree validity.
example (c : C699p1Case) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (valid : c.collegialDecisionAssertedValid) (short : c.supremeModeratorsCouncilMemberCount < 4) :
    ¬ C699p1Decision c :=
  fun h => Nat.not_lt_of_ge ((h inScope).2.2.2.2.2.2.1 (Or.inl valid)) short

example (c : C699p1Case) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (valid : c.dismissalDecreeAssertedValid) (noFacts : ¬ c.decreeStatesReasonsInFactAtLeastSummarily) :
    ¬ C699p1Decision c :=
  fun h => noFacts ((h inScope).2.2.2.2.2.2.2 valid).2.2

example (c : C699p1Case) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (issued : c.dismissalDecreeIssued) (noBallot : ¬ c.dismissalDecidedBySecretBallot) :
    ¬ C699p1Decision c :=
  fun h => noBallot ((h inScope).2.2.2.2.2.1 issued).1

example (c : C699p1Case) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (noReview : ¬ c.defensesAccuratelyConsidered) : ¬ C699p1Decision c :=
  fun h => noReview (h inScope).2.2.2.1

example (c : C699p1Case) (four : c.supremeModeratorsCouncilMemberCount = 4) :
    C699p1CouncilCompositionRequirement c := by
  unfold C699p1CouncilCompositionRequirement
  omega

example (c : C699p1Case) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (valid : c.dismissalDecreeAssertedValid) (noDecree : ¬ c.dismissalDecreeIssued) :
    ¬ C699p1Decision c :=
  fun h => noDecree ((h inScope).2.2.2.2.2.2.2 valid).1

-- Canon 699 paragraph 2 revised witness: the major superior of a c615 monastery
-- with own-council consent has decision competence for a professed member.
example (c : C699p2RevisedCase) (authority : C699p2RevisedAuthority c)
    (notDecided : ¬ c.dismissalDecisionMadeUnderRevisedCanon699p2) :
    C699p2RevisedAuthority c ∧ C699p2RevisedDecision c :=
  ⟨authority, fun h => False.elim (notDecided h)⟩

example (c : C699p2RevisedCase) (decided : c.dismissalDecisionMadeUnderRevisedCanon699p2)
    (noConsent : ¬ c.majorSuperiorsOwnCouncilConsents) : ¬ C699p2RevisedDecision c :=
  fun h => noConsent (h decided).2.2.2

example (c : C699p2RevisedCase) (decided : c.dismissalDecisionMadeUnderRevisedCanon699p2)
    (notProfessed : ¬ c.memberProfessed) : ¬ C699p2RevisedDecision c :=
  fun h => notProfessed (h decided).2.1

-- Canon 699 paragraph 2 archive witness: the diocesan bishop decides and superior submits own council's reviewed acts.
example (c : C699p2ArchiveCase) (decided : c.dismissalDecisionMadeUnderArchiveCanon699p2)
    (notBishop : ¬ c.decisionAuthorityIsDiocesanBishop) : ¬ C699p2ArchiveDecision c :=
  fun h => notBishop (h.2 decided).1.2

example (c : C699p2ArchiveCase) (monastery : c.monasterySuiIurisUnderCanon615)
    (inScope : c.dismissalCaseUnderArchiveCanon699p2)
    (notReviewed : ¬ c.superiorsOwnCouncilReviewedActsBeforeSubmission) : ¬ C699p2ArchiveDecision c :=
  fun h => notReviewed (h.1 ⟨monastery, inScope⟩).1

example (c : C699p2ArchiveCase) (decided : c.dismissalDecisionMadeUnderArchiveCanon699p2)
    (notSubmitted : ¬ c.superiorSubmittedReviewedActsToSameDiocesanBishop) : ¬ C699p2ArchiveDecision c :=
  fun h => notSubmitted (h.2 decided).2.2

example (c : C699p2ArchiveCase) (authority : C699p2ArchiveAuthority c)
    (notDecided : ¬ c.dismissalDecisionMadeUnderArchiveCanon699p2)
    (noCase : ¬ c.dismissalCaseUnderArchiveCanon699p2) :
    C699p2ArchiveAuthority c ∧ C699p2ArchiveDecision c :=
  ⟨authority, ⟨fun h => False.elim (noCase h.2), fun h => False.elim (notDecided h)⟩⟩

-- Supplementary c699 paragraph 2 faculty under the 25 March 2026 rescript.
-- The dicastery may authorize the competent bishop for a professed major superior's dismissal;
-- the bishop's source-specific route requires that actual authorization.
example (c : C699p2Rescript2026Case) (scope : C699p2Rescript2026DicasteryFaculty c)
    (grant : c.competentDicasteryGrantedFacultyToThatBishop) :
    C699p2Rescript2026BishopFaculty c :=
  ⟨scope, grant⟩

example (c : C699p2Rescript2026Case) (issued : c.bishopIssuesDismissalDecreeUnderRescript)
    (noGrant : ¬ c.competentDicasteryGrantedFacultyToThatBishop) :
    ¬ C699p2Rescript2026DecreeRequirement c :=
  fun h => noGrant (h issued).2

example (c : C699p2Rescript2026Case) (grant : c.competentDicasteryGrantedFacultyToThatBishop)
    (notMajor : ¬ c.professedMemberIsMajorSuperiorOfSameMonastery) :
    ¬ C699p2Rescript2026DicasteryGrantRequirement c :=
  fun h => notMajor (h grant).2.2.1

example (c : C699p2Rescript2026Case) (scope : C699p2Rescript2026DicasteryFaculty c)
    (noGrant : ¬ c.competentDicasteryGrantedFacultyToThatBishop)
    (noDecree : ¬ c.bishopIssuesDismissalDecreeUnderRescript) :
    C699p2Rescript2026DicasteryFaculty c ∧ C699p2Rescript2026DicasteryGrantRequirement c ∧
      C699p2Rescript2026DecreeRequirement c :=
  ⟨scope, fun grant => False.elim (noGrant grant), fun decree => False.elim (noDecree decree)⟩

-- Canon 700 Competentias 2022 witness: notification effect, ten-day indication and suspension of timely actual recourse.
example (c : C700NotificationCase) (eleven : c.legallyCountedDaysSinceReceiptAtRecourse = 11) :
    ¬ C700RecourseWindow2022 c := by
  intro h
  have limit := h.2.2
  omega

example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (received : c.memberReceivedNotification) (ten : c.legallyCountedDaysSinceReceiptAtRecourse = 10) :
    C700RecourseWindow2022 c :=
  ⟨issued, received, by omega⟩

example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (valid : c.decreeAssertedValid) (notIndicated : ¬ c.decreeIndicatesTenDayDeadlineFromReceiptOfNotification) :
    ¬ C700RecourseBy2022 c :=
  fun h => notIndicated (h.2.1 ⟨issued, valid⟩).2

example (c : C700NotificationCase) (effective : c.decreeEffectiveFromNotificationUnderCanon700)
    (notNotified : ¬ c.decreeNotifiedToMemberConcerned) : ¬ C700NotificationEffect c :=
  fun h => notNotified (h.2 effective)

example (c : C700NotificationCase) (window : C700RecourseWindow2022 c)
    (filed : c.recourseFiledToCompetentAuthority) (notSuspensive : ¬ c.recourseHasSuspensiveEffect) :
    ¬ C700RecourseBy2022 c :=
  fun h => notSuspensive (h.2.2 ⟨window, filed⟩)

example (c : C700NotificationCase) (effect : C700NotificationEffect c)
    (indicated : c.decreeIndicatesRightOfRecourseToCompetentAuthority)
    (deadline : c.decreeIndicatesTenDayDeadlineFromReceiptOfNotification)
    (notFiled : ¬ c.recourseFiledToCompetentAuthority) : C700RecourseBy2022 c :=
  ⟨effect, fun _ => ⟨indicated, deadline⟩, fun h => False.elim (notFiled h.2)⟩

-- Canon 700 Expedit 2023 witness: thirty-day term and no prior c1734(1) petition requirement.
example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (received : c.memberReceivedNotification) (eleven : c.legallyCountedDaysSinceReceiptAtRecourse = 11) :
    C700RecourseWindow2023 c ∧ ¬ C700RecourseWindow2022 c := by
  refine ⟨⟨issued, received, by omega⟩, ?_⟩
  intro old
  have limit := old.2.2
  omega

example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (received : c.memberReceivedNotification) (thirty : c.legallyCountedDaysSinceReceiptAtRecourse = 30) :
    C700RecourseWindow2023 c :=
  ⟨issued, received, by omega⟩

example (c : C700NotificationCase) (thirtyOne : c.legallyCountedDaysSinceReceiptAtRecourse = 31) :
    ¬ C700RecourseWindow2023 c := by
  intro h
  have limit := h.2.2
  omega

example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (required : c.priorCanon1734p1PetitionRequiredForRecourse) : ¬ C700RecourseBy2023 c :=
  fun h => h.2.2.1 issued required

example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (valid : c.decreeAssertedValid)
    (notIndicated : ¬ c.decreeIndicatesRecourseWithoutPriorCanon1734p1Petition) :
    ¬ C700RecourseBy2023 c :=
  fun h => notIndicated (h.2.1 ⟨issued, valid⟩).2.2

example (c : C700NotificationCase) (window : C700RecourseWindow2023 c)
    (filed : c.recourseFiledToCompetentAuthority) (noSuspension : ¬ c.recourseHasSuspensiveEffect) :
    ¬ C700RecourseBy2023 c :=
  fun h => noSuspension (h.2.2.2 ⟨window, filed⟩)

-- Pinned c700 archive has the 2023 thirty-day Latin, not the English witness's ten-day term.
example (c : C700NotificationCase) (effect : C700NotificationEffect c)
    (rightIndicated : c.decreeIndicatesRightOfRecourseToCompetentAuthority)
    (deadlineIndicated : c.decreeIndicatesThirtyDayDeadlineFromReceiptOfNotification)
    (noPetitionIndicated : c.decreeIndicatesRecourseWithoutPriorCanon1734p1Petition)
    (noRequirement : ¬ c.priorCanon1734p1PetitionRequiredForRecourse)
    (noRecourse : ¬ c.recourseFiledToCompetentAuthority) : C700RecourseBy2023 c :=
  ⟨effect, fun _ => ⟨rightIndicated, deadlineIndicated, noPetitionIndicated⟩,
    fun _ => noRequirement, fun h => False.elim (noRecourse h.2)⟩

example (c : C700NotificationCase) (issued : c.dismissalDecreeIssuedForProfessedMember)
    (valid : c.decreeAssertedValid) (noThirtyDayIndication : ¬ c.decreeIndicatesThirtyDayDeadlineFromReceiptOfNotification) :
    ¬ C700RecourseBy2023 c :=
  fun h => noThirtyDayIndication (h.2.1 ⟨issued, valid⟩).2.1

-- Canon 701 legitimate dismissal terminates every profession-derived right and obligation
-- and maintains the specific exercise bar pending either bishop route.
example {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation)
    (dismissed : c.memberLegitimatelyDismissed) (right : Right) (arises : c.rightArisesFromProfession right)
    (persists : ¬ c.rightCeasesIpsoFacto right) : ¬ C701Effects c :=
  fun h => persists ((h dismissed).2.1 right arises)

example {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation)
    (dismissed : c.memberLegitimatelyDismissed) (obligation : Obligation)
    (arises : c.obligationArisesFromProfession obligation) (persists : ¬ c.obligationCeasesIpsoFacto obligation) :
    ¬ C701Effects c :=
  fun h => persists ((h dismissed).2.2.1 obligation arises)

example {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation)
    (dismissed : c.memberLegitimatelyDismissed) (barCondition : C701OrderExerciseBarCondition c)
    (exercises : c.memberCanExerciseSacredOrders) : ¬ C701Effects c :=
  fun h => (h dismissed).2.2.2 barCondition exercises

example {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation)
    (permission : c.bishopFoundAtLeastPermitsExerciseOfSacredOrders) : ¬ C701OrderExerciseBarCondition c :=
  fun h => h.2.2 permission

-- Canon 702 paragraph 1 bars every work-based claim from the same religious institute
-- for those who legitimately depart or are legitimately dismissed.
example {Work : Type} (c : C702SeparationCase Work) (departed : c.legitimatelyDepartedFromReligiousInstitute)
    (work : Work) (performed : c.workPerformedInThatInstitute work)
    (claim : c.canClaimFromSameInstituteOnAccountOfWork work) : ¬ C702p1NoWorkClaim c :=
  fun h => h (Or.inl departed) work performed claim

example {Work : Type} (c : C702SeparationCase Work) (dismissed : c.legitimatelyDismissedFromReligiousInstitute)
    (work : Work) (performed : c.workPerformedInThatInstitute work)
    (claim : c.canClaimFromSameInstituteOnAccountOfWork work) : ¬ C702p1NoWorkClaim c :=
  fun h => h (Or.inr dismissed) work performed claim

-- Canon 702 paragraph 2 retains the institute's duties of equity and evangelical charity for separation.
example {Work : Type} (c : C702SeparationCase Work) (departed : c.legitimatelyDepartedFromReligiousInstitute)
    (noCharity : ¬ c.sameInstituteObservesEvangelicalCharityTowardSeparatedMember) :
    ¬ C702p2Equity c :=
  fun h => noCharity (h (Or.inl departed)).2

example {Work : Type} (c : C702SeparationCase Work) (other : c.memberSeparatedFromInstituteInAnotherWay)
    (noEquity : ¬ c.sameInstituteObservesEquityTowardSeparatedMember) : ¬ C702p2Equity c :=
  fun h => noEquity (h (Or.inr (Or.inr other))).1

-- Canon 703 separates immediate house expulsion permission from conditional lawful process/referral.
example (c : C703Case) (member : c.memberOfReligiousInstitute)
    (scandal : c.graveExternalScandal) : C703RemovalAuthorized c .majorSuperior :=
  ⟨member, Or.inl scandal, Or.inl rfl⟩

example (c : C703Case) (authority : C703RemovalAuthorized c c.expellingAuthority)
    (notExpelled : ¬ c.memberExpelledFromReligiousHouseUnderCanon703) :
    C703RemovalAuthorized c c.expellingAuthority ∧ C703Removal c :=
  ⟨authority, fun h => False.elim (notExpelled h)⟩

example (c : C703Case) (expelled : c.memberExpelledFromReligiousHouseUnderCanon703)
    (localActor : c.expellingAuthority = .localSuperior) (noDanger : ¬ c.dangerInDelay) : ¬ C703Removal c := by
  intro h
  rcases (h expelled).1.2.2 with major | localRoute
  · exact C703RemovalAuthority.noConfusion (localActor.symm.trans major)
  · exact noDanger localRoute.2.1

example (c : C703Case) (expelled : c.memberExpelledFromReligiousHouseUnderCanon703)
    (notImmediate : ¬ c.expulsionImmediate) : ¬ C703Removal c :=
  fun h => notImmediate (h expelled).2

example (c : C703Case) (expelled : c.memberExpelledFromReligiousHouseUnderCanon703)
    (necessary : c.followUpNecessary) (noProcess : ¬ c.majorSuperiorEnsuresDismissalProcessInitiatedAccordingToLaw)
    (noReferral : ¬ c.majorSuperiorRefersMatterToApostolicSee) : ¬ C703FollowUp c :=
  fun h => (h ⟨expelled, necessary⟩).elim noProcess noReferral

-- Canon 704 requires the c592(1) report for Apostolic See to mention every separated member,
-- regardless of separation route.
example {Member : Type} (r : ReligiousSeparationReport Member)
    (report : r.reportIsCanon592p1ReportToBeSentToApostolicSee) (member : Member)
    (separated : r.memberSeparatedFromInstituteInAnyWay member)
    (notMentioned : ¬ r.reportMentionsSeparatedMember member) : ¬ SeparationReportByCanon704 r :=
  fun h => notMentioned (h report member separated)

example {Member : Type} (r : ReligiousSeparationReport Member)
    (otherReport : ¬ r.reportIsCanon592p1ReportToBeSentToApostolicSee) :
    SeparationReportByCanon704 r :=
  fun h => False.elim (otherReport h)

-- Canon 705 preserves institute membership and vow-specific subjection to Roman Pontiff,
-- and exempts each obligation personally and prudently judged incompatible by bishop.
example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (raised : b.religiousRaisedToEpiscopate)
    (obligation : Obligation) (judged : b.bishopHimselfPrudentlyJudgesObligationIncompatibleWithHisCondition obligation)
    (bound : b.boundByObligation obligation) : ¬ ReligiousBishopByCanon705 b :=
  fun h => (h raised).2.2 obligation judged bound

example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (raised : b.religiousRaisedToEpiscopate)
    (notMember : ¬ b.remainsMemberOfOwnInstitute) : ¬ ReligiousBishopByCanon705 b :=
  fun h => notMember (h raised).1

example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (raised : b.religiousRaisedToEpiscopate)
    (otherSubjection : ¬ b.subjectOnlyToRomanPontiffByVirtueOfVowOfObedience) :
    ¬ ReligiousBishopByCanon705 b :=
  fun h => otherSubjection (h raised).2.1

-- Canon 706's lead-in refers to the religious raised to episcopate identified in canon 705.
example (b : ReligiousBishopStatusAndGoods) (notRaised : ¬ b.religiousRaisedToEpiscopate) :
    GoodsOfReligiousBishopByCanon706 b :=
  fun h => False.elim (notRaised h)

example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (h : GoodsOfReligiousBishopByCanon706 b) :
    GoodsOfReligiousBishopByCanon706p1 b ∧ GoodsOfReligiousBishopByCanon706p2 b ∧ DonorIntentionByCanon706p3 b :=
  h raised

-- Canon 706 item 1 distinguishes use, usufruct and administration from property acquisition,
-- with both diocesan bishop and c381 paragraph 2 equivalents for particular Church.
example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (lost : b.lostOwnershipByProfession) (accruing : b.goodsAccruingToBishop)
    (notUsufruct : ¬ b.bishopHasUsufructOfAccruingGoods) : ¬ GoodsOfReligiousBishopByCanon706p1 b :=
  fun h => notUsufruct (h ⟨raised, lost, accruing⟩).2.1

example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (lost : b.lostOwnershipByProfession) (accruing : b.goodsAccruingToBishop)
    (diocesan : b.bishopIsDiocesanBishop) (notChurch : ¬ b.bishopAcquiresPropertyForParticularChurch) :
    ¬ GoodsOfReligiousBishopByCanon706p1 b :=
  fun h => notChurch ((h ⟨raised, lost, accruing⟩).2.2.2.1 (Or.inl diocesan))

example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (lost : b.lostOwnershipByProfession) (accruing : b.goodsAccruingToBishop)
    (otherOffice : ¬ (b.bishopIsDiocesanBishop ∨ b.bishopIsOtherPersonMentionedInCanon381p2))
    (cannotPossess : ¬ b.ownInstituteCapableOfPossessing)
    (notSee : ¬ b.bishopAcquiresPropertyForApostolicSee) : ¬ GoodsOfReligiousBishopByCanon706p1 b :=
  fun h => notSee (((h ⟨raised, lost, accruing⟩).2.2.2.2 otherOffice).2 cannotPossess)

example (b : ReligiousBishopStatusAndGoods) (notRaised : ¬ b.religiousRaisedToEpiscopate) :
    GoodsOfReligiousBishopByCanon706p1 b :=
  fun h => False.elim (notRaised h.1)

-- Canon 706 item 2 covers the alternative of retained ownership and each element of restoration.
example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (notLost : ¬ b.lostOwnershipByProfession) (h : GoodsOfReligiousBishopByCanon706p2 b) :
    b.recoversUseOfPriorGoods ∧ b.recoversUsufructOfPriorGoods ∧
    b.recoversAdministrationOfPriorGoods ∧ b.acquiresLaterAccruingGoodsFullyForHimself :=
  h ⟨raised, notLost⟩

example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (notLost : ¬ b.lostOwnershipByProfession) (notAdministration : ¬ b.recoversAdministrationOfPriorGoods) :
    ¬ GoodsOfReligiousBishopByCanon706p2 b :=
  fun h => notAdministration (h ⟨raised, notLost⟩).2.2.1

example (b : ReligiousBishopStatusAndGoods) (lost : b.lostOwnershipByProfession) :
    GoodsOfReligiousBishopByCanon706p2 b :=
  fun h => False.elim (h.2 lost)

example (b : ReligiousBishopStatusAndGoods) (outside : ¬ b.religiousRaisedToEpiscopate) :
    GoodsOfReligiousBishopByCanon706p2 b :=
  fun h => False.elim (outside h.1)

-- Canon 643 paragraph 1 item 3: aliquo covers an institute of consecrated life,
-- independently of whether the institute of the existing bond is the target.
example (c : NovitiateAdmission) (sameInstitute : Prop) (_same : sameInstitute)
    (bond : c.boundBySacredBondToConsecratedLifeInstitute)
    (noException : ¬ c.transferExceptionUnderCanon684) :
    Canon643BondImpedimentByCanon643p1i3 c := ⟨Or.inl bond, noException⟩

example (c : NovitiateAdmission) (sameInstitute : Prop) (_different : ¬ sameInstitute)
    (bond : c.boundBySacredBondToConsecratedLifeInstitute)
    (noException : ¬ c.transferExceptionUnderCanon684) :
    Canon643BondImpedimentByCanon643p1i3 c := ⟨Or.inl bond, noException⟩

example (c : NovitiateAdmission) (_bond : c.boundBySacredBondToConsecratedLifeInstitute)
    (exception : c.transferExceptionUnderCanon684) :
    ¬ Canon643BondImpedimentByCanon643p1i3 c :=
  fun h => h.2 exception

-- Canon 706 item 3 applies to non-personal accruals under either ownership status.
example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (accrued : b.goodsAccruingToBishop) (nonpersonal : b.goodsDoNotAccrueInViewOfBishopsPerson)
    (_lost : b.lostOwnershipByProfession) (h : DonorIntentionByCanon706p3 b) :
    b.bishopDisposesOfGoodsAccordingToDonorsIntention :=
  h ⟨raised, accrued, nonpersonal⟩

example (b : ReligiousBishopStatusAndGoods) (raised : b.religiousRaisedToEpiscopate)
    (accrued : b.goodsAccruingToBishop) (nonpersonal : b.goodsDoNotAccrueInViewOfBishopsPerson)
    (_retained : ¬ b.lostOwnershipByProfession)
    (notDisposedAsIntended : ¬ b.bishopDisposesOfGoodsAccordingToDonorsIntention) :
    ¬ DonorIntentionByCanon706p3 b :=
  fun h => notDisposedAsIntended (h ⟨raised, accrued, nonpersonal⟩)

example (b : ReligiousBishopStatusAndGoods) (personal : ¬ b.goodsDoNotAccrueInViewOfBishopsPerson) :
    DonorIntentionByCanon706p3 b :=
  fun h => False.elim (personal h.2.2)

-- Canon 707 paragraph 1 grants choice; an actual decision to reside elsewhere is unnecessary.
example (b : ReligiousBishopStatusAndGoods) (retired : b.retiredReligiousBishop)
    (unrestricted : ¬ b.apostolicSeeProvidedResidenceOtherwise)
    (actualOutsideChoice : Prop) (_noChoice : ¬ actualOutsideChoice)
    (h : RetiredReligiousBishopResidenceByCanon707p1 b) :
    b.retiredBishopMayChooseResidenceEvenOutsideInstituteHouses :=
  h ⟨retired, unrestricted⟩

example (b : ReligiousBishopStatusAndGoods) (retired : b.retiredReligiousBishop)
    (unrestricted : ¬ b.apostolicSeeProvidedResidenceOtherwise)
    (noFaculty : ¬ b.retiredBishopMayChooseResidenceEvenOutsideInstituteHouses) :
    ¬ RetiredReligiousBishopResidenceByCanon707p1 b :=
  fun h => noFaculty (h ⟨retired, unrestricted⟩)

example (b : ReligiousBishopStatusAndGoods) (seeProvided : b.apostolicSeeProvidedResidenceOtherwise) :
    RetiredReligiousBishopResidenceByCanon707p1 b :=
  fun h => False.elim (h.2 seeProvided)

-- Canon 707 paragraph 2: canon 402 paragraph 2 is the diocesan-service route;
-- the institute can undertake support, and the See provides otherwise without diocesan service.
example (b : ReligiousBishopStatusAndGoods) (retired : b.retiredReligiousBishop)
    (served : b.servedDiocese) (notWilling : ¬ b.instituteWishesToProvideSupport)
    (h : RetiredReligiousBishopSupportByCanon707p2 b) :
    b.bishopsConferenceTakesCareOfSupport ∧ b.primarySupportObligationOfServedDioceseRespected :=
  (h retired).2.1 ⟨served, notWilling⟩

example (b : ReligiousBishopStatusAndGoods) (retired : b.retiredReligiousBishop)
    (served : b.servedDiocese) (notWilling : ¬ b.instituteWishesToProvideSupport)
    (notPrimary : ¬ b.primarySupportObligationOfServedDioceseRespected) :
    ¬ RetiredReligiousBishopSupportByCanon707p2 b :=
  fun h => notPrimary ((h retired).2.1 ⟨served, notWilling⟩).2

example (b : ReligiousBishopStatusAndGoods) (retired : b.retiredReligiousBishop)
    (notServed : ¬ b.servedDiocese) (notSee : ¬ b.apostolicSeeProvidesSupportAnotherWay) :
    ¬ RetiredReligiousBishopSupportByCanon707p2 b :=
  fun h => notSee ((h retired).2.2.2 notServed)

example (b : ReligiousBishopStatusAndGoods)
    (served : b.servedDiocese) (willing : b.instituteWishesToProvideSupport)
    (support : b.appropriateAndWorthySupportProvided) (provided : b.instituteProvidesSupport)
    (_noSee : ¬ b.apostolicSeeProvidesSupportAnotherWay) :
    RetiredReligiousBishopSupportByCanon707p2 b :=
  fun _ => ⟨support, fun h => False.elim (h.2 willing), fun _ => provided,
    fun h => False.elim (h served)⟩

example (b : ReligiousBishopStatusAndGoods) (notRetired : ¬ b.retiredReligiousBishop) :
    RetiredReligiousBishopSupportByCanon707p2 b :=
  fun h => False.elim (notRetired h)

-- Canon 708 allows association for distinct purposes, preserving institute identity.
example (c : MajorSuperiorConference) (major : c.proposedAssociationOfMajorSuperiors)
    (council : c.proposedAssociationInCouncil) (affairs : c.cooperativeEffortsForCommonAffairs)
    (autonomy : c.eachInstituteRetainsAutonomy) (character : c.eachInstituteRetainsCharacter)
    (spirit : c.eachInstituteRetainsProperSpirit) (_noAssociation : ¬ c.associationUnderCanon708Occurs) :
    ConferenceAssociationAuthorizedByCanon708 c :=
  canon708_major_superiors_may_associate_for_common_purposes_preserving_autonomy
    c major (Or.inr council) (Or.inr (Or.inl affairs)) autonomy character spirit

example (c : MajorSuperiorConference) (actual : c.associationUnderCanon708Occurs)
    (noAutonomy : ¬ c.eachInstituteRetainsAutonomy) :
    ¬ ConferenceOfSuperiorsByCanon708 c :=
  fun h => noAutonomy (h actual).2.2.2.1

example (c : MajorSuperiorConference) (actual : c.associationUnderCanon708Occurs)
    (noPurpose : ¬ c.cooperativeEffortsForFullerAttainmentOfIndividualInstitutesPurposes)
    (noAffairs : ¬ c.cooperativeEffortsForCommonAffairs)
    (noCoordinationWithBishops : ¬ c.coordinationAndCooperationWithIndividualBishops) :
    ¬ ConferenceOfSuperiorsByCanon708 c := by
  intro h
  rcases (h actual).2.2.1 with purpose | affairs | cooperation
  · exact noPurpose purpose
  · exact noAffairs affairs
  · exact noCoordinationWithBishops cooperation.2

example (c : MajorSuperiorConference) (noAssociation : ¬ c.associationUnderCanon708Occurs) :
    ConferenceOfSuperiorsByCanon708 c :=
  fun h => False.elim (noAssociation h)

-- Canon 709 requires own approved statutes and continuous direction and reserves erection.
example (c : MajorSuperiorConference) (existing : c.existingMajorSuperiorConference)
    (h : ConferenceStatutesByCanon709 c) :
    c.hasOwnStatutes ∧ c.statutesApprovedByHolySee ∧ c.remainsUnderSupremeDirectionOfHolySee :=
  h.1 existing

example (c : MajorSuperiorConference) (existing : c.existingMajorSuperiorConference)
    (noStatutes : ¬ c.hasOwnStatutes) : ¬ ConferenceStatutesByCanon709 c :=
  fun h => noStatutes (h.1 existing).1

example (c : MajorSuperiorConference) (erected : c.erectionOfMajorSuperiorConferenceOccurs)
    (_juridicPerson : c.erectionForm = .conferenceAsJuridicPerson) (noSee : ¬ c.erectionActorIsHolySee) :
    ¬ ConferenceStatutesByCanon709 c :=
  fun h => noSee (h.2 erected)

example (c : MajorSuperiorConference) (erected : c.erectionOfMajorSuperiorConferenceOccurs)
    (_noJuridicPerson : c.erectionForm = .conferenceWithoutJuridicPersonStatus) (noSee : ¬ c.erectionActorIsHolySee) :
    ¬ ConferenceStatutesByCanon709 c :=
  fun h => noSee (h.2 erected)

example (c : MajorSuperiorConference) (see : c.erectionActorIsHolySee)
    (_juridicPerson : c.erectionForm = .conferenceAsJuridicPerson)
    (_notErected : ¬ c.erectionOfMajorSuperiorConferenceOccurs) :
    ConferenceErectionCompetenceByCanon709 c := see

-- Authentic interpretation of canon 684 paragraph 3 (AAS 79, 1249).
example (t : AutonomousMonasteryTransfer) (temporary : t.transferSubjectProfessedTemporaryVows)
    (_notPerpetual : ¬ t.transferSubjectProfessedPerpetualVows)
    (suiIuris : t.originMonasteryIsSuiIuris) (another : t.receivingMonasteryIsAnotherMonastery)
    (related : t.sameInstitute) : AutonomousMonasteryTransferScopeByCanon684p3 t :=
  autonomous_monastery_transfer_scope_includes_temporary_and_perpetual_profession
    t (Or.inl temporary) suiIuris another (Or.inl related)

example (t : AutonomousMonasteryTransfer) (perpetual : t.transferSubjectProfessedPerpetualVows)
    (_notTemporary : ¬ t.transferSubjectProfessedTemporaryVows)
    (suiIuris : t.originMonasteryIsSuiIuris) (another : t.receivingMonasteryIsAnotherMonastery)
    (related : t.sameFederation) : AutonomousMonasteryTransferScopeByCanon684p3 t :=
  autonomous_monastery_transfer_scope_includes_temporary_and_perpetual_profession
    t (Or.inr perpetual) suiIuris another (Or.inr (Or.inl related))

example (t : AutonomousMonasteryTransfer) (noTemporary : ¬ t.transferSubjectProfessedTemporaryVows)
    (noPerpetual : ¬ t.transferSubjectProfessedPerpetualVows) : ¬ AutonomousMonasteryTransferScopeByCanon684p3 t :=
  fun h => h.1.elim noTemporary noPerpetual

-- Authentic interpretation of canons 705-707 (AAS 78, 1324).
example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (raised : b.religiousRaisedToEpiscopate)
    (h : ReligiousBishopVoiceByAuthenticInterpretation1986 b) :
    ¬ b.hasActiveVoiceInOwnInstitute ∧ ¬ b.hasPassiveVoiceInOwnInstitute := h raised

example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (raised : b.religiousRaisedToEpiscopate)
    (voice : b.hasActiveVoiceInOwnInstitute) : ¬ ReligiousBishopVoiceByAuthenticInterpretation1986 b :=
  fun h => (h raised).1 voice

example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (raised : b.religiousRaisedToEpiscopate)
    (voice : b.hasPassiveVoiceInOwnInstitute) : ¬ ReligiousBishopVoiceByAuthenticInterpretation1986 b :=
  fun h => (h raised).2 voice

example {Obligation : Type} (b : ReligiousBishopStatus Obligation) (outside : ¬ b.religiousRaisedToEpiscopate) :
    ReligiousBishopVoiceByAuthenticInterpretation1986 b :=
  fun h => False.elim (outside h)

-- Authentic interpretation concerning Rota auditors (AAS 80, 1818-1819).
example {Matter : Type} (r : RotaReligiousAuditorCase Matter)
    (appointed : r.religiousAppointedPrelateAuditorOfRomanRota) (m : Matter)
    (outsideOffice : ¬ r.pertainsToExerciseOfOwnOffice m)
    (h : RotaReligiousAuditorExemptionByAuthenticInterpretation1988 r) :
    ¬ r.isExemptFromReligiousOrdinaryByAnalogyToReligiousBishops m ∧
      ¬ r.isExemptFromProfessionObligationsByAnalogyToReligiousBishops m :=
  h appointed m outsideOffice

example {Matter : Type} (r : RotaReligiousAuditorCase Matter)
    (appointed : r.religiousAppointedPrelateAuditorOfRomanRota) (m : Matter)
    (outsideOffice : ¬ r.pertainsToExerciseOfOwnOffice m)
    (exempt : r.isExemptFromReligiousOrdinaryByAnalogyToReligiousBishops m) :
    ¬ RotaReligiousAuditorExemptionByAuthenticInterpretation1988 r :=
  fun h => (h appointed m outsideOffice).1 exempt

example {Matter : Type} (r : RotaReligiousAuditorCase Matter)
    (appointed : r.religiousAppointedPrelateAuditorOfRomanRota) (m : Matter)
    (outsideOffice : ¬ r.pertainsToExerciseOfOwnOffice m)
    (exempt : r.isExemptFromProfessionObligationsByAnalogyToReligiousBishops m) :
    ¬ RotaReligiousAuditorExemptionByAuthenticInterpretation1988 r :=
  fun h => (h appointed m outsideOffice).2 exempt

example {Matter : Type} (r : RotaReligiousAuditorCase Matter)
    (allOfficeMatters : ∀ m, r.pertainsToExerciseOfOwnOffice m) :
    RotaReligiousAuditorExemptionByAuthenticInterpretation1988 r :=
  fun _ m outsideOffice => False.elim (outsideOffice (allOfficeMatters m))

open CanonLaw.Stage4.SecularInstitutesAndSocieties

-- Canon 710 characterizes the recognized institute and the faithful's aims.
example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (h : SecularInstituteByCanon710 m) :
    m.membersInstituteIsInstituteOfConsecratedLife ∧ m.memberIsChristianFaithful ∧
    m.livesInWorld ∧ m.strivesForPerfectionOfCharity ∧
    m.seeksToContributeToSanctificationOfWorldEspeciallyFromWithin :=
  h member

example (m : SecularInstituteMember)
    (institute : m.membersInstituteIsInstituteOfConsecratedLife) (faithful : m.memberIsChristianFaithful)
    (lives : m.livesInWorld) (strives : m.strivesForPerfectionOfCharity)
    (seeks : m.seeksToContributeToSanctificationOfWorldEspeciallyFromWithin)
    (actualWorldSanctified : Prop) (_noOutcome : ¬ actualWorldSanctified) :
    SecularInstituteByCanon710 m :=
  fun _ => ⟨institute, faithful, lives, strives, seeks⟩

example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (noAim : ¬ m.seeksToContributeToSanctificationOfWorldEspeciallyFromWithin) :
    ¬ SecularInstituteByCanon710 m :=
  fun h => noAim (h member).2.2.2.2

example (m : SecularInstituteMember) (noMember : ¬ m.incorporatedInSecularInstitute) :
    SecularInstituteByCanon710 m :=
  fun h => False.elim (noMember h)

-- Canon 711 concerns the effect of consecration itself, with the express reservation.
example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (consecrated : m.consecratedBySacredBond) (h : CanonicalConditionByCanon711 m)
    (lay : m.canonicalConditionBeforeConsecration = .lay) :
    m.canonicalConditionResultingFromConsecrationAlone = .lay :=
  (h ⟨member, consecrated⟩).1.trans lay

example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (consecrated : m.consecratedBySacredBond) (h : CanonicalConditionByCanon711 m)
    (cleric : m.canonicalConditionBeforeConsecration = .clerical) :
    m.canonicalConditionResultingFromConsecrationAlone = .clerical :=
  (h ⟨member, consecrated⟩).1.trans cleric

example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (consecrated : m.consecratedBySacredBond) (noPreservation : ¬ m.prescriptsForInstitutesOfConsecratedLifeObserved) :
    ¬ CanonicalConditionByCanon711 m :=
  fun h => noPreservation (h ⟨member, consecrated⟩).2

example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (consecrated : m.consecratedBySacredBond)
    (lay : m.canonicalConditionBeforeConsecration = .lay)
    (cleric : m.canonicalConditionResultingFromConsecrationAlone = .clerical) :
    ¬ CanonicalConditionByCanon711 m :=
  fun h => CanonicalLayClericalCondition.noConfusion (cleric.symm.trans ((h ⟨member, consecrated⟩).1.trans lay))

-- Canon 712 preserves each other prescript and the institute's proper secularity.
example (s : SecularConstitutionAndLife) (h : SacredBondConstitutionByCanon712 s) :
    s.sacredBondsAssumeChastityCounsel ∧ s.sacredBondsAssumePovertyCounsel ∧
      s.sacredBondsAssumeObedienceCounsel :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

example (s : SecularConstitutionAndLife) (noSecularity : ¬ s.properSecularityPreservedInWayOfLife) :
    ¬ SacredBondConstitutionByCanon712 s :=
  fun h => noSecularity h.2.2.2.2.2.1

example (s : SecularConstitutionAndLife) (noCanon600 : ¬ s.canon600PovertyRequirementPreserved) :
    ¬ SacredBondConstitutionByCanon712 s :=
  fun h => noCanon600 h.2.2.2.2.2.2.2.2.1

example (s : SecularConstitutionAndLife) (noObedience : ¬ s.sacredBondsAssumeObedienceCounsel) :
    ¬ SacredBondConstitutionByCanon712 s :=
  fun h => noObedience h.2.2.2.1

-- Canon 713 paragraph 1 distinguishes expressing/exercising consecration and apostolic aims.
example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (h : SecularApostolateByCanon713 m) : m.exercisesOwnConsecrationInApostolicActivity :=
  (h member).2.1

example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (noExercise : ¬ m.exercisesOwnConsecrationInApostolicActivity) :
    ¬ SecularApostolateByCanon713 m :=
  fun h => noExercise (h member).2.1

example (m : SecularInstituteMember)
    (expresses : m.expressesOwnConsecrationInApostolicActivity)
    (exercises : m.exercisesOwnConsecrationInApostolicActivity)
    (leaven : m.strivesLikeLeavenToImbueAllThingsWithGospelSpirit)
    (strengthening : m.strivesForStrengtheningOfBodyOfChrist)
    (growth : m.strivesForGrowthOfBodyOfChrist) (achievement : Prop) (_notAchieved : ¬ achievement) :
    SecularApostolateByCanon713 m := fun _ => ⟨expresses, exercises, leaven, strengthening, growth⟩

example (m : SecularInstituteMember) (outside : ¬ m.incorporatedInSecularInstitute) :
    SecularApostolateByCanon713 m :=
  fun h => False.elim (outside h)

-- Canon 713 paragraph 2 expressly permits either of the lay means of evangelization.
example (s : SecularConstitutionAndLife)
    (inWorld : s.layParticipatesInChurchEvangelizationInWorld)
    (fromWorld : s.layParticipatesInChurchEvangelizationFromWorld)
    (christian : s.layWitnessesChristianLife) (fidelity : s.layWitnessesFidelityToOwnConsecration)
    (service : s.layOffersCooperationInEcclesialCommunityServiceAccordingToOwnSecularWayOfLife)
    (_noTemporalAssistance : ¬ s.layOffersAssistanceToOrderTemporalThingsAccordingToGod) :
    LaySecularApostolateByCanon713p2 s :=
  fun _ => ⟨inWorld, fromWorld, Or.inl ⟨christian, fidelity⟩, service⟩

example (s : SecularConstitutionAndLife)
    (inWorld : s.layParticipatesInChurchEvangelizationInWorld)
    (fromWorld : s.layParticipatesInChurchEvangelizationFromWorld)
    (order : s.layOffersAssistanceToOrderTemporalThingsAccordingToGod)
    (inform : s.layOffersAssistanceToInformWorldByPowerOfGospel)
    (service : s.layOffersCooperationInEcclesialCommunityServiceAccordingToOwnSecularWayOfLife)
    (_noWitness : ¬ s.layWitnessesChristianLife) : LaySecularApostolateByCanon713p2 s :=
  fun _ => ⟨inWorld, fromWorld, Or.inr ⟨order, inform⟩, service⟩

example (s : SecularConstitutionAndLife) (lay : s.layMember)
    (noService : ¬ s.layOffersCooperationInEcclesialCommunityServiceAccordingToOwnSecularWayOfLife) :
    ¬ LaySecularApostolateByCanon713p2 s :=
  fun h => noService (h lay).2.2.2

example (s : SecularConstitutionAndLife) (lay : s.layMember)
    (noFidelity : ¬ s.layWitnessesFidelityToOwnConsecration)
    (noInform : ¬ s.layOffersAssistanceToInformWorldByPowerOfGospel) :
    ¬ LaySecularApostolateByCanon713p2 s :=
  fun h => (h lay).2.2.1.elim (fun witness => noFidelity witness.2) (fun assistance => noInform assistance.2)

example (s : SecularConstitutionAndLife) (notLay : ¬ s.layMember) :
    LaySecularApostolateByCanon713p2 s := fun h => False.elim (notLay h)

-- Canon 713 paragraph 3 identifies witness especially in the presbyterium,
-- assistance through particular apostolic charity, and ministry among God's people.
example (s : SecularConstitutionAndLife) (cleric : s.clericalMember)
    (h : ClericalSecularApostolateByCanon713p3 s) :
    s.clericHelpsBrothersByParticularApostolicCharityThroughWitness ∧
    s.clericSanctifiesWorldBySacredMinistryAmongPeopleOfGod :=
  (h cleric).2

example (s : SecularConstitutionAndLife) (cleric : s.clericalMember)
    (noAssistance : ¬ s.clericHelpsBrothersByParticularApostolicCharityThroughWitness) :
    ¬ ClericalSecularApostolateByCanon713p3 s :=
  fun h => noAssistance (h cleric).2.1

example (s : SecularConstitutionAndLife) (notCleric : ¬ s.clericalMember) :
    ClericalSecularApostolateByCanon713p3 s := fun h => False.elim (notCleric h)

-- Canon 714 allows each of the three modes of life independently.
example (s : SecularOrdinaryLife) (ordinary : s.ordinaryConditionsOfWorld)
    (alone : s.livesAlone) (constitutions : s.followsConstitutions) :
    OrdinarySecularLifeByCanon714 s := ⟨ordinary, Or.inl alone, constitutions⟩

example (s : SecularOrdinaryLife) (ordinary : s.ordinaryConditionsOfWorld)
    (family : s.livesInOwnFamily) (constitutions : s.followsConstitutions) :
    OrdinarySecularLifeByCanon714 s := ⟨ordinary, Or.inr (Or.inl family), constitutions⟩

example (s : SecularOrdinaryLife) (ordinary : s.ordinaryConditionsOfWorld)
    (group : s.livesInFraternalGroup) (constitutions : s.followsConstitutions) :
    OrdinarySecularLifeByCanon714 s := ⟨ordinary, Or.inr (Or.inr group), constitutions⟩

example (s : SecularOrdinaryLife) (notConstitutions : ¬ s.followsConstitutions) :
    ¬ OrdinarySecularLifeByCanon714 s := fun h => notConstitutions h.2.2

-- Canon 715 paragraph 1 presupposes diocesan incardination, and then identifies dependence.
example (m : SecularInstituteMember) (cleric : m.clericalMember)
    (diocesan : m.clericIncardinatedInDiocese) (h : ClericalMemberAttachmentByCanon715p1 m) :
    m.diocesanIncardinatedMemberSubjectToOwnDiocesanBishop ∧
    m.mattersRegardingConsecratedLifeInOwnInstitutePreserved := h ⟨cleric, diocesan⟩

example (m : SecularInstituteMember) (cleric : m.clericalMember)
    (diocesan : m.clericIncardinatedInDiocese)
    (noReservation : ¬ m.mattersRegardingConsecratedLifeInOwnInstitutePreserved) :
    ¬ ClericalMemberAttachmentByCanon715p1 m :=
  fun h => noReservation (h ⟨cleric, diocesan⟩).2

example (m : SecularInstituteMember) (_cleric : m.clericalMember)
    (notDiocesan : ¬ m.clericIncardinatedInDiocese) :
    ClericalMemberAttachmentByCanon715p1 m :=
  fun h => False.elim (notDiocesan h.2)

-- Canon 715 paragraph 2 concerns actual institute incardination according to canon 266(3).
example (m : SecularInstituteMember) (route : InstituteIncardinationRouteByCanon715p2 m)
    (works : m.clericAssignedToProperInstituteWorks) (h : InstituteClericBishopDependenceByCanon715p2 m) :
    m.clericSubjectToBishopLikeReligious := h ⟨route, Or.inl works⟩

example (m : SecularInstituteMember) (route : InstituteIncardinationRouteByCanon715p2 m)
    (governance : m.clericAssignedToInstituteGovernance)
    (noDependence : ¬ m.clericSubjectToBishopLikeReligious) :
    ¬ InstituteClericBishopDependenceByCanon715p2 m :=
  fun h => noDependence (h ⟨route, Or.inr governance⟩)

example (m : SecularInstituteMember)
    (noGrant : ¬ m.incardinationInInstituteByApostolicSeeGrantUnderCanon266p3) :
    ¬ InstituteIncardinationRouteByCanon715p2 m := fun h => noGrant h.2.2

example (m : SecularInstituteMember) (_grant : m.incardinationInInstituteByApostolicSeeGrantUnderCanon266p3)
    (notIncardinated : ¬ m.clericIncardinatedInInstitute) :
    ¬ InstituteIncardinationRouteByCanon715p2 m := fun h => notIncardinated h.2.1

example (m : SecularInstituteMember) (_route : InstituteIncardinationRouteByCanon715p2 m)
    (noWorks : ¬ m.clericAssignedToProperInstituteWorks)
    (noGovernance : ¬ m.clericAssignedToInstituteGovernance) :
    InstituteClericBishopDependenceByCanon715p2 m :=
  fun h => False.elim (h.2.elim noWorks noGovernance)

-- Canon 716 paragraph 1 requires active participation according to proper law.
example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (h : SecularMemberParticipationByCanon716p1 m) :
    m.activeParticipationInInstitute ∧ m.participationInInstituteAccordingToProperLaw := h member

example (m : SecularInstituteMember) (member : m.incorporatedInSecularInstitute)
    (noProperLaw : ¬ m.participationInInstituteAccordingToProperLaw) :
    ¬ SecularMemberParticipationByCanon716p1 m := fun h => noProperLaw (h member).2

example (m : SecularInstituteMember) (active : m.activeParticipationInInstitute)
    (proper : m.participationInInstituteAccordingToProperLaw) (fraternalUnity : Prop) (_noFraternalUnity : ¬ fraternalUnity) :
    SecularMemberParticipationByCanon716p1 m := fun _ => ⟨active, proper⟩

example (m : SecularInstituteMember) (outside : ¬ m.incorporatedInSecularInstitute) :
    SecularMemberParticipationByCanon716p1 m := fun h => False.elim (outside h)

-- Canon 716 paragraph 2 concerns relations between members of the same institute.
example {Member : Type} (s : SecularMemberCommunion Member) (h : SecularMemberCommunionByCanon716p2 s)
    (a b : Member) (same : s.membersOfSameSecularInstitute a b) :
    s.preserveCommunionWithOneAnother a b ∧ s.solicitouslyCareForUnityOfSpirit a b ∧
    s.solicitouslyCareForGenuineFraternity a b := h a b same

example {Member : Type} (s : SecularMemberCommunion Member) (a b : Member)
    (same : s.membersOfSameSecularInstitute a b)
    (noCare : ¬ s.solicitouslyCareForGenuineFraternity a b) :
    ¬ SecularMemberCommunionByCanon716p2 s := fun h => noCare (h a b same).2.2

example {Member : Type} (s : SecularMemberCommunion Member)
    (noSame : ∀ a b, ¬ s.membersOfSameSecularInstitute a b) :
    SecularMemberCommunionByCanon716p2 s := fun a b h => False.elim (noSame a b h)

-- Canon 717 paragraph 1 separates each required constitutional definition.
example (s : SecularConstitutionAndLife)
    (governance : s.constitutionsDefineGovernanceMode)
    (term : s.constitutionsDefineModeratorTerm)
    (designation : s.constitutionsDefineModeratorDesignation) :
    SecularGovernanceConstitutionByCanon717p1 s := ⟨governance, term, designation⟩

example (s : SecularConstitutionAndLife) (noTerm : ¬ s.constitutionsDefineModeratorTerm) :
    ¬ SecularGovernanceConstitutionByCanon717p1 s := fun h => noTerm h.2.1

example (s : SecularConstitutionAndLife) (noDesignation : ¬ s.constitutionsDefineModeratorDesignation) :
    ¬ SecularGovernanceConstitutionByCanon717p1 s := fun h => noDesignation h.2.2

-- Canon 717 paragraph 2 restricts designation, independently of later assumption of the office.
example (m : SecularInstituteMember) (designation : m.designatedAsSupremeModerator)
    (h : SecularModeratorEligibilityByCanon717p2 m) : m.definitivelyIncorporatedInInstituteAtDesignation :=
  h designation

example (m : SecularInstituteMember) (designation : m.designatedAsSupremeModerator)
    (holdsOffice : Prop) (_notYetHolds : ¬ holdsOffice)
    (notDefinitive : ¬ m.definitivelyIncorporatedInInstituteAtDesignation) :
    ¬ SecularModeratorEligibilityByCanon717p2 m := fun h => notDefinitive (h designation)

example (m : SecularInstituteMember) (notDesignated : ¬ m.designatedAsSupremeModerator)
    (_definitive : m.definitivelyIncorporatedInInstituteAtDesignation) :
    SecularModeratorEligibilityByCanon717p2 m := fun h => False.elim (notDesignated h)

-- Canon 717 paragraph 3 places care for both aims on those charged with governance.
example (s : SecularConstitutionAndLife) (governor : s.placedInChargeOfGovernanceOfInstitute)
    (h : ModeratorParticipationDutyByCanon717p3 s) :
    s.takesCareThatInstituteUnityOfSpiritIsPreserved ∧
    s.takesCareThatActiveParticipationOfMembersIsPromoted := h governor

example (s : SecularConstitutionAndLife) (governor : s.placedInChargeOfGovernanceOfInstitute)
    (noCare : ¬ s.takesCareThatActiveParticipationOfMembersIsPromoted) :
    ¬ ModeratorParticipationDutyByCanon717p3 s := fun h => noCare (h governor).2

example (s : SecularConstitutionAndLife)
    (unity : s.takesCareThatInstituteUnityOfSpiritIsPreserved)
    (participation : s.takesCareThatActiveParticipationOfMembersIsPromoted)
    (actualFullParticipation : Prop) (_notAchieved : ¬ actualFullParticipation) :
    ModeratorParticipationDutyByCanon717p3 s := fun _ => ⟨unity, participation⟩

example (s : SecularConstitutionAndLife) (outside : ¬ s.placedInChargeOfGovernanceOfInstitute) :
    ModeratorParticipationDutyByCanon717p3 s := fun h => False.elim (outside h)

-- Canon 718 concerns administration of institute goods and particular duties to working members.
example (s : SecularConstitutionAndLife) (h : SecularGoodsAdministrationByCanon718 s) :
    s.administrationOfInstituteGoodsGovernedByBookV ∧
    s.administrationOfInstituteGoodsGovernedByInstituteProperLaw :=
  ⟨h.2.2.1, h.2.2.2.1⟩

example (s : SecularConstitutionAndLife)
    (notBookV : ¬ s.administrationOfInstituteGoodsGovernedByBookV) :
    ¬ SecularGoodsAdministrationByCanon718 s := fun h => notBookV h.2.2.1

example (s : SecularConstitutionAndLife)
    (_generalDuties : s.properLawDefinesInstituteObligationsTowardWorkingMembers)
    (notFinancial : ¬ s.properLawDefinesEspeciallyFinancialObligationsTowardWorkingMembers) :
    ¬ SecularGoodsAdministrationByCanon718 s := fun h => notFinancial h.2.2.2.2.2

-- Canon 649: two interrupted counted spells of eight days have different
-- makeup outcomes under the two explicit readings of its second sentence.
example (n : NovitiateValidity) (spells : n.countedAbsencesInDays = [8, 8])
    (scope : n.makeupAbsenceScope = .combinedAbsences) : AbsenceNeedsMakeupByCanon649p1 n := by
  unfold AbsenceNeedsMakeupByCanon649p1 NovitiateValidity.assessedAbsenceDaysForMakeup
  rw [scope, spells]
  decide

example (n : NovitiateValidity) (spells : n.countedAbsencesInDays = [8, 8])
    (scope : n.makeupAbsenceScope = .eachUninterruptedAbsence) : ¬ AbsenceNeedsMakeupByCanon649p1 n := by
  unfold AbsenceNeedsMakeupByCanon649p1 NovitiateValidity.assessedAbsenceDaysForMakeup
  rw [scope, spells]
  decide

-- Canon 653 paragraph 2 and canon 648 paragraph 3: the six-month faculty alone
-- cannot excuse an excessive novitiate if the extension is counted within it.
example (n : NoviceFormation) (scope : n.extendedProbationNovitiateScope = .includedInNovitiate)
    (beyond : ¬ MaximumNovitiateByCanon648p3 n.novitiateDurationIfIncludingExtension) :
    ¬ ProbationExtensionAuthorizedByCanon653p2 n :=
  fun h => beyond (h.2.2.2.2.2.2 scope)

example (n : NoviceFormation) (scope : n.extendedProbationNovitiateScope = .separatePostNovitiateProbation)
    (beforeCap : MaximumNovitiateByCanon648p3 n.novitiateDurationBeforeExtension)
    (_wouldExceed : ¬ MaximumNovitiateByCanon648p3 n.novitiateDurationIfIncludingExtension) :
    ExtensionPreservesNovitiateCapByCanon648p3 n :=
  ⟨beforeCap, fun h => ExtendedProbationNovitiateScope.noConfusion (scope.symm.trans h)⟩

example (n : NoviceFormation)
    (overBefore : ¬ MaximumNovitiateByCanon648p3 n.novitiateDurationBeforeExtension) :
    ¬ ExtensionPreservesNovitiateCapByCanon648p3 n := fun h => overBefore h.1

-- Canon 719 paragraph 1 jointly prescribes the four spiritual practices.
example (s : SecularConstitutionAndLife) (prayer : s.diligentPrayer)
    (scripture : s.fittingScriptureReading) (retreat : s.annualRetreat)
    (other : s.otherSpiritualExercisesUnderProperLaw)
    (achievedApostolicAim : Prop) (_notAchieved : ¬ achievedApostolicAim) :
    SecularSpiritualLifeByCanon719p1 s := ⟨prayer, scripture, retreat, other⟩

example (s : SecularConstitutionAndLife) (notAnnual : ¬ s.annualRetreat) :
    ¬ SecularSpiritualLifeByCanon719p1 s := fun h => notAnnual h.2.2.1

example (s : SecularConstitutionAndLife) (notProper : ¬ s.otherSpiritualExercisesUnderProperLaw) :
    ¬ SecularSpiritualLifeByCanon719p1 s := fun h => notProper h.2.2.2

-- Canon 719 paragraph 2 conditions daily frequency, not source or strength.
example (s : SecularConstitutionAndLife) (_notPossible : ¬ s.dailyEucharisticCelebrationPossible)
    (h : SecularEucharisticLifeByCanon719p2 s) :
    s.eucharisticCelebrationSourceOfWholeConsecratedLife ∧
      s.eucharisticCelebrationStrengthOfWholeConsecratedLife := ⟨h.1, h.2.1⟩

example (s : SecularConstitutionAndLife) (possible : s.dailyEucharisticCelebrationPossible)
    (notDaily : ¬ s.eucharisticCelebrationDaily) :
    ¬ SecularEucharisticLifeByCanon719p2 s := fun h => notDaily (h.2.2 possible)

example (s : SecularConstitutionAndLife) (notPossible : ¬ s.dailyEucharisticCelebrationPossible)
    (source : s.eucharisticCelebrationSourceOfWholeConsecratedLife)
    (strength : s.eucharisticCelebrationStrengthOfWholeConsecratedLife) :
    SecularEucharisticLifeByCanon719p2 s :=
  ⟨source, strength, fun p => False.elim (notPossible p)⟩

-- Canon 719 paragraph 3 joins freely approaching sacramental penance and frequent reception.
example (s : SecularConstitutionAndLife) (free : s.approachesSacramentOfPenanceFreely)
    (frequent : s.receivesSacramentOfPenanceFrequently) :
    SecularPenanceByCanon719p3 s := ⟨free, frequent⟩

example (s : SecularConstitutionAndLife) (notFree : ¬ s.approachesSacramentOfPenanceFreely) :
    ¬ SecularPenanceByCanon719p3 s := fun h => notFree h.1

example (s : SecularConstitutionAndLife) (notFrequent : ¬ s.receivesSacramentOfPenanceFrequently) :
    ¬ SecularPenanceByCanon719p3 s := fun h => notFrequent h.2

-- Canon 719 paragraph 4 grants freedom to seek moderator counsel if desired.
example (s : SecularConstitutionAndLife) (direction : s.obtainsNecessaryConscienceDirectionFreely)
    (freedom : s.freeToSeekSuchCounselEvenFromOwnModerators)
    (notRequested : ¬ s.actuallySeeksSuchCounselFromOwnModerators) :
    SecularConscienceDirectionByCanon719p4 s :=
  ⟨direction, freedom, fun h => False.elim (notRequested h)⟩

example (s : SecularConstitutionAndLife)
    (request : s.actuallySeeksSuchCounselFromOwnModerators)
    (noWish : ¬ s.wishesToSeekSuchCounselFromOwnModerators) :
    ¬ SecularConscienceDirectionByCanon719p4 s := fun h => noWish (h.2.2 request)

example (s : SecularConstitutionAndLife)
    (noDirection : ¬ s.obtainsNecessaryConscienceDirectionFreely) :
    ¬ SecularConscienceDirectionByCanon719p4 s := fun h => noDirection h.1

-- Canon 720 reserves four admission purposes to major moderator acting with own council by constitutions.
example (s : SecularConstitutionAndLife) (intent : s.proposedAdmissionPurpose = .definitiveSacredBonds)
    (major : s.admissionActorIsMajorModerator) (council : s.admissionActorActsWithOwnCouncil)
    (constitutions : s.admissionAuthorityAccordingToConstitutions)
    (_noAdmission : ¬ s.actualAdmissionUnderCanon720) :
    SecularAdmissionRightByCanon720 s :=
  ⟨Or.inr (Or.inr (Or.inr intent)), major, council, constitutions⟩

example (s : SecularConstitutionAndLife) (actual : s.actualAdmissionUnderCanon720)
    (noOwnCouncil : ¬ s.admissionActorActsWithOwnCouncil) :
    ¬ SecularAdmissionCompetenceByCanon720 s := fun h => noOwnCouncil (h actual).2.2.1

example (s : SecularConstitutionAndLife) (intent : s.proposedAdmissionPurpose = .other) :
    ¬ SecularAdmissionRightByCanon720 s := by
  intro h
  rcases h.1 with probation | temporary | perpetual | definitive
  · exact SecularAdmissionPurpose.noConfusion (intent.symm.trans probation)
  · exact SecularAdmissionPurpose.noConfusion (intent.symm.trans temporary)
  · exact SecularAdmissionPurpose.noConfusion (intent.symm.trans perpetual)
  · exact SecularAdmissionPurpose.noConfusion (intent.symm.trans definitive)

-- Canon 721 paragraph 1 lead-in attaches invalidity to any stated impediment.
example (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (impediment : ¬ f.candidateOfAgeOfMajority ∨ (f.currentlyBoundBySacredBondInConsecratedLifeInstitute ∨ f.incorporatedInSocietyOfApostolicLife) ∨ f.continuingMarriage) :
    ¬ f.validlyAdmittedToProbation := h impediment

example (f : SecularInstituteFormation) (majority : f.candidateOfAgeOfMajority)
    (notBound : ¬ (f.currentlyBoundBySacredBondInConsecratedLifeInstitute ∨ f.incorporatedInSocietyOfApostolicLife)) (notMarried : ¬ f.continuingMarriage)
    (_notValid : ¬ f.validlyAdmittedToProbation) : InvalidInitialProbationByCanon721p1 f :=
  fun h => False.elim (h.elim (fun underage => underage majority) (fun remaining => remaining.elim notBound notMarried))

-- Canon 721 paragraph 1 item 1 preserves the eighteen-year canonical majority boundary.
example (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (age : f.candidateCompletedAgeYears = 17) : ¬ f.validlyAdmittedToProbation := by
  apply canon721p1i1_candidate_below_legal_majority_not_validly_admitted f h
  unfold SecularInstituteFormation.candidateOfAgeOfMajority
  rw [age]
  decide

example (f : SecularInstituteFormation) (age : f.candidateCompletedAgeYears = 18) :
    f.candidateOfAgeOfMajority := by
  unfold SecularInstituteFormation.candidateOfAgeOfMajority
  rw [age]
  decide

-- Canon 721 paragraph 1 item 2: each branch independently precludes valid admission.
example (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (bond : f.currentlyBoundBySacredBondInConsecratedLifeInstitute) :
    ¬ f.validlyAdmittedToProbation :=
  canon721p1i2_sacred_bond_or_society_incorporation_precludes_valid_admission f h (Or.inl bond)

example (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (society : f.incorporatedInSocietyOfApostolicLife)
    (_notBound : ¬ f.currentlyBoundBySacredBondInConsecratedLifeInstitute) :
    ¬ f.validlyAdmittedToProbation :=
  canon721p1i2_sacred_bond_or_society_incorporation_precludes_valid_admission f h (Or.inr society)

-- Canon 721 paragraph 1 item 3: the continuing marriage itself suffices.
example (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (marriage : f.continuingMarriage) : ¬ f.validlyAdmittedToProbation :=
  h (Or.inr (Or.inr marriage))

example (f : SecularInstituteFormation) (majority : f.candidateOfAgeOfMajority)
    (notBound : ¬ f.currentlyBoundBySacredBondInConsecratedLifeInstitute)
    (notSociety : ¬ f.incorporatedInSocietyOfApostolicLife)
    (notContinuing : ¬ f.continuingMarriage) (pastMarriage : Prop) (_past : pastMarriage) :
    InvalidInitialProbationByCanon721p1 f := by
  intro h
  rcases h with underage | (bond | society) | marriage
  · exact False.elim (underage majority)
  · exact False.elim (notBound bond)
  · exact False.elim (notSociety society)
  · exact False.elim (notContinuing marriage)

-- Canon 721 paragraph 2 authorizes additional impediments (including invalidating ones)
-- and attached conditions; it does not demand that constitutions enact them.
example (d : SecularProbationAndDeparture) (_none : ¬ d.constitutionsSetAdditionalValidityImpediment) :
    SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2 .attachedCondition :=
  canon721p2_constitutions_may_establish_impediments_or_conditions.2.2

example : SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2 .additionalNonInvalidatingImpediment :=
  canon721p2_constitutions_may_establish_impediments_or_conditions.1

example (d : SecularProbationAndDeparture) (h : AdditionalAdmissionImpedimentByCanon721p2 d)
    (enacted : d.constitutionsSetAdditionalValidityImpediment) (present : d.additionalValidityImpedimentPresent) :
    ¬ d.initialProbationValid := h ⟨enacted, present⟩

example (d : SecularProbationAndDeparture) (notInvalidating : ¬ d.constitutionsSetAdditionalValidityImpediment) :
    AdditionalAdmissionImpedimentByCanon721p2 d := fun h => False.elim (notInvalidating h.1)

-- Canon 721 paragraph 3 prescribes a maturity requirement for actual reception;
-- paragraph 1 explicitly addresses validity, unlike paragraph 3.
example (f : SecularInstituteFormation) (received : f.candidateActuallyReceivedToInitialProbation)
    (_invalid : ¬ f.validlyAdmittedToProbation)
    (h : ProbationMaturityByCanon721p3 f) :
    f.candidateHasMaturityNecessaryToLeadProperInstituteLifeRightly := h received

example (f : SecularInstituteFormation) (received : f.candidateActuallyReceivedToInitialProbation)
    (immature : ¬ f.candidateHasMaturityNecessaryToLeadProperInstituteLifeRightly) :
    ¬ ProbationMaturityByCanon721p3 f := fun h => immature (h received)

example (f : SecularInstituteFormation) (notReceived : ¬ f.candidateActuallyReceivedToInitialProbation) :
    ProbationMaturityByCanon721p3 f := fun h => False.elim (notReceived h)

-- Canon 722 paragraph 1 concerns the aims of the initial probation program.
example (d : SecularProbationAndDeparture)
    (vocation : d.initialProbationOrderedTowardBetterUnderstandingOfOwnInstituteSpecificDivineVocation)
    (spirit : d.initialProbationOrderedTowardTrainingInInstituteSpirit)
    (life : d.initialProbationOrderedTowardTrainingInInstituteWayOfLife)
    (candidateUnderstands : Prop) (_notYetUnderstands : ¬ candidateUnderstands) :
    InitialProbationProgramByCanon722p1 d := ⟨vocation, spirit, life⟩

example (d : SecularProbationAndDeparture)
    (noSpirit : ¬ d.initialProbationOrderedTowardTrainingInInstituteSpirit) :
    ¬ InitialProbationProgramByCanon722p1 d := fun h => noSpirit h.2.1

example (d : SecularProbationAndDeparture)
    (noLife : ¬ d.initialProbationOrderedTowardTrainingInInstituteWayOfLife) :
    ¬ InitialProbationProgramByCanon722p1 d := fun h => noLife h.2.2

-- Canon 722 paragraph 2 requires instruction and suitable employed evangelization forms.
example (d : SecularProbationAndDeparture) (h : CandidateFormationByCanon722p2 d) :
    d.candidateTaughtToTurnWholeLifeIntoApostolate ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteCharacter := ⟨h.2.1, h.2.2.2.2⟩

example (d : SecularProbationAndDeparture)
    (noInstruction : ¬ d.candidateTaughtToTurnWholeLifeIntoApostolate) :
    ¬ CandidateFormationByCanon722p2 d := fun h => noInstruction h.2.1

example (d : SecularProbationAndDeparture)
    (_purpose : d.candidateEmploysEvangelizationFormsBetterRespondingToInstitutePurpose)
    (_spirit : d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteSpirit)
    (noCharacter : ¬ d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteCharacter) :
    ¬ CandidateFormationByCanon722p2 d := fun h => noCharacter h.2.2.2.2

-- Canon 722 paragraph 3 distinguishes minimum constitution term and actual
-- time before first sacred bonds, including longer constitutional periods.
example (d : SecularProbationAndDeparture)
    (mode : d.constitutionsDefineInitialProbationMode) (duration : d.constitutionsDefineInitialProbationDuration)
    (prescribed : d.constitutionPrescribedInitialProbationFullYears = 2)
    (completed : d.initialProbationCompletedYearsBeforeFirstSacredBonds = 2)
    (proper : d.constitutionPrescribedProbationDurationCompletedBeforeFirstBonds) :
    ProbationDurationByCanon722p3 d := by
  refine ⟨mode, duration, ?_, fun _ => ⟨?_, proper⟩⟩
  · rw [prescribed]
    decide
  · rw [completed]
    decide

example (d : SecularProbationAndDeparture) (prescribed : d.constitutionPrescribedInitialProbationFullYears = 1) :
    ¬ ProbationDurationByCanon722p3 d := by
  intro h
  have duration := h.2.2.1
  rw [prescribed] at duration
  exact (by decide : ¬ (2 ≤ 1)) duration

example (d : SecularProbationAndDeparture) (bonds : d.firstSacredBondsAssumed)
    (completed : d.initialProbationCompletedYearsBeforeFirstSacredBonds = 1) :
    ¬ ProbationDurationByCanon722p3 d := by
  intro h
  have duration := (h.2.2.2 bonds).1
  rw [completed] at duration
  exact (by decide : ¬ (2 ≤ 1)) duration

example (d : SecularProbationAndDeparture) (bonds : d.firstSacredBondsAssumed)
    (notCompleted : ¬ d.constitutionPrescribedProbationDurationCompletedBeforeFirstBonds) :
    ¬ ProbationDurationByCanon722p3 d := fun h => notCompleted (h.2.2.2 bonds).2

-- Canon 723 paragraph 1 expressly allows the suitable candidate to depart.
example (f : SecularInstituteFormation)
    (departed : f.candidateDepartsFromInstituteAfterProbation)
    (_notBound : ¬ f.candidateAssumesChastityCounselStrengthenedBySacredBond) :
    FirstIncorporationByCanon723p1 f := fun _ => Or.inr departed

example (f : SecularInstituteFormation) (elapsed : f.initialProbationTimeElapsed)
    (suitable : f.candidateJudgedSuitableAfterProbation)
    (noPoverty : ¬ f.candidateAssumesPovertyCounselStrengthenedBySacredBond)
    (notDeparted : ¬ f.candidateDepartsFromInstituteAfterProbation) :
    ¬ FirstIncorporationByCanon723p1 f :=
  fun h => (h ⟨elapsed, suitable⟩).elim (fun bonds => noPoverty bonds.2.1) notDeparted

example (f : SecularInstituteFormation) (notElapsed : ¬ f.initialProbationTimeElapsed) :
    FirstIncorporationByCanon723p1 f :=
  fun h => False.elim (notElapsed h.1)

-- Canon 723 paragraph 2: first incorporation is temporary, constitution-governed,
-- and the prescribed term has a five-full-year inclusive minimum.
example (f : SecularInstituteFormation) (first : f.firstIncorporationOccurs)
    (permanent : ¬ f.firstIncorporationIsTemporary) :
    ¬ MinimumTemporaryIncorporationByCanon723p2 f := fun h => permanent (h first).1

example (f : SecularInstituteFormation) (temporary : f.firstIncorporationIsTemporary)
    (proper : f.firstIncorporationTermAccordingToConstitutions)
    (years : f.firstIncorporationTermFullYears = 5) :
    MinimumTemporaryIncorporationByCanon723p2 f := by
  intro _
  refine ⟨temporary, proper, ?_⟩
  unfold SecularInstituteFormation.temporaryIncorporationAtLeastFiveYears
  rw [years]
  decide

example (f : SecularInstituteFormation) (first : f.firstIncorporationOccurs)
    (years : f.firstIncorporationTermFullYears = 4) :
    ¬ MinimumTemporaryIncorporationByCanon723p2 f := by
  intro h
  have bound := (h first).2.2
  unfold SecularInstituteFormation.temporaryIncorporationAtLeastFiveYears at bound
  rw [years] at bound
  exact (by decide : ¬ (5 ≤ 4)) bound

-- Canon 723 paragraph 3 requires admission after actual expiry and suitable judgment;
-- definitive incorporation preserves temporary regularly renewed bonds.
example (f : SecularInstituteFormation)
    (definitive : f.admittedToDefinitiveIncorporation)
    (temporary : f.definitiveIncorporationUsesTemporaryBonds)
    (renewed : f.definitiveIncorporationTemporaryBondsAlwaysToBeRenewed)
    (_notPerpetual : ¬ f.admittedToPerpetualIncorporation) :
    FurtherIncorporationByCanon723p3 f := ⟨fun _ => Or.inr definitive, fun _ => ⟨temporary, renewed⟩⟩

example (f : SecularInstituteFormation) (elapsed : f.firstTemporaryIncorporationPeriodElapsed)
    (suitable : f.memberJudgedSuitableAfterTemporaryIncorporation)
    (notPerpetual : ¬ f.admittedToPerpetualIncorporation) (notDefinitive : ¬ f.admittedToDefinitiveIncorporation) :
    ¬ FurtherIncorporationByCanon723p3 f :=
  fun h => (h.1 ⟨elapsed, suitable⟩).elim notPerpetual notDefinitive

example (f : SecularInstituteFormation) (definitive : f.admittedToDefinitiveIncorporation)
    (noRenewal : ¬ f.definitiveIncorporationTemporaryBondsAlwaysToBeRenewed) :
    ¬ FurtherIncorporationByCanon723p3 f := fun h => noRenewal (h.2 definitive).2

example (f : SecularInstituteFormation) (_minimum : f.temporaryIncorporationAtLeastFiveYears)
    (notElapsed : ¬ f.firstTemporaryIncorporationPeriodElapsed)
    (notDefinitive : ¬ f.admittedToDefinitiveIncorporation) :
    FurtherIncorporationByCanon723p3 f :=
  ⟨fun h => False.elim (notElapsed h.1), fun h => False.elim (notDefinitive h)⟩

-- Canon 723 paragraph 4 equivalence concerns every specific effect set in constitutions.
example {Effect : Type} (d : DefinitiveSecularIncorporationEffects Effect)
    (h : DefinitiveIncorporationEffectsByCanon723p4 d) (definitive : d.definitiveIncorporation)
    (effect : Effect) (specified : d.constitutionsSpecifyJuridicEffectForEquivalence effect) :
    d.definitiveIncorporationEffectEquivalentToPerpetual effect := h.2 definitive effect specified

example {Effect : Type} (d : DefinitiveSecularIncorporationEffects Effect)
    (specifiedRoute : d.constitutionsProvideForDefinitiveIncorporation)
    (noSpecified : ∀ effect, ¬ d.constitutionsSpecifyJuridicEffectForEquivalence effect) :
    ¬ DefinitiveIncorporationEffectsByCanon723p4 d :=
  fun h => Exists.elim (h.1 (Or.inl specifiedRoute)) (fun e specified => noSpecified e specified)

example {Effect : Type} (d : DefinitiveSecularIncorporationEffects Effect)
    (definitive : d.definitiveIncorporation) (e : Effect)
    (specified : d.constitutionsSpecifyJuridicEffectForEquivalence e)
    (different : ¬ d.definitiveIncorporationEffectEquivalentToPerpetual e) :
    ¬ DefinitiveIncorporationEffectsByCanon723p4 d :=
  fun h => different (h.2 definitive e specified)

example : DefinitiveIncorporationEffectsByCanon723p4
    { constitutionsProvideForDefinitiveIncorporation := True
      definitiveIncorporation := True
      constitutionsSpecifyJuridicEffectForEquivalence := fun effect : Bool => effect = true
      definitiveIncorporationEffectEquivalentToPerpetual := fun effect : Bool => effect = true } := by
  refine ⟨fun _ => ⟨true, rfl⟩, ?_⟩
  intro _ _ specified
  exact specified

example {Effect : Type} (d : DefinitiveSecularIncorporationEffects Effect)
    (noRoute : ¬ d.constitutionsProvideForDefinitiveIncorporation)
    (notDefinitive : ¬ d.definitiveIncorporation) :
    DefinitiveIncorporationEffectsByCanon723p4 d :=
  ⟨fun h => False.elim (h.elim noRoute notDefinitive), fun h => False.elim (notDefinitive h)⟩

-- Canon 724 paragraph 1 requires continued ongoing formation under constitutions.
example (d : SecularProbationAndDeparture) (first : d.firstSacredBondsAssumed)
    (h : ContinuingSecularFormationByCanon724p1 d) :
    d.formationContinuesWithoutInterruptionAfterFirstBonds ∧
    d.formationAfterFirstBondsAccordingToConstitutions := h first

example (d : SecularProbationAndDeparture) (first : d.firstSacredBondsAssumed)
    (_continued : d.formationContinuesWithoutInterruptionAfterFirstBonds)
    (notProper : ¬ d.formationAfterFirstBondsAccordingToConstitutions) :
    ¬ ContinuingSecularFormationByCanon724p1 d := fun h => notProper (h first).2

example (d : SecularProbationAndDeparture) (beforeFirst : ¬ d.firstSacredBondsAssumed) :
    ContinuingSecularFormationByCanon724p1 d := fun h => False.elim (beforeFirst h)

-- Canon 724 paragraph 2: parity of progression and serious moderator care are distinct.
example (d : SecularProbationAndDeparture) (member : d.formationSubjectIsSecularInstituteMember)
    (h : IntegralSecularFormationByCanon724p2 d) :
    d.memberFormedInDivineThings ∧ d.memberFormedInHumanThings ∧
    d.divineAndHumanFormationProceedConcurrently ∧
    d.instituteModeratorsTakeSeriousCareOfMembersContinuingSpiritualFormation := h member

example (d : SecularProbationAndDeparture) (member : d.formationSubjectIsSecularInstituteMember)
    (_divine : d.memberFormedInDivineThings) (_human : d.memberFormedInHumanThings)
    (notConcurrent : ¬ d.divineAndHumanFormationProceedConcurrently) :
    ¬ IntegralSecularFormationByCanon724p2 d := fun h => notConcurrent (h member).2.2.1

example (d : SecularProbationAndDeparture) (member : d.formationSubjectIsSecularInstituteMember)
    (noCare : ¬ d.instituteModeratorsTakeSeriousCareOfMembersContinuingSpiritualFormation) :
    ¬ IntegralSecularFormationByCanon724p2 d := fun h => noCare (h member).2.2.2

example (d : SecularProbationAndDeparture) (outside : ¬ d.formationSubjectIsSecularInstituteMember) :
    IntegralSecularFormationByCanon724p2 d := fun h => False.elim (outside h)

-- Retrospective review of canon 665 paragraph 1: a lengthy absence from
-- the assigned house remains an absence even if spent within another institute house.
example (r : ReligiousCommonLife) (member : r.member)
    (lengthy : r.lengthyAbsenceFromAssignedOwnHouse)
    (residesInAnotherInstituteHouse : Prop) (_atAnotherHouse : residesInAnotherInstituteHouse)
    (_ordinaryPermission : r.permissionOfOwnSuperiorForAbsence)
    (missingCouncil : ¬ r.consentOfMajorSuperiorsOwnCouncil) :
    ¬ CommonResidenceByCanon665p1 r :=
  fun h => missingCouncil ((h member).2.2.2 lengthy).2.2.2.2.1

example (r : ReligiousCommonLife) (member : r.member)
    (lengthy : r.lengthyAbsenceFromAssignedOwnHouse)
    (residesInAnotherInstituteHouse : Prop) (_another : residesInAnotherInstituteHouse)
    (year : r.proposedLengthyAbsenceCompletedYears = 1)
    (residual : r.proposedLengthyAbsenceHasResidualTime)
    (notIllness : ¬ r.lengthyAbsenceForCaringForIllHealth)
    (notStudy : ¬ r.lengthyAbsenceForStudies)
    (notApostolate : ¬ r.lengthyAbsenceForInstituteNamedApostolate) :
    ¬ CommonResidenceByCanon665p1 r := by
  intro h
  have cap := ((h member).2.2.2 lengthy).2.2.2.2.2.2
  rcases cap with before | exactYear | illness | study | apostolate
  · rw [year] at before
    exact (by decide : ¬ (1 < 1)) before
  · exact exactYear.2 residual
  · exact notIllness illness
  · exact notStudy study
  · exact notApostolate apostolate

-- A legitimately reassigned house is the new own house; the prior house
-- is not the operative assigned house in this residence case.
example (r : ReligiousCommonLife) (atOwn : r.livesInOwnHouse)
    (common : r.observesCommonLifeInOwnHouse) (notAbsent : ¬ r.absentFromOwnHouse)
    (notLengthy : ¬ r.lengthyAbsenceFromAssignedOwnHouse)
    (_noMajorGrant : ¬ r.lengthyAbsencePermissionActuallyGranted) :
    CommonResidenceByCanon665p1 r :=
  fun _ => ⟨Or.inl atOwn, fun _ => common, fun h => False.elim (notAbsent h),
    fun h => False.elim (notLengthy h)⟩

example (r : ReligiousCommonLife) (member : r.member)
    (lengthyProposed : r.lengthyAbsenceProposedFromAssignedOwnHouse)
    (major : r.lengthyAbsenceGrantorIsMajorSuperior) (council : r.consentOfMajorSuperiorsOwnCouncil)
    (justCause : r.justCauseForLengthyAbsence) (study : r.lengthyAbsenceForStudies)
    (grant : r.lengthyAbsencePermissionActuallyGranted)
    (anotherHouse : Prop) (_atAnotherHouse : anotherHouse) (_noOrdinaryPermission : ¬ r.permissionOfOwnSuperiorForAbsence)
    (notOwn : ¬ r.livesInOwnHouse) : CommonResidenceByCanon665p1 r := by
  have authority : LongAbsenceAuthorizationByCanon665p1 r :=
    ⟨member, lengthyProposed, major, council, justCause, Or.inr (Or.inr (Or.inr (Or.inl study)))⟩
  have authorized : OwnHouseAbsenceAuthorizedByCanon665p1 r := Or.inr ⟨grant, authority⟩
  exact fun _ => ⟨Or.inr authorized, fun own => False.elim (notOwn own), fun _ => authorized, fun _ => ⟨grant, authority⟩⟩

example (r : ReligiousCommonLife) (ordinary : r.permissionOfOwnSuperiorForAbsence)
    (notOwn : ¬ r.livesInOwnHouse) (notLengthy : ¬ r.lengthyAbsenceFromAssignedOwnHouse) :
    CommonResidenceByCanon665p1 r :=
  fun _ => ⟨Or.inr (Or.inl ordinary), fun own => False.elim (notOwn own), fun _ => Or.inl ordinary,
    fun h => False.elim (notLengthy h)⟩

-- Canon 725 associates other faithful by a constitution-defined bond,
-- with the faculty distinct from actual association.
example (d : SecularProbationAndDeparture)
    (faithful : d.proposedAssociateIsOtherChristianFaithful)
    (bond : d.proposedAssociationBondDeterminedInConstitutions)
    (_notAssociated : ¬ d.actualAssociationUnderCanon725Occurs) :
    SecularInstituteAssociationAuthorizedByCanon725 d := ⟨faithful, bond⟩

example (d : SecularProbationAndDeparture) (associated : d.actualAssociationUnderCanon725Occurs)
    (noBond : ¬ d.proposedAssociationBondDeterminedInConstitutions) :
    ¬ SecularInstituteAssociationByCanon725 d := fun h => noBond (h associated).1.2

example (d : SecularProbationAndDeparture) (associated : d.actualAssociationUnderCanon725Occurs)
    (noMission : ¬ d.associatesParticipateInInstituteMission) :
    ¬ SecularInstituteAssociationByCanon725 d := fun h => noMission (h associated).2.2.2

example (d : SecularProbationAndDeparture) (notAssociated : ¬ d.actualAssociationUnderCanon725Occurs) :
    SecularInstituteAssociationByCanon725 d := fun h => False.elim (notAssociated h)

-- Canon 726 paragraph 1 affords freedom to leave and a distinct conditioned power to exclude;
-- neither is necessarily exercised.
example (d : SecularProbationAndDeparture) (free : d.memberFreeToLeaveAtExpiry)
    (notExcluded : ¬ d.exclusionFromSacredBondRenewalUnderCanon726p1Occurs) :
    EndTemporaryIncorporationByCanon726p1 d :=
  ⟨fun _ => free, fun h => False.elim (notExcluded h)⟩

example (d : SecularProbationAndDeparture) (expired : d.temporaryIncorporationPeriodExpired)
    (major : d.exclusionActorIsMajorModerator) (heard : d.majorModeratorsOwnCouncilHeardBeforeExclusion)
    (cause : d.justCauseForExclusion) (_notExcluded : ¬ d.exclusionFromSacredBondRenewalUnderCanon726p1Occurs) :
    ExclusionFromBondRenewalAuthorizedByCanon726p1 d := ⟨expired, major, heard, cause⟩

example (d : SecularProbationAndDeparture) (excluded : d.exclusionFromSacredBondRenewalUnderCanon726p1Occurs)
    (notExpired : ¬ d.temporaryIncorporationPeriodExpired) :
    ¬ EndTemporaryIncorporationByCanon726p1 d := fun h => notExpired (h.2 excluded).1

example (d : SecularProbationAndDeparture) (excluded : d.exclusionFromSacredBondRenewalUnderCanon726p1Occurs)
    (notHeard : ¬ d.majorModeratorsOwnCouncilHeardBeforeExclusion) :
    ¬ EndTemporaryIncorporationByCanon726p1 d := fun h => notHeard (h.2 excluded).2.2.1

-- Canon 726 paragraph 2 provides a grave-cause indult faculty, not compelled grant.
example (d : SecularProbationAndDeparture)
    (temporary : d.memberTemporarilyIncorporated) (petition : d.memberFreelyPetitionsDepartureIndult)
    (grave : d.graveCauseForDeparture) (supreme : d.departureIndultGrantorIsSupremeModerator)
    (consent : d.supremeModeratorsOwnCouncilConsentsToDepartureIndult)
    (_notGranted : ¬ d.temporaryDepartureIndultGrantedUnderCanon726p2) :
    TemporaryDepartureIndultAuthorizedByCanon726p2 d := ⟨temporary, petition, grave, supreme, consent⟩

example (d : SecularProbationAndDeparture) (granted : d.temporaryDepartureIndultGrantedUnderCanon726p2)
    (notTemporary : ¬ d.memberTemporarilyIncorporated) : ¬ TemporaryDepartureIndultByCanon726p2 d :=
  fun h => notTemporary (h granted).1

example (d : SecularProbationAndDeparture) (granted : d.temporaryDepartureIndultGrantedUnderCanon726p2)
    (notGrave : ¬ d.graveCauseForDeparture) : ¬ TemporaryDepartureIndultByCanon726p2 d :=
  fun h => notGrave (h granted).2.2.1

example (d : SecularProbationAndDeparture) (notGranted : ¬ d.temporaryDepartureIndultGrantedUnderCanon726p2)
    (_petition : d.memberFreelyPetitionsDepartureIndult) (_grave : d.graveCauseForDeparture) :
    TemporaryDepartureIndultByCanon726p2 d := fun h => False.elim (notGranted h)

-- Canon 727 paragraph 1: both routes require serious deliberation; the
-- non-pontifical episcopal route is additional and constitution-dependent.
example (d : SecularProbationAndDeparture) (serious : d.departureSeriouslyConsideredBeforeLord)
    (apostolic : d.apostolicSeeDepartureIndultSoughtThroughSupremeModerator)
    (noBishop : ¬ d.departureIndultSoughtFromDiocesanBishop) :
    PerpetualSecularDepartureByCanon727p1 d :=
  ⟨fun _ => ⟨serious, Or.inl apostolic⟩, fun h => False.elim (noBishop h.2)⟩

example (d : SecularProbationAndDeparture) (serious : d.departureSeriouslyConsideredBeforeLord)
    (bishop : d.departureIndultSoughtFromDiocesanBishop)
    (notPontifical : ¬ d.instituteOfPontificalRight)
    (constitution : d.diocesanBishopAuthorityDefinedByConstitutions) :
    PerpetualSecularDepartureByCanon727p1 d :=
  ⟨fun wishes => ⟨serious, Or.inr ⟨bishop, wishes, notPontifical, constitution⟩⟩,
    fun h => ⟨h.1, notPontifical, constitution⟩⟩

example (d : SecularProbationAndDeparture) (wishes : d.perpetuallyIncorporatedMemberWishesToDepart)
    (notSerious : ¬ d.departureSeriouslyConsideredBeforeLord) :
    ¬ PerpetualSecularDepartureByCanon727p1 d := fun h => notSerious (h.1 wishes).1

example (d : SecularProbationAndDeparture) (wishes : d.perpetuallyIncorporatedMemberWishesToDepart)
    (bishop : d.departureIndultSoughtFromDiocesanBishop) (pontifical : d.instituteOfPontificalRight) :
    ¬ PerpetualSecularDepartureByCanon727p1 d := fun h => ((h.2 ⟨wishes, bishop⟩).2.1) pontifical

example (d : SecularProbationAndDeparture) (wishes : d.perpetuallyIncorporatedMemberWishesToDepart)
    (bishop : d.departureIndultSoughtFromDiocesanBishop)
    (noConstitution : ¬ d.diocesanBishopAuthorityDefinedByConstitutions) :
    ¬ PerpetualSecularDepartureByCanon727p1 d := fun h => noConstitution (h.2 ⟨wishes, bishop⟩).2.2

example (d : SecularProbationAndDeparture) (notWishes : ¬ d.perpetuallyIncorporatedMemberWishesToDepart) :
    PerpetualSecularDepartureByCanon727p1 d :=
  ⟨fun h => False.elim (notWishes h), fun h => False.elim (notWishes h.1)⟩

-- Canon 727 paragraph 2 applies both conditions of canon 693 to
-- the same institute-incardinated cleric's departure.
example (d : SecularProbationAndDeparture)
    (cleric : d.canon693DepartureCase.memberIsCleric)
    (grantRule : ClericDepartureByCanon693 d.canon693DepartureCase)
    (experimentRule : AdExperimentumIncardinationByCanon693 d.canon693DepartureCase)
    (sameGrant : d.legitimateDepartureIndultGranted → d.canon693DepartureCase.indultGranted) :
    ClericalDepartureCrossReferenceByCanon727p2 d := fun _ => ⟨cleric, grantRule, experimentRule, sameGrant⟩

example (d : SecularProbationAndDeparture)
    (cleric : d.instituteIncardinatedCleric) (grant : d.canon693DepartureCase.indultGranted)
    (noIncardination : ¬ d.canon693DepartureCase.bishopFoundBeforeGrantWhoIncardinatesMemberInHisDiocese)
    (noExperiment : ¬ d.canon693DepartureCase.bishopFoundBeforeGrantWhoReceivesMemberAdExperimentum) :
    ¬ ClericalDepartureCrossReferenceByCanon727p2 d := by
  intro h
  rcases (h cleric).2.1 ⟨(h cleric).1, grant⟩ with incardination | experiment
  · exact noIncardination incardination
  · exact noExperiment experiment

example (d : SecularProbationAndDeparture)
    (cleric : d.instituteIncardinatedCleric)
    (received : d.canon693DepartureCase.bishopReceivesMemberAdExperimentum)
    (fiveYears : 5 ≤ d.canon693DepartureCase.experimentCompletedYears)
    (notRefused : ¬ d.canon693DepartureCase.receivingBishopRefusedMemberByEndOfFiveYears)
    (h : ClericalDepartureCrossReferenceByCanon727p2 d) :
    d.canon693DepartureCase.incardinatedByOperationOfLawInReceivingBishopsDioceseAtFiveYearMark :=
  (h cleric).2.2.1 ⟨(h cleric).1, received, fiveYears, notRefused⟩

example (d : SecularProbationAndDeparture) (notCleric : ¬ d.instituteIncardinatedCleric) :
    ClericalDepartureCrossReferenceByCanon727p2 d := fun h => False.elim (notCleric h)


example (d : SecularProbationAndDeparture)
    (cleric : d.instituteIncardinatedCleric) (legitimateGrant : d.legitimateDepartureIndultGranted)
    (noGrant : ¬ d.canon693DepartureCase.indultGranted) :
    ¬ ClericalDepartureCrossReferenceByCanon727p2 d :=
  fun h => noGrant ((h cleric).2.2.2 legitimateGrant)

-- Canon 728: the cessation resulting from legitimate grant covers every
-- incorporation bond, right and obligation, with no unrelated right affected.
example (d : SecularProbationAndDeparture)
    (bonds : ∀ item, d.bondOfIncorporation item → d.departureItemCeases item)
    (rights : ∀ item, d.rightArisesFromIncorporation item → d.departureItemCeases item)
    (obligations : ∀ item, d.obligationArisesFromIncorporation item → d.departureItemCeases item) :
    LegitimateDepartureEffectsByCanon728 d := fun _ => ⟨bonds, rights, obligations⟩

example (d : SecularProbationAndDeparture) (item : d.departureItem)
    (grant : d.legitimateDepartureIndultGranted) (bond : d.bondOfIncorporation item)
    (retained : ¬ d.departureItemCeases item) : ¬ LegitimateDepartureEffectsByCanon728 d :=
  fun h => retained ((h grant).1 item bond)

example (d : SecularProbationAndDeparture) (item : d.departureItem)
    (grant : d.legitimateDepartureIndultGranted) (right : d.rightArisesFromIncorporation item)
    (retained : ¬ d.departureItemCeases item) : ¬ LegitimateDepartureEffectsByCanon728 d :=
  fun h => retained ((h grant).2.1 item right)

example (d : SecularProbationAndDeparture) (item : d.departureItem)
    (grant : d.legitimateDepartureIndultGranted) (obligation : d.obligationArisesFromIncorporation item)
    (retained : ¬ d.departureItemCeases item) : ¬ LegitimateDepartureEffectsByCanon728 d :=
  fun h => retained ((h grant).2.2 item obligation)

example (d : SecularProbationAndDeparture) (notGrant : ¬ d.legitimateDepartureIndultGranted) :
    LegitimateDepartureEffectsByCanon728 d := fun h => False.elim (notGrant h)

example (d : SecularProbationAndDeparture) (item : d.departureItem)
    (externalBond : ¬ d.bondOfIncorporation item)
    (externalRight : ¬ d.rightArisesFromIncorporation item)
    (externalObligation : ¬ d.obligationArisesFromIncorporation item)
    (othersCease : ∀ other, other ≠ item → d.departureItemCeases other) :
    LegitimateDepartureEffectsByCanon728 d := by
  refine fun _ => ⟨?_, ?_, ?_⟩
  · intro other bond
    exact othersCease other (fun eq => externalBond (eq ▸ bond))
  · intro other right
    exact othersCease other (fun eq => externalRight (eq ▸ right))
  · intro other obligation
    exact othersCease other (fun eq => externalObligation (eq ▸ obligation))

-- Canon 729 2019 witness: secular-institute dismissal does not
-- automatically incorporate canon 694 paragraph 1 item 3.
example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (defection : c.automaticDismissalCase.notoriouslyDefectedFromCatholicFaith) :
    C729SecularDismissalRoute c := Or.inl (Or.inl defection)

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (_absence : C694AbsenceGround c.automaticDismissalCase)
    (notDefection : ¬ c.automaticDismissalCase.notoriouslyDefectedFromCatholicFaith)
    (notMarriage : ¬ C694MarriageGround c.automaticDismissalCase)
    (noPenal : ¬ C695MandatoryDismissal c.penalDismissalCase)
    (noOther : ¬ ∃ cause, C729OtherCause c cause) : ¬ C729SecularDismissalRoute c := by
  intro h
  rcases h with (defection | marriage) | (penal | other)
  · exact notDefection defection
  · exact notMarriage marriage
  · exact noPenal penal.1
  · exact noOther other

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) (constitutions : c.constitutionDeterminesOtherDismissalCauses)
    (stipulated : c.otherCauseStipulatedInConstitutions cause)
    (grave : c.otherCauseProportionatelyGrave cause) (external : c.otherCauseExternal cause)
    (imputable : c.otherCauseImputable cause) (proven : c.otherCauseJuridicallyProven cause)
    (procedure : c.procedure697to700ObservedForOtherCause cause) :
    C729SecularDismissalRoute c :=
  Or.inr (Or.inr ⟨cause, constitutions, stipulated, grave, external, imputable, proven, procedure⟩)

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) (notGrave : ¬ c.otherCauseProportionatelyGrave cause) :
    ¬ C729OtherCause c cause := fun h => notGrave h.2.2.1

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) (notExternal : ¬ c.otherCauseExternal cause) :
    ¬ C729OtherCause c cause := fun h => notExternal h.2.2.2.1

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) (notImputable : ¬ c.otherCauseImputable cause) :
    ¬ C729OtherCause c cause := fun h => notImputable h.2.2.2.2.1

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) (notProven : ¬ c.otherCauseJuridicallyProven cause) :
    ¬ C729OtherCause c cause := fun h => notProven h.2.2.2.2.2.1

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) (notProcedure : ¬ c.procedure697to700ObservedForOtherCause cause) :
    ¬ C729OtherCause c cause := fun h => notProcedure h.2.2.2.2.2.2

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (h : C729SecularDismissalRules c) (member : c.memberOfSecularInstitute)
    (dismissed : c.dismissalEffectCase.memberLegitimatelyDismissed)
    (bar : C701OrderExerciseBarCondition c.dismissalEffectCase) :
    ¬ c.dismissalEffectCase.memberCanExerciseSacredOrders := ((h member).2.2.2 dismissed).2.2.2 bar

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (member : c.memberOfSecularInstitute)
    (noAdditionalCauseDutyPerformance : ¬ c.constitutionDeterminesOtherDismissalCauses) :
    ¬ C729AdditionalConstitutionalDuty c := fun h => noAdditionalCauseDutyPerformance (h member)

-- The pinned archive c729 repeats the post-2019 restriction, and a penal
-- ground without the required process does not establish a legitimate route.
example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (penal : C695MandatoryDismissal c.penalDismissalCase)
    (completed : c.canon695DismissalProcedureCompleted) :
    C729SecularDismissalRoute c := Or.inr (Or.inl ⟨penal, completed⟩)

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (_penal : C695MandatoryDismissal c.penalDismissalCase)
    (incomplete : ¬ c.canon695DismissalProcedureCompleted)
    (noAutomatic : ¬ C729FirstTwoAutomaticGrounds c.automaticDismissalCase)
    (noOther : ¬ ∃ cause, C729OtherCause c cause) :
    ¬ C729SecularDismissalRoute c := by
  intro h
  rcases h with automatic | (penal | other)
  · exact noAutomatic automatic
  · exact incomplete penal.2
  · exact noOther other

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (notMember : ¬ c.memberOfSecularInstitute) : C729SecularDismissalRules c :=
  fun h => False.elim (notMember h)

-- Canon 730: map exact temporal and authority obligations of secular transfer,
-- and limit the See route to the specified source/destination pairs.
example (d : SecularProbationAndDeparture) (transfer : d.secularTransferOccurs)
    (origin : d.transferOriginForm = .secularInstitute)
    (destination : d.transferDestinationForm = .societyOfApostolicLife)
    (h : SecularTransferByCanon730 d) :
    d.apostolicSeeTransferPermission ∧ d.apostolicSeeMandatesObserved :=
  h.2 ⟨transfer, Or.inl ⟨origin, Or.inr destination⟩⟩

example (d : SecularProbationAndDeparture) (transfer : d.secularTransferOccurs)
    (origin : d.transferOriginForm = .religiousInstitute)
    (destination : d.transferDestinationForm = .secularInstitute)
    (noPermission : ¬ d.apostolicSeeTransferPermission) :
    ¬ SecularTransferByCanon730 d :=
  fun h => noPermission (h.2 ⟨transfer, Or.inr ⟨Or.inl origin, destination⟩⟩).1

example (d : SecularProbationAndDeparture)
    (origin : d.transferOriginForm = .religiousInstitute)
    (destination : d.transferDestinationForm = .societyOfApostolicLife) :
    ¬ SecularCrossFormTransferScopeByCanon730 d := by
  intro h
  rcases h with h | h
  · rw [origin] at h
    exact CanonicalInstituteForm.noConfusion h.1
  · rw [destination] at h
    exact CanonicalInstituteForm.noConfusion h.2

example (d : SecularProbationAndDeparture) (transfer : d.secularTransferOccurs)
    (scope : SecularToSecularTransferScopeByCanon730 d)
    (perpetual : d.transferMemberPerpetuallyIncorporatedAtOrigin)
    (noConsent : ¬ d.adaptedTransferCase.receivingSupremeModeratorsOwnCouncilConsents) :
    ¬ SecularTransferByCanon730 d := fun h => noConsent ((h.1 ⟨transfer, scope⟩).1 (Or.inl perpetual)).2.2.2

example (d : SecularProbationAndDeparture) (transfer : d.secularTransferOccurs)
    (scope : SecularToSecularTransferScopeByCanon730 d)
    (admitted : d.admittedToPerpetualIncorporationInReceiving)
    (tooShort : d.adaptedTransferCase.probationCompletedYears < 3) :
    ¬ SecularTransferByCanon730 d := fun h => (Nat.not_le_of_gt tooShort) ((h.1 ⟨transfer, scope⟩).2.1 admitted).2

example (d : SecularProbationAndDeparture) (transfer : d.secularTransferOccurs)
    (scope : SecularToSecularTransferScopeByCanon730 d)
    (h : SecularTransferByCanon730 d) (notIncorporated : ¬ d.newIncorporationOccurs) :
    d.originSacredBondsRemainBeforeNewIncorporation :=
  ((h.1 ⟨transfer, scope⟩).2.2.2.2.2.2.1 notIncorporated).1

example (d : SecularProbationAndDeparture) (notTransfer : ¬ d.secularTransferOccurs) :
    SecularTransferByCanon730 d :=
  ⟨fun h => False.elim (notTransfer h.1), fun h => False.elim (notTransfer h.1)⟩


example (d : SecularProbationAndDeparture) (transfer : d.secularTransferOccurs)
    (scope : SecularToSecularTransferScopeByCanon730 d)
    (definitive : d.transferMemberDefinitiveIncorporationEquivalentForThisEffectByCanon723p4)
    (noConsent : ¬ d.adaptedTransferCase.receivingSupremeModeratorsOwnCouncilConsents) :
    ¬ SecularTransferByCanon730 d :=
  fun h => noConsent ((h.1 ⟨transfer, scope⟩).1 (Or.inr definitive)).2.2.2

-- Canon 731 paragraph 1 characterizes a society in all the distinct
-- respects stated, including proper apostolic end and perfection of charity.
example (s : SocietyOfApostolicLife)
    (resemblance : s.societyResemblesInstitutesOfConsecratedLife)
    (noVows : s.withoutReligiousVows) (purpose : s.pursuesApostolicPurposeProperToSociety)
    (common : s.fraternalLifeInCommonAccordingToSocietysProperWay)
    (charity : s.strivesForPerfectionOfCharityThroughObservanceOfConstitutions) :
    SocietyCharacterByCanon731 s := ⟨resemblance, noVows, purpose, common, charity⟩

example (s : SocietyOfApostolicLife)
    (notCharity : ¬ s.strivesForPerfectionOfCharityThroughObservanceOfConstitutions) :
    ¬ SocietyCharacterByCanon731 s := fun h => notCharity h.2.2.2.2

example (s : SocietyOfApostolicLife)
    (notOwnCommonLife : ¬ s.fraternalLifeInCommonAccordingToSocietysProperWay) :
    ¬ SocietyCharacterByCanon731 s := fun h => notOwnCommonLife h.2.2.2.1

example (s : SocietyOfApostolicLife)
    (noVows : s.withoutReligiousVows) (_otherBond : s.constitutionsMaySpecifyOtherBond)
    (resemblance : s.societyResemblesInstitutesOfConsecratedLife)
    (purpose : s.pursuesApostolicPurposeProperToSociety)
    (common : s.fraternalLifeInCommonAccordingToSocietysProperWay)
    (charity : s.strivesForPerfectionOfCharityThroughObservanceOfConstitutions) :
    SocietyCharacterByCanon731 s := ⟨resemblance, noVows, purpose, common, charity⟩

-- Canon 731 paragraph 2 identifies the special society class by
-- its constitution-defined evangelical-counsel bond, without a duplicate flag.
example (s : SocietyMemberAndGovernance)
    (assumed : s.memberAssumesEvangelicalCounselsByConstitutionalBond) :
    SocietyCounselBondByCanon731p2 s := fun _ => assumed

example (s : SocietyMemberAndGovernance)
    (counselSociety : s.societyConstitutionsDefineEvangelicalCounselBond)
    (member : s.societyCase.memberBelongsToThisSociety)
    (notAssumed : ¬ s.memberAssumesEvangelicalCounselsByConstitutionalBond) :
    ¬ SocietyCounselBondByCanon731p2 s := fun h => notAssumed (h ⟨counselSociety, member⟩)

example (s : SocietyMemberAndGovernance)
    (notCounselSociety : ¬ s.societyConstitutionsDefineEvangelicalCounselBond) :
    SocietyCounselBondByCanon731p2 s := fun h => False.elim (notCounselSociety h.1)

example (s : SocietyMemberAndGovernance)
    (notMember : ¬ s.societyCase.memberBelongsToThisSociety) :
    SocietyCounselBondByCanon731p2 s := fun h => False.elim (notMember h.2)

-- Canon 732: precise canon ranges and nature preservation, with conditional
-- application of the additional five norms only in the subclass of 731 p2.
example (s : SocietyMemberAndGovernance) (h : ConsecratedLifeNormsByCanon732 s) :
    s.consecratedLifeCanonAppliesToSociety 606 ∧ s.societyNaturePreservedInApplication 606 :=
  h.1 606 (Or.inr rfl)

example (s : SocietyMemberAndGovernance) (h : ConsecratedLifeNormsByCanon732 s) :
    s.consecratedLifeCanonAppliesToSociety 578 ∧ s.societyNaturePreservedInApplication 578 :=
  h.1 578 (Or.inl ⟨by decide, by decide⟩)

example (s : SocietyMemberAndGovernance)
    (notNature : ¬ s.societyNaturePreservedInApplication 597) :
    ¬ ConsecratedLifeNormsByCanon732 s :=
  fun h => notNature (h.1 597 (Or.inl ⟨by decide, by decide⟩)).2

example (s : SocietyMemberAndGovernance) (counsel : s.societyConstitutionsDefineEvangelicalCounselBond)
    (missing : ¬ s.consecratedLifeCanonAppliesToSociety 602) :
    ¬ ConsecratedLifeNormsByCanon732 s := fun h => missing (h.2 counsel 602 ⟨by decide, by decide⟩)

example (s : SocietyMemberAndGovernance)
    (ordinary : ∀ canon, Canon732OrdinarilyReferencedNorm canon →
      s.consecratedLifeCanonAppliesToSociety canon ∧ s.societyNaturePreservedInApplication canon)
    (notCounsel : ¬ s.societyConstitutionsDefineEvangelicalCounselBond)
    (_notAdditional : ¬ s.consecratedLifeCanonAppliesToSociety 598) :
    ConsecratedLifeNormsByCanon732 s := ⟨ordinary, fun h => False.elim (notCounsel h)⟩

example : ¬ Canon732OrdinarilyReferencedNorm 598 := by unfold Canon732OrdinarilyReferencedNorm; decide
example : ¬ Canon732OrdinarilyReferencedNorm 605 := by unfold Canon732OrdinarilyReferencedNorm; decide
example : ¬ Canon732CounselSocietyReferencedNorm 603 := by unfold Canon732CounselSocietyReferencedNorm; decide

-- Canon 733 paragraph 1: competent authority and prior written consent
-- qualify actual erection/establishment; suppression consultation is separate.
example (s : SocietyOfApostolicLife) (competent : s.competentSocietyAuthority)
    (consent : s.diocesanBishopPriorWrittenConsent) (consulted : s.diocesanBishopConsultedAboutSuppression) :
    SocietyHouseByCanon733p1 s := ⟨fun _ => ⟨competent, consent⟩, fun _ => consulted⟩

example (s : SocietyOfApostolicLife) (erected : s.houseErected)
    (missingConsent : ¬ s.diocesanBishopPriorWrittenConsent) :
    ¬ SocietyHouseByCanon733p1 s := fun h => missingConsent (h.1 (Or.inl erected)).2

example (s : SocietyOfApostolicLife) (community : s.localCommunityEstablished)
    (notCompetent : ¬ s.competentSocietyAuthority) :
    ¬ SocietyHouseByCanon733p1 s := fun h => notCompetent (h.1 (Or.inr community)).1

example (s : SocietyOfApostolicLife) (suppression : s.suppressionOfHouseOrLocalCommunityUnderConsideration)
    (notConsulted : ¬ s.diocesanBishopConsultedAboutSuppression) :
    ¬ SocietyHouseByCanon733p1 s := fun h => notConsulted (h.2 suppression)

example (s : SocietyOfApostolicLife) (notHouse : ¬ s.houseErected)
    (notCommunity : ¬ s.localCommunityEstablished)
    (notSuppression : ¬ s.suppressionOfHouseOrLocalCommunityUnderConsideration)
    (_authority : SocietyHouseErectionAuthorizedByCanon733p1 s) :
    SocietyHouseByCanon733p1 s := by
  refine ⟨?_, fun h => False.elim (notSuppression h)⟩
  intro h
  rcases h with house | community
  · exact False.elim (notHouse house)
  · exact False.elim (notCommunity community)

-- Canon 733 paragraph 2: the consent entails an oratory right with
-- Eucharistic use, without compelling exercise of the right or immediate acts.
example (s : SocietyMemberAndGovernance) (oratory : s.rightToHaveAtLeastOratoryInThatHouse)
    (celebration : s.rightIncludesOratoryForEucharisticCelebration)
    (reservation : s.rightIncludesOratoryForEucharisticReservation)
    (notEstablished : ¬ s.oratoryActuallyEstablishedInThatHouse) :
    SocietyOratoryRightByCanon733p2 s :=
  fun _ => ⟨oratory, celebration, reservation, fun h => False.elim (notEstablished h)⟩

example (s : SocietyMemberAndGovernance) (consent : s.societyCase.diocesanBishopPriorWrittenConsent)
    (noRight : ¬ s.rightToHaveAtLeastOratoryInThatHouse) :
    ¬ SocietyOratoryRightByCanon733p2 s := fun h => noRight (h consent).1

example (s : SocietyMemberAndGovernance) (consent : s.societyCase.diocesanBishopPriorWrittenConsent)
    (noReservation : ¬ s.rightIncludesOratoryForEucharisticReservation) :
    ¬ SocietyOratoryRightByCanon733p2 s := fun h => noReservation (h consent).2.2.1

example (s : SocietyMemberAndGovernance) (consent : s.societyCase.diocesanBishopPriorWrittenConsent)
    (established : s.oratoryActuallyEstablishedInThatHouse)
    (notPrescribed : ¬ s.eucharisticCelebrationPrescribedForThatOratory) :
    ¬ SocietyOratoryRightByCanon733p2 s := fun h => notPrescribed ((h consent).2.2.2 established).1

example (s : SocietyMemberAndGovernance)
    (noConsent : ¬ s.societyCase.diocesanBishopPriorWrittenConsent) :
    SocietyOratoryRightByCanon733p2 s := fun h => False.elim (noConsent h)

-- Canon 734: constitutional governance observes each exact referenced
-- canon in its application according to the particular society's nature.
example (s : SocietyMemberAndGovernance) (constitutions : s.governanceByConstitutions)
    (observance : ∀ canon, Canon734GovernanceReferencedNorm canon →
      s.governanceCanonObservedAccordingToSocietyNature canon) :
    SocietyGovernanceByCanon734 s := ⟨constitutions, observance⟩

example (s : SocietyMemberAndGovernance) (h : SocietyGovernanceByCanon734 s) :
    s.governanceCanonObservedAccordingToSocietyNature 617 := h.2 617 ⟨by decide, by decide⟩

example (s : SocietyMemberAndGovernance)
    (missing : ¬ s.governanceCanonObservedAccordingToSocietyNature 633) :
    ¬ SocietyGovernanceByCanon734 s := fun h => missing (h.2 633 ⟨by decide, by decide⟩)

example (s : SocietyMemberAndGovernance) (notConstitutional : ¬ s.governanceByConstitutions) :
    ¬ SocietyGovernanceByCanon734 s := fun h => notConstitutional h.1

example : ¬ Canon734GovernanceReferencedNorm 616 := by unfold Canon734GovernanceReferencedNorm; decide
example : ¬ Canon734GovernanceReferencedNorm 634 := by unfold Canon734GovernanceReferencedNorm; decide


-- Canon 735 paragraph 1 covers all four determinations by the proper law
-- of the very society, with both existing entry points sharing the same rule.
example (s : SocietyMemberAndGovernance)
    (admission : s.societyCase.societysProperLawDeterminesAdmission)
    (probation : s.societyCase.societysProperLawDeterminesProbation)
    (incorporation : s.societyCase.societysProperLawDeterminesIncorporation)
    (formation : s.societyCase.societysProperLawDeterminesFormation) :
    SocietyAdmissionAndFormationByCanon735p1 s := ⟨admission, probation, incorporation, formation⟩

example (s : SocietyMemberAndGovernance)
    (missing : ¬ s.societyCase.societysProperLawDeterminesIncorporation) :
    ¬ SocietyAdmissionAndFormationByCanon735p1 s := fun h => missing h.2.2.1

example (s : SocietyMemberAndGovernance)
    (missing : ¬ s.societyCase.societysProperLawDeterminesProbation) :
    ¬ SocietyAdmissionAndFormationByCanon735p1 s := fun h => missing h.2.1

example (s : SocietyMemberAndGovernance) :
    SocietyAdmissionAndFormationByCanon735p1 s ↔ SocietyFormationByCanon735p1 s.societyCase := Iff.rfl

-- Canon 735 paragraph 2: the actual society admission triggers the
-- cited admission conditions; validity and permitted admission stay distinct.
example (s : SocietyMemberAndGovernance)
    (h : SocietyAdmissionConditionsByCanon735p2 s)
    (admitted : s.societyAdmissionOccurs) :
    s.adaptedAdmissionCandidate.baptismProofPresentedBeforeAdmission :=
  (h.2.2.2.2.2.1 admitted).1

example (s : SocietyMemberAndGovernance)
    (marriage : s.adaptedAdmissionCandidate.marriageContinues)
    (valid : s.adaptedAdmissionCandidate.validlyAdmitted) :
    ¬ SocietyAdmissionConditionsByCanon735p2 s := fun h =>
      (h.2.1 (Or.inr (Or.inl marriage))) valid

example (s : SocietyMemberAndGovernance) (admitted : s.societyAdmissionOccurs)
    (debt : s.adaptedAdmissionCandidate.candidateBurdenedByDebt)
    (noRepayment : ¬ s.adaptedAdmissionCandidate.candidateCanRepayDebt) :
    ¬ SocietyAdmissionConditionsByCanon735p2 s := fun h => noRepayment (h.2.2.2.2.1 admitted debt)

example (s : SocietyMemberAndGovernance)
    (h : SocietyAdmissionConditionsByCanon735p2 s)
    (_notAuthority : ¬ s.adaptedAdmissionCandidate.admissionActorIsMajorSuperior)
    (admitted : s.societyAdmissionOccurs) :
    s.adaptedAdmissionCandidate.candidateHealthAdequate := (h.1 admitted).2.1

example (s : SocietyMemberAndGovernance) (admitted : s.societyAdmissionOccurs)
    (cleric : s.adaptedAdmissionCandidate.secularCleric)
    (notConsulted : ¬ s.adaptedAdmissionCandidate.properOrdinaryConsultedBeforeAdmission) :
    ¬ SocietyAdmissionConditionsByCanon735p2 s :=
  fun h => notConsulted (h.2.2.2.1 ⟨cleric, admitted⟩)

example (s : SocietyMemberAndGovernance)
    (admission : s.societyAdmissionOccurs)
    (notProperLaw : ¬ s.adaptedAdmissionCandidate.properLawAdmissionNormObserved) :
    ¬ SocietyAdmissionConditionsByCanon735p2 s :=
  fun h => notProperLaw (h.2.2.2.2.2.2.2.2.2 admission)

-- Canon 735 paragraph 3: method, formation domains, two adaptation
-- criteria, and preparation for both the society's mission and life.
example (s : SocietyMemberAndGovernance)
    (probation : s.societyCase.societysProperLawDeterminesProbation)
    (formation : s.societyCase.societysProperLawDeterminesFormation)
    (manner : s.properLawDeterminesMannerOfProbationAndFormation)
    (doctrinal : s.programProvidesDoctrinalFormation)
    (spiritual : s.programProvidesSpiritualFormation)
    (apostolic : s.programProvidesApostolicFormation)
    (purpose : s.programMannerAdaptedToSocietyPurpose)
    (character : s.programMannerAdaptedToSocietyCharacter)
    (vocation : s.programAimsAtMembersRecognitionOfDivineVocation)
    (mission : s.programSuitablyPreparesMembersForSocietyMission)
    (life : s.programSuitablyPreparesMembersForSocietyLife) :
    SocietyFormationProgramByCanon735p3 s :=
  ⟨probation, formation, manner, doctrinal, spiritual, apostolic, purpose, character, vocation, mission, life⟩

example (s : SocietyMemberAndGovernance) (notDoctrinal : ¬ s.programProvidesDoctrinalFormation) :
    ¬ SocietyFormationProgramByCanon735p3 s := fun h => notDoctrinal h.2.2.2.1

example (s : SocietyMemberAndGovernance) (notCharacter : ¬ s.programMannerAdaptedToSocietyCharacter) :
    ¬ SocietyFormationProgramByCanon735p3 s := fun h => notCharacter h.2.2.2.2.2.2.2.1

example (s : SocietyMemberAndGovernance) (notLife : ¬ s.programSuitablyPreparesMembersForSocietyLife) :
    ¬ SocietyFormationProgramByCanon735p3 s := fun h => notLife h.2.2.2.2.2.2.2.2.2.2

example (s : SocietyMemberAndGovernance)
    (notDivineVocationAim : ¬ s.programAimsAtMembersRecognitionOfDivineVocation) :
    ¬ SocietyFormationProgramByCanon735p3 s := fun h => notDivineVocationAim h.2.2.2.2.2.2.2.2.1

-- Canon 736 paragraph 1 applies to clerics of the clerical society,
-- with only an actually applicable constitutional exception.
example (s : SocietyOfApostolicLife) (incardinated : s.clericIncardinatedInSociety) :
    ClericalSocietyIncardinationByCanon736p1 s := fun _ => incardinated

example (s : SocietyOfApostolicLife) (clerical : s.clericalSociety)
    (cleric : s.memberIsClericOfThisSociety)
    (noException : ¬ s.constitutionsProvideOtherwiseForThisClericsIncardination)
    (notIncardinated : ¬ s.clericIncardinatedInSociety) :
    ¬ ClericalSocietyIncardinationByCanon736p1 s :=
  fun h => notIncardinated (h ⟨clerical, cleric, noException⟩)

example (s : SocietyOfApostolicLife) (notCleric : ¬ s.memberIsClericOfThisSociety) :
    ClericalSocietyIncardinationByCanon736p1 s := fun h => False.elim (notCleric h.2.1)

example (s : SocietyOfApostolicLife)
    (exception : s.constitutionsProvideOtherwiseForThisClericsIncardination) :
    ClericalSocietyIncardinationByCanon736p1 s := fun h => False.elim (h.2.2 exception)

-- Canon 736 paragraph 2 covers studies and reception of orders,
-- including an as-yet unordained candidate, while retaining paragraph 1.
example (s : SocietyMemberAndGovernance)
    (study : s.secularClericStudyNormsObserved) (orders : s.secularClericReceptionOfOrdersNormsObserved)
    (incardinationRule : ClericalSocietyIncardinationByCanon736p1 s.societyCase) :
    SocietyClericStudyByCanon736p2 s := ⟨fun _ => study, fun _ => orders, incardinationRule⟩

example (s : SocietyMemberAndGovernance)
    (_notYetCleric : ¬ s.societyCase.memberIsClericOfThisSociety)
    (orders : s.societyReceptionOfOrdersMatterConcernsCandidate)
    (notNorms : ¬ s.secularClericReceptionOfOrdersNormsObserved) :
    ¬ SocietyClericStudyByCanon736p2 s := fun h => notNorms (h.2.1 orders)

example (s : SocietyMemberAndGovernance)
    (study : s.societyStudyProgramMatterConcernsClericOrCandidate)
    (notNorms : ¬ s.secularClericStudyNormsObserved) :
    ¬ SocietyClericStudyByCanon736p2 s := fun h => notNorms (h.1 study)

example (s : SocietyMemberAndGovernance)
    (badIncardination : ¬ ClericalSocietyIncardinationByCanon736p1 s.societyCase) :
    ¬ SocietyClericStudyByCanon736p2 s := fun h => badIncardination h.2.2

example (s : SocietyMemberAndGovernance)
    (notStudy : ¬ s.societyStudyProgramMatterConcernsClericOrCandidate)
    (notOrders : ¬ s.societyReceptionOfOrdersMatterConcernsCandidate)
    (incardinationRule : ClericalSocietyIncardinationByCanon736p1 s.societyCase) :
    SocietyClericStudyByCanon736p2 s :=
  ⟨fun h => False.elim (notStudy h), fun h => False.elim (notOrders h), incardinationRule⟩

-- Canon 737: incorporation entails each constitution-defined obligation
-- and right, plus the society's care according to those constitutions.
example (s : SocietyMemberAndGovernance)
    (same : s.definitivelyIncorporated → s.memberIncorporatedInSociety)
    (rights : ∀ item, s.constitutionDefinesIncorporationRight item → s.memberBearsIncorporationRight item)
    (obligations : ∀ item, s.constitutionDefinesIncorporationObligation item → s.memberBearsIncorporationObligation item)
    (care : s.societyCaresToLeadMemberToPurposeOfProperVocationAccordingToConstitutions) :
    SocietyIncorporationByCanon737 s := ⟨same, fun _ => ⟨rights, obligations, care⟩⟩

example (s : SocietyMemberAndGovernance) (incorporated : s.memberIncorporatedInSociety)
    (item : s.incorporationItem) (defined : s.constitutionDefinesIncorporationRight item)
    (absent : ¬ s.memberBearsIncorporationRight item) :
    ¬ SocietyIncorporationByCanon737 s := fun h => absent ((h.2 incorporated).1 item defined)

example (s : SocietyMemberAndGovernance) (incorporated : s.memberIncorporatedInSociety)
    (item : s.incorporationItem) (defined : s.constitutionDefinesIncorporationObligation item)
    (absent : ¬ s.memberBearsIncorporationObligation item) :
    ¬ SocietyIncorporationByCanon737 s := fun h => absent ((h.2 incorporated).2.1 item defined)

example (s : SocietyMemberAndGovernance) (incorporated : s.memberIncorporatedInSociety)
    (noCare : ¬ s.societyCaresToLeadMemberToPurposeOfProperVocationAccordingToConstitutions) :
    ¬ SocietyIncorporationByCanon737 s := fun h => noCare (h.2 incorporated).2.2

example (s : SocietyMemberAndGovernance)
    (notDefinitive : ¬ s.definitivelyIncorporated) (notIncorporated : ¬ s.memberIncorporatedInSociety) :
    SocietyIncorporationByCanon737 s :=
  ⟨fun h => False.elim (notDefinitive h), fun h => False.elim (notIncorporated h)⟩


-- Canon 738 paragraph 1: all members, internal life or discipline,
-- and their proper moderator's constitutional authority, independent of
-- the separate external authority rule of paragraph 2.
example (s : SocietyMemberAndGovernance)
    (subject : s.societyCase.memberSubjectToProperModeratorAccordingToConstitutions) :
    SocietyInternalAuthorityByCanon738p1 s := fun _ => subject

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (internal : s.societyCase.matterConcernsInternalLife)
    (notSubject : ¬ s.societyCase.memberSubjectToProperModeratorAccordingToConstitutions) :
    ¬ SocietyInternalAuthorityByCanon738p1 s := fun h => notSubject (h ⟨member, Or.inl internal⟩)

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (discipline : s.societyCase.matterConcernsSocietyDiscipline)
    (notSubject : ¬ s.societyCase.memberSubjectToProperModeratorAccordingToConstitutions) :
    ¬ SocietyInternalAuthorityByCanon738p1 s := fun h => notSubject (h ⟨member, Or.inr discipline⟩)

example (s : SocietyMemberAndGovernance) (notMember : ¬ s.societyCase.memberBelongsToThisSociety) :
    SocietyInternalAuthorityByCanon738p1 s := fun h => False.elim (notMember h.1)

example (s : SocietyMemberAndGovernance)
    (notInternal : ¬ s.societyCase.matterConcernsInternalLife)
    (notDiscipline : ¬ s.societyCase.matterConcernsSocietyDiscipline) :
    SocietyInternalAuthorityByCanon738p1 s := by
  intro h
  rcases h.2 with internal | discipline
  · exact False.elim (notInternal internal)
  · exact False.elim (notDiscipline discipline)

-- Canon 738 paragraph 2: the same member is subject to the diocesan
-- bishop in the three external matter classes, considering cc.679-683.
example (s : SocietyMemberAndGovernance)
    (subject : s.societyCase.memberSubjectToDiocesanBishopInThisMatter)
    (attention : ∀ canon, Canon738p2ReferencedNorm canon → s.societyCase.authorityReferenceCanonConsidered canon) :
    SocietyExternalAuthorityByCanon738p2 s := fun _ => ⟨subject, attention⟩

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (work : s.societyCase.matterConcernsOtherApostolicWorks)
    (notSubject : ¬ s.societyCase.memberSubjectToDiocesanBishopInThisMatter) :
    ¬ SocietyExternalAuthorityByCanon738p2 s :=
  fun h => notSubject (h ⟨member, Or.inr (Or.inr work)⟩).1

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (worship : s.societyCase.matterConcernsPublicWorship)
    (ignored : ¬ s.societyCase.authorityReferenceCanonConsidered 683) :
    ¬ SocietyExternalAuthorityByCanon738p2 s :=
  fun h => ignored ((h ⟨member, Or.inl worship⟩).2 683 ⟨by decide, by decide⟩)

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (souls : s.societyCase.matterConcernsCareOfSouls)
    (h : SocietyExternalAuthorityByCanon738p2 s) :
    s.societyCase.authorityReferenceCanonConsidered 679 :=
  (h ⟨member, Or.inr (Or.inl souls)⟩).2 679 ⟨by decide, by decide⟩

example (s : SocietyMemberAndGovernance)
    (notPublic : ¬ s.societyCase.matterConcernsPublicWorship)
    (notSouls : ¬ s.societyCase.matterConcernsCareOfSouls)
    (notWork : ¬ s.societyCase.matterConcernsOtherApostolicWorks) :
    SocietyExternalAuthorityByCanon738p2 s := by
  intro h
  rcases h.2 with worship | (souls | work)
  · exact False.elim (notPublic worship)
  · exact False.elim (notSouls souls)
  · exact False.elim (notWork work)

example : ¬ Canon738p2ReferencedNorm 678 := by unfold Canon738p2ReferencedNorm; decide
example : ¬ Canon738p2ReferencedNorm 684 := by unfold Canon738p2ReferencedNorm; decide

-- Canon 738 paragraph 3: one of the two actual instruments defines
-- the relationship of the diocesan-incardinated society member with his own bishop.
example (s : SocietyMemberAndGovernance)
    (constitution : s.societyCase.constitutionsDefineMemberRelationWithOwnBishop) :
    DiocesanIncardinateRelationByCanon738p3 s := fun _ => Or.inl constitution

example (s : SocietyMemberAndGovernance)
    (agreement : s.societyCase.particularAgreementDefinesMemberRelationWithOwnBishop) :
    DiocesanIncardinateRelationByCanon738p3 s := fun _ => Or.inr agreement

example (s : SocietyMemberAndGovernance)
    (member : s.societyCase.memberBelongsToThisSociety)
    (incardinated : s.societyCase.memberIncardinatedInDiocese)
    (noConstitution : ¬ s.societyCase.constitutionsDefineMemberRelationWithOwnBishop)
    (noAgreement : ¬ s.societyCase.particularAgreementDefinesMemberRelationWithOwnBishop) :
    ¬ DiocesanIncardinateRelationByCanon738p3 s := by
  intro h
  rcases h ⟨member, incardinated⟩ with constitution | agreement
  · exact noConstitution constitution
  · exact noAgreement agreement

example (s : SocietyMemberAndGovernance) (notDiocesan : ¬ s.societyCase.memberIncardinatedInDiocese) :
    DiocesanIncardinateRelationByCanon738p3 s := fun h => False.elim (notDiocesan h.2)

-- Canon 739 says members, while each common clerical obligation may
-- have its own evident nature/context exception, leaving proper-law duties.
example (s : SocietyMemberAndGovernance)
    (proper : ∀ item, s.constitutionDefinesIncorporationObligation item → s.memberBearsIncorporationObligation item)
    (common : ∀ duty, s.isCommonClericalObligation duty → s.memberBearsCommonClericalObligation duty) :
    CommonClericalObligationsByCanon739 s :=
  fun _ => ⟨proper, fun duty h _ _ => common duty h⟩

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (_notCleric : ¬ s.societyCase.memberIsClericOfThisSociety)
    (duty : s.commonClericalObligation) (common : s.isCommonClericalObligation duty)
    (notNature : ¬ s.exceptionEvidentFromNatureOfObligation duty)
    (notContext : ¬ s.exceptionEvidentFromContextOfObligation duty)
    (noDuty : ¬ s.memberBearsCommonClericalObligation duty) :
    ¬ CommonClericalObligationsByCanon739 s :=
  fun h => noDuty ((h member).2 duty common notNature notContext)

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (item : s.incorporationItem)
    (constitutional : s.constitutionDefinesIncorporationObligation item)
    (noDuty : ¬ s.memberBearsIncorporationObligation item) :
    ¬ CommonClericalObligationsByCanon739 s := fun h => noDuty ((h member).1 item constitutional)

example (s : SocietyMemberAndGovernance)
    (proper : ∀ item, s.constitutionDefinesIncorporationObligation item → s.memberBearsIncorporationObligation item)
    (duty : s.commonClericalObligation) (excepted : s.exceptionEvidentFromNatureOfObligation duty)
    (others : ∀ other, other ≠ duty → s.memberBearsCommonClericalObligation other) :
    CommonClericalObligationsByCanon739 s := by
  refine fun _ => ⟨proper, ?_⟩
  intro other _ notNature _
  exact others other (fun eq => notNature (eq.symm ▸ excepted))

example (s : SocietyMemberAndGovernance)
    (notMember : ¬ s.societyCase.memberBelongsToThisSociety) :
    CommonClericalObligationsByCanon739 s := fun h => False.elim (notMember h)

-- Canon 740: residence and common life according to proper law,
-- with properly authorized absence preserving the distinct requirement.
example (s : SocietyMemberAndGovernance)
    (house : s.societyCase.memberResidesInHouse)
    (common : s.societyCase.memberObservesCommonLifeAccordingToProperLaw)
    (proper : s.societyCase.properLawGovernsAbsencesFromHouseOrCommunity)
    (notAbsent : ¬ s.societyCase.memberAbsentFromHouseOrCommunity) :
    SocietyResidenceByCanon740 s :=
  fun _ => ⟨Or.inl house, common, proper, fun h => False.elim (notAbsent h)⟩

example (s : SocietyMemberAndGovernance)
    (community : s.societyCase.memberResidesInLegitimatelyEstablishedCommunity)
    (common : s.societyCase.memberObservesCommonLifeAccordingToProperLaw)
    (proper : s.societyCase.properLawGovernsAbsencesFromHouseOrCommunity)
    (notAbsent : ¬ s.societyCase.memberAbsentFromHouseOrCommunity) :
    SocietyResidenceByCanon740 s :=
  fun _ => ⟨Or.inr (Or.inl community), common, proper, fun h => False.elim (notAbsent h)⟩

example (s : SocietyMemberAndGovernance)
    (absent : s.societyCase.memberAbsentFromHouseOrCommunity)
    (permission : s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw)
    (common : s.societyCase.memberObservesCommonLifeAccordingToProperLaw)
    (proper : s.societyCase.properLawGovernsAbsencesFromHouseOrCommunity) :
    SocietyResidenceByCanon740 s :=
  fun _ => ⟨Or.inr (Or.inr ⟨absent, permission⟩), common, proper, fun _ => permission⟩

example (s : SocietyMemberAndGovernance)
    (member : s.societyCase.memberBelongsToThisSociety)
    (absent : s.societyCase.memberAbsentFromHouseOrCommunity)
    (unauthorized : ¬ s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw) :
    ¬ SocietyResidenceByCanon740 s := fun h => unauthorized ((h member).2.2.2 absent)

example (s : SocietyMemberAndGovernance)
    (member : s.societyCase.memberBelongsToThisSociety)
    (noCommon : ¬ s.societyCase.memberObservesCommonLifeAccordingToProperLaw) :
    ¬ SocietyResidenceByCanon740 s := fun h => noCommon (h member).2.1

example (s : SocietyMemberAndGovernance) (notMember : ¬ s.societyCase.memberBelongsToThisSociety) :
    SocietyResidenceByCanon740 s := fun h => False.elim (notMember h)

-- Canon 741 paragraph 1: the society itself is a person; each part
-- and house has its own constitutional exception. Juridic persons'
-- four temporal goods capacities remain subject to named legal provisions.
example (s : SocietyMemberAndGovernance) (h : SocietyJuridicPersonGoodsByCanon741p1 s) :
    SocietyGoodsCapacityByCanon741p1 s.societyCase s.societyCase.thisSocietyEntity :=
  h.2.2 _ (Or.inl rfl) h.1

example (s : SocietyMemberAndGovernance)
    (notSocietyPerson : ¬ s.societyCase.entityIsJuridicPerson s.societyCase.thisSocietyEntity)
    (_exception : s.societyCase.constitutionsProvidePersonalityExceptionForEntity s.societyCase.thisSocietyEntity) :
    ¬ SocietyJuridicPersonGoodsByCanon741p1 s := fun h => notSocietyPerson h.1

example (s : SocietyMemberAndGovernance) (house : s.societyCase.propertyEntity)
    (isHouse : s.societyCase.entityIsHouseOfThisSociety house)
    (noException : ¬ s.societyCase.constitutionsProvidePersonalityExceptionForEntity house)
    (notPerson : ¬ s.societyCase.entityIsJuridicPerson house) :
    ¬ SocietyJuridicPersonGoodsByCanon741p1 s := fun h => notPerson (h.2.1 house (Or.inr isHouse) noException)

example (s : SocietyMemberAndGovernance) (part : s.societyCase.propertyEntity)
    (isPart : s.societyCase.entityIsPartOfThisSociety part)
    (_exception : s.societyCase.constitutionsProvidePersonalityExceptionForEntity part)
    (person : s.societyCase.entityIsJuridicPerson part)
    (notBookV : ¬ s.societyCase.entityGoodsCapacitySubjectToBookV part) :
    ¬ SocietyJuridicPersonGoodsByCanon741p1 s :=
  fun h => notBookV (h.2.2 part (Or.inr (Or.inl isPart)) person).2.2.2.2.1

example (s : SocietyMemberAndGovernance)
    (noAlienation : ¬ s.societyCase.entityCanAlienateTemporalGoods s.societyCase.thisSocietyEntity) :
    ¬ SocietyJuridicPersonGoodsByCanon741p1 s :=
  fun h => noAlienation (h.2.2 _ (Or.inl rfl) h.1).2.2.2.1

example (s : SocietyMemberAndGovernance)
    (noCanon639 : ¬ s.societyCase.entityGoodsCapacitySubjectToCanon639 s.societyCase.thisSocietyEntity) :
    ¬ SocietyJuridicPersonGoodsByCanon741p1 s :=
  fun h => noCanon639 (h.2.2 _ (Or.inl rfl) h.1).2.2.2.2.2.2.2.1

-- Canon 741 paragraph 2: member's four property capacities according to proper law,
-- and every actual good received on account of the society accrues to it.
example (s : SocietyMemberAndGovernance)
    (acquire : s.societyCase.memberCanAcquireTemporalGoods)
    (possess : s.societyCase.memberCanPossessTemporalGoods)
    (admin : s.societyCase.memberCanAdministerTemporalGoods)
    (dispose : s.societyCase.memberCanDisposeOfTemporalGoods)
    (proper : s.societyCase.memberGoodsCapacitySubjectToProperLaw)
    (accrue : ∀ good, s.societyCase.goodComesToMemberOnAccountOfSociety good → s.societyCase.goodAcquiredBySociety good) :
    SocietyMemberGoodsByCanon741p2 s :=
  fun _ => ⟨acquire, possess, admin, dispose, proper, accrue⟩

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (good : s.societyCase.temporalGood)
    (onBehalf : s.societyCase.goodComesToMemberOnAccountOfSociety good)
    (notSociety : ¬ s.societyCase.goodAcquiredBySociety good) :
    ¬ SocietyMemberGoodsByCanon741p2 s :=
  fun h => notSociety ((h member).2.2.2.2.2 good onBehalf)

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (noDispose : ¬ s.societyCase.memberCanDisposeOfTemporalGoods) :
    ¬ SocietyMemberGoodsByCanon741p2 s := fun h => noDispose (h member).2.2.2.1

example (s : SocietyMemberAndGovernance) (unrelated : s.societyCase.temporalGood)
    (notOnBehalf : ¬ s.societyCase.goodComesToMemberOnAccountOfSociety unrelated)
    (_notSociety : ¬ s.societyCase.goodAcquiredBySociety unrelated)
    (othersAccrue : ∀ good, good ≠ unrelated → s.societyCase.goodAcquiredBySociety good)
    (acquire : s.societyCase.memberCanAcquireTemporalGoods)
    (possess : s.societyCase.memberCanPossessTemporalGoods)
    (admin : s.societyCase.memberCanAdministerTemporalGoods)
    (dispose : s.societyCase.memberCanDisposeOfTemporalGoods)
    (proper : s.societyCase.memberGoodsCapacitySubjectToProperLaw) :
    SocietyMemberGoodsByCanon741p2 s := by
  refine fun _ => ⟨acquire, possess, admin, dispose, proper, ?_⟩
  intro good received
  exact othersAccrue good (fun eq => notOnBehalf (eq ▸ received))

example (s : SocietyMemberAndGovernance) (notMember : ¬ s.societyCase.memberBelongsToThisSociety) :
    SocietyMemberGoodsByCanon741p2 s := fun h => False.elim (notMember h)

-- Canon 742 governs both departure and dismissal of a member
-- not yet definitively incorporated, without inferring either event.
example (s : SocietyMemberAndGovernance)
    (departure : s.departureOfNondefinitiveMemberGovernedBySocietyConstitutions)
    (dismissal : s.dismissalOfNondefinitiveMemberGovernedBySocietyConstitutions) :
    SocietyDepartureByCanon742 s := fun _ => ⟨departure, dismissal⟩

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (notDefinitive : ¬ s.definitivelyIncorporated)
    (missing : ¬ s.dismissalOfNondefinitiveMemberGovernedBySocietyConstitutions) :
    ¬ SocietyDepartureByCanon742 s := fun h => missing (h ⟨member, notDefinitive⟩).2

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (notDefinitive : ¬ s.definitivelyIncorporated)
    (missing : ¬ s.departureOfNondefinitiveMemberGovernedBySocietyConstitutions) :
    ¬ SocietyDepartureByCanon742 s := fun h => missing (h ⟨member, notDefinitive⟩).1

example (s : SocietyMemberAndGovernance) (definitive : s.definitivelyIncorporated) :
    SocietyDepartureByCanon742 s := fun h => False.elim (h.2 definitive)

example (s : SocietyMemberAndGovernance) (notMember : ¬ s.societyCase.memberBelongsToThisSociety) :
    SocietyDepartureByCanon742 s := fun h => False.elim (notMember h.1)

-- Canon 743: the departure grant can be made under the default moderator
-- route or a constitution-reserved Holy See route, maintaining canon 693.
example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (definitive : s.definitivelyIncorporated)
    (grantor : s.departureGrantorUnderCanon743 = .supremeModerator)
    (notReserved : ¬ s.constitutionsReserveDepartureIndultToHolySee)
    (consent : s.supremeModeratorsOwnCouncilConsentsToDepartureIndult)
    (_notGranted : ¬ s.departureIndultGrantedUnderCanon743) :
    SocietyDepartureAuthorityByCanon743 s :=
  ⟨member, definitive, Or.inl ⟨grantor, notReserved, consent⟩⟩

example (s : SocietyMemberAndGovernance) (member : s.societyCase.memberBelongsToThisSociety)
    (definitive : s.definitivelyIncorporated)
    (grantor : s.departureGrantorUnderCanon743 = .holySee)
    (reserved : s.constitutionsReserveDepartureIndultToHolySee) :
    SocietyDepartureAuthorityByCanon743 s := ⟨member, definitive, Or.inr ⟨grantor, reserved⟩⟩

example (s : SocietyMemberAndGovernance)
    (grant : s.departureIndultGrantedUnderCanon743)
    (grantor : s.departureGrantorUnderCanon743 = .supremeModerator)
    (reserved : s.constitutionsReserveDepartureIndultToHolySee) :
    ¬ SocietyDefinitiveDepartureByCanon743 s := by
  intro h
  rcases (h.2 grant).1.2.2 with moderator | see
  · exact moderator.2.1 reserved
  · exact SocietyDepartureGrantor.noConfusion (grantor.symm.trans see.1)

example (s : SocietyMemberAndGovernance)
    (grant : s.departureIndultGrantedUnderCanon743)
    (grantor : s.departureGrantorUnderCanon743 = .supremeModerator)
    (noConsent : ¬ s.supremeModeratorsOwnCouncilConsentsToDepartureIndult) :
    ¬ SocietyDefinitiveDepartureByCanon743 s := by
  intro h
  rcases (h.2 grant).1.2.2 with moderator | see
  · exact noConsent moderator.2.2
  · exact SocietyDepartureGrantor.noConfusion (grantor.symm.trans see.1)

example (s : SocietyMemberAndGovernance) (grant : s.departureIndultGrantedUnderCanon743)
    (member : s.societyCase.memberBelongsToThisSociety)
    (cleric : s.societyCase.memberIsClericOfThisSociety)
    (noIncard : ¬ s.departureCanon693Case.bishopFoundBeforeGrantWhoIncardinatesMemberInHisDiocese)
    (noTrial : ¬ s.departureCanon693Case.bishopFoundBeforeGrantWhoReceivesMemberAdExperimentum) :
    ¬ SocietyDefinitiveDepartureByCanon743 s := by
  intro h
  have caseRule := h.1 ⟨member, cleric⟩
  rcases caseRule.2.2.1 ⟨caseRule.1, caseRule.2.1.mpr grant⟩ with incard | trial
  · exact noIncard incard
  · exact noTrial trial

example (s : SocietyMemberAndGovernance)
    (grant : s.departureIndultGrantedUnderCanon743) (item : s.incorporationItem)
    (right : s.constitutionDefinesIncorporationRight item)
    (notCease : ¬ s.incorporationRightCeasesOnIndult item) :
    ¬ SocietyDefinitiveDepartureByCanon743 s := fun h => notCease ((h.2 grant).2.1 item right)

example (s : SocietyMemberAndGovernance)
    (grant : s.departureIndultGrantedUnderCanon743) (item : s.incorporationItem)
    (duty : s.constitutionDefinesIncorporationObligation item)
    (notCease : ¬ s.incorporationObligationCeasesOnIndult item) :
    ¬ SocietyDefinitiveDepartureByCanon743 s := fun h => notCease ((h.2 grant).2.2 item duty)

example (s : SocietyMemberAndGovernance)
    (preserved : SocietyDepartureCanon693PreservedByCanon743 s)
    (notGrant : ¬ s.departureIndultGrantedUnderCanon743) :
    SocietyDefinitiveDepartureByCanon743 s := ⟨preserved, fun h => False.elim (notGrant h)⟩

-- Canon 744 paragraph 1: transfer permission is reserved to the
-- competent moderator; suspension and return right belong to the interim.
example (s : SocietyMemberAndGovernance)
    (member : s.societyCase.memberBelongsToThisSociety)
    (definitive : s.definitivelyIncorporated)
    (destination : s.proposedTransferIsToAnotherSocietyOfApostolicLife)
    (moderator : s.transferPermissionGrantorIsSupremeModerator)
    (consent : s.supremeModeratorsOwnCouncilConsentsToTransferPermission)
    (_notGranted : ¬ s.transferPermissionGrantedUnderCanon744p1) :
    SocietyTransferPermissionAuthorityByCanon744p1 s := ⟨member, definitive, destination, moderator, consent⟩

example (s : SocietyMemberAndGovernance) (transfer : s.transferToAnotherSocietyHasBegun)
    (noPermission : ¬ s.transferPermissionGrantedUnderCanon744p1) :
    ¬ SocietyTransferByCanon744p1 s := fun h => noPermission (h.2.1 transfer)

example (s : SocietyMemberAndGovernance) (permission : s.transferPermissionGrantedUnderCanon744p1)
    (noConsent : ¬ s.supremeModeratorsOwnCouncilConsentsToTransferPermission) :
    ¬ SocietyTransferByCanon744p1 s := fun h => noConsent (h.1 permission).2.2.2.2

example (s : SocietyMemberAndGovernance) (interim : SocietyTransferInterimByCanon744p1 s)
    (item : s.incorporationItem) (right : s.constitutionDefinesIncorporationRight item)
    (missing : ¬ s.originSocietyRightSuspendedDuringTransfer item) :
    ¬ SocietyTransferByCanon744p1 s := fun h => missing ((h.2.2 interim).1 item right)

example (s : SocietyMemberAndGovernance) (interim : SocietyTransferInterimByCanon744p1 s)
    (noReturn : ¬ s.rightToReturnToOriginSocietyBeforeNewDefinitiveIncorporation) :
    ¬ SocietyTransferByCanon744p1 s := fun h => noReturn (h.2.2 interim).2.2

example (s : SocietyMemberAndGovernance)
    (authority : SocietyTransferPermissionAuthorityByCanon744p1 s)
    (permission : s.transferPermissionGrantedUnderCanon744p1)
    (incorporated : s.memberDefinitivelyIncorporatedInNewSociety)
    (_noReturn : ¬ s.rightToReturnToOriginSocietyBeforeNewDefinitiveIncorporation) :
    SocietyTransferByCanon744p1 s := ⟨fun _ => authority, fun _ => permission,
      fun h => False.elim (h.2.1 incorporated)⟩

example (s : SocietyMemberAndGovernance) (notPermission : ¬ s.transferPermissionGrantedUnderCanon744p1)
    (notTransfer : ¬ s.transferToAnotherSocietyHasBegun) :
    SocietyTransferByCanon744p1 s :=
  ⟨fun h => False.elim (notPermission h), fun h => False.elim (notTransfer h),
    fun h => False.elim (notTransfer h.1)⟩

-- Canon 744 paragraph 2: actual cross-form transfer involving a society
-- requires obtained See permission and observation of its same-transfer mandates.
example (s : SocietyMemberAndGovernance)
    (permission : s.apostolicSeePermissionObtainedForThisTransfer)
    (mandates : s.apostolicSeeTransferMandatesForThisTransferObserved) :
    SocietyTransferByCanon744p2 s := fun _ => ⟨permission, mandates⟩

example (s : SocietyMemberAndGovernance)
    (transfer : s.societyCrossFormTransferOccurs)
    (origin : s.societyTransferOriginForm = .societyOfApostolicLife)
    (destination : s.societyTransferDestinationForm = .secularInstitute)
    (noPermission : ¬ s.apostolicSeePermissionObtainedForThisTransfer) :
    ¬ SocietyTransferByCanon744p2 s :=
  fun h => noPermission (h ⟨transfer, Or.inl ⟨origin, Or.inr destination⟩⟩).1

example (s : SocietyMemberAndGovernance)
    (transfer : s.societyCrossFormTransferOccurs)
    (origin : s.societyTransferOriginForm = .religiousInstitute)
    (destination : s.societyTransferDestinationForm = .societyOfApostolicLife)
    (noMandates : ¬ s.apostolicSeeTransferMandatesForThisTransferObserved) :
    ¬ SocietyTransferByCanon744p2 s :=
  fun h => noMandates (h ⟨transfer, Or.inr ⟨Or.inl origin, destination⟩⟩).2

example (s : SocietyMemberAndGovernance)
    (origin : s.societyTransferOriginForm = .societyOfApostolicLife)
    (destination : s.societyTransferDestinationForm = .societyOfApostolicLife) :
    ¬ SocietyCrossFormTransferScopeByCanon744p2 s := by
  intro h
  rcases h with outbound | inbound
  · rw [destination] at outbound
    rcases outbound.2 with religious | secular
    · exact CanonicalInstituteForm.noConfusion religious
    · exact CanonicalInstituteForm.noConfusion secular
  · rw [origin] at inbound
    rcases inbound.1 with religious | secular
    · exact CanonicalInstituteForm.noConfusion religious
    · exact CanonicalInstituteForm.noConfusion secular

example (s : SocietyMemberAndGovernance) (noTransfer : ¬ s.societyCrossFormTransferOccurs) :
    SocietyTransferByCanon744p2 s := fun h => False.elim (noTransfer h.1)

-- Canon 745: grant authority, exactly three years (no residual time at limit),
-- actual same-case consent, and effects only during operative indult status.
example (s : SocietyMemberAndGovernance) (exactlyThree : s.outOfSocietyIndultCompletedYears = 3)
    (noResidual : ¬ s.outOfSocietyIndultHasResidualTimeBeyondCompletedYears) :
    SocietyOutOfSocietyIndultDurationByCanon745 s := ⟨by omega, fun _ => noResidual⟩

example (s : SocietyMemberAndGovernance) (exactlyThree : s.outOfSocietyIndultCompletedYears = 3)
    (residual : s.outOfSocietyIndultHasResidualTimeBeyondCompletedYears) :
    ¬ SocietyOutOfSocietyIndultDurationByCanon745 s := fun h => h.2 exactlyThree residual

example (s : SocietyMemberAndGovernance) (grant : s.outOfSocietyIndultGrantedUnderCanon745)
    (over : 3 < s.outOfSocietyIndultCompletedYears) :
    ¬ SocietyExclaustrationByCanon745 s := fun h => (Nat.not_le_of_gt over) (h.1 grant).2.2.2.2.1.1

example (s : SocietyMemberAndGovernance) (grant : s.outOfSocietyIndultGrantedUnderCanon745)
    (noCouncil : ¬ s.supremeModeratorsOwnCouncilConsentsToOutOfSocietyIndult) :
    ¬ SocietyExclaustrationByCanon745 s := fun h => noCouncil (h.1 grant).2.2.2.1

example (s : SocietyMemberAndGovernance) (grant : s.outOfSocietyIndultGrantedUnderCanon745)
    (cleric : s.societyCase.memberIsClericOfThisSociety)
    (noConsent : ¬ s.ordinaryOfPlaceOfIntendedResidenceConsentsToIndult) :
    ¬ SocietyExclaustrationByCanon745 s := fun h => noConsent ((h.1 grant).2.2.2.2.2 cleric)

example (s : SocietyMemberAndGovernance) (operative : s.outOfSocietyIndultOperativeForMember)
    (item : s.incorporationItem) (right : s.constitutionDefinesIncorporationRight item)
    (incompatible : s.incorporationRightIncompatibleWithNewCondition item)
    (notSuspended : ¬ s.incorporationRightSuspendedUnderOutOfSocietyIndult item) :
    ¬ SocietyExclaustrationByCanon745 s :=
  fun h => notSuspended ((h.2 operative).2.1 item right incompatible)

example (s : SocietyMemberAndGovernance) (operative : s.outOfSocietyIndultOperativeForMember)
    (cleric : s.societyCase.memberIsClericOfThisSociety)
    (noDependence : ¬ s.memberRemainsDependentOnOrdinaryOfPlaceOfResidence) :
    ¬ SocietyExclaustrationByCanon745 s := fun h => noDependence ((h.2 operative).2.2.2.2 cleric).2

example (s : SocietyMemberAndGovernance)
    (member : s.societyCase.memberBelongsToThisSociety) (definitive : s.definitivelyIncorporated)
    (moderator : s.outOfSocietyIndultGrantorIsSupremeModerator)
    (council : s.supremeModeratorsOwnCouncilConsentsToOutOfSocietyIndult)
    (duration : SocietyOutOfSocietyIndultDurationByCanon745 s)
    (lay : ¬ s.societyCase.memberIsClericOfThisSociety)
    (_noOrdinaryConsent : ¬ s.ordinaryOfPlaceOfIntendedResidenceConsentsToIndult)
    (_notGranted : ¬ s.outOfSocietyIndultGrantedUnderCanon745) :
    SocietyOutOfSocietyIndultAuthorizedByCanon745 s :=
  ⟨member, definitive, moderator, council, duration, fun h => False.elim (lay h)⟩

example (s : SocietyMemberAndGovernance)
    (notGranted : ¬ s.outOfSocietyIndultGrantedUnderCanon745)
    (notOperative : ¬ s.outOfSocietyIndultOperativeForMember) :
    SocietyExclaustrationByCanon745 s :=
  ⟨fun h => False.elim (notGranted h), fun h => False.elim (notOperative h)⟩


example (s : SocietyMemberAndGovernance) (item : s.incorporationItem)
    (compatible : ¬ s.incorporationRightIncompatibleWithNewCondition item)
    (_notSuspended : ¬ s.incorporationRightSuspendedUnderOutOfSocietyIndult item)
    (otherRights : ∀ other, other ≠ item → s.incorporationRightSuspendedUnderOutOfSocietyIndult other)
    (allObligations : ∀ other, s.incorporationObligationSuspendedUnderOutOfSocietyIndult other)
    (care : s.memberRemainsUnderOwnModeratorsCare)
    (localCare : s.memberRemainsUnderOrdinaryOfPlaceOfResidenceCare)
    (dependence : s.memberRemainsDependentOnOrdinaryOfPlaceOfResidence) :
    SocietyOutOfSocietyIndultEffectsByCanon745 s := by
  refine ⟨?_, fun other _ _ => allObligations other, care, fun _ => ⟨localCare, dependence⟩⟩
  intro other _ incompatible
  exact otherRights other (fun eq => compatible (eq ▸ incompatible))

-- Canon 746 requires appropriate treatment and observance of every cited
-- norm in the definitive society member dismissal case.
example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (member : s.societyCase.memberBelongsToThisSociety) (definitive : s.definitivelyIncorporated)
    (requirements : ∀ norm, Canon746RequirementAt a norm)
    (automaticRules : Canon746AdaptedCanon694Rules s a) :
    SocietyDismissalByCanon746 s a := ⟨fun _ => ⟨member, definitive, requirements⟩, automaticRules⟩

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (case : s.dismissalCaseUnderCanon746ConcernsMember)
    (_observed : a.adaptedNormObserved .c698Defense)
    (notAppropriate : ¬ a.treatmentEstablishedAsAppropriateForNormAndSociety .c698Defense) :
    ¬ SocietyDismissalByCanon746 s a := fun h => notAppropriate ((h.1 case).2.2 .c698Defense).1

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (case : s.dismissalCaseUnderCanon746ConcernsMember)
    (notDefinitive : ¬ s.definitivelyIncorporated) :
    ¬ SocietyDismissalByCanon746 s a := fun h => notDefinitive (h.1 case).2.1

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (notCase : ¬ s.dismissalCaseUnderCanon746ConcernsMember)
    (automaticRules : Canon746AdaptedCanon694Rules s a) :
    SocietyDismissalByCanon746 s a := ⟨fun h => False.elim (notCase h), automaticRules⟩

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (absent : s.societyCase.memberAbsentFromHouseOrCommunity)
    (notAuthorized : ¬ s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw)
    (house : a.absenceFromCurrentlyAssignedSocietyHouse) :
    Canon746AdaptedCanon694AbsenceScope s a := ⟨absent, notAuthorized, Or.inl house⟩

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (permission : s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw) :
    ¬ Canon746AdaptedCanon694AbsenceScope s a := fun h => h.2.1 permission

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (absent : s.societyCase.memberAbsentFromHouseOrCommunity)
    (notAuthorized : ¬ s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw)
    (community : a.absenceFromCurrentlyAssignedLegitimateSocietyCommunityOtherThanHouse) :
    Canon746AdaptedCanon694AbsenceScope s a := ⟨absent, notAuthorized, Or.inr community⟩

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (notHouse : ¬ a.absenceFromCurrentlyAssignedSocietyHouse)
    (notCommunity : ¬ a.absenceFromCurrentlyAssignedLegitimateSocietyCommunityOtherThanHouse) :
    ¬ Canon746AdaptedCanon694AbsenceScope s a := by
  intro h
  rcases h.2.2 with house | community
  · exact notHouse house
  · exact notCommunity community


-- Official 8 September 2019 circular on canon 694 ?1 n.3:
-- illegal absence and unlocatability must coincide, the legal 12 months
-- are reckoned from the established day a quo, and no retroactivity.
example (c : C694Case) (noUnlocatable : ¬ c.sameMemberUnlocatableThroughoutRequiredContinuousPeriod) :
    ¬ C694AbsenceGround c := fun h => noUnlocatable h.2.2.1

example (c : C694Case) (noDeclaration : ¬ c.competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo) :
    ¬ C694AbsenceGround c := fun h => noDeclaration h.2.2.2.2.1

example (c : C694Case) (tooShort : c.completedMonthsSinceEstablishedUnlocatabilityDayAQuo < 12) :
    ¬ C694AbsenceGround c := fun h => Nat.not_lt_of_ge h.2.2.2.2.2 tooShort

example (c : C694Case) (prior : ¬ c.absenceCaseWithinNonretroactiveScopeFrom10April2019) :
    ¬ C694AbsenceGround c := fun h => prior h.2.2.2.1

example (c : C694Case) (member : c.memberOfInstitute)
    (absence : c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2)
    (unlocatable : c.sameMemberCurrentlyUnlocatable)
    (nonretroactive : c.absenceCaseWithinNonretroactiveScopeFrom10April2019)
    (notDocumented : ¬ c.competentSuperiorDocumentsSearchesAndContactAttemptsVerifiably) :
    ¬ C694SearchAndUnlocatabilityDeclarationBy2019Circular c :=
  fun h => notDocumented (h ⟨member, absence, unlocatable, nonretroactive⟩).2.1

example (c : C694Case) (member : c.memberOfInstitute) (absence : C694AbsenceGround c)
    (issued : c.declarationIssuedUnderAbsenceGround)
    (_notYetEstablished : ¬ c.declarationJuridicallyEstablishedUnderAbsenceGround)
    (notConfirmed : ¬ c.declarationActuallyConfirmed) :
    ¬ C694p3Confirmation c :=
  fun h => notConfirmed (h ⟨member, absence, Or.inl issued⟩).2.1

example (c : C694Case) (member : c.memberOfInstitute) (absence : C694AbsenceGround c)
    (noDefection : ¬ c.notoriouslyDefectedFromCatholicFaith) (noMarriage : ¬ C694MarriageGround c)
    (noAbsenceDeclaration : ¬ c.declarationIssuedUnderAbsenceGround) :
    ¬ C694Declaration c :=
  fun h => noAbsenceDeclaration (canon694p2_absence_only_fact_declaration_identifies_absence_ground c h member absence noDefection noMarriage)

-- Official circular no.2 explicitly includes societies. A member of a
-- qualifying community must satisfy the adapted c694 absence conditions.
example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (member : s.societyCase.memberBelongsToThisSociety) (definitive : s.definitivelyIncorporated)
    (absence : Canon746AdaptedCanon694AbsenceScope s a)
    (months : 12 ≤ a.canon694Case.continuousAbsenceCompletedMonths)
    (unlocatable : a.canon694Case.sameMemberUnlocatableThroughoutRequiredContinuousPeriod)
    (timing : C694AbsenceTimingBy2019Circular a.canon694Case) :
    a.canon694Case.memberHeldDismissedIpsoFacto :=
  canon746_adapted_absence_ground_reuses_canon694_conditions s a rule member definitive absence months unlocatable timing

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (noUnlocatable : ¬ a.canon694Case.sameMemberUnlocatableThroughoutRequiredContinuousPeriod) :
    ¬ C694AbsenceGround (Canon746AdaptedCanon694Case s a) :=
  fun h => noUnlocatable h.2.2.1

example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (noDayAQuo : ¬ a.canon694Case.competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo) :
    ¬ C694AbsenceGround (Canon746AdaptedCanon694Case s a) :=
  fun h => noDayAQuo h.2.2.2.2.1

-- The secondary report of a reserved extension above 3 years cannot itself
-- establish competence. The conditional route requires primary authority.
example (e : SocietyOutOfSocietyExtensionCase)
    (original : e.originalIndultWasLegitimatelyGrantedUnderCanon745)
    (over : 3 < e.totalCompletedYearsAfterProposedExtension)
    (authority : e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument)
    (approved : e.dicasteryApprovesThisExtension) :
    QualifiedSocietyReservedExtensionAuthority e := ⟨original, Or.inl over, authority, approved⟩

example (e : SocietyOutOfSocietyExtensionCase) (grant : e.actualReservedExtensionGranted)
    (noPrimary : ¬ e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument) :
    ¬ SocietyReservedExtensionConditionalRule e := fun h => noPrimary (h grant).2.2.1

example (e : SocietyOutOfSocietyExtensionCase)
    (three : e.totalCompletedYearsAfterProposedExtension = 3)
    (residual : e.totalHasResidualTimeBeyondCompletedYears) :
    SocietyReservedExtensionExceedsThreeYearLimit e := Or.inr ⟨three, residual⟩

example (e : SocietyOutOfSocietyExtensionCase)
    (three : e.totalCompletedYearsAfterProposedExtension = 3)
    (notResidual : ¬ e.totalHasResidualTimeBeyondCompletedYears) :
    ¬ SocietyReservedExtensionExceedsThreeYearLimit e := by
  intro h
  rcases h with over | residual
  · omega
  · exact notResidual residual.2

open CanonLaw.Stage4.TeachingAuthority

-- Canon 747 paragraph 1: all peoples receive the scope of the Church's
-- innate preaching right and duty, even without actual human authorization.
example (x : EcclesialTeachingRight)
    (entrusted : x.depositOfFaithEntrustedByChristLord)
    (spirit : x.holySpiritAssistsChurchInDepositMission)
    (safeguard : x.churchMissionToSafeguardRevealedTruthReverently)
    (examine : x.churchMissionToExamineRevealedTruthMoreClosely)
    (proclaim : x.churchMissionToProclaimRevealedTruthFaithfully)
    (expound : x.churchMissionToExpoundRevealedTruthFaithfully)
    (independent : x.preachingRightIndependentOfAnyHumanPower)
    (all : ∀ peoples, x.churchHasDutyToPreachGospelTo peoples ∧ x.churchHasInnateRightToPreachGospelTo peoples)
    (means : x.rightIncludesUsingChurchsOwnSocialCommunicationMeans) :
    ExerciseTeachingRight x := fun _ => ⟨entrusted, spirit, safeguard, examine, proclaim, expound, independent, all, means⟩

example (x : EcclesialTeachingRight) (church : x.church) (people : x.people)
    (noDuty : ¬ x.churchHasDutyToPreachGospelTo people) :
    ¬ ExerciseTeachingRight x := fun h => noDuty ((h church).2.2.2.2.2.2.2.1 people).1

example (x : EcclesialTeachingRight) (church : x.church) (people : x.people)
    (noRight : ¬ x.churchHasInnateRightToPreachGospelTo people) :
    ¬ ExerciseTeachingRight x := fun h => noRight ((h church).2.2.2.2.2.2.2.1 people).2

example (x : EcclesialTeachingRight) (church : x.church)
    (notIndependent : ¬ x.preachingRightIndependentOfAnyHumanPower) :
    ¬ ExerciseTeachingRight x := fun h => notIndependent (h church).2.2.2.2.2.2.1

example (x : EcclesialTeachingRight) (church : x.church)
    (noExpound : ¬ x.churchMissionToExpoundRevealedTruthFaithfully) :
    ¬ ExerciseTeachingRight x := fun h => noExpound (h church).2.2.2.2.2.1

example (x : EcclesialTeachingRight) (notChurch : ¬ x.church) :
    ExerciseTeachingRight x := fun h => False.elim (notChurch h)

-- Canon 747 paragraph 2: always and everywhere moral competence,
-- including social order; judgment faculty under either specified condition.
example (x : EcclesialTeachingRight) (church : x.church)
    (affair : x.humanAffair) (rights : x.fundamentalHumanPersonRightsRequireJudgment affair)
    (_noJudgment : ¬ x.actualJudgmentRenderedUnderCanon747p2 affair) :
    HumanAffairsJudgmentAuthorizedByCanon747p2 x affair := ⟨church, Or.inl rights⟩

example (x : EcclesialTeachingRight) (church : x.church)
    (affair : x.humanAffair) (salvation : x.salvationOfSoulsRequiresJudgment affair) :
    HumanAffairsJudgmentAuthorizedByCanon747p2 x affair := ⟨church, Or.inr salvation⟩

example (x : EcclesialTeachingRight) (affair : x.humanAffair)
    (judgment : x.actualJudgmentRenderedUnderCanon747p2 affair)
    (notRights : ¬ x.fundamentalHumanPersonRightsRequireJudgment affair)
    (notSalvation : ¬ x.salvationOfSoulsRequiresJudgment affair) :
    ¬ HumanAffairsJudgmentWithinCanon747 x := by
  intro h
  rcases (h.2 affair judgment).2 with rights | salvation
  · exact notRights rights
  · exact notSalvation salvation

example (x : EcclesialTeachingRight) (church : x.church)
    (time : x.preachingTime) (place : x.preachingPlace)
    (noSocial : ¬ x.churchCompetentToAnnounceSocialOrderMoralPrinciplesAt time place) :
    ¬ HumanAffairsJudgmentWithinCanon747 x := fun h => noSocial (h.1 church time place).2

example (x : EcclesialTeachingRight)
    (competent : ∀ time place, x.churchCompetentToAnnounceMoralPrinciplesAt time place ∧
      x.churchCompetentToAnnounceSocialOrderMoralPrinciplesAt time place)
    (none : ∀ affair, ¬ x.actualJudgmentRenderedUnderCanon747p2 affair) :
    HumanAffairsJudgmentWithinCanon747 x := ⟨fun _ => competent, fun affair h => False.elim (none affair h)⟩

-- Canon 748 paragraph 1 distinguishes universal duty of truth seeking
-- from the divine-law duty and right of embracing and observing known truth.
example (x : ConscienceFaithCase) (duty : x.personBoundToSeekTruthAboutGodAndChurch) :
    TruthSeekingDutyByCanon748p1 x := fun _ => duty

example (x : ConscienceFaithCase) (person : x.person)
    (noDuty : ¬ x.personBoundToSeekTruthAboutGodAndChurch) :
    ¬ TruthSeekingDutyByCanon748p1 x := fun h => noDuty (h person)

example (x : ConscienceFaithCase)
    (embrace : ∀ truth, x.divineLawObligesPersonToEmbraceKnownTruth truth)
    (observe : ∀ truth, x.divineLawObligesPersonToObserveKnownTruth truth)
    (embraceRight : ∀ truth, x.personHasRightByDivineLawToEmbraceKnownTruth truth)
    (observeRight : ∀ truth, x.personHasRightByDivineLawToObserveKnownTruth truth) :
    KnownTruthObligationAndRightByCanon748p1 x :=
  fun _ truth _ => ⟨embrace truth, observe truth, embraceRight truth, observeRight truth⟩

example (x : ConscienceFaithCase) (person : x.person) (truth : x.truth)
    (known : x.personKnowsTruthConcerningGodAndChurch truth)
    (noRight : ¬ x.personHasRightByDivineLawToObserveKnownTruth truth) :
    ¬ KnownTruthObligationAndRightByCanon748p1 x := fun h => noRight (h person truth known).2.2.2

example (x : ConscienceFaithCase) (person : x.person) (truth : x.truth)
    (known : x.personKnowsTruthConcerningGodAndChurch truth)
    (noDuty : ¬ x.divineLawObligesPersonToEmbraceKnownTruth truth) :
    ¬ KnownTruthObligationAndRightByCanon748p1 x := fun h => noDuty (h person truth known).1

example (x : ConscienceFaithCase) (noneKnown : ∀ truth, ¬ x.personKnowsTruthConcerningGodAndChurch truth) :
    KnownTruthObligationAndRightByCanon748p1 x := fun _ truth known => False.elim (noneKnown truth known)

-- Canon 748 paragraph 2 forbids any actor at any time from coercing
-- a person to embrace Catholic faith contrary to that person's conscience.
example (x : ConscienceFaithCase)
    (nonePermitted : ∀ actor time, ¬ x.coerciveActPermitted actor time) :
    CoercionProhibitedByCanon748 x := fun _ _ actor time _ => nonePermitted actor time

example (x : ConscienceFaithCase)
    (person : x.person) (against : x.embracingCatholicFaithWouldBeAgainstPersonsConscience)
    (actor : x.coercingActor) (time : x.coercionTime)
    (coercive : x.actUsesCoercionToInduceEmbracingCatholicFaith actor time)
    (permitted : x.coerciveActPermitted actor time) :
    ¬ CoercionProhibitedByCanon748 x := fun h => h person against actor time coercive permitted

example (x : ConscienceFaithCase)
    (notAgainst : ¬ x.embracingCatholicFaithWouldBeAgainstPersonsConscience) :
    CoercionProhibitedByCanon748 x := fun _ against => False.elim (notAgainst against)

example (x : ConscienceFaithCase)
    (noCoercion : ∀ actor time, ¬ x.actUsesCoercionToInduceEmbracingCatholicFaith actor time) :
    CoercionProhibitedByCanon748 x := fun _ _ actor time h => False.elim (noCoercion actor time h)

-- Canon 749 p1 is about the specified papal office and definitive act.
-- Revealed doctrine is not excluded merely by a separate assent classification.
example (a : TeachingAct) (pontiff : a.actor = .romanPontiff)
    (pastor : a.pontiffActsAsSupremePastorAndTeacherOfAllFaithful)
    (definitive : a.definitiveAct) (universal : a.proposedForUniversalChurch)
    (faithMorals : a.doctrineConcernsFaithOrMorals) (held : a.proclaimsDoctrineAsToBeHeld)
    (_revealed : a.doctrine = .revealed) :
    PapalInfallibilityGate a := ⟨pontiff, pastor, definitive, universal, faithMorals, held⟩

example (a : TeachingAct) (notPastor : ¬ a.pontiffActsAsSupremePastorAndTeacherOfAllFaithful) :
    ¬ PapalInfallibilityGate a := fun h => notPastor h.2.1

example (a : TeachingAct) (notDefinitive : ¬ a.definitiveAct) :
    ¬ PapalInfallibilityGate a := fun h => notDefinitive h.2.2.1

example (a : TeachingAct) (notFaithMorals : ¬ a.doctrineConcernsFaithOrMorals) :
    ¬ PapalInfallibilityGate a := fun h => notFaithMorals h.2.2.2.2.1

example (a : TeachingAct) (notHeld : ¬ a.proclaimsDoctrineAsToBeHeld) :
    ¬ PapalInfallibilityGate a := fun h => notHeld h.2.2.2.2.2

example (a : TeachingAct) (scope : PapalInfallibilityGate a)
    (notInfallibility : ¬ a.teachingInfallibilityExercisedByVirtueOfPapalOffice) :
    ¬ PapalTeachingInfallibilityByCanon749p1 a := fun h => notInfallibility (h scope)

example (a : TeachingAct) (notScope : ¬ PapalInfallibilityGate a) :
    PapalTeachingInfallibilityByCanon749p1 a := fun h => False.elim (notScope h)

-- Canon 749 p2 distinguishes an ecumenical council's definitive declaration
-- and dispersed bishops' authentic teaching and definitive agreement.
example (a : TeachingAct) (college : a.actor = .episcopalCollege)
    (faithMorals : a.doctrineConcernsFaithOrMorals)
    (council : a.bishopsGatheredInEcumenicalCouncil) (exercise : a.bishopsExerciseMagisteriumInCouncil)
    (teachers : a.bishopsActAsTeachersAndJudgesOfFaithAndMorals)
    (universal : a.proposedForUniversalChurch) (held : a.bishopsDeclareDoctrineDefinitivelyToBeHeld)
    (union : a.collegeCouncilActInUnionWithSuccessorOfPeter) :
    CollegeInfallibilityGate a := ⟨college, faithMorals, Or.inl ⟨council, exercise, teachers, universal, held, union⟩⟩

example (a : TeachingAct) (college : a.actor = .episcopalCollege)
    (faithMorals : a.doctrineConcernsFaithOrMorals)
    (dispersed : a.bishopsDispersedThroughoutWorld)
    (communion : a.bishopsPreserveCommunionAmongThemselves)
    (petrine : a.bishopsPreserveCommunionWithSuccessorOfPeter)
    (authentic : a.bishopsTeachAuthenticallyTogetherWithRomanPontiff)
    (agree : a.bishopsAgreeOnSamePropositionAsDefinitivelyToBeHeld)
    (_noSingleDefinitiveAct : ¬ a.definitiveAct) :
    CollegeInfallibilityGate a := ⟨college, faithMorals, Or.inr ⟨dispersed, communion, petrine, authentic, agree⟩⟩

example (a : TeachingAct) (notExercise : ¬ a.bishopsExerciseMagisteriumInCouncil) :
    ¬ CouncilInfallibilityGateByCanon749p2 a := fun h => notExercise h.2.1

example (a : TeachingAct) (notPetrine : ¬ a.bishopsPreserveCommunionWithSuccessorOfPeter) :
    ¬ DispersedCollegeInfallibilityGateByCanon749p2 a := fun h => notPetrine h.2.2.1

example (a : TeachingAct) (notAgreement : ¬ a.bishopsAgreeOnSamePropositionAsDefinitivelyToBeHeld) :
    ¬ DispersedCollegeInfallibilityGateByCanon749p2 a := fun h => notAgreement h.2.2.2.2

example (a : TeachingAct) (notFaithMorals : ¬ a.doctrineConcernsFaithOrMorals) :
    ¬ CollegeInfallibilityGate a := fun h => notFaithMorals h.2.1

example (a : TeachingAct) (gate : CollegeInfallibilityGate a) (noInfallibility : ¬ a.teachingInfallibilityExercisedByEpiscopalCollege) :
    ¬ CollegeTeachingInfallibilityByCanon749p2 a := fun h => noInfallibility (h gate)

example (a : TeachingAct) (notGate : ¬ CollegeInfallibilityGate a) :
    CollegeTeachingInfallibilityByCanon749p2 a := fun h => False.elim (notGate h)

-- Canon 749 p3 governs recognition with manifest evidence, not denial of
-- actual papal or collegiate infallibility solely from absence of evidence.
example (a : TeachingAct) (manifest : a.infallibleDefinitionManifestlyEstablishedForThisDoctrine) :
    InfallibleDefinitionRecognitionByCanon749p3 a := fun _ => manifest

example (a : TeachingAct) (recognized : a.doctrineUnderstoodAsInfalliblyDefined)
    (notManifest : ¬ ManifestDefinition a) :
    ¬ InfallibleDefinitionRecognitionByCanon749p3 a := fun h => notManifest (h recognized)

example (a : TeachingAct) (_scope : PapalInfallibilityGate a)
    (_actual : a.teachingInfallibilityExercisedByVirtueOfPapalOffice)
    (_notManifest : ¬ ManifestDefinition a)
    (notRecognized : ¬ a.doctrineUnderstoodAsInfalliblyDefined) :
    InfallibleDefinitionRecognitionByCanon749p3 a := fun h => False.elim (notRecognized h)

example (a : TeachingAct) (manifest : ManifestDefinition a)
    (_notRecognized : ¬ a.doctrineUnderstoodAsInfalliblyDefined) :
    InfallibleDefinitionRecognitionByCanon749p3 a := fun _ => manifest

-- Registered canon 750 p1: written or handed-down word, single entrusted
-- deposit, and one of two revealed-proposal routes. Duty of faith assent
-- is distinct from classification; manifestation is a separate requirement.
example (d : RevealedDoctrineCase) (written : d.containedInWrittenWordOfGod)
    (deposit : d.containedInSingleDepositOfFaithEntrustedToChurch)
    (solemn : d.solemnMagisteriumProposesAsDivinelyRevealed) :
    RevealedDoctrineByCanon750p1 d := ⟨Or.inl written, deposit, Or.inl solemn⟩

example (d : RevealedDoctrineCase) (tradition : d.containedInHandedDownWordOfGod)
    (deposit : d.containedInSingleDepositOfFaithEntrustedToChurch)
    (ordinary : d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed) :
    RevealedDoctrineByCanon750p1 d := ⟨Or.inr tradition, deposit, Or.inr ordinary⟩

example (d : RevealedDoctrineCase) (ordinary : d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed)
    (notManifest : ¬ d.commonAdherenceOfFaithfulUnderSacredMagisteriumManifestsOrdinaryUniversalProposal) :
    ¬ OrdinaryUniversalProposalManifestationByCanon750p1 d := fun h => notManifest (h ordinary)

example (d : RevealedDoctrineCase)
    (_adherence : d.commonAdherenceOfFaithfulUnderSacredMagisteriumManifestsOrdinaryUniversalProposal)
    (notSolemn : ¬ d.solemnMagisteriumProposesAsDivinelyRevealed)
    (notOrdinary : ¬ d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed) :
    ¬ RevealedDoctrineByCanon750p1 d := fun h => h.2.2.elim notSolemn notOrdinary

example (d : RevealedDoctrineCase) (qualifies : RevealedDoctrineByCanon750p1 d)
    (person : d.faithObligationSubject) (noDuty : ¬ d.personBoundToBelieveDoctrineByDivineAndCatholicFaith person) :
    ¬ RevealedDoctrineBeliefObligationByCanon750p1 d := fun h => noDuty (h qualifies person)

example (d : RevealedDoctrineCase) (qualifies : RevealedDoctrineByCanon750p1 d)
    (person : d.faithObligationSubject) (other : d.otherDoctrine)
    (contrary : d.otherDoctrineContraryToThisDoctrine other)
    (noAvoid : ¬ d.personBoundToAvoidOtherDoctrine person other) :
    ¬ AvoidContraryRevealedDoctrine d := fun h => noAvoid (h qualifies person other contrary)

example (d : RevealedDoctrineCase) (notQualifies : ¬ RevealedDoctrineByCanon750p1 d) :
    RevealedDoctrineBeliefObligationByCanon750p1 d ∧ AvoidContraryRevealedDoctrine d :=
  ⟨fun h => False.elim (notQualifies h), fun h => False.elim (notQualifies h)⟩

-- Archive canon 750 p1 has the same controlling Latin, with explicit
-- English obligation of faith and distinct ordinary manifestation.
example (d : RevealedDoctrineCase)
    (noDeposit : ¬ d.containedInSingleDepositOfFaithEntrustedToChurch) :
    ¬ RevealedDoctrineByCanon750p1 d := fun h => noDeposit h.2.1

example (d : RevealedDoctrineCase) (person : d.faithObligationSubject)
    (qualifies : RevealedDoctrineByCanon750p1 d)
    (rule : RevealedDoctrineBeliefObligationByCanon750p1 d) :
    d.personBoundToBelieveDoctrineByDivineAndCatholicFaith person := rule qualifies person

example (d : RevealedDoctrineCase)
    (noneContrary : ∀ other, ¬ d.otherDoctrineContraryToThisDoctrine other) :
    AvoidContraryRevealedDoctrine d := fun _ _ other h => False.elim (noneContrary other h)

-- Registered canon 750 paragraph 2: same qualifying proposition, distinct
-- duties to accept and hold firmly, and exact rejection classification.
example (d : DefinitiveTeachingCase) (faithMorals : d.concernsFaithOrMorals)
    (proposed : d.churchMagisteriumProposesDoctrineAsDefinitivelyToBeHeld)
    (safeguard : d.requiredToSafeguardDepositReverently) (expound : d.requiredToExpoundDepositFaithfully) :
    DefinitiveTeachingScopeByCanon750p2 d := ⟨faithMorals, proposed, safeguard, expound⟩

example (d : DefinitiveTeachingCase) (accept : ∀ person, d.personBoundToFirmlyAcceptDoctrine person)
    (hold : ∀ person, d.personBoundToFirmlyHoldDoctrine person) :
    DefinitiveTeachingObligationByCanon750p2 d := fun _ person => ⟨accept person, hold person⟩

example (d : DefinitiveTeachingCase) (scope : DefinitiveTeachingScopeByCanon750p2 d)
    (person : d.assentSubject) (notHold : ¬ d.personBoundToFirmlyHoldDoctrine person) :
    ¬ DefinitiveTeachingObligationByCanon750p2 d := fun h => notHold (h scope person).2

example (d : DefinitiveTeachingCase) (scope : DefinitiveTeachingScopeByCanon750p2 d)
    (person : d.assentSubject) (rejected : d.personRejectsThisDefinitivelyHeldProposition person)
    (notOpposed : ¬ d.personOpposesTeachingOfCatholicChurch person) :
    ¬ DefinitiveRejectionByCanon750p2 d := fun h => notOpposed (h scope person rejected)

example (d : DefinitiveTeachingCase)
    (outOfScope : ¬ d.requiredToExpoundDepositFaithfully) :
    DefinitiveTeachingObligationByCanon750p2 d ∧ DefinitiveRejectionByCanon750p2 d :=
  ⟨fun h => False.elim (outOfScope h.2.2.2), fun h => False.elim (outOfScope h.2.2.2)⟩

example (d : DefinitiveTeachingCase) (notRejected : ∀ person, ¬ d.personRejectsThisDefinitivelyHeldProposition person) :
    DefinitiveRejectionByCanon750p2 d := fun _ person h => False.elim (notRejected person h)

open CanonLaw.Stage4.TeachingAuthority in
example : HeresyElementsByCanon751 ⟨True, True, True, False⟩ := ⟨trivial,trivial,Or.inl trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : HeresyElementsByCanon751 ⟨True, True, False, True⟩ := ⟨trivial,trivial,Or.inr trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ HeresyElementsByCanon751 ⟨False, True, True, True⟩ := fun h => h.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ HeresyElementsByCanon751 ⟨True, False, True, True⟩ := fun h => h.2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ HeresyElementsByCanon751 ⟨True, True, False, False⟩ :=
  simple_error_alone_does_not_satisfy_modeled_heresy _ id id

open CanonLaw.Stage4.TeachingAuthority in
example : ApostasyElementsByCanon751 ⟨True⟩ := trivial

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ApostasyElementsByCanon751 ⟨False⟩ := id

open CanonLaw.Stage4.TeachingAuthority in
example : SchismElementsByCanon751 ⟨True, False⟩ := Or.inl trivial

open CanonLaw.Stage4.TeachingAuthority in
example : SchismElementsByCanon751 ⟨False, True⟩ := Or.inr trivial

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ SchismElementsByCanon751 ⟨False, False⟩ := fun h => h.elim id id

open CanonLaw.Stage4.TeachingAuthority in
example (r : NondefinitiveTeachingResponse) (pope : r.teacher = .romanPontiff)
    (authentic : r.authenticMagisteriumExercisedInThisTeaching) (topic : r.doctrineConcernsFaithOrMorals)
    (nondefinitive : ¬ r.intendsDefinitiveProclamation) : NondefinitiveTeachingScopeByCanon752 r :=
  ⟨Or.inl pope, authentic, topic, nondefinitive⟩

open CanonLaw.Stage4.TeachingAuthority in
example (r : NondefinitiveTeachingResponse) (college : r.teacher = .episcopalCollege)
    (authentic : r.authenticMagisteriumExercisedInThisTeaching) (topic : r.doctrineConcernsFaithOrMorals)
    (nondefinitive : ¬ r.intendsDefinitiveProclamation) : NondefinitiveTeachingScopeByCanon752 r :=
  ⟨Or.inr college, authentic, topic, nondefinitive⟩

open CanonLaw.Stage4.TeachingAuthority in
example (r : NondefinitiveTeachingResponse) (bishop : r.teacher = .diocesanBishop) :
    ¬ NondefinitiveTeachingScopeByCanon752 r := by
  intro h
  rcases h.1 with h | h <;> rw [bishop] at h <;> contradiction

open CanonLaw.Stage4.TeachingAuthority in
example (r : NondefinitiveTeachingResponse) (outsideTopic : ¬ r.doctrineConcernsFaithOrMorals) :
    ¬ NondefinitiveTeachingScopeByCanon752 r := fun h => outsideTopic h.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (r : NondefinitiveTeachingResponse) (rule : ResponseByCanon752 r)
    (scope : NondefinitiveTeachingScopeByCanon752 r) (person : r.faithful) :
    r.faithfulOwesReligiousSubmissionOfIntellect person ∧ r.faithfulOwesReligiousSubmissionOfWill person :=
  nondefinitive_teaching_requires_religious_submission r rule scope person

open CanonLaw.Stage4.TeachingAuthority in
example (r : NondefinitiveTeachingResponse) (rule : AvoidDisagreeingPropositionsByCanon752 r)
    (scope : NondefinitiveTeachingScopeByCanon752 r) (person : r.faithful) (p : r.proposition)
    (disagrees : r.propositionDisagreesWithThisDoctrine p) : r.faithfulBoundToTakeCareToAvoid person p :=
  canon752_faithful_bound_to_take_care_to_avoid_disagreement r rule scope person p disagrees

open CanonLaw.Stage4.TeachingAuthority in
example : AssentRequired .other = none := rfl

open CanonLaw.Stage4.TeachingAuthority in
example (x : EpiscopalTeaching) (office : EpiscopalMagisterialOffice x)
    (teaching : EpiscopalAuthenticTeachingByCanon753 x) (rule : EpiscopalSubmissionByCanon753 x)
    (person : x.faithful) (entrusted : x.faithfulEntrustedToTheseBishops person) :
    x.bishopsAreAuthenticTeachersOfFaithFor person ∧
      x.subjectOwesReligiousSubmissionOfMindToTheirAuthenticTeaching person :=
  canon753_authentic_magisterium_entails_religious_submission x office teaching rule person entrusted

open CanonLaw.Stage4.TeachingAuthority in
example (x : EpiscopalTeaching) (withoutHead : ¬ x.communionWithCollegeHead) :
    ¬ EpiscopalMagisterialOffice x := fun h => withoutHead h.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : EpiscopalTeaching) (withoutMembers : ¬ x.communionWithCollegeMembers) :
    ¬ EpiscopalMagisterialOffice x := fun h => withoutMembers h.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : EpiscopalTeaching) (bishops : x.bishopOrBishops) (head : x.communionWithCollegeHead)
    (members : x.communionWithCollegeMembers) (teaching : x.exercisesTeachingOfFaith) :
    EpiscopalMagisterialOffice x := ⟨bishops, head, members, teaching⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceAuthenticMagisteriumByApostolosSuos
    ⟨True,True,True,True,False,False,True,True,False,False⟩ :=
  fun _ => ⟨fun _ => ⟨trivial,Or.inl trivial⟩, fun _ => trivial, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceAuthenticMagisteriumByApostolosSuos
    ⟨True,True,True,False,True,True,True,True,False,False⟩ :=
  fun _ => ⟨fun _ => ⟨trivial,Or.inr ⟨trivial,trivial⟩⟩, fun _ => trivial, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceAuthenticMagisteriumByApostolosSuos
    ⟨True,True,True,False,True,False,True,True,False,False⟩ :=
  fun h => ((h trivial).1 ⟨trivial,Or.inl trivial⟩).2.elim id (fun pair => pair.2)

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceAuthenticMagisteriumByApostolosSuos
    ⟨True,True,False,True,True,True,True,True,False,False⟩ :=
  fun h => (h trivial).2.1 trivial

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceAuthenticMagisteriumByApostolosSuos
    ⟨True,True,True,True,True,True,False,False,True,True⟩ :=
  fun h => (h trivial).2.2 trivial trivial

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceAuthenticMagisteriumByApostolosSuos
    ⟨False,True,False,False,False,False,True,True,True,True⟩ := False.elim

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (constitution : x.instrumentIsConstitution)
    (doctrine : x.instrumentProposesDoctrine) (authority : x.instrumentIssuedByLegitimateChurchAuthority) :
    DoctrinalInstrumentScopeByCanon754 x := ⟨Or.inl constitution, Or.inl doctrine, authority⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (decree : x.instrumentIsDecree)
    (proscribes : x.instrumentProscribesErroneousOpinions) (authority : x.instrumentIssuedByLegitimateChurchAuthority) :
    DoctrinalInstrumentScopeByCanon754 x := ⟨Or.inr decree, Or.inr proscribes, authority⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (authority : ¬ x.instrumentIssuedByLegitimateChurchAuthority) :
    ¬ DoctrinalInstrumentScopeByCanon754 x := fun h => authority h.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (noDoctrine : ¬ x.instrumentProposesDoctrine)
    (noProscription : ¬ x.instrumentProscribesErroneousOpinions) :
    ¬ DoctrinalInstrumentScopeByCanon754 x := fun h => h.2.1.elim noDoctrine noProscription

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (scope : DoctrinalInstrumentScopeByCanon754 x)
    (rule : ObservesCanon754 x) (person : x.faithful) :
    x.faithfulBoundToObserveThisInstrument person :=
  faithful_must_observe_competent_doctrinal_decrees x rule scope person

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (scope : DoctrinalInstrumentScopeByCanon754 x)
    (rule : SpecialObservationDutyByCanon754 x) (pope : x.issuer = .romanPontiff) (person : x.faithful) :
    x.faithfulBoundBySpecialReasonToObserveThisInstrument person :=
  canon754_special_observation_duty_for_pontiff_or_college x rule scope (Or.inl pope) person

open CanonLaw.Stage4.TeachingAuthority in
example (x : TeachingObligation) (scope : DoctrinalInstrumentScopeByCanon754 x)
    (rule : SpecialObservationDutyByCanon754 x) (college : x.issuer = .episcopalCollege) (person : x.faithful) :
    x.faithfulBoundBySpecialReasonToObserveThisInstrument person :=
  canon754_special_observation_duty_for_pontiff_or_college x rule scope (Or.inr college) person

open CanonLaw.Stage4.TeachingAuthority in
example : EcumenicalDirectionByCanon755p1 ⟨True,True,True,True,True,True,True⟩ :=
  fun _ => ⟨trivial,trivial,trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ EcumenicalDirectionByCanon755p1 ⟨True,True,True,True,True,False,True⟩ :=
  fun h => (h trivial).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ EcumenicalDirectionByCanon755p1 ⟨True,True,False,True,True,True,True⟩ :=
  fun h => (h trivial).1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ EcumenicalPurposeByCanon755p1 ⟨True,False,True,True,True,True,True⟩ :=
  fun h => h.1 trivial

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ EcumenicalPurposeByCanon755p1 ⟨False,True,True,True,True,True,False⟩ :=
  fun h => h.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : EcumenicalLocalCase) (bishop : x.authority = .bishop) :
    EcumenicalLocalAuthorityByCanon755p2 x := Or.inl bishop

open CanonLaw.Stage4.TeachingAuthority in
example (x : EcumenicalLocalCase) (conference : x.authority = .episcopalConference)
    (accordingToLaw : x.conferenceActsAccordingToNormOfLaw) :
    EcumenicalLocalAuthorityByCanon755p2 x := Or.inr ⟨conference, accordingToLaw⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : EcumenicalLocalCase) (conference : x.authority = .episcopalConference)
    (withoutLaw : ¬ x.conferenceActsAccordingToNormOfLaw) :
    ¬ EcumenicalLocalAuthorityByCanon755p2 x := by
  intro h
  rcases h with bishop | h
  · rw [conference] at bishop; contradiction
  · exact withoutLaw h.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : EcumenicalLocalCase) (rule : EcumenicalPromotionAndPracticalNormsByCanon755p2 x)
    (authority : EcumenicalLocalAuthorityByCanon755p2 x) (circumstance : x.circumstance)
    (need : x.practicalNormNeededInCircumstance circumstance) :
    x.authorityChargedToImpartPracticalNormSuitedToCircumstance circumstance :=
  canon755p2_practical_norms_address_need_or_opportunity x rule authority circumstance (Or.inl need)

open CanonLaw.Stage4.TeachingAuthority in
example (x : EcumenicalLocalCase) (rule : EcumenicalPromotionAndPracticalNormsByCanon755p2 x)
    (authority : EcumenicalLocalAuthorityByCanon755p2 x) (circumstance : x.circumstance)
    (opportunity : x.practicalNormOpportuneInCircumstance circumstance) :
    x.authorityChargedToImpartPracticalNormSuitedToCircumstance circumstance :=
  canon755p2_practical_norms_address_need_or_opportunity x rule authority circumstance (Or.inr opportunity)

open CanonLaw.Stage4.TeachingAuthority in
example (x : EcumenicalLocalCase) (rule : EcumenicalPromotionAndPracticalNormsByCanon755p2 x)
    (authority : EcumenicalLocalAuthorityByCanon755p2 x) (circumstance : x.circumstance)
    (issued : x.actuallyIssuesPracticalNormInCircumstance circumstance) :
    x.issuedNormTakesAccountOfApplicableSupremeChurchAuthorityPrescripts circumstance :=
  canon755p2_actual_norm_takes_account_of_supreme_authority_prescripts x rule authority circumstance issued

open CanonLaw.Stage4.TeachingAuthority in
example : UniversalEvangelizationOffice ⟨True,True⟩ := ⟨trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ UniversalEvangelizationOffice ⟨True,False⟩ := fun h => h.2

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ UniversalEvangelizationOffice ⟨False,True⟩ := fun h => h.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParticularEvangelizationCase) (rule : ParticularEvangelizationOffice x)
    (bishop : x.bishop) (church : x.particularChurch) (entrusted : x.churchEntrustedToBishop bishop church) :
    x.bishopChargedWithGospelOfficeForChurch bishop church ∧
    x.bishopModeratorOfEntireWordMinistryForChurch bishop church :=
  canon756p2_entrusted_bishop_exercises_office_and_moderates_word_ministry x rule bishop church entrusted

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParticularEvangelizationCase) (b : x.bishop) (churches : List x.particularChurch) :
    ¬ JointEvangelizationScopeByCanon756p2 x [b] churches := by
  intro h
  have bad := h.1
  simp at bad

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParticularEvangelizationCase) (bishops : List x.bishop) (c : x.particularChurch) :
    ¬ JointEvangelizationScopeByCanon756p2 x bishops [c] := by
  intro h
  have bad := h.2.2.1
  simp at bad

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParticularEvangelizationCase) (bishops : List x.bishop) (c : x.particularChurch) :
    ¬ JointEvangelizationScopeByCanon756p2 x bishops [c,c] := by
  intro h
  have bad := h.2.2.2.1
  simp at bad

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParticularEvangelizationCase) (bishops : List x.bishop) (churches : List x.particularChurch)
    (notLawful : ¬ x.jointExerciseAccordingToNormOfLaw bishops churches) :
    ¬ JointEvangelizationScopeByCanon756p2 x bishops churches := fun h => notLawful h.2.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParticularEvangelizationCase) (b1 b2 : x.bishop) (c1 c2 : x.particularChurch)
    (differentBishops : b1 ≠ b2) (differentChurches : c1 ≠ c2)
    (lawful : x.jointExerciseAccordingToNormOfLaw [b1,b2] [c1,c2]) :
    JointEvangelizationScopeByCanon756p2 x [b1,b2] [c1,c2] := by
  exact ⟨by simp, by simp [differentBishops], by simp, by simp [differentChurches], lawful⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : OrdainedWordMinistryCase) (rule : PresbyterEvangelizationOffice x) (h : x.role = .presbyter) :
    x.presbyterCoworkerOfBishops ∧ x.presbyterChargedToAnnounceGospelOfGod :=
  presbyter_announces_gospel_in_cooperation_with_bishop x rule h

open CanonLaw.Stage4.TeachingAuthority in
example (x : OrdainedWordMinistryCase) (rule : SpecialPresbyterEvangelizationDutyByCanon757 x)
    (presbyter : x.role = .presbyter) (pastor : x.parishPastor)
    (people : x.people) (entrusted : x.peopleEntrustedToThisPresbyter people) :
    x.presbyterEspeciallyBoundToAnnounceGospelTo people :=
  canon757_pastor_or_other_care_of_souls_has_special_gospel_duty x rule presbyter (Or.inl pastor) people entrusted

open CanonLaw.Stage4.TeachingAuthority in
example (x : OrdainedWordMinistryCase) (rule : SpecialPresbyterEvangelizationDutyByCanon757 x)
    (presbyter : x.role = .presbyter) (other : x.otherPersonEntrustedWithCareOfSouls)
    (people : x.people) (entrusted : x.peopleEntrustedToThisPresbyter people) :
    x.presbyterEspeciallyBoundToAnnounceGospelTo people :=
  canon757_pastor_or_other_care_of_souls_has_special_gospel_duty x rule presbyter (Or.inr other) people entrusted

open CanonLaw.Stage4.TeachingAuthority in
example (x : OrdainedWordMinistryCase) (rule : DeaconWordMinistryByCanon757 x) (h : x.role = .deacon) :
    x.deaconChargedToServePeopleOfGodInMinistryOfWord := (rule h).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : OrdainedWordMinistryCase) (rule : DeaconWordMinistryByCanon757 x)
    (h : x.role = .deacon) (serve : x.deaconActuallyServesUnderThisMinistry)
    (noPresbyterium : ¬ x.deaconServingInCommunionWithBishopsPresbyterium) : False :=
  noPresbyterium (canon757_deacon_word_ministry_in_communion_with_bishop_and_presbyterium x rule h serve).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : OrdainedWordMinistryCase) (rule : DeaconWordMinistryByCanon757 x)
    (h : x.role = .deacon) (serve : x.deaconActuallyServesUnderThisMinistry)
    (noBishop : ¬ x.deaconServingInCommunionWithBishop) : False :=
  noBishop (canon757_deacon_word_ministry_in_communion_with_bishop_and_presbyterium x rule h serve).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedEvangelizationCase) (rule : ConsecratedEvangelicalWitness x)
    (member : x.memberOfInstituteOfConsecratedLife) (consecrated : x.personallyConsecratedToGod) :
    x.specialGospelWitnessByVirtueOfOwnConsecration :=
  consecrated_state_is_a_distinct_evangelical_witness_basis x rule member consecrated

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedEvangelizationCase) (rule : ConsecratedAssistanceByCanon758 x) (bishop : x.bishop) :
    x.bishopChargedToCallOnMembersOfInstitutesAsAppropriate bishop := rule.1 bishop

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedEvangelizationCase) (rule : ConsecratedAssistanceByCanon758 x)
    (bishop : x.bishop) (actual : x.actuallyEnlistsThisMemberToHelpProclaimGospel bishop)
    (notAppropriate : ¬ x.thisEnlistmentAppropriateToMemberAndMinistry bishop) : False :=
  notAppropriate (canon758_bishop_enlistment_of_consecrated_member_is_appropriate x rule bishop actual).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedEvangelizationCase) (rule : ConsecratedAssistanceByCanon758 x)
    (bishop : x.bishop) (actual : x.actuallyEnlistsThisMemberToHelpProclaimGospel bishop) :
    x.memberOfInstituteOfConsecratedLife := (rule.2 bishop actual).1


open CanonLaw.Stage4.ReligiousDismissal in
example (c : C694Case) (declaration : C694Declaration c)
    (noAbsenceGroundDeclared : ¬ c.declaredGround .absence)
    (noJuridicalClaim : ¬ c.declarationJuridicallyEstablishedUnderAbsenceGround) :
    C694ConcurrentDeclarationByReading c .atLeastOneEstablishedGround := by
  refine ⟨declaration, ?_, trivial⟩
  intro h
  rcases h.2.2 with issued | established
  · exact False.elim (noAbsenceGroundDeclared issued.2)
  · exact False.elim (noJuridicalClaim established)

open CanonLaw.Stage4.ReligiousDismissal in
example (c : C694Case) (member : c.memberOfInstitute) (absence : C694AbsenceGround c)
    (noAbsenceGroundDeclared : ¬ c.declaredGround .absence) :
    ¬ C694ConcurrentDeclarationByReading c .allEstablishedGrounds :=
  fun h => noAbsenceGroundDeclared (canon694p2_all_ground_reading_includes_established_absence c h member absence).2

open CanonLaw.Stage4.ReligiousDismissal in
example (c : C694Case) (reading : C694DeclarationReading) (member : c.memberOfInstitute)
    (absence : C694AbsenceGround c) (issued : c.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil)
    (_independentDeclared : c.declaredGround .notoriousDefection) (absenceDeclared : c.declaredGround .absence)
    (wrongDocument : ¬ c.confirmationGrantedForDeclaration c.declarationIdentifier) :
    ¬ C694ConcurrentDeclarationByReading c reading :=
  fun h => wrongDocument (canon694p3_same_declaration_confirmation_under_either_reading c reading h member absence ⟨issued, absenceDeclared⟩).1

open CanonLaw.Stage4.ReligiousDismissal in
example (c : C694Case) (reading : C694DeclarationReading) (member : c.memberOfInstitute)
    (absence : C694AbsenceGround c) (issued : c.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil)
    (absenceDeclared : c.declaredGround .absence) (rule : C694ConcurrentDeclarationByReading c reading) :
    c.confirmationGrantedForDeclaration c.declarationIdentifier ∧ C694p3ConfirmationCompetence c :=
  canon694p3_same_declaration_confirmation_under_either_reading c reading rule member absence ⟨issued, absenceDeclared⟩

open CanonLaw.Stage4.ReligiousDismissal in
example (c : C694Case)
    (defection : c.declaredGround .notoriousDefection) (notEstablished : ¬ c.notoriouslyDefectedFromCatholicFaith)
    (member : c.memberOfInstitute) (marriage : C694MarriageGround c) : ¬ C694Declaration c :=
  fun h => notEstablished ((h ⟨member, Or.inr (Or.inl marriage)⟩).2.2.2.2.2 .notoriousDefection defection)


-- A concrete concurrent-ground case has real notorious defection and
-- matured absence, no marriage, and one identified declaration of fact.
def concurrentC694Declaration (includeAbsence : Prop) (confirmationId : Nat) : C694Case where
  memberOfInstitute := True
  notoriouslyDefectedFromCatholicFaith := True
  contractedMarriage := False
  attemptedMarriage := False
  attemptedMarriageOnlyCivilly := False
  absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2 := True
  continuousAbsenceCompletedMonths := 12
  sameMemberCurrentlyUnlocatable := True
  sameMemberUnlocatableThroughoutRequiredContinuousPeriod := True
  absenceCaseWithinNonretroactiveScopeFrom10April2019 := True
  competentSuperiorConductsDiligentSearchesForMember := True
  competentSuperiorDocumentsSearchesAndContactAttemptsVerifiably := True
  searchesResultInMemberRemainingUnlocatable := True
  competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo := True
  completedMonthsSinceEstablishedUnlocatabilityDayAQuo := 12
  memberHeldDismissedIpsoFacto := True
  declarationOfFactIssuedByMajorSuperiorWithOwnCouncil := True
  proofsCollectedBeforeDeclaration := True
  declarationIssuedWithoutDelay := True
  declarationForJuridicalEstablishmentOfDismissal := True
  declarationIdentifier := 101
  declaredGround ground := ground = .notoriousDefection ∨ (includeAbsence ∧ ground = .absence)
  juridicallyEstablishedGroundForDeclaration _ _ := False
  confirmationGrantedForDeclaration identifier := identifier = confirmationId
  instituteOfDiocesanRight := False
  confirmingAuthorityForDeclaration _ := .holySee

theorem concurrentC694DeclarationActualAbsence (includeAbsence : Prop) (confirmationId : Nat) :
    C694AbsenceGround (concurrentC694Declaration includeAbsence confirmationId) :=
  ⟨trivial, by simp [concurrentC694Declaration], trivial, trivial, trivial, by simp [concurrentC694Declaration]⟩

theorem concurrentC694DeclarationCommonRule (includeAbsence : Prop) (confirmationId : Nat) :
    C694Declaration (concurrentC694Declaration includeAbsence confirmationId) := by
  intro _
  refine ⟨trivial, trivial, trivial, trivial, ⟨.notoriousDefection, Or.inl rfl⟩, ?_⟩
  intro ground declared
  rcases declared with independent | ⟨_, absence⟩
  · subst ground; exact trivial
  · subst ground; exact concurrentC694DeclarationActualAbsence includeAbsence confirmationId

-- Defection-only declaration, even though both grounds factually apply.
example : C694ConcurrentDeclarationByReading (concurrentC694Declaration False 999) .atLeastOneEstablishedGround := by
  refine ⟨concurrentC694DeclarationCommonRule False 999, ?_, trivial⟩
  intro h
  have noIssued : ¬ (concurrentC694Declaration False 999).declarationIssuedUnderAbsenceGround := by
    intro issued
    rcases issued.2 with independent | absent
    · contradiction
    · exact absent.1
  exact False.elim (h.2.2.elim noIssued id)

-- The alternative requiring every established ground rejects that very case.
example : ¬ C694ConcurrentDeclarationByReading (concurrentC694Declaration False 999) .allEstablishedGrounds := by
  intro h
  have declared := canon694p2_all_ground_reading_includes_established_absence _ h trivial
    (concurrentC694DeclarationActualAbsence False 999)
  rcases declared.2 with independent | absent
  · contradiction
  · exact absent.1

-- A mixed-ground declaration confirmed on its own identity is compliant under both readings.
example : C694ConcurrentDeclarationByReading (concurrentC694Declaration True 101) .allEstablishedGrounds := by
  refine ⟨concurrentC694DeclarationCommonRule True 101, ?_, ?_⟩
  · intro _
    exact ⟨⟨trivial, Or.inr ⟨trivial,rfl⟩⟩, rfl, Or.inl ⟨id,rfl⟩⟩
  · intro _ ground applies
    cases ground with
    | notoriousDefection => exact Or.inl rfl
    | marriage => exact False.elim (applies.elim id (fun h => h.elim id id))
    | absence => exact Or.inr ⟨trivial,rfl⟩

-- Confirmation attached to a different identifier cannot satisfy the mixed declaration.
example (reading : C694DeclarationReading) :
    ¬ C694ConcurrentDeclarationByReading (concurrentC694Declaration True 999) reading := by
  intro rule
  have correctId := (canon694p3_same_declaration_confirmation_under_either_reading _ reading rule trivial
    (concurrentC694DeclarationActualAbsence True 999) ⟨trivial, Or.inr ⟨trivial,rfl⟩⟩).1
  change 101 = 999 at correctId
  omega


open CanonLaw.Stage4.SecularInstitutesAndSocieties in
example (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (reading : C694DeclarationReading)
    (qualified : a.canon694DeclarationReadingEstablishedAsApplicable reading) :
    C694ConcurrentDeclarationByReading (Canon746AdaptedCanon694Case s a) reading :=
  canon746_qualified_concurrent_ground_reading_applies_to_adapted_declaration s a rule reading qualified

open CanonLaw.Stage4.TeachingAuthority in
example : LayEvangelicalWitness ⟨True,True,True,True,True,True,False,False,False⟩ :=
  fun _ => ⟨trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ LayEvangelicalWitness ⟨True,True,True,True,False,True,False,False,False⟩ :=
  fun h => (h ⟨trivial,trivial,trivial⟩).2

open CanonLaw.Stage4.TeachingAuthority in
example : LayWordMinistryCallByCanon759 ⟨True,True,True,True,True,True,False,False,False⟩ :=
  ⟨fun _ => trivial, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ LayWordMinistryCallByCanon759 ⟨True,True,True,True,True,True,True,False,True⟩ :=
  fun h => (h.2 trivial).2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ LayWordMinistryCallByCanon759 ⟨True,True,True,True,True,True,True,True,False⟩ :=
  fun h => (h.2 trivial).2.2

open CanonLaw.Stage4.TeachingAuthority in
example : LayWordMinistryCallByCanon759 ⟨True,True,False,True,True,True,False,False,False⟩ :=
  ⟨fun _ => trivial, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : WordMinistryWithinCanon760 ⟨True,True,True,True,True,True,True,True⟩ :=
  fun _ => ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ WordMinistryWithinCanon760 ⟨True,True,True,False,True,True,True,True⟩ :=
  fun h => (h trivial).2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ WordMinistryWithinCanon760 ⟨True,True,True,True,True,True,False,True⟩ :=
  fun h => (h trivial).2.2.2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ WordMinistryWithinCanon760 ⟨True,True,True,True,True,True,True,False⟩ :=
  fun h => (h trivial).2.2.2.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example : WordMinistryWithinCanon760 ⟨False,False,False,False,False,False,False,False⟩ := False.elim

open CanonLaw.Stage4.TeachingAuthority in
example (x : WordMinistryMediaCase) (rule : WordMinistryUsesAvailableMeans x)
    (available : x.mediumAvailableForChristianDoctrineProclamation .academy) :
    x.mediumToBeUsedForChristianDoctrineProclamation .academy :=
  canon761_available_doctrine_medium_is_to_be_used x rule .academy available

open CanonLaw.Stage4.TeachingAuthority in
example (x : WordMinistryMediaCase) (noCatechesis : ¬ x.catecheticalInstructionAlwaysHoldsPrincipalPlace) :
    ¬ WordMinistryUsesAvailableMeans x := fun h => noCatechesis h.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : WordMinistryMediaCase) (noPreaching : ¬ x.preachingAlwaysHoldsPrincipalPlace) :
    ¬ WordMinistryUsesAvailableMeans x := fun h => noPreaching h.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : WordMinistryMediaCase) (rule : WordMinistryPublicDeclarationsByCanon761 x)
    (d : x.publicDeclaration) (press : x.declarationDiffusesChristianDoctrineThroughPress d) :
    x.declarationMadeByLegitimateAuthority d ∧ x.declarationMadeOnOccasionOfSpecificEvent d :=
  canon761_public_doctrine_declaration_requires_legitimate_authority_and_event x rule d (Or.inl press)

open CanonLaw.Stage4.TeachingAuthority in
example (x : WordMinistryMediaCase) (rule : WordMinistryPublicDeclarationsByCanon761 x)
    (d : x.publicDeclaration) (other : x.declarationDiffusesChristianDoctrineThroughOtherSocialCommunication d)
    (noEvent : ¬ x.declarationMadeOnOccasionOfSpecificEvent d) : False :=
  noEvent (rule d (Or.inr other)).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : WordMinistryMediaCase) (rule : WordMinistryPublicDeclarationsByCanon761 x)
    (d : x.publicDeclaration) (other : x.declarationDiffusesChristianDoctrineThroughOtherSocialCommunication d)
    (noAuthority : ¬ x.declarationMadeByLegitimateAuthority d) : False :=
  noAuthority (rule d (Or.inr other)).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : SacredMinisterPreachingCase) (rule : WordAssembleDuty x)
    (minister : x.sacredMinister) (audience : x.audience) :
    x.sacredMinisterBoundToEsteemPreachingOfficeHighly minister ∧
      x.sacredMinisterHasPrincipalDutyOfProclaimingGospelOfGodTo minister audience :=
  word_assembly_obligation_is_explicit x rule minister audience

open CanonLaw.Stage4.TeachingAuthority in
example (x : SacredMinisterPreachingCase) (rule : WordAssembleDuty x)
    (person : x.person) (priest : x.priest) (faithful : x.personBelongsToPeopleOfGod person) :
    x.permittedToRequestWordOfLivingGodFromPriest person priest :=
  canon762_people_of_god_may_request_word_of_living_god_from_priests x rule person priest faithful

open CanonLaw.Stage4.TeachingAuthority in
example (x : SacredMinisterPreachingCase) (minister : x.sacredMinister)
    (noEsteem : ¬ x.sacredMinisterBoundToEsteemPreachingOfficeHighly minister) : ¬ WordAssembleDuty x :=
  fun h => noEsteem (h.2.2.1 minister)

open CanonLaw.Stage4.TeachingAuthority in
example (x : SacredMinisterPreachingCase) (minister : x.sacredMinister) (audience : x.audience)
    (excluded : ¬ x.sacredMinisterHasPrincipalDutyOfProclaimingGospelOfGodTo minister audience) : ¬ WordAssembleDuty x :=
  fun h => excluded (h.2.2.2 minister audience)

open CanonLaw.Stage4.TeachingAuthority in
example (x : SacredMinisterPreachingCase) (person : x.person) (priest : x.priest)
    (personOfGod : x.personBelongsToPeopleOfGod person) (notPermitted : ¬ x.permittedToRequestWordOfLivingGodFromPriest person priest) :
    ¬ WordAssembleDuty x := fun h => notPermitted (h.2.1 person priest personOfGod)

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (role : x.role = .bishop) (bishop : x.bishop)
    (noRefusal : ¬ BishopPreachingRefusalByCanon763 x)
    (_religious : x.religiousChurchOrOratory) (_noReligiousPermission : ¬ x.religiousSuperiorLicense) :
    MayPreachInChurch x := Or.inl ⟨role,bishop,noRefusal⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (role : x.role = .bishop) (refusal : BishopPreachingRefusalByCanon763 x)
    (_rectorConsent : x.rectorConsent) (_mission : x.authorizedMission) :
    ¬ MayPreachInChurch x := canon763_express_local_bishop_refusal_blocks_bishops_preaching_route x role refusal

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (role : x.role = .bishop) (bishop : x.bishop)
    (notExpress : ¬ x.refusalExpress) : BishopPreachingRight x :=
  ⟨role, bishop, fun h => notExpress h.2.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (role : x.role = .bishop) (bishop : x.bishop)
    (notThisCase : ¬ x.refusalConcernsThisParticularPreachingCase) : BishopPreachingRight x :=
  ⟨role, bishop, fun h => notThisCase h.2.2⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (role : x.role = .bishop) (bishop : x.bishop)
    (notLocalBishop : ¬ x.refusalIssuedByLocalBishopForThisPlace) : BishopPreachingRight x :=
  ⟨role, bishop, fun h => notLocalBishop h.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (deacon : x.role = .deacon)
    (notWithdrawn : ¬ x.competentOrdinaryWithdrewGeneralPreachingFaculty) :
    GeneralPreachingFaculty x := ⟨Or.inr deacon, notWithdrawn⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (presbyter : x.role = .presbyter)
    (notWithdrawn : ¬ x.competentOrdinaryWithdrewGeneralPreachingFaculty) :
    GeneralPreachingFaculty x := ⟨Or.inl presbyter, notWithdrawn⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (withdrawn : x.competentOrdinaryWithdrewGeneralPreachingFaculty) :
    ¬ GeneralPreachingFaculty x := fun h => h.2 withdrawn

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (restricted : x.competentOrdinaryRestrictedFacultyForThisCase) :
    ¬ ExerciseGeneralPreachingFacultyByCanon764 x := fun h => h.2.1 restricted

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (faculty : GeneralPreachingFaculty x)
    (notRestricted : ¬ x.competentOrdinaryRestrictedFacultyForThisCase)
    (presumedConsent : x.presumedConsent)
    (particularLaw : x.particularLawRequiresExpressPreachingPermissionInThisCase → x.expressPreachingPermissionUnderParticularLaw)
    (religiousLicense : ReligiousPreachingLicenseScopeByCanon765 x → EffectiveReligiousPreachingLicenseByCanon765 x) :
    ExerciseGeneralPreachingFacultyByCanon764 x :=
  ⟨faculty, notRestricted, fun _ => Or.inr presumedConsent, particularLaw, religiousLicense⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (requiresExpress : x.particularLawRequiresExpressPreachingPermissionInThisCase)
    (noExpress : ¬ x.expressPreachingPermissionUnderParticularLaw) :
    ¬ ExerciseGeneralPreachingFacultyByCanon764 x := fun h => noExpress (h.2.2.2.1 requiresExpress)

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (scope : ReligiousPreachingLicenseScopeByCanon765 x)
    (notLicensed : ¬ x.religiousSuperiorLicense)
    (noChaplainException : ¬ ChaplainOfficePreachingExceptionByCanon765 x) : ¬ ExerciseGeneralPreachingFacultyByCanon764 x :=
  fun h => (canon764_preserves_canon765_religious_superior_license x h scope).elim
    (fun valid => notLicensed valid.1) noChaplainException


open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (church : x.venue = .church)
    (_applicabilityDenied : ¬ x.churchRectorConsentApplicableToThisExercise)
    (noExpress : ¬ x.rectorConsent) (noPresumed : ¬ x.presumedConsent) :
    ¬ ExerciseGeneralPreachingFacultyByCanon764 x :=
  fun h => (h.2.2.1 (Or.inl church)).elim noExpress noPresumed


-- Positive affirmative-duty interpretation of c729: the common scheme
-- and the additional constitutional determination are jointly satisfied.
example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (common : C729SecularDismissalRules c)
    (determination : c.constitutionDeterminesOtherDismissalCauses) :
    C729SecularDismissalRules c ∧ C729AdditionalConstitutionalDuty c :=
  ⟨common, fun _ => determination⟩

example {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (affirmative : C729SecularDismissalRules c ∧ C729AdditionalConstitutionalDuty c)
    (member : c.memberOfSecularInstitute) : c.constitutionDeterminesOtherDismissalCauses :=
  affirmative.2 member


open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (scope : ReligiousPreachingLicenseScopeByCanon765 x)
    (license : x.religiousSuperiorLicense) (competent : x.licensingSuperiorCompetentUnderInstituteConstitutions) :
    MayPreachInReligiousChurch x := ⟨scope, Or.inl ⟨license, competent⟩⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (notCompetent : ¬ x.licensingSuperiorCompetentUnderInstituteConstitutions)
    (noChaplainException : ¬ ChaplainOfficePreachingExceptionByCanon765 x) : ¬ MayPreachInReligiousChurch x :=
  fun h => h.2.elim (fun license => notCompetent license.2) noChaplainException

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (bishop : x.role = .bishop) : ¬ ReligiousPreachingLicenseScopeByCanon765 x :=
  fun h => h.1 bishop

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (publicAudience : ¬ x.preachingToReligiousWhoBelongToInstituteOfThisVenue) :
    ¬ ReligiousPreachingLicenseScopeByCanon765 x := fun h => publicAudience h.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (scope : ReligiousPreachingLicenseScopeByCanon765 x)
    (presbyter : x.role = .presbyter) (chaplain : x.preacherIsChaplainOfThisReligiousHouse)
    (entrusted : x.religiousAudienceEntrustedToChaplainPastoralCare)
    (qualified : x.chaplainOfficeSufficesForThisPreachingByQualifiedInterpretation)
    (_noLicense : ¬ x.religiousSuperiorLicense) : MayPreachInReligiousChurch x :=
  ⟨scope, Or.inr ⟨presbyter,chaplain,entrusted,qualified⟩⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (scope : ReligiousPreachingLicenseScopeByCanon765 x)
    (noLicense : ¬ x.religiousSuperiorLicense)
    (_chaplain : x.preacherIsChaplainOfThisReligiousHouse) :
    ¬ ReligiousPreachingStrictLicenseReadingByCanon765 x := fun h => noLicense (h scope).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (license : ValidReligiousPreachingLicenseByCanon765 x) :
    ReligiousPreachingStrictLicenseReadingByCanon765 x ∧ ReligiousPreachingChaplainReadingByCanon765 x :=
  ⟨fun _ => license, fun _ => Or.inl license⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (lay : x.role = .layFaithful) (church : x.venue = .church)
    (necessity : x.necessityRequiresLayPreachingInTheseCircumstances)
    (norms : x.applicableConferencePreachingPrescriptsObserved)
    (notHomily : ¬ x.proposedPreachingIsHomily) :
    LayPreachingException x := ⟨lay, Or.inl church, Or.inl necessity, norms, notHomily⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (lay : x.role = .layFaithful) (oratory : x.venue = .oratory)
    (usefulness : x.usefulnessRecommendsLayPreachingInThisParticularCase)
    (norms : x.applicableConferencePreachingPrescriptsObserved)
    (notHomily : ¬ x.proposedPreachingIsHomily) :
    LayPreachingException x := ⟨lay, Or.inr oratory, Or.inr usefulness, norms, notHomily⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (admitted : LayPreachingAdmissionByCanon766 x) :
    MayPreachInChurch x := Or.inr (Or.inr admitted)

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (homily : x.proposedPreachingIsHomily) :
    ¬ LayPreachingAdmissionByCanon766 x := fun h => canon766_lay_admission_does_not_include_reserved_homily x h homily

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (notAdmitted : ¬ x.actualLayPreachingAdmissionGrantedByCompetentAuthority) :
    ¬ LayPreachingAdmissionByCanon766 x := fun h => notAdmitted h.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (notNorms : ¬ x.applicableConferencePreachingPrescriptsObserved) :
    ¬ LayPreachingException x := fun h => notNorms h.2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (applicable : x.ecclesiaeDeMysterioAppliesToThisLayAdmission)
    (noRecognitio : ¬ x.relevantConferencePreachingPrescriptsReceivedApostolicSeeRecognitio) :
    ¬ LayAdmissionConditionsByEcclesiaeDeMysterio x := fun h => noRecognitio (h applicable).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (applicable : x.ecclesiaeDeMysterioAppliesToThisLayAdmission)
    (ordinary : x.admissionTreatedAsOrdinaryPractice) :
    ¬ LayAdmissionConditionsByEcclesiaeDeMysterio x := fun h => (h applicable).2.2 ordinary

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (recognitio : x.relevantConferencePreachingPrescriptsReceivedApostolicSeeRecognitio)
    (supply : x.admissionSuppliesForSacredMinisters) (notOrdinary : ¬ x.admissionTreatedAsOrdinaryPractice) :
    LayAdmissionConditionsByEcclesiaeDeMysterio x := fun _ => ⟨recognitio, Or.inl supply, notOrdinary⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (recognitio : x.relevantConferencePreachingPrescriptsReceivedApostolicSeeRecognitio)
    (particular : x.admissionForParticularReasonForeseenByUniversalOrConferenceLaw)
    (notOrdinary : ¬ x.admissionTreatedAsOrdinaryPractice) :
    LayAdmissionConditionsByEcclesiaeDeMysterio x := fun _ => ⟨recognitio, Or.inr particular, notOrdinary⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (applicable : x.redemptionisSacramentumAppliesToThisLayAdmission)
    (withinMass : x.proposedLayPreachingWithinMass) : ¬ LayAdmissionConditionsByRedemptionisSacramentum x :=
  fun h => (h applicable).1 withinMass

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (applicable : x.redemptionisSacramentumAppliesToThisLayAdmission)
    (notOrdinaryGrant : ¬ x.localOrdinaryGrantsLayAdmissionForThisAct) :
    ¬ LayAdmissionConditionsByRedemptionisSacramentum x := fun h => notOrdinaryGrant (h applicable).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (applicable : x.redemptionisSacramentumAppliesToThisLayAdmission)
    (noShortage : ¬ x.shortageOfSacredMinistersInThisPlaceRequiresSupply) :
    ¬ LayAdmissionConditionsByRedemptionisSacramentum x := fun h => noShortage (h applicable).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingCase) (outsideMass : ¬ x.proposedLayPreachingWithinMass)
    (shortage : x.shortageOfSacredMinistersInThisPlaceRequiresSupply)
    (notOrdinary : ¬ x.admissionTreatedAsOrdinaryPractice)
    (localGrant : x.localOrdinaryGrantsLayAdmissionForThisAct) :
    LayAdmissionConditionsByRedemptionisSacramentum x := fun _ => ⟨outsideMass, shortage, notOrdinary, localGrant⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (bishop : h.ministerOrder = .bishop)
    (notDismissed : ¬ h.ministerDismissedFromClericalStateOrLeftSacredMinistry) :
    HomilyMinisterQualified h := ⟨Or.inl bishop, fun _ => notDismissed⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (presbyter : h.ministerOrder = .presbyter)
    (notDismissed : ¬ h.ministerDismissedFromClericalStateOrLeftSacredMinistry) :
    HomilyMinisterQualified h := ⟨Or.inr (Or.inl presbyter), fun _ => notDismissed⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (deacon : h.ministerOrder = .deacon)
    (notDismissed : ¬ h.ministerDismissedFromClericalStateOrLeftSacredMinistry) :
    HomilyMinisterQualified h := ⟨Or.inr (Or.inr deacon), fun _ => notDismissed⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (lay : h.ministerOrder = .nonOrdained)
    (actual : h.liturgicalHomily) (mass : h.withinEucharisticCelebration)
    (_priorCustom : h.priorNormOrCustomAllowsLayMassHomily) : ¬ HomilyReservationByCanon767p1 h := by
  intro rule
  have ordained := (canon767p1_eucharistic_homily_requires_qualified_ordained_minister h rule actual mass).1
  rcases ordained with bishop | priest | deacon <;> rw [lay] at * <;> contradiction

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (applicable : h.ecclesiaeDeMysterioAppliesToThisHomily)
    (outsideMass : ¬ h.withinEucharisticCelebration) (lay : h.ministerOrder = .nonOrdained)
    (law : h.applicableLawOrLiturgicalNormPermitsNonOrdainedHomilyOutsideEucharist)
    (conditions : h.conditionsOfSuchNonEucharisticLawOrNormObserved) :
    NonEucharisticNonOrdainedHomilyByEcclesiaeDeMysterio h := ⟨applicable,outsideMass,lay,law,conditions⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (noLaw : ¬ h.applicableLawOrLiturgicalNormPermitsNonOrdainedHomilyOutsideEucharist) :
    ¬ NonEucharisticNonOrdainedHomilyByEcclesiaeDeMysterio h := fun qualified => noLaw qualified.2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (applies : h.authentic1987InterpretationAppliesToThisDispensation)
    (dispensation : h.diocesanBishopCompetentToDispenseFromHomilyReservation) :
    ¬ HomilyDispensationBy1987Interpretation h := fun rule => rule applies dispensation

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (applies : h.ecclesiaeDeMysterioAppliesToThisHomily)
    (dismissed : h.ministerDismissedFromClericalStateOrLeftSacredMinistry) : ¬ HomilyMinisterQualified h :=
  fun hq => hq.2 applies dismissed

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (route : h.massDeliveryRoute = .celebrant)
    (presbyter : h.ministerOrder = .presbyter) (celebrant : h.ministerIsPriestCelebratingMass) :
    MassHomilyMinisterRouteByRedemptionisSacramentum h := by
  rw [MassHomilyMinisterRouteByRedemptionisSacramentum, route]
  exact ⟨Or.inr presbyter, celebrant⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (route : h.massDeliveryRoute = .entrustedConcelebrant)
    (presbyter : h.ministerOrder = .presbyter) (concelebrant : h.ministerIsConcelebratingPriestEntrustedByCelebrant) :
    MassHomilyMinisterRouteByRedemptionisSacramentum h := by
  rw [MassHomilyMinisterRouteByRedemptionisSacramentum, route]
  exact ⟨Or.inr presbyter, concelebrant⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (route : h.massDeliveryRoute = .entrustedDeacon)
    (deacon : h.ministerOrder = .deacon) (entrusted : h.deaconEntrustedByCelebrantOnOccasionAccordingToCircumstances) :
    MassHomilyMinisterRouteByRedemptionisSacramentum h := by
  rw [MassHomilyMinisterRouteByRedemptionisSacramentum, route]
  exact ⟨deacon, entrusted⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (route : h.massDeliveryRoute = .attendingBishopOrPresbyter)
    (bishop : h.ministerOrder = .bishop) (cause : h.particularCaseAndJustCauseForAttendingMinisterToGiveHomily)
    (unable : h.attendingMinisterCannotConcelebrate) :
    MassHomilyMinisterRouteByRedemptionisSacramentum h := by
  rw [MassHomilyMinisterRouteByRedemptionisSacramentum, route]
  exact ⟨Or.inl bishop, cause, unable⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (route : h.massDeliveryRoute = .attendingBishopOrPresbyter)
    (noCause : ¬ h.particularCaseAndJustCauseForAttendingMinisterToGiveHomily) :
    ¬ MassHomilyMinisterRouteByRedemptionisSacramentum h := by
  rw [MassHomilyMinisterRouteByRedemptionisSacramentum, route]
  exact fun h => noCause h.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (noChristianLife : ¬ h.normsOfChristianLifeExplainedThroughLiturgicalYearInHomilies) :
    ¬ HomilyContentByCanon767p1 h := fun rule => noChristianLife rule.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (mass : h.withinEucharisticCelebration)
    (sunday : h.celebratedOnSunday) (people : h.massCelebratedWithCongregation) :
    HomilyRequiredDayScopeByCanon767p2 h := ⟨mass, Or.inl sunday, people⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (mass : h.withinEucharisticCelebration)
    (holyDay : h.celebratedOnHolyDayOfObligation) (people : h.massCelebratedWithCongregation) :
    HomilyRequiredDayScopeByCanon767p2 h := ⟨mass, Or.inr holyDay, people⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (notCongregation : ¬ h.massCelebratedWithCongregation) :
    ¬ HomilyRequiredDayScopeByCanon767p2 h := fun h => notCongregation h.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (scope : HomilyRequiredDayScopeByCanon767p2 h)
    (rule : RequiredHomily h) (noGrave : ¬ h.graveCauseForOmittingHomily) :
    h.homilyRequiredToBeGiven := canon767p2_sunday_or_obligation_day_mass_requires_homily h rule scope noGrave

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (scope : HomilyRequiredDayScopeByCanon767p2 h)
    (omitted : ¬ h.liturgicalHomily) (noGrave : ¬ h.graveCauseForOmittingHomily) : ¬ RequiredHomily h :=
  fun rule => noGrave (canon767p2_omission_of_required_day_homily_requires_grave_cause h rule scope omitted)

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (grave : h.graveCauseForOmittingHomily) : RequiredHomily h :=
  fun _ => ⟨fun noGrave => False.elim (noGrave grave), fun _ => grave⟩

open CanonLaw.Stage4.TeachingAuthority in
example {Mass : Type} (homilies : Mass → HomilyPerformance)
    (rule : AllRequiredDaysHomilyByCanon767p2 Mass homilies) (mass : Mass)
    (scope : HomilyRequiredDayScopeByCanon767p2 (homilies mass))
    (omitted : ¬ (homilies mass).liturgicalHomily) :
    (homilies mass).graveCauseForOmittingHomily :=
  canon767p2_omission_of_required_day_homily_requires_grave_cause (homilies mass) (rule mass) scope omitted

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h)
    (_notGiven : ¬ h.liturgicalHomily) : h.homilyStronglyRecommended :=
  recommended_other_day_homily_depends_on_sufficient_assembly h rule scope

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (insufficient : ¬ h.sufficientCongregation) :
    ¬ WeekdayHomilyRecommendationScopeByCanon767p3 h := fun scope => insufficient scope.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h) (advent : h.duringAdvent) :
    h.homilyEspeciallyRecommendedForOccasion :=
  canon767p3_advent_lent_feast_or_sorrow_particularly_recommend_homily h rule scope (Or.inl advent)

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h) (lent : h.duringLent) :
    h.homilyEspeciallyRecommendedForOccasion :=
  canon767p3_advent_lent_feast_or_sorrow_particularly_recommend_homily h rule scope (Or.inr (Or.inl lent))

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h) (feast : h.occasionOfFeastDay) :
    h.homilyEspeciallyRecommendedForOccasion :=
  canon767p3_advent_lent_feast_or_sorrow_particularly_recommend_homily h rule scope (Or.inr (Or.inr (Or.inl feast)))

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h) (sorrow : h.occasionOfSorrowfulEvent) :
    h.homilyEspeciallyRecommendedForOccasion :=
  canon767p3_advent_lent_feast_or_sorrow_particularly_recommend_homily h rule scope (Or.inr (Or.inr (Or.inr sorrow)))

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyOversightCase) (rule : PastorEnsuresHomilyCompliance h)
    (officer : h.officeholder) (church : h.church) (pastor : h.parishPastorOfChurch officer church) :
    h.chargedToEnsureConscientiousObservance officer church .liturgicalNatureAndMinisterReservation :=
  pastor_homily_compliance_duty_is_explicit h rule officer church (Or.inl pastor) _

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyOversightCase) (rule : PastorEnsuresHomilyCompliance h)
    (officer : h.officeholder) (church : h.church) (rector : h.rectorOfChurch officer church) :
    h.chargedToEnsureConscientiousObservance officer church .sacredTextAndDoctrineThroughLiturgicalYear ∧
    h.chargedToEnsureConscientiousObservance officer church .requiredDaysAndGraveCauseException ∧
    h.chargedToEnsureConscientiousObservance officer church .weekdayRecommendationAndSpecialOccasions :=
  ⟨rule officer church (Or.inr rector) _, rule officer church (Or.inr rector) _, rule officer church (Or.inr rector) _⟩

open CanonLaw.Stage4.TeachingAuthority in
example (h : HomilyOversightCase) (officer : h.officeholder) (church : h.church)
    (rector : h.rectorOfChurch officer church)
    (omittedDuty : ¬ h.chargedToEnsureConscientiousObservance officer church .weekdayRecommendationAndSpecialOccasions) :
    ¬ PastorEnsuresHomilyCompliance h := fun rule => omittedDuty (rule officer church (Or.inr rector) _)

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingPrioritiesCase) (rule : PreachingContentByCanon768 x)
    (preacher : x.preacherOfDivineWord) (person : x.person) (faithful : x.personAmongChristianFaithful person)
    (p : x.proposition) (belief : x.propositionRequiredToBeBelievedForGodsGloryAndHumanSalvation p) :
    x.preacherBoundToProposeBeliefPrincipallyTo person p := (rule preacher person faithful).1 p belief

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingPrioritiesCase) (rule : PreachingContentByCanon768 x)
    (preacher : x.preacherOfDivineWord) (person : x.person) (faithful : x.personAmongChristianFaithful person)
    (a : x.action) (conduct : x.actionRequiredToBeDoneForGodsGloryAndHumanSalvation a) :
    x.preacherBoundToProposeActionPrincipallyTo person a := (rule preacher person faithful).2 a conduct

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingPrioritiesCase) (preacher : x.preacherOfDivineWord)
    (person : x.person) (faithful : x.personAmongChristianFaithful person) (a : x.action)
    (conduct : x.actionRequiredToBeDoneForGodsGloryAndHumanSalvation a)
    (ignored : ¬ x.preacherBoundToProposeActionPrincipallyTo person a) :
    ¬ PreachingContentByCanon768 x := fun h => ignored ((h preacher person faithful).2 a conduct)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MagisterialSocialDoctrineCase) (rule : HumanDignitySocialDoctrineByCanon768 x)
    (preacher : x.preacherOfDivineWord) (person : x.person) (faithful : x.personAmongFaithful person)
    (doctrine : x.doctrine) (magisterium : x.churchMagisteriumProposesDoctrineOn doctrine .humanFreedom) :
    x.preacherBoundToImpartDoctrineToFaithful person doctrine :=
  preaching_proposes_magisterial_human_dignity_and_social_teaching x rule preacher person faithful doctrine _ magisterium

open CanonLaw.Stage4.TeachingAuthority in
example (x : MagisterialSocialDoctrineCase) (preacher : x.preacherOfDivineWord)
    (person : x.person) (faithful : x.personAmongFaithful person) (doctrine : x.doctrine)
    (magisterium : x.churchMagisteriumProposesDoctrineOn doctrine .familyStability)
    (omitted : ¬ x.preacherBoundToImpartDoctrineToFaithful person doctrine) :
    ¬ HumanDignitySocialDoctrineByCanon768 x :=
  fun h => omitted (h preacher person faithful doctrine _ magisterium)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MagisterialSocialDoctrineCase) (rule : HumanDignitySocialDoctrineByCanon768 x)
    (preacher : x.preacherOfDivineWord) (person : x.person) (faithful : x.personAmongFaithful person)
    (doctrine : x.doctrine)
    (magisterium : x.churchMagisteriumProposesDoctrineOn doctrine .orderingTemporalAffairsAccordingToDivineOrder) :
    x.preacherBoundToImpartDoctrineToFaithful person doctrine :=
  rule preacher person faithful doctrine _ magisterium

open CanonLaw.Stage4.TeachingAuthority in
example : HumanDignitySocialDoctrineByCanon768
    { preacherOfDivineWord := True, person := Unit, personAmongFaithful := fun _ => True
      doctrine := Unit, churchMagisteriumProposesDoctrineOn := fun _ _ => False
      preacherBoundToImpartDoctrineToFaithful := fun _ _ => False } :=
  fun _ _ _ _ _ h => False.elim h

open CanonLaw.Stage4.TeachingAuthority in
example : PreachingAdaptsToAudienceAndTime ⟨True,True,True⟩ := fun _ => ⟨trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ PreachingAdaptsToAudienceAndTime ⟨True,False,True⟩ := fun h => (h trivial).1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ PreachingAdaptsToAudienceAndTime ⟨True,True,False⟩ := fun h => (h trivial).2

open CanonLaw.Stage4.TeachingAuthority in
example : PreachingAdaptsToAudienceAndTime ⟨False,False,False⟩ := False.elim

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishSpecialPreachingCase) (rule : ParishSpecialPreachingDutyByCanon770 x)
    (pastor : x.parishPastor) (time : x.time) (due : x.timeForPeriodicSpecialPreaching time) :
    x.pastorChargedToArrangeSpecialPreaching time := rule pastor time due

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishSpecialPreachingCase)
    (exercises : ∀ t, x.spiritualExercisesArranged t) (missions : ∀ t, x.sacredMissionsArranged t)
    (norms : ∀ t, x.arrangementConformsToDiocesanBishopPrescripts t) :
    ParishSpecialPreachingSchedule x := fun _ t _ => ⟨Or.inl ⟨exercises t,missions t⟩,norms t⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishSpecialPreachingCase) (other : ∀ t, x.otherFormsOfPreachingAdaptedToNeedsArranged t)
    (norms : ∀ t, x.arrangementConformsToDiocesanBishopPrescripts t) :
    ParishSpecialPreachingSchedule x := fun _ t _ => ⟨Or.inr (other t),norms t⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishSpecialPreachingCase) (pastor : x.parishPastor) (t : x.time)
    (due : x.timeForPeriodicSpecialPreaching t) (notMissions : ¬ x.sacredMissionsArranged t)
    (noOther : ¬ x.otherFormsOfPreachingAdaptedToNeedsArranged t) :
    ¬ ParishSpecialPreachingSchedule x :=
  fun h => (h pastor t due).1.elim (fun both => notMissions both.2) noOther

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishSpecialPreachingCase) (pastor : x.parishPastor) (t : x.time)
    (due : x.timeForPeriodicSpecialPreaching t) (notNorms : ¬ x.arrangementConformsToDiocesanBishopPrescripts t) :
    ¬ ParishSpecialPreachingSchedule x := fun h => notNorms (h pastor t due).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (pastor : x.pastorRole = .bishop)
    (faithful : x.christianFaithfulRecipient) (life : x.faithfulDueToLifeCondition)
    (insufficient : x.ordinaryPastoralCareInsufficient) : PastoralCareDeficitScopeByCanon771p1 x :=
  ⟨Or.inl pastor, faithful, life, Or.inl insufficient⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (pastor : x.pastorRole = .otherPastorOfSouls)
    (faithful : x.christianFaithfulRecipient) (life : x.faithfulDueToLifeCondition)
    (absent : x.ordinaryPastoralCareAbsent) : PastoralCareDeficitScopeByCanon771p1 x :=
  ⟨Or.inr (Or.inr pastor), faithful, life, Or.inr absent⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (notFaithful : ¬ x.christianFaithfulRecipient) :
    ¬ PastoralCareDeficitScopeByCanon771p1 x := fun h => notFaithful h.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (rule : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1 x)
    (scope : PastoralCareDeficitScopeByCanon771p1 x) (_notReached : ¬ x.gospelReached) :
    x.pastorBoundToTakeCareThatWordIsProclaimedToRecipient :=
  canon771p1_gospel_mission_includes_faithful_lacking_ordinary_care x rule scope

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (rule : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1 x)
    (scope : PastoralCareDeficitScopeByCanon771p1 x) (pastor : x.pastorRole = .parishPastor) :
    x.bishopOrParishPastorEspeciallyChargedToReachRecipient :=
  canon771p1_bishop_and_parish_pastor_have_particular_solicitude x rule scope (Or.inr pastor)

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (pastor : x.pastorRole = .otherPastorOfSouls)
    (nonbelief : x.recipientIsNonbeliever) (territory : x.recipientLivesInPastorsTerritory) :
    NonbelieverPastoralMissionScopeByCanon771p2 x := ⟨Or.inr (Or.inr pastor),nonbelief,territory⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (outsider : ¬ x.recipientLivesInPastorsTerritory) :
    ¬ NonbelieverPastoralMissionScopeByCanon771p2 x := fun h => outsider h.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (rule : MissionToNonbelieversSatisfied x)
    (scope : NonbelieverPastoralMissionScopeByCanon771p2 x) (_notReached : ¬ x.gospelReached) :
    x.pastorBoundToProvideThatGospelMessageReachesNonbeliever ∧
    x.careOfSoulsBoundToExtendToNonbelieverNoLessThanFaithful :=
  nonbeliever_in_territory_is_within_gospel_reach_duty x rule scope

open CanonLaw.Stage4.TeachingAuthority in
example (x : PreachingAudience) (scope : NonbelieverPastoralMissionScopeByCanon771p2 x)
    (excludedCare : ¬ x.careOfSoulsBoundToExtendToNonbelieverNoLessThanFaithful) :
    ¬ MissionToNonbelieversSatisfied x := fun h => excludedCare (h scope).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanPreachingNormCase) (rule : AllPreachersObserveDiocesanNormsByCanon772p1 x)
    (preacher : x.preacher) (norm : x.norm) (exercise : x.preacherExercisesPreaching preacher)
    (applicable : x.normIssuedByDiocesanBishopAndApplicableToExercise norm preacher) :
    x.preacherBoundToObserveNorm preacher norm :=
  canon772p1_all_exercising_preaching_bound_to_observe_diocesan_prescripts x rule preacher norm exercise applicable

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanPreachingNormCase) (preacher : x.preacher) (norm : x.norm)
    (exercise : x.preacherExercisesPreaching preacher)
    (applicable : x.normIssuedByDiocesanBishopAndApplicableToExercise norm preacher)
    (notBound : ¬ x.preacherBoundToObserveNorm preacher norm) :
    ¬ AllPreachersObserveDiocesanNormsByCanon772p1 x := fun h => notBound (h preacher norm exercise applicable)

open CanonLaw.Stage4.TeachingAuthority in
example : AllPreachersObserveDiocesanNormsByCanon772p1
    {preacher := Unit, norm := Unit, preacherExercisesPreaching := fun _ => True
     normIssuedByDiocesanBishopAndApplicableToExercise := fun _ _ => False
     preacherBoundToObserveNorm := fun _ _ => False} :=
  fun _ _ _ h => False.elim h

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastPreachingCase) (rule : BroadcastPreachingByCanon772 b)
    (talk : b.talkActuallyGivenOnChristianDoctrine) (radio : b.medium = .radio)
    (prescript : b.prescript) (applicable : b.prescriptEstablishedByBishopsConferenceApplicableToTalk prescript) :
    b.speakerBoundToObservePrescript prescript :=
  broadcast_doctrine_preaching_is_subject_to_conference_norms b rule ⟨talk, Or.inl radio⟩ prescript applicable

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastPreachingCase) (rule : BroadcastPreachingByCanon772 b)
    (talk : b.talkActuallyGivenOnChristianDoctrine) (television : b.medium = .television)
    (prescript : b.prescript) (applicable : b.prescriptEstablishedByBishopsConferenceApplicableToTalk prescript) :
    b.speakerBoundToObservePrescript prescript :=
  broadcast_doctrine_preaching_is_subject_to_conference_norms b rule ⟨talk, Or.inr television⟩ prescript applicable

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastPreachingCase) (other : b.medium = .other) : ¬ BroadcastDoctrineScopeByCanon772p2 b := by
  intro h
  rcases h.2 with radio | television <;> rw [other] at * <;> contradiction

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastPreachingCase) (notDoctrine : ¬ b.talkActuallyGivenOnChristianDoctrine) :
    ¬ BroadcastDoctrineScopeByCanon772p2 b := fun h => notDoctrine h.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PastoralCatechesisCase) (rule : PastoralCatechesisDuty x) (pastor : x.isPastorOfSouls) :
    x.hasProperAndGraveDutyToCareForCatechesisOfChristianPeople ∧ x.especiallyChargedAsPastorOfSouls :=
  ⟨(rule (Or.inr pastor)).1, (rule (Or.inr pastor)).2 pastor⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PastoralCatechesisCase) (rule : PastoralCatechesisDuty x) (pastor : x.isPastorOfChurch) :
    x.hasProperAndGraveDutyToCareForCatechesisOfChristianPeople :=
  canon773_catechesis_is_proper_grave_duty_of_pastors x rule (Or.inl pastor)

open CanonLaw.Stage4.TeachingAuthority in
example (x : PastoralCatechesisCase) (rule : CatechesisMethodsAndGoalByCanon773 x)
    (scope : x.catechesisOfChristianPeopleInScope) :
    x.catechesisUsesDoctrinalInstruction ∧ x.catechesisUsesExperienceOfChristianLife :=
  ⟨(rule scope).1, (rule scope).2.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : PastoralCatechesisCase) (scope : x.catechesisOfChristianPeopleInScope)
    (noPractice : ¬ x.catechesisUsesExperienceOfChristianLife) :
    ¬ CatechesisMethodsAndGoalByCanon773 x := fun h => noPractice (h scope).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : PastoralCatechesisCase) (scope : x.catechesisOfChristianPeopleInScope)
    (noActiveFaithAim : ¬ x.catechesisAimsForFaithOfFaithfulToBecomeActive) :
    ¬ CatechesisMethodsAndGoalByCanon773 x := fun h => noActiveFaithAim (h scope).2.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : SharedCatechesisCase) (rule : SharedCatechesisResponsibility x)
    (person : x.person) (member : x.memberOfChurch person) :
    x.solicitudeForCatechesisBelongsToMemberAccordingToOwnShare person ∧
      x.membersCatecheticalResponsibilityUnderDirectionOfLegitimateChurchAuthority person :=
  catechesis_is_shared_but_remains_under_legitimate_authority x rule person member

open CanonLaw.Stage4.TeachingAuthority in
example (x : SharedCatechesisCase) (person : x.person) (member : x.memberOfChurch person)
    (omitted : ¬ x.solicitudeForCatechesisBelongsToMemberAccordingToOwnShare person) :
    ¬ SharedCatechesisResponsibility x := fun h => omitted (h person member).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : SharedCatechesisCase) (person : x.person) (member : x.memberOfChurch person)
    (noAuthority : ¬ x.membersCatecheticalResponsibilityUnderDirectionOfLegitimateChurchAuthority person) :
    ¬ SharedCatechesisResponsibility x := fun h => noAuthority (h person member).2

open CanonLaw.Stage4.TeachingAuthority in
example : SharedCatechesisResponsibility
    {person := Unit, memberOfChurch := fun _ => False,
     solicitudeForCatechesisBelongsToMemberAccordingToOwnShare := fun _ => False,
     membersCatecheticalResponsibilityUnderDirectionOfLegitimateChurchAuthority := fun _ => False} :=
  fun _ h => False.elim h

open CanonLaw.Stage4.TeachingAuthority in
example (x : FamilyCatechesisCase) (rule : ParentCatechesisResponsibility x)
    (person : x.person) (child : x.child) (parent : x.parentOfChild person child) :
    x.parentHasPrimaryFormationResponsibility person child ∧ FamilyCatechesisObligationsByCanon774p2 x person child :=
  parents_are_primary_catechesis_agents_for_children_in_care x rule person child parent

open CanonLaw.Stage4.TeachingAuthority in
example (x : FamilyCatechesisCase) (rule : ParentCatechesisResponsibility x)
    (person : x.person) (child : x.child) (substitute : x.takesPlaceOfParentsForChild person child) :
    FamilyCatechesisObligationsByCanon774p2 x person child :=
  canon774p2_substitutes_and_sponsors_have_equal_formation_duties x rule person child (Or.inl substitute)

open CanonLaw.Stage4.TeachingAuthority in
example (x : FamilyCatechesisCase) (rule : ParentCatechesisResponsibility x)
    (person : x.person) (child : x.child) (sponsor : x.sponsorOfChild person child) :
    FamilyCatechesisObligationsByCanon774p2 x person child :=
  canon774p2_substitutes_and_sponsors_have_equal_formation_duties x rule person child (Or.inr sponsor)

open CanonLaw.Stage4.TeachingAuthority in
example (x : FamilyCatechesisCase) (person : x.person) (child : x.child)
    (sponsor : x.sponsorOfChild person child)
    (ignoredExample : ¬ x.boundToFormInChristianLifePracticeByExample person child) :
    ¬ ParentCatechesisResponsibility x :=
  fun rule => ignoredExample (canon774p2_substitutes_and_sponsors_have_equal_formation_duties x rule person child (Or.inr sponsor)).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanCatechesisCase) (rule : DiocesanCatecheticalNorms x) (bishop : x.diocesanBishop) :
    x.bishopChargedToIssueCatecheticalNorms ∧ x.bishopChargedToProvideSuitableCatechesisInstruments ∧
      x.bishopChargedToFosterCatecheticalUndertakings ∧ x.bishopChargedToCoordinateCatecheticalUndertakings :=
  diocesan_bishop_issues_catechesis_norms x rule bishop

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanCatechesisCase) (rule : DiocesanCatecheticalNorms x) (bishop : x.diocesanBishop)
    (prescript : x.apostolicPrescript) (applicable : x.prescriptIssuedByApostolicSeeAndAppliesToCatechesis prescript) :
    x.bishopBoundToObservePrescript prescript :=
  canon775p1_diocesan_bishop_observes_applicable_apostolic_prescripts x rule bishop prescript applicable

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanCatechesisCase) (rule : DiocesanCatechismPreparationByCanon775p1 x)
    (bishop : x.diocesanBishop) (opportune : x.bishopJudgesPreparationOfCatechismOpportune)
    (_notPrepared : ¬ x.bishopActuallyPreparesCatechismUnderCanon775p1) :
    x.bishopMayPrepareCatechismAsMeansOfProvidingInstruments :=
  canon775p1_catechism_preparation_is_opportune_option x rule bishop opportune

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanCatechesisCase) (actual : x.bishopActuallyPreparesCatechismUnderCanon775p1)
    (notOpportune : ¬ x.bishopJudgesPreparationOfCatechismOpportune) :
    ¬ DiocesanCatechismPreparationByCanon775p1 x := fun h => notOpportune (h.2 actual).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanCatechesisCase) (bishop : x.diocesanBishop)
    (noCoordinate : ¬ x.bishopChargedToCoordinateCatecheticalUndertakings) : ¬ DiocesanCatecheticalNorms x :=
  fun h => noCoordinate (h bishop).2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceCatechismProvisionRevised2022 ⟨True,True,True,True,False,False⟩ :=
  ⟨fun _ => trivial, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceCatechismProvisionRevised2022 ⟨True,True,True,True,True,True⟩ :=
  ⟨fun _ => trivial, fun _ => ⟨trivial,trivial,trivial,trivial⟩⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceCatechismProvisionRevised2022 ⟨True,True,True,True,True,False⟩ :=
  fun h => (h.2 trivial).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceCatechismProvisionRevised2022 ⟨True,True,False,True,True,True⟩ :=
  fun h => (h.2 trivial).2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceCatechismProvisionRevised2022 ⟨True,True,True,False,False,False⟩ :=
  fun h => h.1 ⟨trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceCatechismProvisionRevised2022 ⟨True,False,False,False,False,False⟩ :=
  ⟨fun h => False.elim h.2, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceCatechismProvisionArchive ⟨True,True,True,True,False,False⟩ :=
  ⟨fun _ => trivial, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceCatechismProvisionArchive ⟨True,True,True,True,True,True⟩ :=
  ⟨fun _ => trivial, fun _ => ⟨trivial,trivial,trivial,trivial⟩⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceCatechismProvisionArchive ⟨True,True,True,True,True,False⟩ :=
  fun h => (h.2 trivial).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceCatechismProvisionArchive ⟨True,True,False,True,True,True⟩ :=
  fun h => (h.2 trivial).2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example : ¬ ConferenceCatechismProvisionArchive ⟨True,True,True,False,False,False⟩ :=
  fun h => h.1 ⟨trivial,trivial⟩

open CanonLaw.Stage4.TeachingAuthority in
example : ConferenceCatechismProvisionArchive ⟨True,False,False,False,False,False⟩ :=
  ⟨fun h => False.elim h.2, False.elim⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConferenceCatecheticalOfficeCase) (rule : ConferenceCatecheticalOfficeProvision x)
    (conference : x.conferenceOfBishops) (_notEstablished : ¬ x.catecheticalOfficeActuallyEstablishedAtConference) :
    x.conferenceMayEstablishCatecheticalOffice :=
  conference_catechetical_office_is_a_distinct_provision x rule conference

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConferenceCatecheticalOfficeCase) (rule : ConferenceCatecheticalOfficeProvision x)
    (established : x.catecheticalOfficeActuallyEstablishedAtConference)
    (diocese : x.diocese) (territory : x.dioceseWithinConferenceTerritory diocese) :
    x.establishedOfficeHasPrimaryFunctionToAssistDioceseInCatechesis diocese :=
  canon775p3_established_office_primarily_assists_individual_dioceses x rule established diocese territory

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConferenceCatecheticalOfficeCase) (established : x.catecheticalOfficeActuallyEstablishedAtConference)
    (diocese : x.diocese) (territory : x.dioceseWithinConferenceTerritory diocese)
    (noFunction : ¬ x.establishedOfficeHasPrimaryFunctionToAssistDioceseInCatechesis diocese) :
    ¬ ConferenceCatecheticalOfficeProvision x :=
  fun h => noFunction (canon775p3_established_office_primarily_assists_individual_dioceses x h established diocese territory)

open CanonLaw.Stage4.TeachingAuthority in
example (c : ParishCatecheticalFormation) (rule : ParishCatechesisDutyByCanon776 c) (pastor : c.parishPastor) :
    c.pastorBoundByOfficeToCareForAdultCatechesis ∧ c.pastorBoundByOfficeToCareForYouthCatechesis ∧
    c.pastorBoundByOfficeToCareForChildCatechesis := ⟨(rule.1 pastor).1,(rule.1 pastor).2.1,(rule.1 pastor).2.2.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (c : ParishCatecheticalFormation) (rule : ParishCatechesisDutyByCanon776 c)
    (person : c.collaborator) (society : c.collaboratorIsMemberOfSocietyOfApostolicLife person)
    (asked : c.collaboratorAskedForParishCatechesisHelp person)
    (unimpeded : ¬ c.collaboratorLegitimatelyImpededFromHelping person) :
    c.collaboratorBoundNotToRefuseOfferingHelpWillingly person :=
  canon776_unimpeded_collaborators_do_not_refuse_cooperation c rule person (Or.inr (Or.inr (Or.inl society))) asked unimpeded

open CanonLaw.Stage4.TeachingAuthority in
example (c : ParishCatecheticalFormation) (rule : ParishCatechesisDutyByCanon776 c)
    (person : c.collaborator) (catechist : c.collaboratorIsCatechist person)
    (asked : c.collaboratorAskedForParishCatechesisHelp person)
    (unimpeded : ¬ c.collaboratorLegitimatelyImpededFromHelping person)
    (omitted : ¬ c.collaboratorBoundNotToRefuseOfferingHelpWillingly person) : False :=
  omitted (canon776_unimpeded_collaborators_do_not_refuse_cooperation c rule person
    (Or.inr (Or.inr (Or.inr (Or.inr catechist)))) asked unimpeded)

open CanonLaw.Stage4.TeachingAuthority in
example (c : ParishCatecheticalFormation)
    (pastorDuties : c.parishPastor →
      c.pastorBoundByOfficeToCareForAdultCatechesis ∧ c.pastorBoundByOfficeToCareForYouthCatechesis ∧
      c.pastorBoundByOfficeToCareForChildCatechesis ∧ c.pastorChargedToUseCooperationOfParishAttachedClergy ∧
      c.pastorChargedToUseCooperationOfConsecratedInstituteMembers ∧ c.pastorChargedToUseCooperationOfApostolicSocietyMembers ∧
      c.pastorChargedToRespectNatureOfEachInstituteInCooperation ∧ c.pastorChargedToUseCooperationOfLayFaithful ∧
      c.pastorChargedEspeciallyToUseCatechistCooperation ∧ c.pastorChargedToPromoteParentalRoleInFamilyCatechesisByCanon774p2 ∧
      c.pastorChargedToFosterParentalRoleInFamilyCatechesisByCanon774p2)
    (allImpeded : ∀ person, c.collaboratorLegitimatelyImpededFromHelping person) :
    ParishCatechesisDutyByCanon776 c := ⟨pastorDuties, fun person _ _ uh => False.elim (uh (allImpeded person))⟩

open CanonLaw.Stage4.TeachingAuthority in
example (c : ParishCatecheticalFormation) (pastor : c.parishPastor)
    (ignoredNature : ¬ c.pastorChargedToRespectNatureOfEachInstituteInCooperation) :
    ¬ ParishCatechesisDutyByCanon776 c := fun h => ignoredNature (h.1 pastor).2.2.2.2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishCatecheticalPriorityCase) (rule : ParishCatechesisPriorityDutyByCanon777 x)
    (pastor : x.parishPastor) (priority : ParishCatecheticalPriority) :
    x.pastorChargedToTakeParticularCareOf priority := (rule pastor priority).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishCatecheticalPriorityCase) (rule : ParishCatechesisPriorityDutyByCanon777 x)
    (pastor : x.parishPastor) (priority : ParishCatecheticalPriority) (prescript : x.diocesanPrescript)
    (applicable : x.prescriptEstablishedByDiocesanBishopAndApplicable prescript) :
    x.pastorChargedToTakeAccountOfPrescriptFor prescript priority := (rule pastor priority).2 prescript applicable

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishCatecheticalPriorityCase) (pastor : x.parishPastor)
    (omitted : ¬ x.pastorChargedToTakeParticularCareOf .formationAfterFirstCommunion) :
    ¬ ParishCatechesisPriorityDutyByCanon777 x := fun h => omitted (h pastor _).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ParishCatecheticalPriorityCase) (pastor : x.parishPastor)
    (prescript : x.diocesanPrescript) (applicable : x.prescriptEstablishedByDiocesanBishopAndApplicable prescript)
    (ignored : ¬ x.pastorChargedToTakeAccountOfPrescriptFor prescript .catechesisForPersonsWithDisabilities) :
    ¬ ParishCatechesisPriorityDutyByCanon777 x := fun h => ignored ((h pastor _).2 prescript applicable)

open CanonLaw.Stage4.TeachingAuthority in
example (c : SacramentalCatechesisPreparationCase) (rule : SacramentalCatechesisPreparation c)
    (pastor : c.pastorContext.parishPastor) (celebration : c.celebration)
    (underCare : c.sacramentCelebrationUnderPastorsCatecheticalCare celebration) :
    c.pastorChargedToEnsureSuitableCatechesisForCelebration celebration :=
  canon777i1_suitable_catechesis_for_each_sacramental_celebration c rule pastor celebration underCare

open CanonLaw.Stage4.TeachingAuthority in
example (c : SacramentalCatechesisPreparationCase) (pastor : c.pastorContext.parishPastor)
    (celebration : c.celebration) (underCare : c.sacramentCelebrationUnderPastorsCatecheticalCare celebration)
    (omitted : ¬ c.pastorChargedToEnsureSuitableCatechesisForCelebration celebration) :
    ¬ SacramentalCatechesisPreparation c := fun rule => omitted (rule pastor celebration underCare)

open CanonLaw.Stage4.TeachingAuthority in
example (c : SacramentalCatechesisPreparationCase)
    (outside : ∀ celebration, ¬ c.sacramentCelebrationUnderPastorsCatecheticalCare celebration) :
    SacramentalCatechesisPreparation c := fun _ celebration underCare => False.elim (outside celebration underCare)

open CanonLaw.Stage4.TeachingAuthority in
example (c : ChildrenFirstSacramentsCatechesisCase) (rule : FirstCommunionCatechesisPreparation c)
    (pastor : c.pastorContext.parishPastor) (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child) :
    c.pastorChargedToProvideCatecheticalInstructionForAppropriatePeriod child ∧
    c.pastorChargedToEnsureProperPreparationForFirstPenance child ∧
    c.pastorChargedToEnsureProperPreparationForFirstEucharist child ∧
    c.pastorChargedToEnsureProperPreparationForConfirmation child :=
  canon777i2_child_preparation_covers_penance_eucharist_and_confirmation_for_proper_time c rule pastor child underCare

open CanonLaw.Stage4.TeachingAuthority in
example (c : ChildrenFirstSacramentsCatechesisCase) (pastor : c.pastorContext.parishPastor)
    (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child)
    (noPenance : ¬ c.pastorChargedToEnsureProperPreparationForFirstPenance child) :
    ¬ FirstCommunionCatechesisPreparation c := fun h => noPenance (h pastor child underCare).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (c : ChildrenFirstSacramentsCatechesisCase) (pastor : c.pastorContext.parishPastor)
    (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child)
    (noConfirmation : ¬ c.pastorChargedToEnsureProperPreparationForConfirmation child) :
    ¬ FirstCommunionCatechesisPreparation c := fun h => noConfirmation (h pastor child underCare).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (c : ChildrenFirstSacramentsCatechesisCase) (pastor : c.pastorContext.parishPastor)
    (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child)
    (noProperPeriod : ¬ c.pastorChargedToProvideCatecheticalInstructionForAppropriatePeriod child) :
    ¬ FirstCommunionCatechesisPreparation c := fun h => noProperPeriod (h pastor child underCare).1

open CanonLaw.Stage4.TeachingAuthority in
example (c : PostCommunionCatechesisCase) (rule : PostCommunionCatechesis c)
    (pastor : c.pastorContext.parishPastor) (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child)
    (received : c.childHasReceivedFirstCommunion child) :
    c.pastorChargedToEnrichChildMoreFullyThroughCatechesis child ∧
    c.pastorChargedToEnrichChildMoreDeeplyThroughCatechesis child :=
  canon777i3_postcommunion_formation_enriches_child_more_fully_and_deeply c rule pastor child underCare received

open CanonLaw.Stage4.TeachingAuthority in
example (c : PostCommunionCatechesisCase) (pastor : c.pastorContext.parishPastor)
    (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child)
    (received : c.childHasReceivedFirstCommunion child)
    (notDeep : ¬ c.pastorChargedToEnrichChildMoreDeeplyThroughCatechesis child) :
    ¬ PostCommunionCatechesis c := fun h => notDeep (h pastor child underCare received).2

open CanonLaw.Stage4.TeachingAuthority in
example (c : PostCommunionCatechesisCase) (noneReceived : ∀ child, ¬ c.childHasReceivedFirstCommunion child) :
    PostCommunionCatechesis c := fun _ child _ received => False.elim (noneReceived child received)

open CanonLaw.Stage4.TeachingAuthority in
example (c : AccessibleCatechesisCase) (rule : AccessibleCatechesis c)
    (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient)
    (physical : c.recipientHasPhysicalImpediment recipient) (portion : c.portionOfCatecheticalInstruction)
    (permits : c.recipientsConditionPermitsInstructionPortion recipient portion) :
    c.pastorChargedToEnsureInstructionPortion recipient portion :=
  canon777i4_catechesis_to_extent_permitted_by_individual_condition c rule pastor recipient underCare (Or.inl physical) portion permits

open CanonLaw.Stage4.TeachingAuthority in
example (c : AccessibleCatechesisCase) (rule : AccessibleCatechesis c)
    (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient)
    (mental : c.recipientHasMentalImpediment recipient) (portion other : c.portionOfCatecheticalInstruction)
    (permits : c.recipientsConditionPermitsInstructionPortion recipient portion)
    (_cannotOther : ¬ c.recipientsConditionPermitsInstructionPortion recipient other) :
    c.pastorChargedToEnsureInstructionPortion recipient portion :=
  canon777i4_catechesis_to_extent_permitted_by_individual_condition c rule pastor recipient underCare (Or.inr mental) portion permits

open CanonLaw.Stage4.TeachingAuthority in
example (c : AccessibleCatechesisCase) (pastor : c.pastorContext.parishPastor)
    (recipient : c.recipient) (underCare : c.recipientUnderPastoralCatecheticalCare recipient)
    (mental : c.recipientHasMentalImpediment recipient) (portion : c.portionOfCatecheticalInstruction)
    (permits : c.recipientsConditionPermitsInstructionPortion recipient portion)
    (omitted : ¬ c.pastorChargedToEnsureInstructionPortion recipient portion) : ¬ AccessibleCatechesis c :=
  fun h => omitted (h pastor recipient underCare (Or.inr mental) portion permits)

open CanonLaw.Stage4.TeachingAuthority in
example (c : AccessibleCatechesisCase) (nonePermitted : ∀ recipient portion, ¬ c.recipientsConditionPermitsInstructionPortion recipient portion) :
    AccessibleCatechesis c := fun _ recipient _ _ portion permitted => False.elim (nonePermitted recipient portion permitted)

open CanonLaw.Stage4.TeachingAuthority in
example (c : YouthAdultCatechesisCase) (rule : YouthAndAdultCatechesis c)
    (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient) (youth : c.recipientIsYouth recipient) :
    c.pastorChargedToStrengthenFaithThroughCatechesis recipient ∧
    c.pastorChargedToEnlightenFaithThroughCatechesis recipient ∧ c.pastorChargedToDevelopFaithThroughCatechesis recipient :=
  (rule pastor recipient underCare (Or.inl youth)).2.2

open CanonLaw.Stage4.TeachingAuthority in
example (c : YouthAdultCatechesisCase) (rule : YouthAndAdultCatechesis c)
    (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient) (adult : c.recipientIsAdult recipient) :
    c.pastorChargedToUseVariousCatecheticalForms recipient ∧ c.pastorChargedToUseVariousCatecheticalUndertakings recipient :=
  ⟨(rule pastor recipient underCare (Or.inr adult)).1, (rule pastor recipient underCare (Or.inr adult)).2.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (c : YouthAdultCatechesisCase) (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient) (adult : c.recipientIsAdult recipient)
    (noDevelopment : ¬ c.pastorChargedToDevelopFaithThroughCatechesis recipient) :
    ¬ YouthAndAdultCatechesis c := fun h => noDevelopment (h pastor recipient underCare (Or.inr adult)).2.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (c : YouthAdultCatechesisCase) (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient) (youth : c.recipientIsYouth recipient)
    (noVariousInitiatives : ¬ c.pastorChargedToUseVariousCatecheticalUndertakings recipient) :
    ¬ YouthAndAdultCatechesis c := fun h => noVariousInitiatives (h pastor recipient underCare (Or.inl youth)).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ReligiousPreachingCase) (rule : ReligiousCatechesisWithinPastoralCare x)
    (superior : x.religiousSuperior) (work : x.work) (church : x.ownChurchOfInstituteOrSociety work) :
    x.superiorBoundToEnsureCatecheticalInstructionImpartedDiligently work :=
  canon778_superiors_ensure_diligent_catechesis_in_each_entrusted_work x rule (Or.inl superior) work (Or.inl church)

open CanonLaw.Stage4.TeachingAuthority in
example (x : ReligiousPreachingCase) (rule : ReligiousCatechesisWithinPastoralCare x)
    (superior : x.superiorOfSocietyOfApostolicLife) (work : x.work) (school : x.ownSchoolOfInstituteOrSociety work) :
    x.superiorBoundToEnsureCatecheticalInstructionImpartedDiligently work :=
  canon778_superiors_ensure_diligent_catechesis_in_each_entrusted_work x rule (Or.inr superior) work (Or.inr (Or.inl school))

open CanonLaw.Stage4.TeachingAuthority in
example (x : ReligiousPreachingCase) (superior : x.superiorOfSocietyOfApostolicLife)
    (work : x.work) (entrusted : x.otherWorkEntrustedToSuperiorInAnyManner work)
    (ignored : ¬ x.superiorBoundToEnsureCatecheticalInstructionImpartedDiligently work) :
    ¬ ReligiousCatechesisWithinPastoralCare x :=
  fun rule => ignored (rule (Or.inr superior) work (Or.inr (Or.inr entrusted)))

open CanonLaw.Stage4.TeachingAuthority in
example (x : ReligiousPreachingCase) (noWork : ∀ work, ¬ (x.ownChurchOfInstituteOrSociety work ∨
    x.ownSchoolOfInstituteOrSociety work ∨ x.otherWorkEntrustedToSuperiorInAnyManner work)) :
    ReligiousCatechesisWithinPastoralCare x := fun _ work scope => False.elim (noWork work scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatecheticalMethodCase) (rule : CatecheticalInstructionMethodsByCanon779 x)
    (scope : x.catecheticalInstructionInScope) (aid : x.aid)
    (social : x.socialCommunicationInstrument aid) (effective : x.seemsMoreEffectiveForInstruction aid) :
    x.boundToUseAid aid :=
  canon779_each_apparently_more_effective_aid_is_to_be_used x rule scope aid (Or.inr (Or.inr social)) effective

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatecheticalMethodCase) (scope : x.catecheticalInstructionInScope) (aid : x.aid)
    (help : x.helpForCatechesis aid) (effective : x.seemsMoreEffectiveForInstruction aid)
    (ignored : ¬ x.boundToUseAid aid) : ¬ CatecheticalInstructionMethodsByCanon779 x :=
  fun rule => ignored ((rule scope).1 aid (Or.inl help) effective)

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatecheticalMethodCase)
    (noEffectiveAid : ∀ aid, ¬ x.seemsMoreEffectiveForInstruction aid)
    (noRecipient : ∀ recipient, ¬ x.receivesInstruction recipient) :
    CatecheticalInstructionMethodsByCanon779 x :=
  fun _ => ⟨fun aid _ effective => False.elim (noEffectiveAid aid effective),
    fun recipient receives => False.elim (noRecipient recipient receives)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatecheticalMethodCase) (scope : x.catecheticalInstructionInScope)
    (recipient : x.faithful) (receives : x.receivesInstruction recipient)
    (noAdaptation : ¬ x.boundToAdaptToLifeConditions recipient) : ¬ CatecheticalInstructionMethodsByCanon779 x :=
  fun rule => noAdaptation ((rule scope).2 recipient receives).2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechistPreparationCase) (rule : CatechistPreparationByCanon780 x)
    (ordinary : x.localOrdinary) (catechist : x.catechist) (scope : x.catechistUnderOrdinaryCare catechist) :
    x.ordinaryChargedToEnsureContinuingFormationProvided catechist ∧
    x.ordinaryChargedToEnsurePracticalLearningOfPedagogicalMethods catechist :=
  ⟨(rule ordinary catechist scope).2.1, (rule ordinary catechist scope).2.2.2.2⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechistPreparationCase) (ordinary : x.localOrdinary) (catechist : x.catechist)
    (scope : x.catechistUnderOrdinaryCare catechist)
    (noPractice : ¬ x.ordinaryChargedToEnsurePracticalLearningOfPedagogicalMethods catechist) :
    ¬ CatechistPreparationByCanon780 x :=
  fun rule => noPractice (rule ordinary catechist scope).2.2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechistPreparationCase) (noOrdinary : ¬ x.localOrdinary) :
    CatechistPreparationByCanon780 x := fun ordinary => False.elim (noOrdinary ordinary)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionResponsibilityCase) (rule : UniversalMissionResponsibilityByCanon781 x)
    (person : x.person) (faithful : x.christianFaithful person) :
    x.obligatedToAssumeOwnPartInMissionaryWork person :=
  (canon781_each_faithful_assumes_own_part_in_mission x rule person faithful).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionResponsibilityCase) (person : x.person) (faithful : x.christianFaithful person)
    (noDuty : ¬ x.obligatedToAssumeOwnPartInMissionaryWork person) :
    ¬ UniversalMissionResponsibilityByCanon781 x :=
  fun rule => noDuty (rule.2.2 person faithful).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionResponsibilityCase) (nature : x.wholeChurchMissionaryByNature)
    (duty : x.evangelizationToBeHeldAsFundamentalDutyOfPeopleOfGod)
    (none : ∀ person, ¬ x.christianFaithful person) : UniversalMissionResponsibilityByCanon781 x :=
  ⟨nature, duty, fun person faithful => False.elim (none person faithful)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : SupremeMissionDirectionCase) (rule : UniversalMissionDirection x) (u : x.undertaking)
    (cooperation : x.missionaryCooperationAction u) :
    x.romanPontiffHasSupremeDirection u ∧ x.collegeOfBishopsHasSupremeCoordination u :=
  ⟨ (rule u (Or.inr (Or.inr (Or.inr cooperation)))).1,
    (rule u (Or.inr (Or.inr (Or.inr cooperation)))).2.2.2 ⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : SupremeMissionDirectionCase) (u : x.undertaking) (initiative : x.missionaryWorkInitiative u)
    (noCollegeDirection : ¬ x.collegeOfBishopsHasSupremeDirection u) : ¬ UniversalMissionDirection x :=
  fun rule => noCollegeDirection (rule u (Or.inl initiative)).2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : SupremeMissionDirectionCase)
    (none : ∀ u, ¬ (x.missionaryWorkInitiative u ∨ x.missionaryWorkAction u ∨
      x.missionaryCooperationInitiative u ∨ x.missionaryCooperationAction u)) :
    UniversalMissionDirection x := fun u scope => False.elim (none u scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : BishopMissionSolicitudeCase) (rule : BishopsSponsorMissionaryWork x)
    (bishop : x.individualBishop) (church : x.particularChurch) (own : x.ownParticularChurch church) :
    x.boundToInitiateMissionaryEndeavorsIn church ∧ x.boundToSustainMissionaryEndeavorsIn church :=
  ⟨((rule bishop).2.2.2 church own).1, ((rule bishop).2.2.2 church own).2.2⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : BishopMissionSolicitudeCase) (bishop : x.individualBishop)
    (church : x.particularChurch) (own : x.ownParticularChurch church)
    (noFostering : ¬ x.boundToFosterMissionaryEndeavorsIn church) : ¬ BishopsSponsorMissionaryWork x :=
  fun rule => noFostering ((rule bishop).2.2.2 church own).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : BishopMissionSolicitudeCase) (sponsor : x.sponsorOfUniversalChurch)
    (all : ∀ church, x.sponsorOfChurch church) (solicitude : x.boundToHaveSpecialMissionSolicitude)
    (noOwn : ∀ church, ¬ x.ownParticularChurch church) : BishopsSponsorMissionaryWork x :=
  fun _ => ⟨sponsor, all, solicitude, fun church own => False.elim (noOwn church own)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedMissionCase) (rule : ConsecratedMissionService x)
    (member : x.memberOfInstituteOfConsecratedLife) :
    x.obligatedToPerformMissionaryActionInSpecialManner ∧
    x.obligatedToPerformMissionaryActionInMannerProperToInstitute := (rule member).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedMissionCase) (member : x.memberOfInstituteOfConsecratedLife)
    (noSpecialDuty : ¬ x.obligatedToPerformMissionaryActionInSpecialManner) :
    ¬ ConsecratedMissionService x := fun rule => noSpecialDuty (rule member).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConsecratedMissionCase) (notMember : ¬ x.memberOfInstituteOfConsecratedLife) :
    ConsecratedMissionService x := fun member => False.elim (notMember member)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionarySendingCase) (lay : x.otherLayChristianFaithful) :
    MissionaryCandidateClassByCanon784 {x with nativeToMissionTerritory := false} :=
  (canon784_candidate_class_independent_of_native_origin x false).2 (Or.inr (Or.inr (Or.inr lay)))

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionarySendingCase) (society : x.memberOfSocietyOfApostolicLife) :
    MissionaryCandidateClassByCanon784 {x with nativeToMissionTerritory := true} :=
  (canon784_candidate_class_independent_of_native_origin x true).2 (Or.inr (Or.inr (Or.inl society)))

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionarySendingCase) (secular : x.secularCleric)
    (noSending : ¬ x.sentByCompetentEcclesiasticalAuthority) :
    MissionaryCandidateClassByCanon784 x ∧ ¬ ProperlySentMissionary x :=
  ⟨Or.inl secular, fun sent => noSending sent.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionarySendingCase) (sent : x.sentByCompetentEcclesiasticalAuthority)
    (purpose : x.sentToCarryOutMissionaryWork) : ProperlySentMissionary x := ⟨sent, purpose⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionarySendingCase) (notMission : ¬ x.sentToCarryOutMissionaryWork) :
    ¬ ProperlySentMissionary x := fun sent => notMission sent.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistWorkCase) (rule : MissionCatechistServiceByCanon785p1 x)
    (scope : x.missionaryWorkInScope) (c : x.catechist) (employed : x.actuallyEmployedAsMissionCatechist c) :
    x.subjectToDirectionOfMissionary c ∧ x.devotedToOrganizingWorksOfCharity c :=
  ⟨((rule scope).2 c employed).2.2.2.1, ((rule scope).2 c employed).2.2.2.2.2.2⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistWorkCase) (scope : x.missionaryWorkInScope)
    (c : x.catechist) (employed : x.actuallyEmployedAsMissionCatechist c)
    (noChristianLife : ¬ x.outstandingInChristianLife c) : ¬ MissionCatechistServiceByCanon785p1 x :=
  fun rule => noChristianLife ((rule scope).2 c employed).2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistWorkCase) (duty : x.boundToEmployCatechistsInMissionaryWork)
    (none : ∀ c, ¬ x.actuallyEmployedAsMissionCatechist c) : MissionCatechistServiceByCanon785p1 x :=
  fun _ => ⟨duty, fun c employed => False.elim (none c employed)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistFormationCase) (rule : MissionCatechistFormation x)
    (catechist : x.missionCatechistInScope) (school : x.schoolsDesignatedForCatechistFormationExistInScope) :
    x.catechistToBeFormedInDesignatedSchool := (rule catechist).1 school

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistFormationCase) (rule : MissionCatechistFormation x)
    (catechist : x.missionCatechistInScope) (noSchool : ¬ x.schoolsDesignatedForCatechistFormationExistInScope) :
    x.catechistToBeFormedUnderMissionaryDirection := (rule catechist).2 noSchool

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistFormationCase) (catechist : x.missionCatechistInScope)
    (school : x.schoolsDesignatedForCatechistFormationExistInScope)
    (_missionary : x.catechistToBeFormedUnderMissionaryDirection) (noSchoolFormation : ¬ x.catechistToBeFormedInDesignatedSchool) :
    ¬ MissionCatechistFormation x := fun rule => noSchoolFormation ((rule catechist).1 school)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionCatechistFormationCase) (notCatechist : ¬ x.missionCatechistInScope) :
    MissionCatechistFormation x := fun catechist => False.elim (notCatechist catechist)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionImplantationCase) (rule : MissionaryActionImplantsChurch x)
    (g : x.peopleOrGroup) (unrooted : x.churchNotInitiallyRootedAmong g)
    (cannotEvangelize : ¬ x.youngChurchAbleToEvangelizeByItself g) :
    x.churchUsesSendingGospelHeraldsAsPrincipalMeansUntilEstablished g :=
  canon786_gospel_heralds_principal_until_young_church_self_evangelizes x rule g unrooted
    (fun h => cannotEvangelize h.2.2)

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionImplantationCase) (g : x.peopleOrGroup) (unrooted : x.churchNotInitiallyRootedAmong g)
    (insufficient : ¬ x.youngChurchEquippedWithSufficientMeans g)
    (noHeralds : ¬ x.churchUsesSendingGospelHeraldsAsPrincipalMeansUntilEstablished g) :
    ¬ MissionaryActionImplantsChurch x :=
  fun rule => noHeralds ((rule g unrooted).2 (fun endpoint => insufficient endpoint.2.1))

open CanonLaw.Stage4.TeachingAuthority in
example (x : MissionImplantationCase)
    (aim : ∀ g, x.churchNotInitiallyRootedAmong g → x.implantationByChurchIsMissionaryAim g)
    (resources : ∀ g, x.youngChurchEquippedWithOwnResources g)
    (means : ∀ g, x.youngChurchEquippedWithSufficientMeans g)
    (ability : ∀ g, x.youngChurchAbleToEvangelizeByItself g) :
    MissionaryActionImplantsChurch x :=
  fun g unrooted => ⟨aim g unrooted, fun incomplete => False.elim (incomplete ⟨resources g, means g, ability g⟩)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (m : MissionDialogueCase) (rule : MissionDialogueByCanon787p1 m)
    (missionary : m.missionary) (recipient : m.recipient) (nonbeliever : m.doesNotBelieveInChrist recipient) :
    m.dialogueThroughWitnessOfLife recipient ∧ m.dialogueThroughWitnessOfWord recipient :=
  ⟨(rule missionary recipient nonbeliever).2.1, (rule missionary recipient nonbeliever).2.2.1⟩

open CanonLaw.Stage4.TeachingAuthority in
example (m : MissionDialogueCase) (missionary : m.missionary) (recipient : m.recipient)
    (nonbeliever : m.doesNotBelieveInChrist recipient) (noCulture : ¬ m.dialogueAdaptedToCulture recipient) :
    ¬ MissionDialogueByCanon787p1 m :=
  fun rule => noCulture (rule missionary recipient nonbeliever).2.2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (m : MissionDialogueCase) (none : ∀ recipient, ¬ m.doesNotBelieveInChrist recipient) :
    MissionDialogueByCanon787p1 m := fun _ recipient nonbeliever => False.elim (none recipient nonbeliever)

open CanonLaw.Stage4.TeachingAuthority in
example (m : MissionFaithInstructionCase) (rule : MissionDialogueAndInstruction m)
    (missionary : m.missionary) (recipient : m.recipient)
    (ready : m.missionaryJudgesPreparedToReceiveGospel recipient) :
    m.missionaryBoundToTeachTruthsOfFaith recipient :=
  ((rule missionary recipient).1 ready).1

open CanonLaw.Stage4.TeachingAuthority in
example (m : MissionFaithInstructionCase) (missionary : m.missionary) (recipient : m.recipient)
    (admitted : m.actuallyAdmittedUnderMissionaryInstructionPath recipient)
    (noFreeRequest : ¬ m.freelyRequestsReceptionOfBaptism recipient) :
    ¬ MissionDialogueAndInstruction m :=
  fun rule => noFreeRequest ((rule missionary recipient).2 admitted)

open CanonLaw.Stage4.TeachingAuthority in
example (m : MissionFaithInstructionCase)
    (notReady : ∀ recipient, ¬ m.missionaryJudgesPreparedToReceiveGospel recipient)
    (notAdmitted : ∀ recipient, ¬ m.actuallyAdmittedUnderMissionaryInstructionPath recipient) :
    MissionDialogueAndInstruction m :=
  fun _ recipient => ⟨fun ready => False.elim (notReady recipient ready),
    fun admitted => False.elim (notAdmitted recipient admitted)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateAdmissionCase) (rule : CatechumenateAdmissionProcedureByCanon788p1 x)
    (intent : x.manifestedWillToEmbraceFaithInChrist) (complete : x.precatechumenatePeriodCompleted) :
    x.boundToAdmitThroughLiturgicalCeremony :=
  canon788p1_manifested_intent_and_completed_stage_trigger_admission_duty x rule intent complete

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateAdmissionCase) (rule : CatechumenateAdmissionProcedureByCanon788p1 x)
    (admitted : x.actuallyAdmittedToCatechumenate) : x.nameToBeWrittenInDesignatedBook := (rule.2 admitted).2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateAdmissionCase) (admitted : x.actuallyAdmittedToCatechumenate)
    (incomplete : ¬ x.precatechumenatePeriodCompleted) : ¬ CatechumenateAdmissionProcedureByCanon788p1 x :=
  fun rule => incomplete (rule.2 admitted).1.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateAdmissionCase) (incomplete : ¬ x.precatechumenatePeriodCompleted)
    (noAdmission : ¬ x.actuallyAdmittedToCatechumenate) : CatechumenateAdmissionProcedureByCanon788p1 x :=
  ⟨fun eligible => False.elim (incomplete eligible.2), fun admitted => False.elim (noAdmission admitted)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenInstructionCase) (rule : CatechumenFormationByCanon788p2 x) (catechumen : x.catechumen) :
    x.toReceiveApprenticeshipInChristianLife ∧ x.toBeIntroducedToLifeOfApostolate :=
  ⟨(rule catechumen).2.1, (rule catechumen).2.2.2.2.2.2⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenInstructionCase) (catechumen : x.catechumen)
    (noCharity : ¬ x.toBeIntroducedToLifeOfCharityOfPeopleOfGod) : ¬ CatechumenFormationByCanon788p2 x :=
  fun rule => noCharity (rule catechumen).2.2.2.2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenInstructionCase) (notCatechumen : ¬ x.catechumen) :
    CatechumenFormationByCanon788p2 x := fun catechumen => False.elim (notCatechumen catechumen)

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateStatuteCase) (rule : CatechumenateStatutesByCanon788p3 x)
    (conference : x.conferenceOfBishops) : x.conferenceCompetentAndChargedToIssueCatechumenateStatutes :=
  rule.1 conference

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateStatuteCase) (issued : x.statutesActuallyIssuedByConference)
    (noPrerogatives : ¬ x.issuedStatutesDefinePrerogativesRecognizedForCatechumens) :
    ¬ CatechumenateStatutesByCanon788p3 x := fun rule => noPrerogatives (rule.2 issued).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : CatechumenateStatuteCase) (duty : x.conferenceCompetentAndChargedToIssueCatechumenateStatutes)
    (notIssued : ¬ x.statutesActuallyIssuedByConference) :
    CatechumenateStatutesByCanon788p3 x := ⟨fun _ => duty, fun issued => False.elim (notIssued issued)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : NeophyteFormationCase) (rule : NeophyteFormation x) (neophyte : x.neophyte) :
    x.toBeImbuedWithSincereLoveForChrist ∧ x.toBeImbuedWithSincereLoveForHisChurch :=
  (rule neophyte).2.2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : NeophyteFormationCase) (neophyte : x.neophyte)
    (noDutiesAim : ¬ x.formationAimsAtFulfillmentOfBaptismalDuties) : ¬ NeophyteFormation x :=
  fun rule => noDutiesAim (rule neophyte).2.2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : NeophyteFormationCase) (notNeophyte : ¬ x.neophyte) : NeophyteFormation x :=
  fun neophyte => False.elim (notNeophyte neophyte)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionJurisdictionCase) (bishop : x.diocesanBishop) (territory : x.territoryOfMission) :
    MissionTerritoryDiocesanBishopScope x := ⟨bishop, territory⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionJurisdictionCase) (notMission : ¬ x.territoryOfMission) :
    ¬ MissionTerritoryDiocesanBishopScope x := fun scope => notMission scope.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionJurisdictionCase) (notOrdinary : ¬ x.diocesanBishop) :
    ¬ MissionTerritoryDiocesanBishopScope x := fun scope => notOrdinary scope.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionWorkCase) (rule : DiocesanMissionWorkByCanon790p1i1 x)
    (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (u : x.undertaking) (work : x.missionaryWorkInTerritory u) :
    x.bishopChargedToPromote u ∧ x.bishopChargedToCoordinate u :=
  ⟨(rule scope u (Or.inr work)).1, (rule scope u (Or.inr work)).2.2⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionWorkCase) (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (u : x.undertaking) (initiative : x.missionaryInitiativeInTerritory u) (noDirect : ¬ x.bishopChargedToDirect u) :
    ¬ DiocesanMissionWorkByCanon790p1i1 x :=
  fun rule => noDirect (rule scope u (Or.inl initiative)).2.1

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionWorkCase) (outside : ¬ MissionTerritoryDiocesanBishopScope x.jurisdiction) :
    DiocesanMissionWorkByCanon790p1i1 x := fun scope => False.elim (outside scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionAgreementCase) (rule : DiocesanMissionGovernance x)
    (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (i : x.institute) (mission : x.instituteDedicatedToMissionaryWorkInScope i) :
    x.bishopChargedToEnsureDueAgreementsWithModerators i ∧
    x.bishopChargedToEnsureRelationsWithModeratorsServeGoodOfMission i := rule scope i mission

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionAgreementCase) (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (i : x.institute) (mission : x.instituteDedicatedToMissionaryWorkInScope i)
    (noBenefitDuty : ¬ x.bishopChargedToEnsureRelationsWithModeratorsServeGoodOfMission i) :
    ¬ DiocesanMissionGovernance x := fun rule => noBenefitDuty (rule scope i mission).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionAgreementCase) (none : ∀ i, ¬ x.instituteDedicatedToMissionaryWorkInScope i) :
    DiocesanMissionGovernance x := fun _ i mission => False.elim (none i mission)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPrescriptCase) (rule : MissionariesObserveDiocesanNorms x)
    (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction) (p : x.person)
    (resident : x.livesInBishopJurisdiction p) (religious : x.religiousMissionary p)
    (n : x.prescript) (issued : x.prescriptIssuedByThisDiocesanBishopUnderCanon790p1i1 n) :
    x.subjectToPrescript p n := rule scope p resident (Or.inr (Or.inl religious)) n issued

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPrescriptCase) (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (p : x.person) (resident : x.livesInBishopJurisdiction p) (assistant : x.assistantOfMissionary p)
    (n : x.prescript) (issued : x.prescriptIssuedByThisDiocesanBishopUnderCanon790p1i1 n)
    (exempt : ¬ x.subjectToPrescript p n) :
    ¬ MissionariesObserveDiocesanNorms x :=
  fun rule => exempt (rule scope p resident (Or.inr (Or.inr assistant)) n issued)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPrescriptCase) (noPrescript : ∀ n, ¬ x.prescriptIssuedByThisDiocesanBishopUnderCanon790p1i1 n) :
    MissionariesObserveDiocesanNorms x :=
  fun _ _ _ _ n issued => False.elim (noPrescript n issued)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPrescriptCase) (noResident : ∀ p, ¬ x.livesInBishopJurisdiction p) :
    MissionariesObserveDiocesanNorms x := fun _ p resident => False.elim (noResident p resident)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionCooperationContext) (rule : MissionaryCooperationPurposeByCanon791 x)
    (d : x.diocese) (scope : x.isDiocese d) : x.missionaryCooperationIsToBeFostered d :=
  rule d scope

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionCooperationContext) (d : x.diocese) (scope : x.isDiocese d)
    (noPurpose : ¬ x.missionaryCooperationIsToBeFostered d) : ¬ MissionaryCooperationPurposeByCanon791 x :=
  fun rule => noPurpose (rule d scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionCooperationContext) (none : ∀ d, ¬ x.isDiocese d) :
    MissionaryCooperationPurposeByCanon791 x := fun d scope => False.elim (none d scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionVocationCase) (rule : MissionVocationsByCanon791i1 x)
    (d : x.context.diocese) (scope : x.context.isDiocese d) :
    x.missionaryVocationsToBePromoted d := rule d scope

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionVocationCase) (d : x.context.diocese) (scope : x.context.isDiocese d)
    (noDuty : ¬ x.missionaryVocationsToBePromoted d) : ¬ MissionVocationsByCanon791i1 x :=
  fun rule => noDuty (rule d scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionVocationCase) (none : ∀ d, ¬ x.context.isDiocese d) :
    MissionVocationsByCanon791i1 x := fun d scope => False.elim (none d scope)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPriestCase) (rule : MissionPromotionPriestByCanon791i2 x)
    (d : x.context.diocese) (scope : x.context.isDiocese d) :
    x.dioceseChargedToDesignatePriestForMissionPromotion d := (rule d scope).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPriestCase) (d : x.context.diocese) (scope : x.context.isDiocese d)
    (p : x.person) (designated : x.actuallyDesignatedForMissionPromotion d p)
    (noPriority : ¬ x.especiallyDesignatedToPromotePontificalMissionaryWorks d p) :
    ¬ MissionPromotionPriestByCanon791i2 x := fun rule => noPriority ((rule d scope).2 p designated).2.2

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPriestCase) (d : x.context.diocese) (scope : x.context.isDiocese d)
    (p : x.person) (designated : x.actuallyDesignatedForMissionPromotion d p)
    (notPriest : ¬ x.priest p) : ¬ MissionPromotionPriestByCanon791i2 x :=
  fun rule => notPriest ((rule d scope).2 p designated).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionPriestCase) (duty : ∀ d, x.dioceseChargedToDesignatePriestForMissionPromotion d)
    (none : ∀ d p, ¬ x.actuallyDesignatedForMissionPromotion d p) : MissionPromotionPriestByCanon791i2 x :=
  fun d _ => ⟨duty d, fun p designated => False.elim (none d p designated)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionDayCase) (rule : AnnualMissionDayByCanon791i3 x)
    (d : x.context.diocese) (scope : x.context.isDiocese d)
    (y : x.year) (period : x.annualPeriodInScope d y) : x.missionDayToBeCelebrated d y :=
  rule d scope y period

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionDayCase) (d : x.context.diocese) (scope : x.context.isDiocese d)
    (y : x.year) (period : x.annualPeriodInScope d y) (ignored : ¬ x.missionDayToBeCelebrated d y) :
    ¬ AnnualMissionDayByCanon791i3 x := fun rule => ignored (rule d scope y period)

open CanonLaw.Stage4.TeachingAuthority in
example (x : DiocesanMissionDayCase) (none : ∀ d y, ¬ x.annualPeriodInScope d y) :
    AnnualMissionDayByCanon791i3 x := fun d _ y period => False.elim (none d y period)

open CanonLaw.Stage4.TeachingAuthority in
example (x : AnnualMissionOfferingCase) (rule : AnnualMissionOfferingByCanon791i4 x)
    (d : x.dayContext.context.diocese) (scope : x.dayContext.context.isDiocese d)
    (y : x.dayContext.year) (period : x.dayContext.annualPeriodInScope d y) :
    x.suitableAnnualMissionOfferingToBePaid d y ∧ x.annualMissionOfferingToBeSentToHolySee d y :=
  canon791i4_each_diocese_pays_annual_suitable_offering_and_sends_to_holy_see x rule d scope y period

open CanonLaw.Stage4.TeachingAuthority in
example (x : AnnualMissionOfferingCase) (d : x.dayContext.context.diocese) (scope : x.dayContext.context.isDiocese d)
    (y : x.dayContext.year) (period : x.dayContext.annualPeriodInScope d y) (o : x.offering)
    (paid : x.actuallyPaidAsAnnualMissionOffering d y o) (unsuitable : ¬ x.amountSuitableForMissionOffering o) :
    ¬ AnnualMissionOfferingByCanon791i4 x := fun rule => unsuitable ((rule d scope y period).2.2 o paid).1

open CanonLaw.Stage4.TeachingAuthority in
example (x : AnnualMissionOfferingCase) (d : x.dayContext.context.diocese) (scope : x.dayContext.context.isDiocese d)
    (y : x.dayContext.year) (period : x.dayContext.annualPeriodInScope d y) (o : x.offering)
    (paid : x.actuallyPaidAsAnnualMissionOffering d y o)
    (noTransfer : ¬ x.actualOfferingRequiredToBeTransmittedToHolySee o) : ¬ AnnualMissionOfferingByCanon791i4 x :=
  fun rule => noTransfer ((rule d scope y period).2.2 o paid).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : AnnualMissionOfferingCase) (duty : ∀ d y, x.suitableAnnualMissionOfferingToBePaid d y ∧
    x.annualMissionOfferingToBeSentToHolySee d y) (none : ∀ d y o, ¬ x.actuallyPaidAsAnnualMissionOffering d y o) :
    AnnualMissionOfferingByCanon791i4 x :=
  fun d _ y _ => ⟨(duty d y).1, (duty d y).2, fun o paid => False.elim (none d y o paid)⟩

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConferenceMissionReceptionCase) (rule : ConferenceMissionReceptionByCanon792 x)
    (conference : x.conferenceOfBishops) (p : x.person)
    (arrival : x.arrivesFromMissionLandsIntoConferenceTerritory p) (work : x.comesForWork p) :
    x.worksAimedAtFraternalReception p ∧ x.worksAimedAtAdequatePastoralCare p :=
  canon792_works_receive_workers_or_students_from_mission_lands x rule conference p arrival (Or.inl work)

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConferenceMissionReceptionCase) (conference : x.conferenceOfBishops)
    (p : x.person) (arrival : x.arrivesFromMissionLandsIntoConferenceTerritory p) (study : x.comesForStudy p)
    (noCare : ¬ x.worksAimedAtAdequatePastoralCare p) : ¬ ConferenceMissionReceptionByCanon792 x :=
  fun rule => noCare ((rule conference).2.2 p arrival (Or.inr study)).2

open CanonLaw.Stage4.TeachingAuthority in
example (x : ConferenceMissionReceptionCase) (establish : x.chargedToEstablishWorksForMissionLandArrivals)
    (promote : x.chargedToPromoteWorksForMissionLandArrivals)
    (none : ∀ p, ¬ x.arrivesFromMissionLandsIntoConferenceTerritory p) : ConferenceMissionReceptionByCanon792 x :=
  fun _ => ⟨establish, promote, fun p arrival => False.elim (none p arrival)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentEducationCase) (rule : ParentEducationRightAndDuty x)
    (substitute : x.takesPlaceOfParentOfChild) : x.rightToEducateChild ∧ x.dutyToEducateChild :=
  rule.1 (Or.inr (Or.inl substitute))

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentEducationCase) (rule : ParentEducationRightAndDuty x) (catholic : x.catholicParentOfChild) :
    x.rightToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
    x.dutyToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances :=
  ⟨(rule.2 catholic).2.1, (rule.2 catholic).2.2.1⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentEducationCase) (catholic : x.catholicParentOfChild)
    (noRight : ¬ x.rightToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances) :
    ¬ ParentEducationRightAndDuty x := fun rule => noRight (rule.2 catholic).1

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentEducationCase) (right : x.rightToEducateChild) (duty : x.dutyToEducateChild)
    (nonCatholic : ¬ x.catholicParentOfChild) : ParentEducationRightAndDuty x :=
  ⟨fun _ => ⟨right,duty⟩, fun catholic => False.elim (nonCatholic catholic)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentCivilEducationAssistanceCase) (rule : ParentalCivilAssistanceByCanon793p2 x)
    (parent : x.parent) (aid : x.assistance) (needed : x.needsAssistanceToSecureCatholicEducationOfChild aid) :
    x.parentHasRightToBenefitFromAssistance aid := (rule parent aid needed).2

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentCivilEducationAssistanceCase) (parent : x.parent) (aid : x.assistance)
    (needed : x.needsAssistanceToSecureCatholicEducationOfChild aid)
    (noRight : ¬ x.parentHasRightToBenefitFromAssistance aid) : ¬ ParentalCivilAssistanceByCanon793p2 x :=
  fun rule => noRight (rule parent aid needed).2

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentCivilEducationAssistanceCase) (none : ∀ aid, ¬ x.needsAssistanceToSecureCatholicEducationOfChild aid) :
    ParentalCivilAssistanceByCanon793p2 x := fun _ aid needed => False.elim (none aid needed)

open CanonLaw.Stage4.EducationAndPublication in
example (x : EcclesialEducationMissionCase) (rule : EcclesialEducationMission x) :
    x.churchHasSpecialDutyToEducate ∧ x.churchHasSpecialRightToEducate :=
  canon794p1_church_has_special_education_right_and_duty x rule

open CanonLaw.Stage4.EducationAndPublication in
example (x : EcclesialEducationMissionCase) (noRight : ¬ x.churchHasSpecialRightToEducate) :
    ¬ EcclesialEducationMission x := fun rule => noRight rule.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : EcclesialEducationMissionCase) (p : x.person)
    (noAim : ¬ x.missionToAssistPersonTowardsFullnessOfChristianLife p) :
    ¬ EcclesialEducationMission x := fun rule => noAim (rule.2.2.2 p)

open CanonLaw.Stage4.EducationAndPublication in
example (x : PastorCatholicEducationCase) (rule : PastoralCatholicEducationByCanon794p2 x)
    (pastor : x.pastorOfSouls) (p : x.faithful) (scope : x.faithfulWithinPastoralScope p) :
    x.pastorBoundToArrangeEverythingForCatholicEducation p := rule pastor p scope

open CanonLaw.Stage4.EducationAndPublication in
example (x : PastorCatholicEducationCase) (pastor : x.pastorOfSouls) (p : x.faithful)
    (scope : x.faithfulWithinPastoralScope p) (neglect : ¬ x.pastorBoundToArrangeEverythingForCatholicEducation p) :
    ¬ PastoralCatholicEducationByCanon794p2 x := fun rule => neglect (rule pastor p scope)

open CanonLaw.Stage4.EducationAndPublication in
example (x : PastorCatholicEducationCase) (notPastor : ¬ x.pastorOfSouls) :
    PastoralCatholicEducationByCanon794p2 x := fun pastor => False.elim (notPastor pastor)

open CanonLaw.Stage4.EducationAndPublication in
example (x : IntegralEducationCase) (rule : IntegralEducationByCanon795 x)
    (p : x.learner) (scope : x.learnerWithinEducationalScope p) (youth : x.youth p) :
    x.nurturingAimsAtHarmoniousPhysicalDevelopment p ∧ x.nurturingAimsAtActiveSocialParticipation p :=
  ⟨(rule.2.2.2 p scope (Or.inr youth)).1, (rule.2.2.2 p scope (Or.inr youth)).2.2.2.2.2⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : IntegralEducationCase) (noCommonGood : ¬ x.educationAimsAtCommonGoodOfSocieties) :
    ¬ IntegralEducationByCanon795 x := fun rule => noCommonGood rule.2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : IntegralEducationCase) (p : x.learner) (scope : x.learnerWithinEducationalScope p)
    (child : x.child p) (noFreedom : ¬ x.nurturingAimsAtRightUseOfFreedom p) : ¬ IntegralEducationByCanon795 x :=
  fun rule => noFreedom (rule.2.2.2 p scope (Or.inl child)).2.2.2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : IntegralEducationCase) (integral : x.educationAimsAtIntegralHumanFormation)
    (final : x.educationAimsAtPersonsFinalEnd) (common : x.educationAimsAtCommonGoodOfSocieties)
    (none : ∀ p, ¬ (x.child p ∨ x.youth p)) : IntegralEducationByCanon795 x :=
  ⟨integral, final, common, fun p _ young => False.elim (none p young)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (s : SchoolAidToParents) (rule : SchoolAidByCanon796 s) (school : s.school)
    (p : s.faithful) (faithful : s.christianFaithful p) : s.faithfulBoundToEsteemSchoolAmongEducationMeans p :=
  (rule school).2 p faithful

open CanonLaw.Stage4.EducationAndPublication in
example (s : SchoolAidToParents) (school : s.school) (notPrincipal : ¬ s.schoolIsPrincipalAidToParentsInFulfillingEducation) :
    ¬ SchoolAidByCanon796 s := fun rule => notPrincipal (rule school).1

open CanonLaw.Stage4.EducationAndPublication in
example (s : SchoolAidToParents) (notSchool : ¬ s.school) :
    SchoolAidByCanon796 s := fun school => False.elim (notSchool school)

open CanonLaw.Stage4.EducationAndPublication in
example (x : SchoolParentCooperationCase) (rule : SchoolParentCooperationByCanon796p2 x)
    (school : x.school) (p : x.parent) (entrusted : x.parentEntrustedChildToThisSchool p)
    (t : x.teacher) (teacher : x.teacherOfThisSchool t) (fulfilling : x.teacherFulfillingEducationalDuty t) :
    x.teacherMustCollaborateVeryCloselyWithParent t p ∧ x.parentToBeHeardWillingly p :=
  (canon796p2_parent_and_teacher_mutual_cooperation_and_willing_hearing x rule school p entrusted t teacher fulfilling).2

open CanonLaw.Stage4.EducationAndPublication in
example (x : SchoolParentCooperationCase) (school : x.school) (p : x.parent)
    (entrusted : x.parentEntrustedChildToThisSchool p) (notHeard : ¬ x.parentToBeHeardWillingly p) :
    ¬ SchoolParentCooperationByCanon796p2 x := fun rule => notHeard ((rule school).1 p entrusted).1

open CanonLaw.Stage4.EducationAndPublication in
example (x : SchoolParentCooperationCase) (school : x.school)
    (noAssociationEsteem : ¬ x.parentAssociationsToBeHighlyEsteemed)
    (noMeetingEstablishment : ¬ x.parentMeetingsToBeEstablished) :
    ¬ SchoolParentCooperationByCanon796p2 x := by
  intro rule
  rcases (rule school).2 with association | meeting
  exact noAssociationEsteem association.2
  exact noMeetingEstablishment meeting.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : SchoolParentCooperationCase) (none : ∀ p, ¬ x.parentEntrustedChildToThisSchool p)
    (meeting : x.parentMeetingsToBeEstablished) (esteemed : x.parentMeetingsToBeHighlyEsteemed) :
    SchoolParentCooperationByCanon796p2 x :=
  fun _ => ⟨fun p entrusted => False.elim (none p entrusted), Or.inr ⟨meeting, esteemed⟩⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentSchoolFreedomCase) (rule : ParentalEducationGuarantee x) (p : x.parent) (parent : x.isParent p) :
    x.parentHasTrueFreedomToChooseSchools p := (rule p parent).1

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentSchoolFreedomCase) (p : x.parent) (parent : x.isParent p) (f : x.faithful)
    (faithful : x.isChristianFaithful f) (noJustice : ¬ x.faithfulMustSeekSupportWithDistributiveJusticePreserved f p) :
    ¬ ParentalEducationGuarantee x := fun rule => noJustice ((rule p parent).2 f faithful).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (x : ParentSchoolFreedomCase) (freedom : ∀ p, x.parentHasTrueFreedomToChooseSchools p)
    (none : ∀ f, ¬ x.isChristianFaithful f) : ParentalEducationGuarantee x :=
  fun p _ => ⟨freedom p, fun f faithful => False.elim (none f faithful)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : ParentSchoolPlacement) (rule : ParentPlacementByCanon798 p) (parent : p.parentOfChild)
    (unable : ¬ p.canEntrustChildToSchoolProvidingCatholicEducation) :
    p.dutyToEnsureDueCatholicEducationOutsideSchool := (rule parent).2 unable

open CanonLaw.Stage4.EducationAndPublication in
example (p : ParentSchoolPlacement) (parent : p.parentOfChild)
    (unable : ¬ p.canEntrustChildToSchoolProvidingCatholicEducation)
    (noOutsideDuty : ¬ p.dutyToEnsureDueCatholicEducationOutsideSchool) :
    ¬ ParentPlacementByCanon798 p := fun rule => noOutsideDuty ((rule parent).2 unable)

open CanonLaw.Stage4.EducationAndPublication in
example (p : ParentSchoolPlacement) (parent : p.parentOfChild) (able : p.canEntrustChildToSchoolProvidingCatholicEducation)
    (rule : ParentPlacementByCanon798 p) : p.dutyToEntrustChildToSchoolProvidingCatholicEducation :=
  (rule parent).1 able

open CanonLaw.Stage4.EducationAndPublication in
example (p : ParentSchoolPlacement) (outside : ¬ p.parentOfChild) : ParentPlacementByCanon798 p :=
  fun parent => False.elim (outside parent)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CivilEducationProtectionCase) (rule : CivilEducationProtection x)
    (p : x.person) (faithful : x.christianFaithful p) (law : x.legislation) (scope : x.civilLawRegulatingYouthFormation law) :
    x.faithfulMustSeekReligiousEducationInSchools p law ∧ x.faithfulMustSeekMoralEducationInSchools p law :=
  ⟨(rule p faithful law scope).1, (rule p faithful law scope).2.1⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : CivilEducationProtectionCase) (p : x.person) (faithful : x.christianFaithful p)
    (law : x.legislation) (scope : x.civilLawRegulatingYouthFormation law)
    (noConscience : ¬ x.faithfulMustSeekRespectForParentalConscience p law) :
    ¬ CivilEducationProtection x := fun rule => noConscience (rule p faithful law scope).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (x : CivilEducationProtectionCase) (none : ∀ law, ¬ x.civilLawRegulatingYouthFormation law) :
    CivilEducationProtection x := fun _ _ law scope => False.elim (none law scope)

open CanonLaw.Stage4.EducationAndPublication in
example (x : ChurchSchoolRightCase) (rule : ChurchEstablishesSchools x)
    (d : x.discipline) (k : x.kind) (l : x.level) :
    x.rightToEstablishSchool d k l ∧ x.rightToDirectSchool d k l := rule d k l

open CanonLaw.Stage4.EducationAndPublication in
example (x : ChurchSchoolRightCase) (d : x.discipline) (k : x.kind) (l : x.level)
    (noDirect : ¬ x.rightToDirectSchool d k l) : ¬ ChurchEstablishesSchools x :=
  fun rule => noDirect (rule d k l).2

open CanonLaw.Stage4.EducationAndPublication in
example (x : ChurchSchoolRightCase) (empty : ∀ _d : x.discipline, False) :
    ChurchEstablishesSchools x := fun d _ _ => False.elim (empty d)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolSupportCase) (rule : CatholicSchoolSupportByFaithful x)
    (p : x.faithful) (faithful : x.christianFaithful p) (s : x.school) (catholic : x.catholicSchool s) :
    x.faithfulMustAssistEstablishmentAccordingToMeans p s ∧ x.faithfulMustAssistMaintenanceAccordingToMeans p s :=
  (rule p faithful s catholic).2

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolSupportCase) (p : x.faithful) (faithful : x.christianFaithful p)
    (s : x.school) (catholic : x.catholicSchool s) (noMaintenance : ¬ x.faithfulMustAssistMaintenanceAccordingToMeans p s) :
    ¬ CatholicSchoolSupportByFaithful x := fun rule => noMaintenance (rule p faithful s catholic).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolSupportCase) (none : ∀ s, ¬ x.catholicSchool s) :
    CatholicSchoolSupportByFaithful x := fun _ _ s catholic => False.elim (none s catholic)

open CanonLaw.Stage4.EducationAndPublication in
example (x : ReligiousInstituteEducationCase) (rule : ReligiousInstituteEducation x)
    (scope : x.religiousInstitute ∧ x.educationIsProperMission) (s : x.school)
    (established : x.schoolActuallyEstablishedByInstitute s) : x.diocesanBishopConsentsToEstablishment s :=
  (rule scope).2.2 s established

open CanonLaw.Stage4.EducationAndPublication in
example (x : ReligiousInstituteEducationCase) (scope : x.religiousInstitute ∧ x.educationIsProperMission)
    (s : x.school) (established : x.schoolActuallyEstablishedByInstitute s)
    (noConsent : ¬ x.diocesanBishopConsentsToEstablishment s) : ¬ ReligiousInstituteEducation x :=
  fun rule => noConsent ((rule scope).2.2 s established)

open CanonLaw.Stage4.EducationAndPublication in
example (x : ReligiousInstituteEducationCase) (retain : x.instituteBoundToRetainMissionFaithfully)
    (strive : x.instituteBoundToStriveForCatholicEducationIncludingThroughOwnSchools)
    (none : ∀ s, ¬ x.schoolActuallyEstablishedByInstitute s) : ReligiousInstituteEducation x :=
  fun _ => ⟨retain, strive, fun s established => False.elim (none s established)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanChristianSchoolGapCase) (rule : ChristianSchoolGapByCanon802p1 x)
    (bishop : x.diocesanBishop) (gap : ¬ x.schoolsOfferingEducationImbuedWithChristianSpiritAvailable) :
    x.bishopBoundToEnsureEstablishmentOfSuchSchools := rule bishop gap

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanChristianSchoolGapCase) (bishop : x.diocesanBishop)
    (gap : ¬ x.schoolsOfferingEducationImbuedWithChristianSpiritAvailable)
    (noDuty : ¬ x.bishopBoundToEnsureEstablishmentOfSuchSchools) : ¬ ChristianSchoolGapByCanon802p1 x :=
  fun rule => noDuty (rule bishop gap)

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanChristianSchoolGapCase) (available : x.schoolsOfferingEducationImbuedWithChristianSpiritAvailable) :
    ChristianSchoolGapByCanon802p1 x := fun _ gap => False.elim (gap available)

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanOtherSchoolsCase) (rule : DiocesanSchoolGapResponse x) (bishop : x.diocesanBishop)
    (s : x.proposedSchool) (need : x.otherSchoolRequiredBySpecialNeeds s) (expedient : x.establishmentExpedient s) :
    x.bishopBoundToProvideForEstablishment s := rule bishop s (Or.inr (Or.inr need)) expedient

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanOtherSchoolsCase) (bishop : x.diocesanBishop) (s : x.proposedSchool)
    (technical : x.technicalSchool s) (expedient : x.establishmentExpedient s)
    (noDuty : ¬ x.bishopBoundToProvideForEstablishment s) : ¬ DiocesanSchoolGapResponse x :=
  fun rule => noDuty (rule bishop s (Or.inr (Or.inl technical)) expedient)

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanOtherSchoolsCase) (none : ∀ s, ¬ x.establishmentExpedient s) :
    DiocesanSchoolGapResponse x := fun _ s _ expedient => False.elim (none s expedient)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolClassificationCase)
    (directed : x.directedByCompetentEcclesiasticalAuthority)
    (_noPerson : ¬ x.directedByPublicEcclesiasticalJuridicPerson)
    (_noWritten : ¬ x.recognizedAsCatholicByEcclesiasticalAuthorityInWrittenDocument) :
    CatholicSchoolStatus x := Or.inl directed

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolClassificationCase) (directed : x.directedByPublicEcclesiasticalJuridicPerson) :
    CatholicSchoolStatus x := Or.inr (Or.inl directed)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolClassificationCase) (written : x.recognizedAsCatholicByEcclesiasticalAuthorityInWrittenDocument)
    (_noAuthorityDirection : ¬ x.directedByCompetentEcclesiasticalAuthority) :
    CatholicSchoolStatus x := Or.inr (Or.inr written)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolClassificationCase) (noA : ¬ x.directedByCompetentEcclesiasticalAuthority)
    (noP : ¬ x.directedByPublicEcclesiasticalJuridicPerson)
    (noW : ¬ x.recognizedAsCatholicByEcclesiasticalAuthorityInWrittenDocument) : ¬ CatholicSchoolStatus x := by
  intro status
  rcases status with a | p | w
  exact noA a
  exact noP p
  exact noW w

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolFormationCase) (rule : CatholicSchoolFormationByCanon803p2 x)
    (status : CatholicSchoolStatus x.classification) (t : x.teacher) (teaches : x.teachesAtThisSchool t) :
    x.teacherMustExcelInCorrectDoctrine t ∧ x.teacherMustExcelInIntegrityOfLife t :=
  (rule status).2.2 t teaches

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolFormationCase) (status : CatholicSchoolStatus x.classification)
    (t : x.teacher) (teaches : x.teachesAtThisSchool t) (noIntegrity : ¬ x.teacherMustExcelInIntegrityOfLife t) :
    ¬ CatholicSchoolFormationByCanon803p2 x := fun rule => noIntegrity ((rule status).2.2 t teaches).2

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolFormationCase) (notSchool : ¬ CatholicSchoolStatus x.classification) :
    CatholicSchoolFormationByCanon803p2 x := fun status => False.elim (notSchool status)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolNamingCase) (rule : CatholicSchoolTitleByCanon803p3 x)
    (named : x.actuallyBearsNameCatholicSchool) : x.competentEcclesiasticalAuthorityConsentsToName := rule named

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolNamingCase) (_catholic : CatholicSchoolStatus x.classification)
    (named : x.actuallyBearsNameCatholicSchool) (noConsent : ¬ x.competentEcclesiasticalAuthorityConsentsToName) :
    ¬ CatholicSchoolTitleByCanon803p3 x := fun rule => noConsent (rule named)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolNamingCase) (_catholic : CatholicSchoolStatus x.classification)
    (notNamed : ¬ x.actuallyBearsNameCatholicSchool) : CatholicSchoolTitleByCanon803p3 x :=
  fun named => False.elim (notNamed named)

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (rule : ReligiousInstructionAuthorityByCanon804p1 r)
    (catholic : r.catholicReligiousInstructionOrEducation) (media : r.deliveredThroughInstrumentOfSocialCommunication) :
    r.subjectToChurchAuthority ∧ r.conferenceCompetentAndChargedToIssueGeneralNorms ∧
      r.diocesanBishopCompetentAndChargedToRegulate ∧ r.diocesanBishopCompetentAndChargedToOversee :=
  rule catholic (Or.inr media)

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (catholic : r.catholicReligiousInstructionOrEducation)
    (school : r.school) (delivered : r.deliveredInThisSchool) (noOversight : ¬ r.diocesanBishopCompetentAndChargedToOversee) :
    ¬ ReligiousInstructionAuthorityByCanon804p1 r :=
  fun rule => noOversight (rule catholic (Or.inl ⟨school, delivered⟩)).2.2.2

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (notCatholic : ¬ r.catholicReligiousInstructionOrEducation) :
    ReligiousInstructionAuthorityByCanon804p1 r := fun catholic => False.elim (notCatholic catholic)

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (rule : ReligionTeacherExcellenceByCanon804p2 r)
    (ordinary : r.localOrdinary) (school : r.school) (_nonCatholic : r.schoolIsNonCatholic)
    (designated : r.teacherDesignatedForCatholicReligionInstruction) :
    r.ordinaryChargedToEnsureTeacherExcelsInCorrectDoctrine ∧
      r.ordinaryChargedToEnsureTeacherExcelsInChristianLifeWitness ∧ r.ordinaryChargedToEnsureTeacherExcelsInPedagogicalSkill :=
  rule ⟨ordinary,school,designated⟩

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (ordinary : r.localOrdinary) (school : r.school)
    (designated : r.teacherDesignatedForCatholicReligionInstruction)
    (noPedagogy : ¬ r.ordinaryChargedToEnsureTeacherExcelsInPedagogicalSkill) :
    ¬ ReligionTeacherExcellenceByCanon804p2 r := fun rule => noPedagogy (rule ⟨ordinary,school,designated⟩).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (notDesignated : ¬ r.teacherDesignatedForCatholicReligionInstruction) :
    ReligionTeacherExcellenceByCanon804p2 r := fun h => False.elim (notDesignated h.2.2)

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (rule : LocalOrdinaryTeacherCompetenceByCanon805 r)
    (ordinary : r.localOrdinary) (teacher : r.teacherOfReligionInOrdinaryDiocese)
    (morals : r.reasonOfMoralsRequiresTeacherRemoval) : r.ordinaryHasCompetenceToRequireRemovalOfReligionTeacher :=
  ((rule ⟨ordinary,teacher⟩).2.2 (Or.inr morals)).2

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (ordinary : r.localOrdinary) (teacher : r.teacherOfReligionInOrdinaryDiocese)
    (religion : r.reasonOfReligionRequiresTeacherRemoval) (noRemoval : ¬ r.ordinaryHasRemovalCompetenceForReligionTeacher) :
    ¬ LocalOrdinaryTeacherCompetenceByCanon805 r := fun rule => noRemoval ((rule ⟨ordinary,teacher⟩).2.2 (Or.inl religion)).1

open CanonLaw.Stage4.EducationAndPublication in
example (r : ReligiousInstructionCase) (appoint : r.ordinaryHasAppointmentCompetenceForReligionTeacher)
    (approve : r.ordinaryHasApprovalCompetenceForReligionTeacher)
    (noReligion : ¬ r.reasonOfReligionRequiresTeacherRemoval) (noMorals : ¬ r.reasonOfMoralsRequiresTeacherRemoval) :
    LocalOrdinaryTeacherCompetenceByCanon805 r :=
  fun _ => ⟨appoint, approve, fun reason => False.elim (reason.elim noReligion noMorals)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanCatholicSchoolSupervisionCase) (rule : DiocesanSchoolSupervisionByCanon806p1 x)
    (scope : x.diocesanBishop ∧ CatholicSchoolStatus x.classification ∧ x.schoolInBishopTerritory)
    (_founded : x.foundedByReligiousInstituteMembers) :
    x.bishopHasRightToVisitThisSchool := (rule scope).2.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanCatholicSchoolSupervisionCase) (scope : x.diocesanBishop ∧ CatholicSchoolStatus x.classification ∧ x.schoolInBishopTerritory)
    (directed : x.directedByReligiousInstituteMembers) (n : x.prescript) (issued : x.issuedGeneralSchoolPrescriptByThisBishop n)
    (noAutonomy : ¬ x.religiousDirectorsInternalSchoolAutonomyPreserved n) :
    ¬ DiocesanSchoolSupervisionByCanon806p1 x := fun rule => noAutonomy (((rule scope).2.2.2 n issued).2 directed)

open CanonLaw.Stage4.EducationAndPublication in
example (x : DiocesanCatholicSchoolSupervisionCase) (outside : ¬ x.schoolInBishopTerritory) :
    DiocesanSchoolSupervisionByCanon806p1 x := fun scope => False.elim (outside scope.2.2)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolAcademicQualityCase) (rule : CatholicSchoolAcademicQualityByCanon806p2 x)
    (scope : CatholicSchoolStatus x.classification ∧ x.directorOfSchool)
    (s : x.comparisonSchool) (regional : x.otherSchoolOfThisRegion s) :
    x.directorChargedToEnsureInstructionAtLeastAsAcademicallyExcellent s := (rule scope).2 s regional

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolAcademicQualityCase) (scope : CatholicSchoolStatus x.classification ∧ x.directorOfSchool)
    (s : x.comparisonSchool) (regional : x.otherSchoolOfThisRegion s)
    (noParity : ¬ x.directorChargedToEnsureInstructionAtLeastAsAcademicallyExcellent s) :
    ¬ CatholicSchoolAcademicQualityByCanon806p2 x := fun rule => noParity ((rule scope).2 s regional)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicSchoolAcademicQualityCase)
    (watch : x.localOrdinaryChargedToWatchOverAcademicInstruction)
    (none : ∀ s, ¬ x.otherSchoolOfThisRegion s) :
    CatholicSchoolAcademicQualityByCanon806p2 x := fun _ => ⟨watch, fun s regional => False.elim (none s regional)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : EcclesialHigherEducationRight) (rule : EcclesialHigherEducationByCanon807 x) :
    x.churchHasRightToErectUniversities ∧ x.churchHasRightToDirectUniversities := ⟨rule.1, rule.2.1⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : EcclesialHigherEducationRight) (noPromotion : ¬ x.universitiesAimAtFullerDevelopmentOfHumanPerson) :
    ¬ EcclesialHigherEducationByCanon807 x := fun rule => noPromotion rule.2.2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : EcclesialHigherEducationRight) (erect : x.churchHasRightToErectUniversities)
    (direct : x.churchHasRightToDirectUniversities) (culture : x.universitiesAimAtDeeperHumanCulture)
    (person : x.universitiesAimAtFullerDevelopmentOfHumanPerson)
    (teaching : x.universitiesAimAtFulfillingChurchTeachingFunction) : EcclesialHigherEducationByCanon807 x :=
  ⟨erect,direct,culture,person,teaching⟩

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityNamingCase) (rule : CatholicUniversityTitle u)
    (name : u.actuallyBearsNameCatholicUniversity) : u.competentEcclesiasticalAuthorityConsentsToTitleOrName :=
  rule (Or.inr name)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityNamingCase) (_catholic : u.inFactCatholicUniversity)
    (title : u.actuallyBearsTitleCatholicUniversity) (noConsent : ¬ u.competentEcclesiasticalAuthorityConsentsToTitleOrName) :
    ¬ CatholicUniversityTitle u := fun rule => noConsent (rule (Or.inl title))

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityNamingCase) (noTitle : ¬ u.actuallyBearsTitleCatholicUniversity)
    (noName : ¬ u.actuallyBearsNameCatholicUniversity) : CatholicUniversityTitle u :=
  fun named => False.elim (named.elim noTitle noName)

open CanonLaw.Stage4.EducationAndPublication in
example (x : ConferenceHigherEducationProvisionCase) (rule : ConferenceCatholicUniversityProvision x)
    (scope : x.conferenceOfBishops ∧ x.provisionPossible ∧ x.provisionExpedient)
    (d : x.discipline) (within : x.disciplineInProvidedUniversitiesOrFaculties d) :
    x.academicAutonomyOfDisciplineToBePreserved d ∧ x.researchAndTeachingToTakeAccountOfCatholicDoctrine d :=
  ((rule scope).2.2 d within).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (x : ConferenceHigherEducationProvisionCase) (scope : x.conferenceOfBishops ∧ x.provisionPossible ∧ x.provisionExpedient)
    (noDistribution : ¬ x.chargedToEnsureTheirSuitableDistributionInConferenceTerritory) :
    ¬ ConferenceCatholicUniversityProvision x := fun rule => noDistribution (rule scope).2.1

open CanonLaw.Stage4.EducationAndPublication in
example (x : ConferenceHigherEducationProvisionCase) (notExpedient : ¬ x.provisionExpedient) :
    ConferenceCatholicUniversityProvision x := fun scope => False.elim (notExpedient scope.2.2)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityGovernanceCase) (rule : CatholicUniversityGovernance u)
    (scope : u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes) (t : u.teacher)
    (incumbent : u.currentlyInTeachingOffice t) (noProbity : ¬ (u.currentQualifications t).probityOfLife) :
    u.authorityChargedToEnsureRemovalWithStatutoryProcedure t :=
  (rule scope).2.2.1 t incumbent (fun q => noProbity q.2.2.2)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityGovernanceCase) (scope : u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes)
    (t : u.teacher) (removed : u.actualRemovalForQualificationDeficiency t) (noProcedure : ¬ u.statutoryRemovalProcedureObserved t) :
    ¬ CatholicUniversityGovernance u := fun rule => noProcedure ((rule scope).2.2.2 t removed)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityGovernanceCase) (scope : u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes)
    (t : u.teacher) (appointed : u.appointedByThisAuthorityAtIssue t)
    (notQualified : ¬ (u.qualificationsAtAppointment t).scientificSuitability) :
    ¬ CatholicUniversityGovernance u := fun rule => notQualified ((rule scope).2.1 t appointed).1

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityGovernanceCase) (duty : u.authorityChargedToProvideQualifiedAppointments)
    (noAppointments : ∀ t, ¬ u.appointedByThisAuthorityAtIssue t)
    (allCurrentQualified : ∀ t, CatholicUniversityTeacherQualified (u.currentQualifications t))
    (noRemoval : ∀ t, ¬ u.actualRemovalForQualificationDeficiency t) :
    CatholicUniversityGovernance u :=
  fun _ => ⟨duty, fun t appointed => False.elim (noAppointments t appointed),
    fun t _ deficient => False.elim (deficient (allCurrentQualified t)),
    fun t removed => False.elim (noRemoval t removed)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityDoctrinalOversightCase) (rule : BishopSupervisesCatholicUniversity u)
    (scope : u.catholicUniversity) (a : u.authority) (conference : u.concernedConferenceOfBishops a) :
    u.authorityHasRightToWatchForFaithfulCatholicDoctrineObservance a ∧
    u.authorityHasDutyToWatchForFaithfulCatholicDoctrineObservance a := rule scope a (Or.inl conference)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityDoctrinalOversightCase) (scope : u.catholicUniversity)
    (a : u.authority) (bishop : u.concernedDiocesanBishop a)
    (noDuty : ¬ u.authorityHasDutyToWatchForFaithfulCatholicDoctrineObservance a) :
    ¬ BishopSupervisesCatholicUniversity u := fun rule => noDuty (rule scope a (Or.inr bishop)).2

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityDoctrinalOversightCase)
    (none : ∀ a, ¬ (u.concernedConferenceOfBishops a ∨ u.concernedDiocesanBishop a)) :
    BishopSupervisesCatholicUniversity u := fun _ a concerned => False.elim (none a concerned)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityTheologyProvisionCase) (rule : HigherTheologicalFormation u)
    (scope : u.catholicUniversity ∧ u.competentEcclesiasticalAuthority)
    (unit : u.theologyUnit) (established : u.theologyUnitEstablishedAtUniversity unit) :
    u.classesForLayStudentsAlsoToBeProvided unit := (rule scope).2 unit established

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityTheologyProvisionCase) (scope : u.catholicUniversity ∧ u.competentEcclesiasticalAuthority)
    (unit : u.theologyUnit) (established : u.theologyUnitEstablishedAtUniversity unit)
    (noLay : ¬ u.classesForLayStudentsAlsoToBeProvided unit) : ¬ HigherTheologicalFormation u :=
  fun rule => noLay ((rule scope).2 unit established)

open CanonLaw.Stage4.EducationAndPublication in
example (u : CatholicUniversityTheologyProvisionCase) (chair : u.authorityChargedToEnsureAtLeastTheologyChair)
    (none : ∀ unit, ¬ u.theologyUnitEstablishedAtUniversity unit) : HigherTheologicalFormation u :=
  fun _ => ⟨Or.inr (Or.inr chair), fun unit established => False.elim (none unit established)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicUniversityTheologyLecturesCase) (rule : TheologyLecturesInCatholicUniversity x)
    (u : x.university) (catholic : x.catholicUniversity u)
    (q : x.theologicalQuestion) (connected : x.questionConnectedWithDisciplineOfUniversityFaculty u q) :
    x.lecturesToTreatQuestionWithPriority u q := (rule u catholic).2 q connected

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicUniversityTheologyLecturesCase) (u : x.university) (catholic : x.catholicUniversity u)
    (q : x.theologicalQuestion) (connected : x.questionConnectedWithDisciplineOfUniversityFaculty u q)
    (noPriority : ¬ x.lecturesToTreatQuestionWithPriority u q) :
    ¬ TheologyLecturesInCatholicUniversity x := fun rule => noPriority ((rule u catholic).2 q connected)

open CanonLaw.Stage4.EducationAndPublication in
example (x : CatholicUniversityTheologyLecturesCase) (lectures : ∀ u, x.lecturesToBeProvided u)
    (none : ∀ u q, ¬ x.questionConnectedWithDisciplineOfUniversityFaculty u q) :
    TheologyLecturesInCatholicUniversity x :=
  fun u _ => ⟨lectures u, fun q connected => False.elim (none u q connected)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (u : TheologyTeacherMandateCase) (rule : TheologyTeacherMandate u)
    (scope : u.instituteOfHigherStudies ∧ u.teachesTheologicalDisciplines) : u.hasMandateFromCompetentEcclesiasticalAuthority :=
  rule scope

open CanonLaw.Stage4.EducationAndPublication in
example (u : TheologyTeacherMandateCase) (scope : u.instituteOfHigherStudies ∧ u.teachesTheologicalDisciplines)
    (noMandate : ¬ u.hasMandateFromCompetentEcclesiasticalAuthority) : ¬ TheologyTeacherMandate u :=
  theology_teaching_without_mandate_fails u scope noMandate

open CanonLaw.Stage4.EducationAndPublication in
example (u : TheologyTeacherMandateCase) (notTheology : ¬ u.teachesTheologicalDisciplines) :
    TheologyTeacherMandate u := fun scope => False.elim (notTheology scope.2)

open CanonLaw.Stage4.EducationAndPublication in
example (u : TheologyTeacherMandateCase) (notHigher : ¬ u.instituteOfHigherStudies) :
    TheologyTeacherMandate u := fun scope => False.elim (notHigher scope.1)

open CanonLaw.Stage4.EducationAndPublication in
example (x : StudentPastoralCareCase) (rule : StudentPastoralCare x) (bishop : x.diocesanBishop)
    (u : x.university) (scope : x.universityWithinDiocesanPastoralScope u)
    (_nonCatholic : x.nonCatholicUniversity u) : x.bishopChargedToEnsureCatholicUniversityCenter u :=
  ((rule bishop).2.2 u scope).1

open CanonLaw.Stage4.EducationAndPublication in
example (x : StudentPastoralCareCase) (bishop : x.diocesanBishop) (u : x.university)
    (scope : x.universityWithinDiocesanPastoralScope u) (noSpiritual : ¬ x.centerPurposeToAssistYouthEspeciallySpiritually u) :
    ¬ StudentPastoralCare x := fun rule => noSpiritual ((rule bishop).2.2 u scope).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (x : StudentPastoralCareCase) (care : x.bishopChargedWithEarnestPastoralCareOfStudents)
    (stable : x.bishopToProvideCareByStablePriestDesignation)
    (none : ∀ u, ¬ x.universityWithinDiocesanPastoralScope u) : StudentPastoralCare x :=
  fun _ => ⟨care, Or.inr stable, fun u scope => False.elim (none u scope)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (x : OtherHigherInstituteUniversityPrescriptCase) (rule : OtherHigherInstituteUniversityPrescriptsByCanon814 x)
    (i : x.institute) (higher : x.otherInstituteOfHigherStudies i)
    (n : x.prescript) (university : x.establishedPrescriptConcerningUniversities n) :
    x.prescriptAppliesByEqualReasonToInstitute n i := rule i higher n university

open CanonLaw.Stage4.EducationAndPublication in
example (x : OtherHigherInstituteUniversityPrescriptCase) (i : x.institute) (higher : x.otherInstituteOfHigherStudies i)
    (n : x.prescript) (university : x.establishedPrescriptConcerningUniversities n)
    (noApply : ¬ x.prescriptAppliesByEqualReasonToInstitute n i) :
    ¬ OtherHigherInstituteUniversityPrescriptsByCanon814 x := fun rule => noApply (rule i higher n university)

open CanonLaw.Stage4.EducationAndPublication in
example (x : OtherHigherInstituteUniversityPrescriptCase) (none : ∀ n, ¬ x.establishedPrescriptConcerningUniversities n) :
    OtherHigherInstituteUniversityPrescriptsByCanon814 x :=
  fun _ _ n university => False.elim (none n university)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityPurposeCase) (rule : EcclesiasticalUniversityPurpose u)
    (faculty : u.ecclesiasticalFaculty) (d : u.discipline) (connected : u.disciplineConnectedToSacred d) :
    u.institutionAimsAtResearchingDiscipline d ∧ u.institutionAimsAtScientificallyInstructingStudentsInDiscipline d :=
  (rule (Or.inr faculty)).2 d (Or.inr connected)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityPurposeCase) (university : u.ecclesiasticalUniversity)
    (d : u.discipline) (sacred : u.sacredDiscipline d)
    (noScience : ¬ u.institutionAimsAtScientificallyInstructingStudentsInDiscipline d) :
    ¬ EcclesiasticalUniversityPurpose u := fun rule => noScience ((rule (Or.inl university)).2 d (Or.inl sacred)).2

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityPurposeCase) (noUniversity : ¬ u.ecclesiasticalUniversity)
    (noFaculty : ¬ u.ecclesiasticalFaculty) : EcclesiasticalUniversityPurpose u :=
  fun scope => False.elim (scope.elim noUniversity noFaculty)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityConstitutionCase) (approved : u.constitutionApprovedByApostolicSee)
    (_notErected : ¬ u.erectedByApostolicSee) : EcclesiasticalInstitutionConstitutionSourceGate u :=
  Or.inr approved

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityConstitutionCase) (erected : u.erectedByApostolicSee) :
    EcclesiasticalInstitutionConstitutionSourceGate u := Or.inl erected

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityConstitutionCase) (faculty : u.ecclesiasticalFaculty)
    (constituted : u.actuallyConstituted) (noErection : ¬ u.erectedByApostolicSee)
    (noApproval : ¬ u.constitutionApprovedByApostolicSee) : ¬ EcclesiasticalInstitutionConstitutionByCanon816p1 u :=
  fun rule => False.elim (((rule (Or.inr faculty)).2 constituted).elim noErection noApproval)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityConstitutionCase) (direction : u.superiorDirectionBelongsToApostolicSee)
    (notConstituted : ¬ u.actuallyConstituted) : EcclesiasticalInstitutionConstitutionByCanon816p1 u :=
  fun _ => ⟨direction, fun constituted => False.elim (notConstituted constituted)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityFormationPlanCase) (rule : EcclesiasticalUniversityFormationPlan u)
    (faculty : u.constitution.ecclesiasticalFaculty) :
    u.institutionBoundToHaveOwnStatutesApprovedByApostolicSee ∧
    u.institutionBoundToHaveOwnStudyPlanApprovedByApostolicSee := rule (Or.inr faculty)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityFormationPlanCase) (university : u.constitution.ecclesiasticalUniversity)
    (noPlan : ¬ u.institutionBoundToHaveOwnStudyPlanApprovedByApostolicSee) :
    ¬ EcclesiasticalUniversityFormationPlan u := fun rule => noPlan (rule (Or.inl university)).2

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityFormationPlanCase)
    (noUniversity : ¬ u.constitution.ecclesiasticalUniversity) (noFaculty : ¬ u.constitution.ecclesiasticalFaculty) :
    EcclesiasticalUniversityFormationPlan u := fun scope => False.elim (scope.elim noUniversity noFaculty)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalDegreeAuthorityCase) (approved : u.institutionApprovedByApostolicSee)
    (_notErected : ¬ u.institutionErectedByApostolicSee) : EcclesiasticalDegreeAuthority u :=
  fun _ _ => Or.inr approved

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalDegreeAuthorityCase) (faculty : u.institutionIsFaculty)
    (capacity : u.canConferAcademicDegreesWithCanonicalEffects)
    (noErection : ¬ u.institutionErectedByApostolicSee) (noApproval : ¬ u.institutionApprovedByApostolicSee) :
    ¬ EcclesiasticalDegreeAuthority u :=
  fun rule => False.elim ((rule (Or.inr faculty) capacity).elim noErection noApproval)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalDegreeAuthorityCase) (noCapacity : ¬ u.canConferAcademicDegreesWithCanonicalEffects) :
    EcclesiasticalDegreeAuthority u := fun _ capacity => False.elim (noCapacity capacity)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityCatholicNormsCase) (rule : EcclesiasticalUniversityObservesCatholicNorms u)
    (faculty : u.constitution.ecclesiasticalFaculty) (_notCatholicUniversity : ¬ u.governance.catholicUniversity)
    (competent : u.governance.authorityCompetentAccordingToStatutes) :
    u.governance.authorityChargedToProvideQualifiedAppointments :=
  ((rule (Or.inr faculty)).1 ⟨True.intro, competent⟩).1

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityCatholicNormsCase) (faculty : u.constitution.ecclesiasticalFaculty)
    (teaches : u.theologyTeaching.teachesTheologicalDisciplines)
    (noMandate : ¬ u.theologyTeaching.hasMandateFromCompetentEcclesiasticalAuthority) :
    ¬ EcclesiasticalUniversityObservesCatholicNorms u :=
  fun rule => noMandate ((rule (Or.inr faculty)).2.2.1 ⟨True.intro, teaches⟩)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityCatholicNormsCase)
    (noUniversity : ¬ u.constitution.ecclesiasticalUniversity)
    (noFaculty : ¬ u.constitution.ecclesiasticalFaculty) :
    EcclesiasticalUniversityObservesCatholicNorms u :=
  fun scope => False.elim (scope.elim noUniversity noFaculty)

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityCatholicNormsCase) (rule : EcclesiasticalUniversityObservesCatholicNorms u)
    (faculty : u.constitution.ecclesiasticalFaculty) (a : u.oversight.authority)
    (conference : u.oversight.concernedConferenceOfBishops a) :
    u.oversight.authorityHasDutyToWatchForFaithfulCatholicDoctrineObservance a :=
  ((rule (Or.inr faculty)).2.1 True.intro a (Or.inl conference)).2

open CanonLaw.Stage4.EducationAndPublication in
example (u : EcclesiasticalUniversityCatholicNormsCase) (rule : EcclesiasticalUniversityObservesCatholicNorms u)
    (faculty : u.constitution.ecclesiasticalFaculty) (bishop : u.pastoralCare.diocesanBishop)
    (institute : u.pastoralCare.university) (scope : u.pastoralCare.universityWithinDiocesanPastoralScope institute) :
    u.pastoralCare.bishopChargedToEnsureCatholicUniversityCenter institute :=
  (((rule (Or.inr faculty)).2.2.2 bishop).2.2 institute scope).1

open CanonLaw.Stage4.EducationAndPublication in
example (u : HigherStudyCandidateByCanon819) (rule : HigherStudyDutyByCanon819 u)
    (superior : u.competentInstituteSuperior) (need : u.goodOfReligiousInstituteRequiresStudy)
    (chosen : u.candidateChosenForRequiredStudy) : u.authorityBoundToSendChosenCandidateToEcclesiasticalUniversityOrFaculty :=
  ((rule (Or.inr superior) (Or.inr (Or.inl need))).2 chosen).2.2.2.2

open CanonLaw.Stage4.EducationAndPublication in
example (u : HigherStudyCandidateByCanon819) (bishop : u.diocesanBishop)
    (need : u.goodOfDioceseRequiresStudy) (chosen : u.candidateChosenForRequiredStudy)
    (notVirtuous : ¬ u.candidateOutstandingInVirtue) : ¬ HigherStudyDutyByCanon819 u :=
  fun rule => notVirtuous ((rule (Or.inl bishop) (Or.inl need)).2 chosen).2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (u : HigherStudyCandidateByCanon819) (duty : u.authorityBoundToArrangeSendingQualifiedPersonsForRequiredStudy)
    (notChosen : ¬ u.candidateChosenForRequiredStudy) : HigherStudyDutyByCanon819 u :=
  fun _ _ => ⟨duty, fun chosen => False.elim (notChosen chosen)⟩

open CanonLaw.Stage4.SecularInstitutesAndSocieties in
example (e : SocietyOutOfSocietyExtensionCase) (articleApplicable beyondGrantedTerm : Prop)
    (rule : SocietyReservedExtensionCompetenceByPraedicateEvangeliumArticle124 e articleApplicable beyondGrantedTerm)
    (original : e.originalIndultWasLegitimatelyGrantedUnderCanon745)
    (beyondThreeYears : SocietyReservedExtensionExceedsThreeYearLimit e)
    (applies : articleApplicable) (beyond : beyondGrantedTerm)
    (_noActualApproval : ¬ e.dicasteryApprovesThisExtension) :
    e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument :=
  canon745_article124_competence_for_qualified_reserved_extension e articleApplicable beyondGrantedTerm
    rule original beyondThreeYears applies beyond

open CanonLaw.Stage4.SecularInstitutesAndSocieties in
example (e : SocietyOutOfSocietyExtensionCase) (articleApplicable beyondGrantedTerm : Prop)
    (original : e.originalIndultWasLegitimatelyGrantedUnderCanon745)
    (beyondThreeYears : SocietyReservedExtensionExceedsThreeYearLimit e)
    (applies : articleApplicable) (beyond : beyondGrantedTerm)
    (noAuthority : ¬ e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument) :
    ¬ SocietyReservedExtensionCompetenceByPraedicateEvangeliumArticle124 e articleApplicable beyondGrantedTerm :=
  fun rule => noAuthority (rule ⟨original, beyondThreeYears, applies, beyond⟩)

open CanonLaw.Stage4.SecularInstitutesAndSocieties in
example (e : SocietyOutOfSocietyExtensionCase) (articleApplicable beyondGrantedTerm : Prop)
    (notApplicable : ¬ articleApplicable) :
    SocietyReservedExtensionCompetenceByPraedicateEvangeliumArticle124 e articleApplicable beyondGrantedTerm :=
  fun scope => False.elim (notApplicable scope.2.2.1)

open CanonLaw.Stage4.SecularInstitutesAndSocieties in
example (e : SocietyOutOfSocietyExtensionCase) (rule : SocietyReservedExtensionConditionalRule e)
    (_primaryAuthority : e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument)
    (notApproved : ¬ e.dicasteryApprovesThisExtension) : ¬ e.actualReservedExtensionGranted :=
  fun granted => notApproved (rule granted).2.2.2

open CanonLaw.Stage4.EducationAndPublication in
example (a : AcademicCooperation) (rule : AcademicCooperationNorm a)
    (actor : a.moderatorOrProfessorOfEcclesiasticalUniversityOrFaculty)
    (i : a.otherInstitution) (other : a.otherUniversityOrFaculty i)
    (_nonEcclesiastical : a.otherInstitutionNonEcclesiastical i) :
    a.cooperationIncludesPromotionOfCoordinatedScientificResearch i :=
  ((rule actor).2 i other).2.2.2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (a : AcademicCooperation) (actor : a.moderatorOrProfessorOfEcclesiasticalUniversityOrFaculty)
    (f g : a.faculty) (same : a.distinctFacultiesOfSameUniversity f g)
    (permits : a.subjectMatterPermitsMutualAssistance f g)
    (noAssistance : ¬ a.responsiblePersonsChargedToEnsureMutualFacultyAssistance f g) :
    ¬ AcademicCooperationNorm a := fun rule => noAssistance ((rule actor).1 f g same permits)

open CanonLaw.Stage4.EducationAndPublication in
example (a : AcademicCooperation) (noPermits : ∀ f g, ¬ a.subjectMatterPermitsMutualAssistance f g)
    (none : ∀ i, ¬ a.otherUniversityOrFaculty i) : AcademicCooperationNorm a :=
  fun _ => ⟨fun f g _ permits => False.elim (noPermits f g permits),
    fun i other => False.elim (none i other)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (u : HigherReligiousSciencesInstituteCase) (rule : HigherInstituteProvisionWhenFeasible u)
    (conference : u.conferenceOfBishops) (bishop : u.diocesanBishop) (possible : u.establishmentPossible) :
    u.conferenceChargedToProvideEstablishment ∧ u.bishopChargedToProvideEstablishment :=
  higher_institute_provision_is_conditioned_by_feasibility u rule conference bishop possible

open CanonLaw.Stage4.EducationAndPublication in
example (u : HigherReligiousSciencesInstituteCase) (i : u.institute) (higher : u.higherInstituteOfReligiousSciences i)
    (noCulture : ¬ u.otherDisciplinesOfChristianCultureToBeTaught i) :
    ¬ HigherInstituteProvisionWhenFeasible u := fun rule => noCulture (rule.2.2 i higher).2

open CanonLaw.Stage4.EducationAndPublication in
example (u : HigherReligiousSciencesInstituteCase) (impossible : ¬ u.establishmentPossible)
    (none : ∀ i, ¬ u.higherInstituteOfReligiousSciences i) : HigherInstituteProvisionWhenFeasible u :=
  ⟨fun scope => False.elim (impossible scope.2), fun scope => False.elim (impossible scope.2),
    fun i higher => False.elim (none i higher)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (c : PastoralCommunicationsCase) (rule : PastoralUseOfCommunications c)
    (pastor : c.churchPastor) (ministry : c.fulfillingPastoralFunction) :
    c.pastorBoundToEndeavorUseSocialCommunicationInMinistry := rule.2 ⟨pastor, ministry⟩

open CanonLaw.Stage4.EducationAndPublication in
example (c : PastoralCommunicationsCase) (pastor : c.churchPastor) (ministry : c.fulfillingPastoralFunction)
    (noDuty : ¬ c.pastorBoundToEndeavorUseSocialCommunicationInMinistry) : ¬ PastoralUseOfCommunications c :=
  fun rule => noDuty (rule.2 ⟨pastor, ministry⟩)

open CanonLaw.Stage4.EducationAndPublication in
example (c : PastoralCommunicationsCase) (right : c.churchHasOwnRightToUseSocialCommunication)
    (notPastor : ¬ c.churchPastor) : PastoralUseOfCommunications c :=
  ⟨right, fun h => False.elim (notPastor h.1)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (c : PastoralMediaTeachingCase) (rule : PastoralMediaTeachingByCanon822p2 c)
    (pastor : c.pastor.churchPastor) (p : c.faithful) (faithful : c.christianFaithful p) :
    c.pastorBoundToTeachCooperationDuty p ∧ c.faithfulBoundToCooperateForChristianSpiritInUseOfSocialCommunication p :=
  ⟨(rule pastor p faithful).1, (rule pastor p faithful).2.2⟩

open CanonLaw.Stage4.EducationAndPublication in
example (c : PastoralMediaTeachingCase) (pastor : c.pastor.churchPastor) (p : c.faithful)
    (faithful : c.christianFaithful p) (noHuman : ¬ c.faithfulBoundToCooperateForHumanSpiritInUseOfSocialCommunication p) :
    ¬ PastoralMediaTeachingByCanon822p2 c := fun rule => noHuman (rule pastor p faithful).2.1

open CanonLaw.Stage4.EducationAndPublication in
example (c : PastoralMediaTeachingCase) (notPastor : ¬ c.pastor.churchPastor) :
    PastoralMediaTeachingByCanon822p2 c := fun pastor => False.elim (notPastor pastor)

open CanonLaw.Stage4.EducationAndPublication in
example (c : FaithfulPastoralMediaSupportCase) (rule : FaithfulPastoralMediaSupportByCanon822p3 c)
    (p : c.person) (faithful : c.christianFaithful p)
    (_notUser : ¬ c.hasAnyRoleInUseOfSocialCommunication p) (_notRegulator : ¬ c.hasAnyRoleInRegulationOfSocialCommunication p) :
    c.faithfulChargedToAssistPastoralAction p := (rule p faithful).1

open CanonLaw.Stage4.EducationAndPublication in
example (c : FaithfulPastoralMediaSupportCase) (p : c.person) (faithful : c.christianFaithful p)
    (regulator : c.hasAnyRoleInRegulationOfSocialCommunication p) (noPriority : ¬ c.faithfulEspeciallyChargedIfInvolved p) :
    ¬ FaithfulPastoralMediaSupportByCanon822p3 c :=
  fun rule => noPriority ((rule p faithful).2.2 (Or.inl regulator))

open CanonLaw.Stage4.EducationAndPublication in
example (c : FaithfulPastoralMediaSupportCase) (none : ∀ p, ¬ c.christianFaithful p) :
    FaithfulPastoralMediaSupportByCanon822p3 c := fun p faithful => False.elim (none p faithful)

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightCase) (rule : EcclesialMediaOversight c)
    (actor : c.churchPastoralAuthorityWithinCompetence) (w : c.writing)
    (publication : c.writingToBePublishedByFaithful w) (touches : c.writingTouchesFaithOrMorals w)
    (_notHarmful : ¬ c.writingHarmsCorrectFaithOrGoodMorals w) : c.pastorHasRightToDemandSubmissionForJudgment w :=
  ((rule actor).2.2.1 w publication touches).1

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightCase) (actor : c.churchPastoralAuthorityWithinCompetence)
    (w : c.writing) (harmful : c.writingHarmsCorrectFaithOrGoodMorals w)
    (noDuty : ¬ c.pastorHasDutyToCondemnWriting w) : ¬ EcclesialMediaOversight c :=
  fun rule => noDuty ((rule actor).2.2.2 w harmful).2

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightCase)
    (watchRight : c.pastorHasRightToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia)
    (watchDuty : c.pastorHasDutyToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia)
    (noPublication : ∀ w, ¬ c.writingToBePublishedByFaithful w)
    (noHarmful : ∀ w, ¬ c.writingHarmsCorrectFaithOrGoodMorals w) : EcclesialMediaOversight c :=
  fun _ => ⟨watchRight, watchDuty, fun w publication => False.elim (noPublication w publication),
    fun w harmful => False.elim (noHarmful w harmful)⟩

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightJurisdictionCase) (rule : EcclesialMediaOversightJurisdictionByCanon823p2 c)
    (council : c.bishopsAssembledInParticularCouncil) (entrusted : c.faithfulEntrustedToAuthorityCare) :
    c.oversightWithinThisRecipientScope.pastorHasRightToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia := by
  have h := rule (Or.inl ⟨Or.inr (Or.inl council), entrusted⟩)
  exact (h.2 h.1).1

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightJurisdictionCase) (rule : EcclesialMediaOversightJurisdictionByCanon823p2 c)
    (supreme : c.supremeChurchAuthority) (people : c.recipientAmongEntirePeopleOfGod)
    (_notEntrusted : ¬ c.faithfulEntrustedToAuthorityCare) :
    c.oversightWithinThisRecipientScope.churchPastoralAuthorityWithinCompetence :=
  (rule (Or.inr ⟨supreme, people⟩)).1

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightJurisdictionCase) (conference : c.bishopsAssembledInEpiscopalConference)
    (entrusted : c.faithfulEntrustedToAuthorityCare)
    (noCompetence : ¬ c.oversightWithinThisRecipientScope.churchPastoralAuthorityWithinCompetence) :
    ¬ EcclesialMediaOversightJurisdictionByCanon823p2 c :=
  fun rule => noCompetence (rule (Or.inl ⟨Or.inr (Or.inr conference), entrusted⟩)).1

open CanonLaw.Stage4.EducationAndPublication in
example (c : EcclesialMediaOversightJurisdictionCase) (notEntrusted : ¬ c.faithfulEntrustedToAuthorityCare)
    (notSupreme : ¬ c.supremeChurchAuthority) : EcclesialMediaOversightJurisdictionByCanon823p2 c :=
  fun scope => False.elim (scope.elim (fun h => notEntrusted h.2) (fun h => notSupreme h.1))

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicationOrdinarySelectionCase) (proper : c.candidateIsProperLocalOrdinaryOfAuthor)
    (_notPlace : ¬ c.candidateIsLocalOrdinaryOfPlaceOfPublication) : DefaultOrdinaryEligibleByCanon824p1 c := Or.inl proper

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicationOrdinarySelectionCase) (place : c.candidateIsLocalOrdinaryOfPlaceOfPublication) :
    DefaultOrdinaryEligibleByCanon824p1 c := Or.inr place

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicationOrdinarySelectionCase) (approval : c.localOrdinaryApprovalRequiredUnderThisTitle)
    (defaultApplies : ¬ c.otherwiseEstablishedByLaw) (sought : c.actuallySeeksRequiredPermissionOrApprovalFromCandidate)
    (noProper : ¬ c.candidateIsProperLocalOrdinaryOfAuthor) (noPlace : ¬ c.candidateIsLocalOrdinaryOfPlaceOfPublication) :
    ¬ OrdinaryPublicationLicense c := fun rule => False.elim ((rule (Or.inr approval) defaultApplies sought).elim noProper noPlace)

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicationOrdinarySelectionCase) (otherwise : c.otherwiseEstablishedByLaw) :
    OrdinaryPublicationLicense c := fun _ defaultApplies => False.elim (defaultApplies otherwise)

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicWritingScopeCase) (rule : PublicWritingScope c)
    (publicIntent : c.writingDestinedForPublicDistribution) (n : c.prescript)
    (bookRule : c.establishedBookPrescriptOfThisTitle n) (noContrary : ¬ c.otherwiseEvidentForThisWritingAndPrescript n) :
    c.bookPrescriptAppliesToWriting n := rule publicIntent n bookRule noContrary

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicWritingScopeCase) (publicIntent : c.writingDestinedForPublicDistribution)
    (n : c.prescript) (bookRule : c.establishedBookPrescriptOfThisTitle n)
    (noContrary : ¬ c.otherwiseEvidentForThisWritingAndPrescript n) (noApplication : ¬ c.bookPrescriptAppliesToWriting n) :
    ¬ PublicWritingScope c := fun rule => noApplication (rule publicIntent n bookRule noContrary)

open CanonLaw.Stage4.EducationAndPublication in
example (c : PublicWritingScopeCase) (otherwise : ∀ n, c.otherwiseEvidentForThisWritingAndPrescript n) :
    PublicWritingScope c := fun _ n _ noContrary => False.elim (noContrary (otherwise n))

-- c825 §1: approval by either named authority of the actual work and necessary annotations.
open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase) (approval : p.scriptureApprovedByApostolicSee) :
    ScripturePublicationGate p := fun _ => Or.inl approval

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase) (approval : p.scriptureApprovedByEpiscopalConference) :
    ScripturePublicationGate p := fun _ => Or.inr approval

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase) (scope : p.work = .scripture ∧ p.publishesWork)
    (noSee : ¬ p.scriptureApprovedByApostolicSee) (noConference : ¬ p.scriptureApprovedByEpiscopalConference) :
    ¬ ScripturePublicationGate p := fun rule => (rule scope).elim noSee noConference

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase) (approval : p.translationApprovedByEpiscopalConference)
    (annotations : p.translationHasNecessaryAndSufficientAnnotations)
    (_noOriginalApproval : ¬ p.scriptureApprovedByEpiscopalConference) :
    ScriptureTranslationSameAuthorityByCanon825p1 p := fun _ => ⟨Or.inr approval, annotations⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase) (approval : p.translationApprovedByApostolicSee)
    (annotations : p.translationHasNecessaryAndSufficientAnnotations) :
    ScriptureTranslationSameAuthorityByCanon825p1 p := fun _ => ⟨Or.inl approval, annotations⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase)
    (scope : p.work = .scriptureTranslation ∧ p.vernacularLanguageTranslation ∧ p.publishesWork)
    (_originalApproval : p.scriptureApprovedByApostolicSee)
    (noSee : ¬ p.translationApprovedByApostolicSee) (noConference : ¬ p.translationApprovedByEpiscopalConference) :
    ¬ ScriptureTranslationSameAuthorityByCanon825p1 p := fun rule => (rule scope).1.elim noSee noConference

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase)
    (scope : p.work = .scriptureTranslation ∧ p.vernacularLanguageTranslation ∧ p.publishesWork)
    (noAnnotations : ¬ p.translationHasNecessaryAndSufficientAnnotations) :
    ¬ ScriptureTranslationGate p := fun rule => noAnnotations (rule scope).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationCase) (nonVernacular : ¬ p.vernacularLanguageTranslation) :
    ScriptureTranslationSameAuthorityByCanon825p1 p := fun scope => False.elim (nonVernacular scope.2.1)

-- c825 p2: specific collaborative faculty; no universal collaboration obligation.
open CanonLaw.Stage4.EducationAndPublication in
example (p : EcumenicalScriptureTranslationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (faithful : p.catholicFaithful) (collaborates : p.collaborationWithSeparatedBrethren)
    (annotated : p.translationToBePreparedAndPublishedWithAppropriateAnnotations)
    (permission : p.priorEpiscopalConferencePermissionForCollaborativeTranslation) :
    p.mayPrepareAndPublishUnderCanon825p2 := rule.mpr ⟨faithful, collaborates, annotated, permission⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : EcumenicalScriptureTranslationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (noPermission : ¬ p.priorEpiscopalConferencePermissionForCollaborativeTranslation) :
    ¬ p.mayPrepareAndPublishUnderCanon825p2 := fun faculty => noPermission (rule.mp faculty).2.2.2

open CanonLaw.Stage4.EducationAndPublication in
example (p : EcumenicalScriptureTranslationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (noCollaboration : ¬ p.collaborationWithSeparatedBrethren) :
    ¬ p.mayPrepareAndPublishUnderCanon825p2 := fun faculty => noCollaboration (rule.mp faculty).2.1

open CanonLaw.Stage4.EducationAndPublication in
example (p : EcumenicalScriptureTranslationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (missingAnnotations : ¬ p.translationToBePreparedAndPublishedWithAppropriateAnnotations) :
    ¬ p.mayPrepareAndPublishUnderCanon825p2 := fun faculty => missingAnnotations (rule.mp faculty).2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example : CatholicFaithfulScriptureTranslationByCanon825p2 ⟨True, False, True, False, False⟩ := by
  simp [CatholicFaithfulScriptureTranslationByCanon825p2]

-- c825 p2 auxiliary helper: absent collaboration does not imply its existence.
open CanonLaw.Stage4.EducationAndPublication in
example (c : CommunicationsCase) (notCollaborating : ¬ c.translationPreparedEcumenically) :
    ScriptureTranslationPreparation c := fun scope => False.elim (notCollaborating scope.2)

-- c826 p1: every applicable c838 prescript, not only one selected example.
open CanonLaw.Stage4.EducationAndPublication in
example (c : LiturgicalBookComplianceCase) (rule : Canon826p1Compliance c)
    (matter : c.liturgicalBookMatter) (n : c.canon838Prescription)
    (applies : c.canon838PrescriptionApplies n) : c.canon838PrescriptionObserved n :=
  rule matter n applies

open CanonLaw.Stage4.EducationAndPublication in
example (c : LiturgicalBookComplianceCase) (matter : c.liturgicalBookMatter) (n : c.canon838Prescription)
    (applies : c.canon838PrescriptionApplies n) (notObserved : ¬ c.canon838PrescriptionObserved n) :
    ¬ Canon826p1Compliance c := fun rule => notObserved (rule matter n applies)

open CanonLaw.Stage4.EducationAndPublication in
example : ¬ Canon826p1Compliance ⟨True, Bool, fun _ => True, fun n => n = false⟩ := by
  intro rule
  have h : true = false := rule True.intro true True.intro
  cases h

open CanonLaw.Stage4.EducationAndPublication in
example : Canon826p1Compliance ⟨True, Bool, fun n => n = false, fun n => n = false⟩ :=
  fun _ _ applies => applies

-- c826 p2: reprint of a book, its vernacular translation, or its part.
open CanonLaw.Stage4.EducationAndPublication in
example (p : LiturgicalReeditionCase) (rule : LiturgicalReeditionGate p)
    (part : p.partOfLiturgicalBookOrVernacularTranslation) (reprint : p.reprintsWork) :
    p.agreementEstablishedByAttestationOfOrdinaryOfPlaceOfPublication :=
  (rule ⟨Or.inr (Or.inr part), reprint⟩).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : LiturgicalReeditionCase) (book : p.liturgicalBook) (reprint : p.reprintsWork)
    (noAttestation : ¬ p.agreementEstablishedByAttestationOfOrdinaryOfPlaceOfPublication) :
    ¬ LiturgicalReeditionGate p := fun rule => noAttestation (rule ⟨Or.inl book, reprint⟩).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : LiturgicalReeditionCase) (translation : p.vernacularTranslationOfLiturgicalBook)
    (reprint : p.reprintsWork) (disagrees : ¬ p.agreesWithApprovedEdition) :
    ¬ LiturgicalReeditionGate p := fun rule => disagrees (rule ⟨Or.inr (Or.inl translation), reprint⟩).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : LiturgicalReeditionCase) (notReprint : ¬ p.reprintsWork) :
    LiturgicalReeditionGate p := fun scope => False.elim (notReprint scope.2)

-- c826 p3: both public and private faithful-use scope; prior permission to publish.
open CanonLaw.Stage4.EducationAndPublication in
example (c : PrayerBookPublicationCase) (rule : PrayerBookPublicationGate c)
    (book : c.prayerBook) (privateUse : c.intendedForPrivateUseOfFaithful)
    (published : c.publishesPrayerBook) : c.priorPermissionOfLocalOrdinary :=
  rule ⟨book, Or.inr privateUse, published⟩

open CanonLaw.Stage4.EducationAndPublication in
example (c : PrayerBookPublicationCase) (book : c.prayerBook)
    (publicUse : c.intendedForPublicUseOfFaithful) (published : c.publishesPrayerBook)
    (noPermission : ¬ c.priorPermissionOfLocalOrdinary) :
    ¬ PrayerBookPublicationGate c := fun rule => noPermission (rule ⟨book, Or.inl publicUse, published⟩)

open CanonLaw.Stage4.EducationAndPublication in
example (c : PrayerBookPublicationCase) (unpublished : ¬ c.publishesPrayerBook) :
    PrayerBookPublicationGate c := fun scope => False.elim (unpublished scope.2.2)

open CanonLaw.Stage4.EducationAndPublication in
example (c : PrayerBookPublicationCase) (noPublic : ¬ c.intendedForPublicUseOfFaithful)
    (noPrivate : ¬ c.intendedForPrivateUseOfFaithful) :
    PrayerBookPublicationGate c := fun scope => False.elim (scope.2.1.elim noPublic noPrivate)

-- c827 p1: specific approval for ordinary publication, retaining c775 p2 special routes.
open CanonLaw.Stage4.EducationAndPublication in
example (p : CatecheticalPublicationCase) (rule : CatecheticalPublicUseGate p)
    (translation : p.translationOfCatechismOrCatecheticalWriting) (published : p.actuallyPublishes)
    (ordinary : p.applicableRoute = .ordinary) : p.priorApprovalByLocalOrdinary :=
  catechetical_publication_requires_ecclesiastical_approval p rule ⟨Or.inr (Or.inr translation), published⟩ ordinary

open CanonLaw.Stage4.EducationAndPublication in
example (p : CatecheticalPublicationCase) (writing : p.writingPertainingToCatecheticalInstruction)
    (published : p.actuallyPublishes) (ordinary : p.applicableRoute = .ordinary) (noApproval : ¬ p.priorApprovalByLocalOrdinary) :
    ¬ CatecheticalPublicUseGate p := fun rule =>
  noApproval (catechetical_publication_requires_ecclesiastical_approval p rule ⟨Or.inr (Or.inl writing), published⟩ ordinary)

open CanonLaw.Stage4.EducationAndPublication in
example (p : CatecheticalPublicationCase) (catechism : p.catechism) (published : p.actuallyPublishes)
    (route : p.applicableRoute = .canon775p2Archive) (noSee : ¬ p.conferenceArchive.apostolicSeeApprovalObtainedBeforeThisIssuance) :
    ¬ CatecheticalPublicUseGate p := fun rule =>
  noSee (canon827p1_archive_conference_catechism_preserves_prior_see_approval p rule ⟨catechism, published⟩ route)

open CanonLaw.Stage4.EducationAndPublication in
example (p : CatecheticalPublicationCase) (rule : CatecheticalPublicUseGate p)
    (catechism : p.catechism) (published : p.actuallyPublishes)
    (route : p.applicableRoute = .canon775p2Revised2022) :
    p.conferenceRevised2022.apostolicSeeConfirmationObtainedBeforeThisIssuance :=
  canon827p1_revised_conference_catechism_preserves_prior_see_confirmation p rule ⟨catechism, published⟩ route

open CanonLaw.Stage4.EducationAndPublication in
example (p : CatecheticalPublicationCase) (unpublished : ¬ p.actuallyPublishes) :
    CatecheticalPublicUseGate p := fun scope => False.elim (unpublished scope.2)

-- c827 p2: listed subject, school level and foundational text use.
open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousTextbookCase) (approved : p.subsequentlyApprovedByCompetentEcclesiasticalAuthorityBeforeInstructionalUse) :
    ReligiousTextbookUseGate p := fun _ => Or.inr approved

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousTextbookCase) (approved : p.publishedWithApprovalOfCompetentEcclesiasticalAuthority) :
    ReligiousTextbookUseGate p := fun _ => Or.inl approved

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousTextbookCase) (book : p.book) (law : p.subjects.concernsCanonLaw)
    (middle : p.middleSchool) (text : p.usedAsTextOnWhichInstructionBased)
    (noPrior : ¬ p.publishedWithApprovalOfCompetentEcclesiasticalAuthority)
    (noLater : ¬ p.subsequentlyApprovedByCompetentEcclesiasticalAuthorityBeforeInstructionalUse) :
    ¬ ReligiousTextbookUseGate p := fun rule =>
  (rule ⟨book, Or.inr (Or.inr (Or.inl law)), Or.inr (Or.inl middle), text⟩).elim noPrior noLater

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousTextbookCase) (notFoundational : ¬ p.usedAsTextOnWhichInstructionBased) :
    ReligiousTextbookUseGate p := fun scope => False.elim (notFoundational scope.2.2.2)

-- c827 p3: recommendation to submit, regardless of textbook status.
open CanonLaw.Stage4.EducationAndPublication in
example (p : OrdinaryJudgmentRecommendationCase) (rule : OrdinaryJudgmentRecommendationByCanon827p3 p)
    (book : p.book) (scripture : p.subjects.concernsSacredScripture) :
    p.recommendedToSubmitToJudgmentOfLocalOrdinary := rule (Or.inl ⟨book, Or.inl scripture⟩)

open CanonLaw.Stage4.EducationAndPublication in
example (p : OrdinaryJudgmentRecommendationCase) (rule : OrdinaryJudgmentRecommendationByCanon827p3 p)
    (writing : p.writing) (special : p.speciallyConcernsReligionOrGoodMorals) :
    p.recommendedToSubmitToJudgmentOfLocalOrdinary := rule (Or.inr ⟨writing, special⟩)

open CanonLaw.Stage4.EducationAndPublication in
example (p : OrdinaryJudgmentRecommendationCase) (book : p.book) (theology : p.subjects.concernsTheology)
    (noRecommendation : ¬ p.recommendedToSubmitToJudgmentOfLocalOrdinary) :
    ¬ OrdinaryJudgmentRecommendationByCanon827p3 p :=
  fun rule => noRecommendation (rule (Or.inl ⟨book, Or.inr (Or.inl theology)⟩))

open CanonLaw.Stage4.EducationAndPublication in
example (p : OrdinaryJudgmentRecommendationCase) (notSubject : ¬ SubjectCoveredByCanon827p2 p.subjects)
    (notSpecial : ¬ p.speciallyConcernsReligionOrGoodMorals) :
    OrdinaryJudgmentRecommendationByCanon827p3 p :=
  fun scope => False.elim (scope.elim (fun s => notSubject s.2) (fun s => notSpecial s.2))

-- c827 p4: an oratory, gift, and subsequent approval each included.
open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousWorkInChurchCase) (prior : p.publishedWithCompetentEcclesiasticalPermission) :
    ReligiousWorkInChurchGate p := fun _ => Or.inl prior

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousWorkInChurchCase) (later : p.subsequentlyApprovedByCompetentAuthorityBeforeExhibitionSaleOrGift) :
    ReligiousWorkInChurchGate p := fun _ => Or.inr later

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousWorkInChurchCase) (writing : p.bookOrOtherWriting)
    (religion : p.treatsQuestionsOfReligionOrMorals) (oratory : p.oratory) (gift : p.given)
    (noPermission : ¬ p.publishedWithCompetentEcclesiasticalPermission)
    (noApproval : ¬ p.subsequentlyApprovedByCompetentAuthorityBeforeExhibitionSaleOrGift) :
    ¬ ReligiousWorkInChurchGate p := fun rule =>
  (rule ⟨⟨writing, religion⟩, ⟨Or.inr oratory, Or.inr (Or.inr gift)⟩⟩).elim noPermission noApproval

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousWorkInChurchCase) (noChurch : ¬ p.church) (noOratory : ¬ p.oratory) :
    ReligiousWorkInChurchGate p :=
  fun scope => False.elim (scope.2.1.elim noChurch noOratory)

-- c828: permission of the same issuing authority plus all of its conditions.
open CanonLaw.Stage4.EducationAndPublication in
example (p : EcclesiasticalActsCollectionReprintCase) (permission : p.obtainedPriorPermissionFrom p.issuer)
    (conditions : ∀ c, p.conditionPrescribedBy p.issuer c → p.conditionObserved c) :
    EcclesiasticalActsCollectionReprint p := fun _ => ⟨permission, conditions⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : EcclesiasticalActsCollectionReprintCase)
    (scope : p.collectionOfDecreesOrActs ∧ p.issuerIsEcclesiasticalAuthorityAndPublishedCollection ∧ p.reprintsCollection)
    (_otherAuthority : p.authority) (_otherPermission : p.obtainedPriorPermissionFrom _otherAuthority)
    (noIssuerPermission : ¬ p.obtainedPriorPermissionFrom p.issuer) :
    ¬ EcclesiasticalActsCollectionReprint p := fun rule => noIssuerPermission (rule scope).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : EcclesiasticalActsCollectionReprintCase)
    (scope : p.collectionOfDecreesOrActs ∧ p.issuerIsEcclesiasticalAuthorityAndPublishedCollection ∧ p.reprintsCollection)
    (n : p.condition) (prescribed : p.conditionPrescribedBy p.issuer n) (notObserved : ¬ p.conditionObserved n) :
    ¬ EcclesiasticalActsCollectionReprint p := fun rule => notObserved ((rule scope).2 n prescribed)

open CanonLaw.Stage4.EducationAndPublication in
example (p : EcclesiasticalActsCollectionReprintCase) (initialPublication : ¬ p.reprintsCollection) :
    EcclesiasticalActsCollectionReprint p := fun scope => False.elim (initialPublication scope.2.2)

-- c829: valid original grant, no extension to new editions or translations.
open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationGrantScopeCase) (rule : NewEditionSeparatePermission p)
    (approval : p.grantOfApprovalForPublicationOf p.original) :
    p.originalGrantValidFor p.original := (rule (Or.inl approval)).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationGrantScopeCase) (rule : NewEditionSeparatePermission p)
    (permission : p.grantOfPermissionForPublicationOf p.original)
    (text : p.originalText) (translated : p.translationOfOriginal text) :
    ¬ p.originalGrantValidFor text := (rule (Or.inr permission)).2 text (Or.inr translated)

open CanonLaw.Stage4.EducationAndPublication in
example (p : PublicationGrantScopeCase) (approval : p.grantOfApprovalForPublicationOf p.original)
    (text : p.originalText) (newEdition : p.newEditionOfOriginal text) (extended : p.originalGrantValidFor text) :
    ¬ NewEditionSeparatePermission p := fun rule => (rule (Or.inl approval)).2 text (Or.inl newEdition) extended

open CanonLaw.Stage4.EducationAndPublication in
example : NewEditionSeparatePermission ⟨Bool, false, (fun n => n = false), (fun _ => False),
    (fun n => n = true), (fun _ => False), (fun n => n = false)⟩ := by
  intro _
  refine ⟨rfl, ?_⟩
  intro n newText
  intro h
  subst n
  rcases newText with imposs | imposs
  cases imposs
  exact imposs

-- c830 p1: ordinary's preserved right, conference faculties and actual list criteria.
open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p) (o : p.localOrdinary)
    (c : p.censor) (ordinary : p.isLocalOrdinary o) (approved : p.ordinaryApprovesPerson o c)
    (_noConferenceList : ¬ p.conferenceActuallyCompiledList) :
    p.ordinaryMayEntrustBookJudgmentToPerson o c := rule.1 o c ordinary approved

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p) (conference : p.conferenceOfBishops) :
    p.conferenceMayCompileCensorList ∧ p.conferenceMayEstablishCensorCommission := rule.2.1 conference

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorAppointmentCase) (listed : p.conferenceActuallyCompiledList)
    (c : p.censor) (member : p.personOnConferenceCensorList c) (notPrudent : ¬ p.censorOutstandingInPrudence c) :
    ¬ CensorAppointmentRoute p := fun rule => notPrudent ((rule.2.2.1 listed).2 c member).2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p)
    (established : p.conferenceActuallyEstablishedCommission) (o : p.localOrdinary)
    (ordinary : p.isLocalOrdinary o) : p.ordinaryMayConsultEstablishedCommission o :=
  (rule.2.2.2 established).2 o ordinary

-- c830 p2: impartial, exclusively magisterial faith/moral criteria in censor office.
open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorReviewStandardsCase) (impartial : p.laysAsideAllFavoritism)
    (doctrine : p.considersOnlyChurchDoctrineOnFaithAndMoralsAsProposedByEcclesiasticalMagisterium) :
    CensorReviewStandardsByCanon830p2 p := fun _ => ⟨impartial, doctrine⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorReviewStandardsCase) (scope : p.isCensor ∧ p.fulfillingCensorOffice)
    (favoritism : ¬ p.laysAsideAllFavoritism) :
    ¬ CensorReviewStandardsByCanon830p2 p := fun rule => favoritism (rule scope).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorReviewStandardsCase) (scope : p.isCensor ∧ p.fulfillingCensorOffice)
    (otherCriteria : ¬ p.considersOnlyChurchDoctrineOnFaithAndMoralsAsProposedByEcclesiasticalMagisterium) :
    ¬ CensorReviewStandardsByCanon830p2 p := fun rule => otherCriteria (rule scope).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorReviewStandardsCase) (notOffice : ¬ p.fulfillingCensorOffice) :
    CensorReviewStandardsByCanon830p2 p := fun scope => False.elim (notOffice scope.2)

-- c830 p3: written opinion, retained prudential decision, grant metadata, refusal reasons.
open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p) (assigned : p.censorAssignedToGiveJudgment) :
    p.censorBoundToGiveOpinionInWriting := rule.1 assigned

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p)
    (favorable : p.favorableWrittenCensorOpinion) (ordinary : p.ordinaryResponsibleForLicenseDecision)
    (prudent : p.ordinaryJudgesPermissionOpportune) : p.ordinaryBoundToGrantPermissionForPublication :=
  rule.2.1 ⟨favorable, ordinary, prudent⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p)
    (denied : p.ordinaryActuallyDeniesPermission) (_favorable : p.favorableWrittenCensorOpinion) :
    p.ordinaryBoundToCommunicateReasonsForDenialToAuthor := rule.2.2.2 denied

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorLicenseDecisionCase) (granted : p.ordinaryActuallyGrantsPermission)
    (noPlace : ¬ p.placeOfGrantExpressedInPermission) :
    ¬ WrittenCensorReview p := fun rule => noPlace (rule.2.2.1 granted).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (p : CensorLicenseDecisionCase) (_favorable : p.favorableWrittenCensorOpinion)
    (notOpportune : ¬ p.ordinaryJudgesPermissionOpportune) :
    ¬ ReviewToLicenseRoute p := fun route => notOpportune route.2.2

-- c830 p3 authentic interpretation in AAS 79 (1987) p1249.
open CanonLaw.Stage4.EducationAndPublication in
example (p : PrintedBookPermissionInterpretationCase) (rule : PrintedBookPermissionBy1987Interpretation p)
    (license : p.licenseGrantedUnderCanon830p3) (printed : p.bookPublishedInPrint)
    (applies : p.authenticInterpretation1987Applies) :
    p.dayOfConcessionPrinted := (rule ⟨license, printed, applies⟩).2.2.1

open CanonLaw.Stage4.EducationAndPublication in
example (p : PrintedBookPermissionInterpretationCase)
    (scope : p.licenseGrantedUnderCanon830p3 ∧ p.bookPublishedInPrint ∧ p.authenticInterpretation1987Applies)
    (noName : ¬ p.grantorNamePrinted) :
    ¬ PrintedBookPermissionBy1987Interpretation p := fun rule => noName (rule scope).2.1

open CanonLaw.Stage4.EducationAndPublication in
example (p : PrintedBookPermissionInterpretationCase) (notPrint : ¬ p.bookPublishedInPrint) :
    PrintedBookPermissionBy1987Interpretation p := fun scope => False.elim (notPrint scope.2.1)

-- c831 p1: habitual open attacks, actual writing, just and reasonable cause, added prior permission.
open CanonLaw.Stage4.EducationAndPublication in
example (p : HostilePeriodicalWritingCase) (just : p.justCauseForWriting) (reasonable : p.reasonableCauseForWriting) :
    FaithfulHostilePeriodicalRestriction p := fun _ => ⟨just, reasonable⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : HostilePeriodicalWritingCase) (just : p.justCauseForWriting) (reasonable : p.reasonableCauseForWriting)
    (permission : p.priorPermissionOfLocalOrdinary) : HostilePeriodicalWritingGate p :=
  fun _ => ⟨just, reasonable, permission⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : HostilePeriodicalWritingCase)
    (scope : p.newspaperMagazineOrPeriodical ∧ p.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
      p.actuallyWritesForPublication ∧ p.christianFaithfulWriter)
    (notReasonable : ¬ p.reasonableCauseForWriting) :
    ¬ FaithfulHostilePeriodicalRestriction p := fun rule => notReasonable (rule scope).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : HostilePeriodicalWritingCase)
    (scope : p.newspaperMagazineOrPeriodical ∧ p.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
      p.actuallyWritesForPublication ∧ (p.clericWriter ∨ p.memberOfReligiousInstituteWriter))
    (noPermission : ¬ p.priorPermissionOfLocalOrdinary) : ¬ HostilePeriodicalWritingGate p :=
  fun rule => noPermission (rule scope).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (p : HostilePeriodicalWritingCase) (notHabitual : ¬ p.accustomedToOpenAttackOnCatholicReligionOrGoodMorals) :
    FaithfulHostilePeriodicalRestriction p ∧ HostilePeriodicalWritingGate p :=
  ⟨fun scope => False.elim (notHabitual scope.2.1), fun scope => False.elim (notHabitual scope.2.1)⟩

-- c831 p2: legislative duty independent of actual participation; applicable requirements.
open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastDoctrinalParticipationCase) (rule : BroadcastDoctrinalParticipation b)
    (conference : b.conferenceOfBishops) (_noParticipation : ¬ b.actuallyParticipates) :
    b.conferenceChargedToEstablishRequirements := rule.1 conference

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastDoctrinalParticipationCase) (rule : BroadcastDoctrinalParticipation b)
    (scope : b.clericOrMemberOfReligiousInstitute ∧ b.radioOrTelevisionProgram ∧ b.treatsCatholicDoctrineOrMorals ∧ b.actuallyParticipates)
    (r : b.requirement) (applies : b.conferenceNormAppliesToParticipation r) : b.participantMeetsRequirement r :=
  rule.2 scope r applies

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastDoctrinalParticipationCase)
    (scope : b.clericOrMemberOfReligiousInstitute ∧ b.radioOrTelevisionProgram ∧ b.treatsCatholicDoctrineOrMorals ∧ b.actuallyParticipates)
    (r : b.requirement) (applies : b.conferenceNormAppliesToParticipation r)
    (notMet : ¬ b.participantMeetsRequirement r) : ¬ BroadcastDoctrinalParticipation b :=
  fun rule => notMet (rule.2 scope r applies)

open CanonLaw.Stage4.TeachingAuthority in
example (b : BroadcastDoctrinalParticipationCase) (conference : b.conferenceChargedToEstablishRequirements)
    (notRelevantMedia : ¬ b.radioOrTelevisionProgram) : BroadcastDoctrinalParticipation b :=
  ⟨fun _ => conference, fun scope => False.elim (notRelevantMedia scope.2.1)⟩

-- c832: members of religious institutes publishing religious/moral writing, own major superior.
open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousMemberPublicationCase) (permission : p.priorPermissionOfOwnMajorSuperiorAccordingToConstitutions) :
    ReligiousMemberPublicationGate p := fun _ => permission

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousMemberPublicationCase) (scope : p.memberOfReligiousInstitute ∧
    p.writingDealsWithQuestionsOfReligionOrMorals ∧ p.actuallyPublishesWriting)
    (noPermission : ¬ p.priorPermissionOfOwnMajorSuperiorAccordingToConstitutions) :
    ¬ ReligiousMemberPublicationGate p := fun rule => noPermission (rule scope)

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousMemberPublicationCase) (notMember : ¬ p.memberOfReligiousInstitute) :
    ReligiousMemberPublicationGate p := fun scope => False.elim (notMember scope.1)

open CanonLaw.Stage4.EducationAndPublication in
example (p : ReligiousMemberPublicationCase) (unpublished : ¬ p.actuallyPublishesWriting) :
    ReligiousMemberPublicationGate p := fun scope => False.elim (unpublished scope.2.2)

-- c833 opening: duty is not proof of a completed profession.
open CanonLaw.Stage4.EducationAndPublication in
example (p : ProfessionCase) (rule : ProfessionRequired p) (scope : p.numberedCategoryApplies) :
    p.boundToMakePersonalProfessionOfFaith ∧ p.boundToUseApostolicSeeApprovedFormula := rule scope

open CanonLaw.Stage4.EducationAndPublication in
example (p : ProfessionCase) (scope : p.numberedCategoryApplies)
    (noForm : ¬ p.boundToUseApostolicSeeApprovedFormula) :
    ¬ ProfessionRequired p := fun rule => noForm (rule scope).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : ProfessionCase) (scope : p.numberedCategoryApplies)
    (rule : ProfessionRequired p) : p.boundToMakePersonalProfessionOfFaith := (rule scope).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : ProfessionCase) (outsideScope : ¬ p.numberedCategoryApplies) :
    ProfessionDutyByCanon833 p :=
  ⟨fun scope => False.elim (outsideScope scope), fun scope => False.elim (outsideScope scope)⟩

-- c833 i1: deliberative/consultative participation in named gatherings; president exception.
open CanonLaw.Stage4.EducationAndPublication in
example (p : CouncilAndSynodProfessionCase) (rule : CouncilAndSynodProfessionByCanon833i1 p)
    (synod : p.diocesanSynod) (attends : p.attendsAssembly) (consultative : p.consultativeVote)
    (notPresident : ¬ p.presidentOfAssembly) : p.boundToProfessBeforePresidentOrHisDelegate :=
  (council_consultative_vote_is_within_profession_rule p rule ⟨Or.inr (Or.inr (Or.inr synod)), attends, Or.inr consultative, notPresident⟩).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (p : CouncilAndSynodProfessionCase) (rule : CouncilAndSynodProfessionByCanon833i1 p)
    (synod : p.synodOfBishops) (presiding : p.presidentOfAssembly) :
    p.boundToProfessBeforeCouncilOrSynod :=
  (canon833i1_president_professes_before_council_or_synod p rule ⟨Or.inr (Or.inr (Or.inl synod)), presiding⟩).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (p : CouncilAndSynodProfessionCase) (scope : CoveredCouncilOrSynod p ∧ p.attendsAssembly ∧
    (p.deliberativeVote ∨ p.consultativeVote) ∧ ¬ p.presidentOfAssembly)
    (notBeforePresident : ¬ p.boundToProfessBeforePresidentOrHisDelegate) :
    ¬ CouncilAndSynodProfessionByCanon833i1 p := fun rule => notBeforePresident (rule.2.1 scope).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : CouncilAndSynodProfessionCase) (genericRule : ProfessionDutyByCanon833 p.profession)
    (notCovered : ¬ CoveredCouncilOrSynod p) : CouncilAndSynodProfessionByCanon833i1 p :=
  ⟨genericRule, fun scope => False.elim (notCovered scope.1), fun scope => False.elim (notCovered scope.1)⟩

-- c833 i2: promotion to cardinalatial dignity and all relevant sacred college statutes.
open CanonLaw.Stage4.EducationAndPublication in
example (p : CardinalPromotionProfessionCase) (rule : CardinalProfessionByCanon833i2 p)
    (promoted : p.promotedToCardinalatialDignity) :
    p.profession.boundToMakePersonalProfessionOfFaith :=
  (canon833i2_cardinal_promotion_requires_profession_under_college_statutes p rule promoted).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : CardinalPromotionProfessionCase) (promoted : p.promotedToCardinalatialDignity)
    (n : p.statute) (applies : p.sacredCollegeStatuteAppliesToProfession n)
    (notBound : ¬ p.boundToObserveStatuteInMakingProfession n) :
    ¬ CardinalProfessionByCanon833i2 p := fun rule => notBound ((rule.2 promoted).2 n applies)

open CanonLaw.Stage4.EducationAndPublication in
example (p : CardinalPromotionProfessionCase) (parent : ProfessionDutyByCanon833 p.profession)
    (notPromoted : ¬ p.promotedToCardinalatialDignity) :
    CardinalProfessionByCanon833i2 p := ⟨parent, fun promoted => False.elim (notPromoted promoted)⟩

-- c833 i3: promoted to episcopate OR equivalent to diocesan bishop.
open CanonLaw.Stage4.EducationAndPublication in
example (p : EpiscopalProfessionCase) (rule : EpiscopalProfessionByCanon833i3 p)
    (promoted : p.promotedToEpiscopate) : p.boundToProfessBeforeApostolicSeeDelegate := (rule.2 (Or.inl promoted)).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : EpiscopalProfessionCase) (rule : EpiscopalProfessionByCanon833i3 p)
    (equivalent : p.legallyEquivalentToDiocesanBishop) (_notPromoted : ¬ p.promotedToEpiscopate) :
    p.profession.boundToMakePersonalProfessionOfFaith :=
  (canon833i3_episcopal_promotion_or_equivalence_requires_profession_before_see_delegate p rule (Or.inr equivalent)).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : EpiscopalProfessionCase) (equivalent : p.legallyEquivalentToDiocesanBishop)
    (noForum : ¬ p.boundToProfessBeforeApostolicSeeDelegate) :
    ¬ EpiscopalProfessionByCanon833i3 p := fun rule => noForum (rule.2 (Or.inr equivalent)).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : EpiscopalProfessionCase) (parent : ProfessionDutyByCanon833 p.profession)
    (notPromoted : ¬ p.promotedToEpiscopate) (notEquivalent : ¬ p.legallyEquivalentToDiocesanBishop) :
    EpiscopalProfessionByCanon833i3 p :=
  ⟨parent, fun scope => False.elim (scope.elim notPromoted notEquivalent)⟩

-- c833 i4: diocesan administrator duty and specified college forum.
open CanonLaw.Stage4.EducationAndPublication in
example (p : DiocesanAdministratorProfessionCase) (rule : DiocesanAdministratorProfessionByCanon833i4 p)
    (administrator : p.diocesanAdministrator) : p.boundToProfessBeforeCollegeOfConsultors := (rule.2 administrator).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : DiocesanAdministratorProfessionCase) (administrator : p.diocesanAdministrator)
    (noForum : ¬ p.boundToProfessBeforeCollegeOfConsultors) :
    ¬ DiocesanAdministratorProfessionByCanon833i4 p := fun rule => noForum (rule.2 administrator).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : DiocesanAdministratorProfessionCase) (parent : ProfessionDutyByCanon833 p.profession)
    (notAdministrator : ¬ p.diocesanAdministrator) :
    DiocesanAdministratorProfessionByCanon833i4 p :=
  ⟨parent, fun scope => False.elim (notAdministrator scope)⟩

-- c833 i5: all three vicars, bishop or his delegate.
open CanonLaw.Stage4.EducationAndPublication in
example (p : VicarProfessionCase) (rule : VicarProfessionByCanon833i5 p)
    (vicar : p.vicarGeneral) : p.boundToProfessBeforeDiocesanBishopOrHisDelegate := (rule.2 (Or.inl vicar)).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : VicarProfessionCase) (rule : VicarProfessionByCanon833i5 p)
    (vicar : p.judicialVicar) : p.boundToProfessBeforeDiocesanBishopOrHisDelegate :=
  (rule.2 (Or.inr (Or.inr vicar))).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : VicarProfessionCase) (vicar : p.episcopalVicar)
    (noForum : ¬ p.boundToProfessBeforeDiocesanBishopOrHisDelegate) :
    ¬ VicarProfessionByCanon833i5 p := fun rule => noForum (rule.2 (Or.inr (Or.inl vicar))).2

open CanonLaw.Stage4.EducationAndPublication in
example (p : VicarProfessionCase) (parent : ProfessionDutyByCanon833 p.profession)
    (noGeneral : ¬ p.vicarGeneral) (noEpiscopal : ¬ p.episcopalVicar) (noJudicial : ¬ p.judicialVicar) :
    VicarProfessionByCanon833i5 p :=
  ⟨parent, fun scope => False.elim (scope.elim noGeneral (fun rest => rest.elim noEpiscopal noJudicial))⟩

-- c833 i6: seminary and pastoral office at commencement, prospective diaconate separately.
open CanonLaw.Stage4.EducationAndPublication in
example (p : PastoralSeminaryAndDiaconateProfessionCase) (rule : PastoralSeminaryAndDiaconateProfessionByCanon833i6 p)
    (teacher : p.seminaryPhilosophyTeacher) : p.boundToProfessAtBeginningOfUndertakenOffice :=
  rule.2.2 (Or.inr (Or.inr (Or.inr teacher)))

open CanonLaw.Stage4.EducationAndPublication in
example (p : PastoralSeminaryAndDiaconateProfessionCase) (rule : PastoralSeminaryAndDiaconateProfessionByCanon833i6 p)
    (candidate : p.toBePromotedToDiaconate) (_notOffice : ¬ PastoralSeminaryOfficeByCanon833i6 p) :
    p.boundToProfessBeforeLocalOrdinaryOrHisDelegate :=
  (canon833i6_diaconate_candidate_professes_before_ordinary_or_delegate p rule candidate).2.2

open CanonLaw.Stage4.EducationAndPublication in
example (p : PastoralSeminaryAndDiaconateProfessionCase) (pastor : p.pastor)
    (noTiming : ¬ p.boundToProfessAtBeginningOfUndertakenOffice) :
    ¬ PastoralSeminaryAndDiaconateProfessionByCanon833i6 p := fun rule => noTiming (rule.2.2 (Or.inl pastor))

open CanonLaw.Stage4.EducationAndPublication in
example (p : PastoralSeminaryAndDiaconateProfessionCase) (parent : ProfessionDutyByCanon833 p.profession)
    (notOffice : ¬ PastoralSeminaryOfficeByCanon833i6 p) (notCandidate : ¬ p.toBePromotedToDiaconate) :
    PastoralSeminaryAndDiaconateProfessionByCanon833i6 p :=
  ⟨parent, fun scope => False.elim (scope.elim notOffice notCandidate), fun scope => False.elim (notOffice scope)⟩

-- c833 i7: university rector and any-university faith/morals teacher distinct fora.
open CanonLaw.Stage4.EducationAndPublication in
example (p : UniversityProfessionCase) (rule : UniversityProfessionByCanon833i7 p)
    (teacher : p.teachesFaithOrMoralsDisciplineInAnyUniversity) :
    p.boundToProfessAtBeginningOfFunction := (rule.2.1 (Or.inr teacher)).2.1

open CanonLaw.Stage4.EducationAndPublication in
example (p : UniversityProfessionCase) (lacking : p.grandChancellorLacking)
    (ordinary : p.candidateForumIsLocalOrdinaryOrDelegate) : UniversityRectorProfessionForumEligible p :=
  Or.inr ⟨lacking, ordinary⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : UniversityProfessionCase) (available : ¬ p.grandChancellorLacking)
    (notChancellor : ¬ p.candidateForumIsGrandChancellorOrDelegate) :
    ¬ UniversityRectorProfessionForumEligible p := fun route =>
  route.elim (fun r => notChancellor r.2) (fun r => available r.1)

open CanonLaw.Stage4.EducationAndPublication in
example (p : UniversityProfessionCase) (priest : p.universityRectorIsPriest)
    (rector : p.candidateForumIsUniversityRectorOrDelegate) : UniversityTeacherProfessionForumEligible p :=
  Or.inl ⟨priest, rector⟩

open CanonLaw.Stage4.EducationAndPublication in
example (p : UniversityProfessionCase) (_nonPriest : ¬ p.universityRectorIsPriest)
    (ordinary : p.candidateForumIsLocalOrdinaryOrDelegate) : UniversityTeacherProfessionForumEligible p :=
  Or.inr ordinary

open CanonLaw.Stage4.EducationAndPublication in
example (p : UniversityProfessionCase) (nonPriest : ¬ p.universityRectorIsPriest)
    (notOrdinary : ¬ p.candidateForumIsLocalOrdinaryOrDelegate) : ¬ UniversityTeacherProfessionForumEligible p :=
  fun route => route.elim (fun r => nonPriest r.1) notOrdinary

-- c833 i8: superiors of both clerical forms, constitutions.
open CanonLaw.Stage4.EducationAndPublication in
example (p : ClericalInstituteOrSocietySuperiorProfessionCase) (rule : SuperiorProfessionByCanon833i8 p)
    (superior : p.superiorInClericalReligiousInstitute) :
    p.profession.boundToMakePersonalProfessionOfFaith :=
  (canon833i8_clerical_institute_or_society_superiors_profess_under_constitutions p rule (Or.inl superior)).1

open CanonLaw.Stage4.EducationAndPublication in
example (p : ClericalInstituteOrSocietySuperiorProfessionCase) (rule : SuperiorProfessionByCanon833i8 p)
    (superior : p.superiorInClericalSocietyOfApostolicLife) (n : p.constitutionalNorm)
    (applies : p.constitutionalNormAppliesToProfession n) : p.boundToObserveConstitutionalNormInMakingProfession n :=
  (rule.2 (Or.inr superior)).2 n applies

open CanonLaw.Stage4.EducationAndPublication in
example (p : ClericalInstituteOrSocietySuperiorProfessionCase) (superior : p.superiorInClericalSocietyOfApostolicLife)
    (n : p.constitutionalNorm) (applies : p.constitutionalNormAppliesToProfession n)
    (notBound : ¬ p.boundToObserveConstitutionalNormInMakingProfession n) :
    ¬ SuperiorProfessionByCanon833i8 p := fun rule => notBound ((rule.2 (Or.inr superior)).2 n applies)

open CanonLaw.Stage4.EducationAndPublication in
example (p : ClericalInstituteOrSocietySuperiorProfessionCase) (parent : ProfessionDutyByCanon833 p.profession)
    (notInstitute : ¬ p.superiorInClericalReligiousInstitute) (notSociety : ¬ p.superiorInClericalSocietyOfApostolicLife) :
    SuperiorProfessionByCanon833i8 p :=
  ⟨parent, fun scope => False.elim (scope.elim notInstitute notSociety)⟩

-- c834 p1: source-description conjunction, no independent theological validity certification.
open CanonLaw.Stage4.SacramentalFoundations in
example : SanctifyingLiturgy ⟨True, True, True, True, True⟩ := by simp [SanctifyingLiturgy]

open CanonLaw.Stage4.SacramentalFoundations in
example (l : SanctifyingLiturgyByCanon834p1)
    (missing : ¬ l.churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy) :
    ¬ SanctifyingLiturgy l := fun h => missing h.2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ SanctifyingLiturgy ⟨True, False, True, True, True⟩ := by simp [SanctifyingLiturgy]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ SanctifyingLiturgy ⟨True, True, False, True, True⟩ := by simp [SanctifyingLiturgy]

-- c834 p2: all three constitutive public-worship conditions.
open CanonLaw.Stage4.SacramentalFoundations in
example : PublicWorshipByCanon834p2 ⟨True, True, True⟩ := by simp [PublicWorshipByCanon834p2]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ PublicWorshipByCanon834p2 ⟨False, True, True⟩ := by simp [PublicWorshipByCanon834p2]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ PublicWorshipByCanon834p2 ⟨True, False, True⟩ := by simp [PublicWorshipByCanon834p2]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ PublicWorshipByCanon834p2 ⟨True, True, False⟩ := by simp [PublicWorshipByCanon834p2]

-- c835 p1: episcopal theological role and whole entrusted Church liturgy.
open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (moderation : m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch)
    (first : m.bishopsExerciseSanctifyingFunctionInFirstPlace) (highPriest : m.bishopsAreHighPriests)
    (dispenser : m.bishopsPrincipalDispensersOfMysteriesOfGod) :
    BishopLiturgicalModerationByCanon835p1 m := ⟨moderation, first, highPriest, dispenser⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (missing : ¬ m.bishopsExerciseSanctifyingFunctionInFirstPlace) :
    ¬ BishopLiturgicalModerationByCanon835p1 m := fun rule => missing rule.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (missing : ¬ m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch) :
    ¬ BishopLiturgicalModerationByCanon835p1 m := fun rule => missing rule.1

-- c835 p2: source-described presbyteral role and both consecration purposes.
open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (authority : m.presbyterServesUnderBishopAuthority) (sanctifying : m.presbytersExerciseSanctifyingFunction)
    (shares : m.presbytersShareInChristsPriesthood) (minister : m.presbytersAreChristsMinisters)
    (worship : m.presbytersConsecratedToCelebrateDivineWorship)
    (people : m.presbytersConsecratedToSanctifyPeople) :
    PresbyterSanctifyingMinistryByCanon835p2 m := ⟨authority, sanctifying, shares, minister, worship, people⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (missing : ¬ m.presbyterServesUnderBishopAuthority) :
    ¬ PresbyterSanctifyingMinistryByCanon835p2 m := fun rule => missing rule.1

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (missing : ¬ m.presbytersConsecratedToSanctifyPeople) :
    ¬ PresbyterSanctifyingMinistryByCanon835p2 m := fun rule => missing rule.2.2.2.2.2

-- c835 p3: deacons' prescript-qualified part in divine worship, not proof of a concrete act.
open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (part : m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts) :
    DeaconSanctifyingParticipationByCanon835p3 m := part

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (missing : ¬ m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts) :
    ¬ DeaconSanctifyingParticipationByCanon835p3 m := missing

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (part : m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts)
    (_presbyteralRelationAbsent : ¬ m.presbyterServesUnderBishopAuthority) :
    DeaconSanctifyingParticipationByCanon835p3 m := part

-- c835 p4: faithful's particular liturgical participation and parents' distinct contribution.
open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (ownPart : m.otherFaithfulHaveOwnPartInSanctifyingFunction)
    (liturgy : m.otherFaithfulActivelyParticipateInLiturgyInOwnWay)
    (eucharist : m.otherFaithfulParticipationEspeciallyEucharistic) :
    OtherFaithfulSanctifyingRoleByCanon835p4 m := ⟨ownPart, liturgy, eucharist⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835)
    (ownPart : m.parentsShareInSanctifyingFunctionInParticularWay)
    (conjugal : m.parentsLeadConjugalLifeInChristianSpirit) (education : m.parentsProvideChristianEducationOfChildren) :
    ParentSanctifyingRoleByCanon835p4 m := ⟨ownPart, conjugal, education⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (missing : ¬ m.otherFaithfulParticipationEspeciallyEucharistic) :
    ¬ OtherFaithfulSanctifyingRoleByCanon835p4 m := fun h => missing h.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (missing : ¬ m.parentsProvideChristianEducationOfChildren) :
    ¬ FaithfulSanctifyingParticipationByCanon835p4 m := fun h => missing h.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (m : SanctifyingMinistryByCanon835) (faithful : OtherFaithfulSanctifyingRoleByCanon835p4 m)
    (_parents : ¬ ParentSanctifyingRoleByCanon835p4 m) : OtherFaithfulSanctifyingRoleByCanon835p4 m := faithful

-- c836: descriptive grounds and diligent pastoral charge, especially through the word.
open CanonLaw.Stage4.SacramentalFoundations in
example : FaithGroundedWorship ⟨True, True, True, True, True, True⟩ := by simp [FaithGroundedWorship]

open CanonLaw.Stage4.SacramentalFoundations in
example (w : FaithGroundedWorshipByCanon836) (missing : ¬ w.christianWorshipExercisesCommonPriesthoodOfFaithful) :
    ¬ FaithGroundedWorship w := fun h => missing h.2.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (w : FaithGroundedWorshipByCanon836)
    (missing : ¬ w.sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith) :
    ¬ FaithGroundedWorship w := fun h => missing h.2.2.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ FaithGroundedWorship ⟨True, True, True, True, False, True⟩ := by simp [FaithGroundedWorship]

-- c837 p1: whole-Church action and its differentiated effect on individual members.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (ecclesial : a.celebrationIsEcclesialNotPrivate)
    (unity : a.churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops)
    (belongs : a.belongsToWholeChurchBody) (manifests : a.manifestsAndAffectsWholeChurchBody)
    (touches : a.touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation) :
    EcclesialNatureByCanon837p1 a := ⟨ecclesial, unity, belongs, manifests, touches⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (missing : ¬ a.belongsToWholeChurchBody) :
    ¬ EcclesialNatureByCanon837p1 a := fun h => missing h.2.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837)
    (missing : ¬ a.touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation) :
    ¬ EcclesialNatureByCanon837p1 a := fun h => missing h.2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (ecclesial : EcclesialNatureByCanon837p1 a)
    (_noCommon : ¬ a.commonCelebrationPossible) :
    EcclesialNatureByCanon837p1 a := ecclesial

-- c837 p2: natural common celebration and possibility, presence and active participation.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (rule : CommonParticipationByCanon837p2 a)
    (nature : a.liturgicalActionByNatureEntailsCommonCelebration) (possible : a.commonCelebrationPossible) :
    a.boundToCelebrateWithPresenceOfFaithful ∧ a.boundToCelebrateWithActiveParticipationOfFaithful :=
  rule ⟨nature, possible⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (scope : a.liturgicalActionByNatureEntailsCommonCelebration ∧ a.commonCelebrationPossible)
    (missing : ¬ a.boundToCelebrateWithActiveParticipationOfFaithful) :
    ¬ CommonParticipationByCanon837p2 a := fun rule => missing (rule scope).2

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (impossible : ¬ a.commonCelebrationPossible) :
    CommonParticipationByCanon837p2 a := fun scope => False.elim (impossible scope.2)

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAssemblyByCanon837) (notEntailed : ¬ a.liturgicalActionByNatureEntailsCommonCelebration) :
    CommonParticipationByCanon837p2 a := fun scope => False.elim (notEntailed scope.1)

-- c838 p1 Magnum principium 2017: exclusive Church authority and both named authority allocations.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (sole : a.liturgicalModerationDependsSolelyOnChurchAuthority)
    (see : a.apostolicSeeHasAuthorityForLiturgicalModeration)
    (bishop : a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw) :
    LiturgicalModerationByCanon838p1 a := ⟨sole, see, bishop⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (notSole : ¬ a.liturgicalModerationDependsSolelyOnChurchAuthority) :
    ¬ LiturgicalModerationByCanon838p1 a := fun rule => notSole rule.1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (missing : ¬ a.apostolicSeeHasAuthorityForLiturgicalModeration) :
    ¬ LiturgicalModerationByCanon838p1 a := fun rule => missing rule.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (missing : ¬ a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw) :
    ¬ LiturgicalModerationByCanon838p1 a := fun rule => missing rule.2.2

-- c838 p1 archival witness: same allocation wording as amended witness, separate review.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (rule : LiturgicalModerationByCanon838p1 a) :
    a.liturgicalModerationDependsSolelyOnChurchAuthority ∧ a.apostolicSeeHasAuthorityForLiturgicalModeration ∧
      a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw :=
  canon838p1_archive_allocates_liturgical_moderation_authority a rule

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (notExclusive : ¬ a.liturgicalModerationDependsSolelyOnChurchAuthority) :
    ¬ LiturgicalModerationByCanon838p1 a := fun rule => notExclusive rule.1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : LiturgicalAuthorityByCanon838) (scope : ¬ a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw) :
    ¬ LiturgicalModerationByCanon838p1 a := fun rule => scope rule.2.2

-- c838 p2 revised 2017: distinct See competence for conference-approved adaptations.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : UniversalLiturgicalAuthority2017Case) (rule : UniversalLiturgicalAuthorityByCanon838p2_2017 a)
    (n : a.adaptation) (approved : a.adaptationApprovedByEpiscopalConferenceAccordingToLaw n) :
    a.recognitioOfAdaptationBelongsToApostolicSee n := rule.2.2.1 n approved

open CanonLaw.Stage4.SacramentalFoundations in
example (a : UniversalLiturgicalAuthority2017Case) (n : a.adaptation)
    (approved : a.adaptationApprovedByEpiscopalConferenceAccordingToLaw n)
    (noAuthority : ¬ a.recognitioOfAdaptationBelongsToApostolicSee n) :
    ¬ UniversalLiturgicalAuthorityByCanon838p2_2017 a := fun rule => noAuthority (rule.2.2.1 n approved)

open CanonLaw.Stage4.SacramentalFoundations in
example (a : UniversalLiturgicalAuthority2017Case)
    (order : a.apostolicSeeHasCompetenceToOrderSacredLiturgyOfUniversalChurch)
    (books : a.apostolicSeeHasCompetenceToPublishLiturgicalBooks)
    (vigilance : a.apostolicSeeChargedWithVigilanceForFaithfulObservanceOfLiturgicalRegulationsEverywhere)
    (noneApproved : ∀ n, ¬ a.adaptationApprovedByEpiscopalConferenceAccordingToLaw n) :
    UniversalLiturgicalAuthorityByCanon838p2_2017 a :=
  ⟨order, books, fun n approved => False.elim (noneApproved n approved), vigilance⟩

-- c838 p2 supplemental 2021 general executory decree nn.41-43.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : RecognitioCaseByPostquamSummusPontifex2021)
    (rule : SupplementaryRecognitioByPostquamSummusPontifex2021 a)
    (scope : a.decree2021Applies ∧ a.adaptationNotProvidedForInTypicalLiturgicalBooks)
    (_notGranted : ¬ a.actualRecognitioByApostolicSee) :
    a.adaptationRequiresRecognitioAfterConferenceApproval := (rule scope).1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : RecognitioCaseByPostquamSummusPontifex2021)
    (scope : a.decree2021Applies ∧ a.adaptationNotProvidedForInTypicalLiturgicalBooks)
    (granted : a.actualRecognitioByApostolicSee) (noPriorApproval : ¬ a.conferenceLawfullyApprovedAdaptationBeforeRecognitio) :
    ¬ SupplementaryRecognitioByPostquamSummusPontifex2021 a :=
  fun rule => noPriorApproval ((rule scope).2 granted).1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : RecognitioCaseByPostquamSummusPontifex2021)
    (typical : ¬ a.adaptationNotProvidedForInTypicalLiturgicalBooks) :
    SupplementaryRecognitioByPostquamSummusPontifex2021 a := fun scope => False.elim (typical scope.2)

-- c838 p2 pinned consolidated archive, identical 2017 wording, distinct witness.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : UniversalLiturgicalAuthority2017Case) (rule : UniversalLiturgicalAuthorityByCanon838p2 a)
    (adaptation : a.adaptation) (approved : a.adaptationApprovedByEpiscopalConferenceAccordingToLaw adaptation) :
    a.recognitioOfAdaptationBelongsToApostolicSee adaptation :=
  canon838p2_archive_see_competence_for_lawfully_approved_adaptation a rule adaptation approved

open CanonLaw.Stage4.SacramentalFoundations in
example (a : UniversalLiturgicalAuthority2017Case)
    (missing : ¬ a.apostolicSeeChargedWithVigilanceForFaithfulObservanceOfLiturgicalRegulationsEverywhere) :
    ¬ UniversalLiturgicalAuthorityByCanon838p2 a := fun rule => missing rule.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (a : UniversalLiturgicalAuthority2017Case) (rule : UniversalLiturgicalAuthorityByCanon838p2 a) :
    UniversalLiturgicalAuthorityByCanon838p2_2017 a := rule

-- c838 p3 MP2017: conference competence, faithful preparation and actual publication gate.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (rule : ConferenceLiturgicalAuthorityByCanon838p3_2017 a)
    (published : a.conferenceActuallyPublishesLiturgicalBook) :
    a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication := (rule.2.2.2.2 published).2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (approved : a.conferenceActuallyApprovesVersion)
    (notFaithful : ¬ a.versionFaithfullyPreparedInVernacular) : ¬ ConferenceLiturgicalAuthorityByCanon838p3_2017 a :=
  fun rule => notFaithful (rule.2.2.2.1 approved).1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (published : a.conferenceActuallyPublishesLiturgicalBook)
    (noConfirmation : ¬ a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication) :
    ¬ ConferenceLiturgicalAuthorityByCanon838p3_2017 a := fun rule => noConfirmation (rule.2.2.2.2 published).2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case)
    (prepare : a.conferenceResponsibleToPrepareFaithfulVernacularVersionsWithinDefinedLimits)
    (approve : a.conferenceCompetentToApproveSuchVersions)
    (publish : a.conferenceCompetentToPublishLiturgicalBooksForOwnRegions)
    (notApproved : ¬ a.conferenceActuallyApprovesVersion) (notPublished : ¬ a.conferenceActuallyPublishesLiturgicalBook) :
    ConferenceLiturgicalAuthorityByCanon838p3_2017 a :=
  ⟨prepare, approve, publish, fun h => False.elim (notApproved h), fun h => False.elim (notPublished h)⟩

-- Supplemental 2021 nn8,45-47: confirmation, not recognition of unprovided adaptations.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConfirmatioCaseByPostquamSummusPontifex2021)
    (rule : SupplementaryConfirmatioByPostquamSummusPontifex2021 a)
    (scope : a.decree2021Applies ∧ a.translationOfLiturgicalOrBiblicalTexts)
    (granted : a.actualConfirmatioByApostolicSee) (formula : a.translationOfSacramentalFormula) :
    a.supremePontiffApprovalOfTranslatedFormulaBeforeConfirmatio :=
  canon838p3_2021_confirmation_of_sacramental_formula_requires_prior_papal_approval a rule ⟨scope.1, Or.inl scope.2⟩ granted formula

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConfirmatioCaseByPostquamSummusPontifex2021)
    (scope : a.decree2021Applies ∧ a.adaptationAlreadyProvidedForInTypicalLiturgicalBooks)
    (published : a.liturgicalBookActuallyPublished) (noConfirm : ¬ a.confirmationOfThisBookObtainedBeforePublication) :
    ¬ SupplementaryConfirmatioByPostquamSummusPontifex2021 a :=
  fun rule => noConfirm ((rule ⟨scope.1, Or.inr scope.2⟩).1 published)

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConfirmatioCaseByPostquamSummusPontifex2021)
    (rule : SupplementaryConfirmatioByPostquamSummusPontifex2021 a)
    (scope : a.decree2021Applies ∧ a.translationOfLiturgicalOrBiblicalTexts)
    (granted : a.actualConfirmatioByApostolicSee) (lectionary : a.lectionary) :
    a.lectionaryPericopesAndApparatusCorrespondToTypicalRomanRiteOrdering :=
  ((rule ⟨scope.1, Or.inl scope.2⟩).2 granted).2.2.2.2.2.1 lectionary

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (published : a.conferenceActuallyPublishesLiturgicalBook)
    (notFaithful : ¬ a.versionFaithfullyPreparedInVernacular) : ¬ ConferenceLiturgicalAuthorityByCanon838p3_2017 a :=
  fun rule => notFaithful (rule.2.2.2.2 published).2.1

-- c838 p3 archive is consolidated 2017 wording, not the original 1983.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (rule : ConferenceLiturgicalAuthorityByCanon838p3 a)
    (published : a.conferenceActuallyPublishesLiturgicalBook) :
    a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication :=
  (canon838p3_archive_conference_publication_needs_prior_confirmation a rule published).2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (published : a.conferenceActuallyPublishesLiturgicalBook)
    (outOfRegion : ¬ a.publishedForRegionWithinConferenceResponsibility) :
    ¬ ConferenceLiturgicalAuthorityByCanon838p3 a := fun rule => outOfRegion (rule.2.2.2.2 published).2.2.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : ConferenceLiturgicalAuthority2017Case) (rule : ConferenceLiturgicalAuthorityByCanon838p3 a) :
    ConferenceLiturgicalAuthorityByCanon838p3_2017 a := rule

-- c838 p4 2017: power and every actual competent norm binds persons within entrusted Church.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (rule : DiocesanLiturgicalAuthorityByCanon838p4 a)
    (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (n : a.norm) (liturgical : a.normConcernsLiturgy n) (competent : a.normWithinBishopsLegalCompetence n)
    (issued : a.bishopActuallyIssuedNormForEntrustedChurch n) (p : a.person)
    (subject : a.personSubjectToNormInEntrustedChurch p) : a.personBoundByNorm p n :=
  (rule scope).2 n liturgical competent issued p subject

open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (noPower : ¬ a.bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence) :
    ¬ DiocesanLiturgicalAuthorityByCanon838p4 a := fun rule => noPower (rule scope).1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (power : a.bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence)
    (noneInCompetence : ∀ n, ¬ a.normWithinBishopsLegalCompetence n) :
    DiocesanLiturgicalAuthorityByCanon838p4 a :=
  fun _ => ⟨power, fun n _ competent => False.elim (noneInCompetence n competent)⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (notOwnChurch : ¬ a.churchEntrustedToThisBishop) :
    DiocesanLiturgicalAuthorityByCanon838p4 a := fun scope => False.elim (notOwnChurch scope.2)

-- c838 p4 archive: same statutory allocation, independent source comparison.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (rule : DiocesanLiturgicalAuthorityByCanon838p4 a)
    (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (n : a.norm) (liturgical : a.normConcernsLiturgy n) (competent : a.normWithinBishopsLegalCompetence n)
    (issued : a.bishopActuallyIssuedNormForEntrustedChurch n) (p : a.person)
    (subject : a.personSubjectToNormInEntrustedChurch p) : a.personBoundByNorm p n :=
  canon838p4_archive_bishop_issues_binding_norms_within_competence a rule scope n liturgical competent issued p subject

open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (rule : DiocesanLiturgicalAuthorityByCanon838p4 a)
    (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (_noneIssued : ∀ n, ¬ a.bishopActuallyIssuedNormForEntrustedChurch n) :
    a.bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence := (rule scope).1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : DiocesanLiturgicalAuthorityCase) (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (n : a.norm) (liturgical : a.normConcernsLiturgy n) (competent : a.normWithinBishopsLegalCompetence n)
    (issued : a.bishopActuallyIssuedNormForEntrustedChurch n) (p : a.person)
    (subject : a.personSubjectToNormInEntrustedChurch p) (notBound : ¬ a.personBoundByNorm p n) :
    ¬ DiocesanLiturgicalAuthorityByCanon838p4 a :=
  fun rule => notBound (canon838p4_archive_bishop_issues_binding_norms_within_competence a rule scope n liturgical competent issued p subject)

-- c839 p1: prayer's petition and distinct penance/charity benefits.
open CanonLaw.Stage4.SacramentalFoundations in
example (m : OtherSanctifyingMeansByCanon839)
    (prayer : m.churchSanctifiesByPrayersPetitioningGodForFaithfulToBeSanctifiedInTruth)
    (penance : m.churchSanctifiesByWorksOfPenance) (charity : m.churchSanctifiesByWorksOfCharity)
    (root : m.worksOfPenanceAndCharityGreatlyHelpRootKingdomOfChristInSouls)
    (strengthen : m.worksOfPenanceAndCharityGreatlyHelpStrengthenKingdomOfChristInSouls)
    (salvation : m.worksOfPenanceAndCharityContributeToSalvationOfWorld) :
    OtherSanctifyingMeansByCanon839p1 m := ⟨prayer, penance, charity, root, strengthen, salvation⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (m : OtherSanctifyingMeansByCanon839)
    (missing : ¬ m.churchSanctifiesByPrayersPetitioningGodForFaithfulToBeSanctifiedInTruth) :
    ¬ OtherSanctifyingMeansByCanon839p1 m := fun h => missing h.1

open CanonLaw.Stage4.SacramentalFoundations in
example (m : OtherSanctifyingMeansByCanon839)
    (missing : ¬ m.worksOfPenanceAndCharityGreatlyHelpStrengthenKingdomOfChristInSouls) :
    ¬ OtherSanctifyingMeansByCanon839p1 m := fun h => missing h.2.2.2.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (m : OtherSanctifyingMeansByCanon839) (rule : OtherSanctifyingMeansByCanon839p1 m)
    (d : DevotionalNormOversightCase) (_noDevotionalOversight : ¬ DevotionalNormOversightByCanon839p2 d) :
    m.churchSanctifiesByWorksOfCharity := rule.2.2.1

-- c839 p2: the duty covers prayer and pious or sacred exercises separately.
open CanonLaw.Stage4.SacramentalFoundations in
example (m : DevotionalNormOversightCase) (h : DevotionalNormOversightByCanon839p2 m)
    (ordinary : m.ordinary) (d : m.devotion)
    (oversight : m.localOrdinaryHasOversightOf ordinary d)
    (prayer : m.isPrayerOfChristianPeople d) :
    m.chargedToEnsureFullConformityWithChurchNorms ordinary d :=
  h ordinary d oversight (Or.inl prayer)

open CanonLaw.Stage4.SacramentalFoundations in
example (m : DevotionalNormOversightCase) (h : DevotionalNormOversightByCanon839p2 m)
    (ordinary : m.ordinary) (d : m.devotion)
    (oversight : m.localOrdinaryHasOversightOf ordinary d)
    (pious : m.isPiousExerciseOfChristianPeople d) :
    m.chargedToEnsureFullConformityWithChurchNorms ordinary d :=
  h ordinary d oversight (Or.inr (Or.inl pious))

open CanonLaw.Stage4.SacramentalFoundations in
example (m : DevotionalNormOversightCase) (ordinary : m.ordinary) (d : m.devotion)
    (oversight : m.localOrdinaryHasOversightOf ordinary d)
    (sacred : m.isSacredExerciseOfChristianPeople d)
    (missing : ¬ m.chargedToEnsureFullConformityWithChurchNorms ordinary d) :
    ¬ DevotionalNormOversightByCanon839p2 m :=
  fun h => missing (h ordinary d oversight (Or.inr (Or.inr sacred)))

open CanonLaw.Stage4.SacramentalFoundations in
example : let d : DevotionalNormOversightCase :=
    { ordinary := Unit, devotion := Bool,
      localOrdinaryHasOversightOf := fun _ a => a = true,
      isPrayerOfChristianPeople := fun _ => True,
      isPiousExerciseOfChristianPeople := fun _ => False,
      isSacredExerciseOfChristianPeople := fun _ => False,
      chargedToEnsureFullConformityWithChurchNorms := fun _ a => a = true,
      actuallyFullyConformsToChurchNorms := fun _ => False }
  DevotionalNormOversightByCanon839p2 d ∧
    ¬ d.actuallyFullyConformsToChurchNorms true ∧
    ¬ d.chargedToEnsureFullConformityWithChurchNorms () false := by
  simp only
  exact ⟨fun _ _ withinScope _ => withinScope, id, Bool.noConfusion⟩

-- c840: descriptive source claims and individual celebration duties.
open CanonLaw.Stage4.SacramentalFoundations in
example (s : NewCovenantSacramentByCanon840) (h : SacramentalCelebrationByCanon840 s)
    (celebration : s.celebration) (participant : s.participant)
    (minister : s.sacredMinisterInCelebration celebration participant) :
    s.owesGreatestVeneration celebration participant ∧ s.owesDueDiligence celebration participant :=
  (canon840_sacraments_express_faith_and_build_communion_with_due_care
    s h celebration participant (Or.inl minister)).2.2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (s : NewCovenantSacramentByCanon840) (h : SacramentalCelebrationByCanon840 s)
    (celebration : s.celebration) (participant : s.participant)
    (faithful : s.otherChristianFaithfulInCelebration celebration participant) :
    s.contributeGreatlyToManifestEcclesialCommunion ∧
    s.owesGreatestVeneration celebration participant ∧ s.owesDueDiligence celebration participant :=
  (canon840_sacraments_express_faith_and_build_communion_with_due_care
    s h celebration participant (Or.inr faithful)).2.2.2.2

open CanonLaw.Stage4.SacramentalFoundations in
example (s : NewCovenantSacramentByCanon840)
    (missing : ¬ s.actionsOfChristAndChurch) : ¬ SacramentalCelebrationByCanon840 s :=
  fun h => missing h.2.2.1

open CanonLaw.Stage4.SacramentalFoundations in
example : let s : NewCovenantSacramentByCanon840 :=
    { institutedByChristTheLord := True, entrustedToChurch := True,
      actionsOfChristAndChurch := True, areSignsAndMeans := True,
      expressFaith := True, strengthenFaith := True, renderWorshipToGod := True,
      effectHumanSanctification := True, contributeGreatlyToEstablishEcclesialCommunion := True,
      contributeGreatlyToStrengthenEcclesialCommunion := True,
      contributeGreatlyToManifestEcclesialCommunion := True,
      celebration := Unit, participant := Bool,
      sacredMinisterInCelebration := fun _ p => p = true,
      otherChristianFaithfulInCelebration := fun _ p => p = false,
      owesGreatestVeneration := fun _ _ => True,
      owesDueDiligence := fun _ _ => True,
      actuallyUsesGreatestVeneration := fun _ _ => False,
      actuallyUsesDueDiligence := fun _ _ => False }
    SacramentalCelebrationByCanon840 s ∧
    ¬ s.actuallyUsesGreatestVeneration () true ∧
    ¬ s.actuallyUsesDueDiligence () false := by
  simp [SacramentalCelebrationByCanon840]

-- c841: the same supreme authority can rule over liceity/order; a lower
-- competent authority cannot thereby approve or define validity requirements.
open CanonLaw.Stage4.SacramentalFoundations in
example (n : SacramentalNormAuthorityByCanon841) (h : SacramentalNormAllocation n)
    (a : n.authority) (supreme : n.isSupremeEcclesiasticalAuthority a) :
    n.mayApproveValidityRequirements a ∧ n.mayDefineValidityRequirements a ∧
    n.mayDetermineRules a .celebrationOrder :=
  ⟨(h.2.2.1 a).1.mpr supreme, (h.2.2.1 a).2.1.mpr supreme,
    (h.2.2.2 a .celebrationOrder (by decide)).mpr (Or.inl supreme)⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (n : SacramentalNormAuthorityByCanon841) (h : SacramentalNormAllocation n)
    (a : n.authority) (competent : n.competentUnderCanon838p3p4 a .licitReception)
    (notSupreme : ¬ n.isSupremeEcclesiasticalAuthority a) :
    n.mayDetermineRules a .licitReception ∧
    ¬ n.mayApproveValidityRequirements a ∧ ¬ n.mayDefineValidityRequirements a :=
  ⟨(h.2.2.2 a .licitReception (by decide)).mpr (Or.inr competent),
    fun ha => notSupreme ((h.2.2.1 a).1.mp ha),
    fun ha => notSupreme ((h.2.2.1 a).2.1.mp ha)⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (n : SacramentalNormAuthorityByCanon841) (h : SacramentalNormAllocation n)
    (a : n.authority) (notSupreme : ¬ n.isSupremeEcclesiasticalAuthority a)
    (notCompetent : ¬ n.competentUnderCanon838p3p4 a .celebrationOrder) :
    ¬ n.mayDetermineRules a .celebrationOrder := by
  intro actual
  exact ((h.2.2.2 a .celebrationOrder (by decide)).mp actual).elim notSupreme notCompetent

open CanonLaw.Stage4.SacramentalFoundations in
example : authorityForSacramentalNormDomain .celebrationOrder = .competentEcclesiasticalAuthority := rfl

open CanonLaw.Stage4.SacramentalFoundations in
example (n : SacramentalNormAuthorityByCanon841) (h : SacramentalNormAllocation n)
    (a : n.authority) (notSupreme : ¬ n.isSupremeEcclesiasticalAuthority a) :
    ¬ n.mayDetermineRules a .validityRequirements :=
  fun ha => notSupreme ((h.2.2.1 a).2.2.mp ha)

-- c842 p1: only valid admission to a sacrament other than baptism
-- is subject to the necessary prior baptism condition.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : OtherSacramentAdmissionCase) (rule : OtherSacramentAdmission a)
    (other : a.sacrament ≠ .baptism) (admitted : a.validlyAdmitted) :
    a.baptismReceivedBeforeAdmission := rule other admitted

open CanonLaw.Stage4.SacramentalFoundations in
example (a : OtherSacramentAdmissionCase) (rule : OtherSacramentAdmission a)
    (other : a.sacrament ≠ .baptism) (missing : ¬ a.baptismReceivedBeforeAdmission) :
    ¬ a.validlyAdmitted := canon842p1_unbaptized_person_cannot_be_admitted_under_this_rule a rule other missing

open CanonLaw.Stage4.SacramentalFoundations in
example : let a : OtherSacramentAdmissionCase :=
    { sacrament := .eucharist, baptismReceivedBeforeAdmission := False,
      admissionAttempted := True, validlyAdmitted := False }
  OtherSacramentAdmission a ∧ a.admissionAttempted := by
  simp [OtherSacramentAdmission]

open CanonLaw.Stage4.SacramentalFoundations in
example : let a : OtherSacramentAdmissionCase :=
    { sacrament := .baptism, baptismReceivedBeforeAdmission := False,
      admissionAttempted := True, validlyAdmitted := True }
  OtherSacramentAdmission a := by simp [OtherSacramentAdmission]

open CanonLaw.Stage4.SacramentalFoundations in
example : let a : OtherSacramentAdmissionCase :=
    { sacrament := .orders, baptismReceivedBeforeAdmission := True,
      admissionAttempted := True, validlyAdmitted := False }
  OtherSacramentAdmission a ∧ ¬ a.validlyAdmitted := by simp [OtherSacramentAdmission]

-- c842 p2: all three sacraments are individually necessary, and their
-- interrelation is a source assertion independent of a person's completion.
open CanonLaw.Stage4.SacramentalFoundations in
example (a : SacramentalAccessByCanon842) (rule : InitiationSacramentsByCanon842p2 a)
    (full : FullInitiation a) :
    a.baptismReceived ∧ a.confirmationReceived ∧ a.mostHolyEucharistReceived := rule.2 full

open CanonLaw.Stage4.SacramentalFoundations in
example (a : SacramentalAccessByCanon842) (rule : InitiationSacramentsByCanon842p2 a)
    (missing : ¬ a.confirmationReceived) : ¬ FullInitiation a := fun h => missing (rule.2 h).2.1

open CanonLaw.Stage4.SacramentalFoundations in
example (a : SacramentalAccessByCanon842) (rule : InitiationSacramentsByCanon842p2 a)
    (missing : ¬ a.mostHolyEucharistReceived) : ¬ FullInitiation a := fun h => missing (rule.2 h).2.2

open CanonLaw.Stage4.SacramentalFoundations in
example : let a : SacramentalAccessByCanon842 :=
    { baptismConfirmationAndMostHolyEucharistInterrelated := True,
      baptismReceived := True, confirmationReceived := True,
      mostHolyEucharistReceived := True, fullChristianInitiation := False }
  InitiationSacramentsByCanon842p2 a ∧ ¬ FullInitiation a := by
  simp [InitiationSacramentsByCanon842p2, FullInitiation]

-- c843 p1: the canon imposes a charge of non-denial on the sacred
-- minister for a qualified request, independently of factual administration.
open CanonLaw.Stage4.SacramentalFoundations in
example (r : SacramentalRequestByCanon843) (rule : MustAdministerRequestedSacrament r)
    (minister : r.sacredMinisterToWhomRequestMade) (petition : r.opportunePetition)
    (disposed : r.recipientProperlyDisposed) (permitted : r.recipientNotProhibitedByLaw) :
    r.sacredMinisterOwesNonDenial := rule ⟨minister, petition, disposed, permitted⟩

open CanonLaw.Stage4.SacramentalFoundations in
example (r : SacramentalRequestByCanon843)
    (minister : r.sacredMinisterToWhomRequestMade) (petition : r.opportunePetition)
    (disposed : r.recipientProperlyDisposed) (permitted : r.recipientNotProhibitedByLaw)
    (missing : ¬ r.sacredMinisterOwesNonDenial) : ¬ MustAdministerRequestedSacrament r :=
  fun h => missing (h ⟨minister, petition, disposed, permitted⟩)

open CanonLaw.Stage4.SacramentalFoundations in
example : let r : SacramentalRequestByCanon843 :=
    { sacredMinisterToWhomRequestMade := True, opportunePetition := True,
      recipientProperlyDisposed := True, recipientNotProhibitedByLaw := True,
      sacredMinisterOwesNonDenial := True, ministerAdministers := False }
  MustAdministerRequestedSacrament r ∧ ¬ r.ministerAdministers := by
  simp [MustAdministerRequestedSacrament]

open CanonLaw.Stage4.SacramentalFoundations in
example : let r : SacramentalRequestByCanon843 :=
    { sacredMinisterToWhomRequestMade := False, opportunePetition := True,
      recipientProperlyDisposed := True, recipientNotProhibitedByLaw := True,
      sacredMinisterOwesNonDenial := False, ministerAdministers := False }
  MustAdministerRequestedSacrament r ∧ ¬ r.sacredMinisterOwesNonDenial := by
  simp [MustAdministerRequestedSacrament]

open CanonLaw.Stage4.SacramentalFoundations in
example : MustAdministerRequestedSacrament nonqualifiedRequestByCanon843 ∧
    ¬ nonqualifiedRequestByCanon843.sacredMinisterOwesNonDenial :=
  canon843p1_prohibition_blocks_the_mandatory_request_route

-- c843 p2: care for evangelization, catechesis, and attention to norms
-- applies to each pastor or other faithful under their respective function.
open CanonLaw.Stage4.SacramentalFoundations in
example (r : SacramentalPreparationCaseByCanon843) (rule : SacramentalPreparationDuty r)
    (a : r.actor) (q : r.request) (pastor : r.pastorOfSouls a)
    (office : r.careWithinRespectiveEcclesiasticalFunction a q) (seeks : r.seeksSacrament q) :
    r.owesCareForProperEvangelization a q ∧ r.owesCareForCatecheticalPreparation a q ∧
      r.owesAttentionToNormsIssuedByCompetentAuthority a q :=
  rule a q (Or.inl pastor) office seeks

open CanonLaw.Stage4.SacramentalFoundations in
example (r : SacramentalPreparationCaseByCanon843) (rule : SacramentalPreparationDuty r)
    (a : r.actor) (q : r.request) (faithful : r.otherChristianFaithful a)
    (office : r.careWithinRespectiveEcclesiasticalFunction a q) (seeks : r.seeksSacrament q) :
    r.owesCareForProperEvangelization a q ∧ r.owesCareForCatecheticalPreparation a q ∧
      r.owesAttentionToNormsIssuedByCompetentAuthority a q :=
  rule a q (Or.inr faithful) office seeks

open CanonLaw.Stage4.SacramentalFoundations in
example (r : SacramentalPreparationCaseByCanon843)
    (a : r.actor) (q : r.request) (pastor : r.pastorOfSouls a)
    (office : r.careWithinRespectiveEcclesiasticalFunction a q) (seeks : r.seeksSacrament q)
    (missing : ¬ r.owesAttentionToNormsIssuedByCompetentAuthority a q) :
    ¬ SacramentalPreparationDuty r := fun h => missing (h a q (Or.inl pastor) office seeks).2.2

open CanonLaw.Stage4.SacramentalFoundations in
example : let r : SacramentalPreparationCaseByCanon843 :=
    { actor := Bool, request := Unit,
      pastorOfSouls := fun a => a = true, otherChristianFaithful := fun a => a = false,
      careWithinRespectiveEcclesiasticalFunction := fun a _ => a = true,
      seeksSacrament := fun _ => True,
      owesCareForProperEvangelization := fun a _ => a = true,
      owesCareForCatecheticalPreparation := fun a _ => a = true,
      owesAttentionToNormsIssuedByCompetentAuthority := fun a _ => a = true,
      actuallyPreparedByEvangelizationAndCatechesis := fun _ => False }
  SacramentalPreparationDuty r ∧ ¬ r.actuallyPreparedByEvangelizationAndCatechesis () ∧
    ¬ r.owesCareForProperEvangelization false () := by
  simp [SacramentalPreparationDuty]

-- c844 p1: fixed minister/recipient/church and sacrament identity.
open CanonLaw.Stage4.SacramentalFoundations in
private def sharingCase844p1 : SacramentalAccessByCanon844 where
  person := Bool
  church := Bool
  minister := true
  recipient := false
  ministerChurch := true
  recipientChurch := false
  sacrament := .eucharist
  isCatholicMinister := fun p => p = true
  isCatholicFaithful := fun p => p = false
  isNonCatholicChurchMinister := fun _ _ => False
  isMemberOfChurch := fun p c => p = c
  sacramentValidInChurch := fun _ _ => False
  ministerAdministersLicitly := True
  recipientReceivesLicitly := True
  physicallyImpossibleToApproachCatholicMinister := False
  morallyImpossibleToApproachCatholicMinister := False
  necessityRequiresReception := False
  trueSpiritualAdvantageSuggestsReception := False
  recipientMayReceiveUnderCanon844p2 := False
  ministerMayAdministerUnderCanon844p3 := False
  ministerMayAdministerUnderCanon844p4 := False
  dangerOfErrorAvoided := False
  dangerOfIndifferentismAvoided := False
  isEasternChurchWithoutFullCommunion := fun _ => False
  recipientSeeksOnOwnAccord := False
  recipientProperlyDisposed := False
  apostolicSeeJudgesChurchEquivalentInSacramentalCondition := fun _ => False
  isOtherChristianWithoutFullCommunionWithCatholicChurch := fun _ => False
  dangerOfDeath := False
  graveNecessityJudgedByBishopOrConference := False
  cannotApproachOwnCommunityMinister := False
  recipientManifestsCatholicSacramentalFaith := False
  qualifiedSubstituteBaptismMinisterUnderCanon861p2 := False
  lawfulRecipientRouteUnderBaptismCanons864To869 := False
  mixedMarriageSpecificNormsAuthorizeThisCase := False

open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1 sharingCase844p1 := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.catholicFaithfulRecipient]

open CanonLaw.Stage4.SacramentalFoundations in
private def sharingReception844p1 : SacramentalAccessByCanon844 :=
  { sharingCase844p1 with
    isCatholicMinister := fun _ => False,
    isNonCatholicChurchMinister := fun p c => p = true ∧ c = true,
    sacramentValidInChurch := fun c s => c = true ∧ s = .eucharist,
    physicallyImpossibleToApproachCatholicMinister := True, necessityRequiresReception := True,
    dangerOfErrorAvoided := True, dangerOfIndifferentismAvoided := True }

open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1 sharingReception844p1 := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingReception844p1, sharingCase844p1,
    Canon844p2Exception, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.catholicFaithfulRecipient, SacramentalAccessByCanon844.nonCatholicMinister,
    SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

-- Validity in a different Church cannot support the actual non-Catholic minister route.
open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ CatholicOnlySacramentalLiceityByCanon844p1
    { sharingReception844p1 with
      sacramentValidInChurch := fun c s => c = false ∧ s = .eucharist } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingReception844p1, sharingCase844p1,
    Canon844p2Exception, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.catholicFaithfulRecipient, SacramentalAccessByCanon844.nonCatholicMinister,
    SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    PreservedBaptismMinisterRouteByCanon844p1, PreservedMixedMarriageRouteByCanon844p1]

open CanonLaw.Stage4.SacramentalFoundations in
private def sharingEastern844p1 : SacramentalAccessByCanon844 :=
  { sharingCase844p1 with
    isCatholicFaithful := fun _ => False,
    recipientSeeksOnOwnAccord := True, recipientProperlyDisposed := True,
    isEasternChurchWithoutFullCommunion := fun c => c = false }

open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1 sharingEastern844p1 := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingEastern844p1, sharingCase844p1,
    Canon844p3Exception, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.catholicFaithfulRecipient,
    SacramentalAccessByCanon844.easternChurchWithoutFullCommunion,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1
    { sharingEastern844p1 with
      isEasternChurchWithoutFullCommunion := fun _ => False,
      apostolicSeeJudgesChurchEquivalentInSacramentalCondition := fun c => c = false } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingEastern844p1, sharingCase844p1,
    Canon844p3Exception, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.catholicFaithfulRecipient,
    SacramentalAccessByCanon844.easternChurchWithoutFullCommunion,
    SacramentalAccessByCanon844.apostolicSeeJudgesOtherChurchEquivalent,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
private def sharingOtherChristian844p1 : SacramentalAccessByCanon844 :=
  { sharingCase844p1 with
    isCatholicFaithful := fun _ => False,
    isOtherChristianWithoutFullCommunionWithCatholicChurch := fun p => p = false, dangerOfDeath := True,
    cannotApproachOwnCommunityMinister := True, recipientSeeksOnOwnAccord := True,
    recipientManifestsCatholicSacramentalFaith := True, recipientProperlyDisposed := True }

open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1 sharingOtherChristian844p1 := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.catholicFaithfulRecipient,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ CatholicOnlySacramentalLiceityByCanon844p1
    { sharingOtherChristian844p1 with
      sacrament := .confirmation } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p3Exception, Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.catholicFaithfulRecipient,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    PreservedBaptismRecipientRouteByCanon844p1, PreservedMixedMarriageRouteByCanon844p1]

-- c861 p2 preservation for the actual baptism minister exception.
open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1
    { sharingCase844p1 with
      sacrament := .baptism, isCatholicMinister := fun _ => False,
      qualifiedSubstituteBaptismMinisterUnderCanon861p2 := True } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.catholicFaithfulRecipient,
    PreservedBaptismMinisterRouteByCanon844p1]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ CatholicOnlySacramentalLiceityByCanon844p1
    { sharingCase844p1 with
      sacrament := .orders, isCatholicMinister := fun _ => False,
      qualifiedSubstituteBaptismMinisterUnderCanon861p2 := True } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.catholicFaithfulRecipient,
    Canon844p2Exception, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    PreservedBaptismMinisterRouteByCanon844p1, PreservedMixedMarriageRouteByCanon844p1]

-- Specific baptism recipient law and mixed-marriage scope are not
-- permissions to bypass the separate sacramental-sharing norms.
open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1
    { sharingCase844p1 with
      sacrament := .baptism, isCatholicFaithful := fun _ => False,
      lawfulRecipientRouteUnderBaptismCanons864To869 := True } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.catholicFaithfulRecipient,
    PreservedBaptismRecipientRouteByCanon844p1]

open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1
    { sharingCase844p1 with
      sacrament := .matrimony, isCatholicFaithful := fun _ => False,
      mixedMarriageSpecificNormsAuthorizeThisCase := True } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.catholicFaithfulRecipient,
    PreservedMixedMarriageRouteByCanon844p1]

-- Neither party is Catholic: no assertion about their own communion
-- is supplied by c844 p1 alone.
open CanonLaw.Stage4.SacramentalFoundations in
example : CatholicOnlySacramentalLiceityByCanon844p1
    { sharingCase844p1 with
      isCatholicMinister := fun _ => False, isCatholicFaithful := fun _ => False } := by
  simp [CatholicOnlySacramentalLiceityByCanon844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.catholicFaithfulRecipient]

-- c844 p2: the qualified reception route confers source-relative permission.
open CanonLaw.Stage4.SacramentalFoundations in
example : let a : SacramentalAccessByCanon844 :=
    { sharingReception844p1 with
      recipientMayReceiveUnderCanon844p2 := True
      recipientReceivesLicitly := False }
  Canon844p2Exception a ∧ NonCatholicMinisterReceptionByCanon844p2 a ∧ ¬ a.recipientReceivesLicitly := by
  simp [Canon844p2Exception, NonCatholicMinisterReceptionByCanon844p2, sharingReception844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicFaithfulRecipient, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.nonCatholicMinister, SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example : Canon844p2Exception
    { sharingReception844p1 with
      physicallyImpossibleToApproachCatholicMinister := False
      morallyImpossibleToApproachCatholicMinister := True
      necessityRequiresReception := False
      trueSpiritualAdvantageSuggestsReception := True } := by
  simp [Canon844p2Exception, sharingReception844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicFaithfulRecipient, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.nonCatholicMinister, SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example (a : SacramentalAccessByCanon844) (rule : NonCatholicMinisterReceptionByCanon844p2 a)
    (qualified : Canon844p2Exception a) : a.recipientMayReceiveUnderCanon844p2 := rule qualified

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ Canon844p2Exception { sharingReception844p1 with dangerOfErrorAvoided := False } := by
  simp [Canon844p2Exception]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ Canon844p2Exception { sharingReception844p1 with dangerOfIndifferentismAvoided := False } := by
  simp [Canon844p2Exception]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ Canon844p2Exception
    { sharingReception844p1 with
      physicallyImpossibleToApproachCatholicMinister := False
      morallyImpossibleToApproachCatholicMinister := False } := by
  simp [Canon844p2Exception]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ Canon844p2Exception
    { sharingReception844p1 with
      necessityRequiresReception := False
      trueSpiritualAdvantageSuggestsReception := False } := by
  simp [Canon844p2Exception]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ Canon844p2Exception
    { sharingReception844p1 with
      sacrament := .confirmation
      sacramentValidInChurch := fun _ _ => True } := by
  simp [Canon844p2Exception, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ Canon844p2Exception { sharingReception844p1 with isCatholicFaithful := fun _ => False } := by
  simp [Canon844p2Exception, SacramentalAccessByCanon844.catholicFaithfulRecipient]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ NonCatholicMinisterReceptionByCanon844p2 sharingReception844p1 := by
  simp [Canon844p2Exception, NonCatholicMinisterReceptionByCanon844p2, sharingReception844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicFaithfulRecipient, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.nonCatholicMinister, SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

-- Supplementary 1993 Directory n124 discipline duties and n132 request condition.
open CanonLaw.Stage4.SacramentalFoundations in
private def directoryEastern844p2 : EcumenicalDirectory1993ReceptionCase where
  sharing := { sharingReception844p1 with
    isEasternChurchWithoutFullCommunion := fun c => c = true }
  directoryApplies := True
  legitimatelyDesiresCommunionWithEasternChristians := True
  easternChurchRestrictsSacramentalCommunionToItsOwnMembers := True
  owesCareToAvoidScandalAndSuspicionThroughNeglectOfEasternUsage := True
  owesRespectForEasternDisciplineAsFarAsPossible := True
  owesAbstentionFromRestrictedCommunion := True
  requestInCircumstancesUnderDirectory130And131 := True
  lawfullyRequestsThisSacramentUnderDirectory132 := True
  actualMinisterKnownValidlyOrdainedAccordingToCatholicTeaching := False

open CanonLaw.Stage4.SacramentalFoundations in
example : EasternDisciplineByEcumenicalDirectory1993n124 directoryEastern844p2 := by
  simp [EasternDisciplineByEcumenicalDirectory1993n124, directoryEastern844p2,
    sharingReception844p1, sharingCase844p1, SacramentalAccessByCanon844.catholicFaithfulRecipient]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ EasternDisciplineByEcumenicalDirectory1993n124
    { directoryEastern844p2 with owesAbstentionFromRestrictedCommunion := False } := by
  simp [EasternDisciplineByEcumenicalDirectory1993n124, directoryEastern844p2,
    sharingReception844p1, sharingCase844p1, SacramentalAccessByCanon844.catholicFaithfulRecipient]

open CanonLaw.Stage4.SacramentalFoundations in
example : EasternDisciplineByEcumenicalDirectory1993n124
    { directoryEastern844p2 with
      easternChurchRestrictsSacramentalCommunionToItsOwnMembers := False
      owesAbstentionFromRestrictedCommunion := False } := by
  simp [EasternDisciplineByEcumenicalDirectory1993n124, directoryEastern844p2,
    sharingReception844p1, sharingCase844p1, SacramentalAccessByCanon844.catholicFaithfulRecipient]

open CanonLaw.Stage4.SacramentalFoundations in
example : let c : EcumenicalDirectory1993ReceptionCase :=
    { directoryEastern844p2 with
      sharing := { directoryEastern844p2.sharing with sacramentValidInChurch := fun _ _ => False }
      actualMinisterKnownValidlyOrdainedAccordingToCatholicTeaching := True }
  RequestConditionByEcumenicalDirectory1993n132 c ∧ ¬ Canon844p2Exception c.sharing := by
  simp [RequestConditionByEcumenicalDirectory1993n132, Canon844p2Exception,
    directoryEastern844p2, sharingReception844p1, sharingCase844p1,
    SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid]

open CanonLaw.Stage4.SacramentalFoundations in
example : ¬ RequestConditionByEcumenicalDirectory1993n132
    { directoryEastern844p2 with
      sharing := { directoryEastern844p2.sharing with sacramentValidInChurch := fun _ _ => False } } := by
  simp [RequestConditionByEcumenicalDirectory1993n132, directoryEastern844p2,
    sharingReception844p1, sharingCase844p1, SacramentalAccessByCanon844.catholicFaithfulRecipient,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid]

-- c844 p3: exact Catholic minister, sacrament, recipient Church and personal request/disposition.
open CanonLaw.Stage4.SacramentalFoundations in
private def sharingAdministration844p3 : SacramentalAccessByCanon844 :=
  { sharingEastern844p1 with
    ministerMayAdministerUnderCanon844p3 := True
    ministerAdministersLicitly := False }

open CanonLaw.Stage4.SacramentalFoundations in
example : Canon844p3Exception sharingAdministration844p3 ∧
    EasternChurchCatholicMinisterByCanon844p3 sharingAdministration844p3 ∧
    Not sharingAdministration844p3.ministerAdministersLicitly := by
  simp [Canon844p3Exception, EasternChurchCatholicMinisterByCanon844p3,
    sharingAdministration844p3, sharingEastern844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.easternChurchWithoutFullCommunion,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example : EasternChurchCatholicMinisterByCanon844p3
    { sharingAdministration844p3 with
      isEasternChurchWithoutFullCommunion := fun _ => False
      apostolicSeeJudgesChurchEquivalentInSacramentalCondition := fun c => c = false } := by
  simp [EasternChurchCatholicMinisterByCanon844p3, Canon844p3Exception, sharingAdministration844p3,
    sharingEastern844p1, sharingCase844p1, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.easternChurchWithoutFullCommunion,
    SacramentalAccessByCanon844.apostolicSeeJudgesOtherChurchEquivalent]

-- A judgment about a different Church cannot establish the alternative for this member.
open CanonLaw.Stage4.SacramentalFoundations in
example : Not (EasternChurchCatholicMinisterByCanon844p3
    { sharingAdministration844p3 with
      isEasternChurchWithoutFullCommunion := fun _ => False
      apostolicSeeJudgesChurchEquivalentInSacramentalCondition := fun c => c = true }) := by
  simp [EasternChurchCatholicMinisterByCanon844p3, Canon844p3Exception, sharingAdministration844p3,
    sharingEastern844p1, sharingCase844p1, SacramentalAccessByCanon844.catholicMinister,
    SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.easternChurchWithoutFullCommunion,
    SacramentalAccessByCanon844.apostolicSeeJudgesOtherChurchEquivalent]

open CanonLaw.Stage4.SacramentalFoundations in
example : Not (Canon844p3Exception { sharingAdministration844p3 with isCatholicMinister := fun _ => False }) := by
  simp [Canon844p3Exception, SacramentalAccessByCanon844.catholicMinister]

open CanonLaw.Stage4.SacramentalFoundations in
example : Not (Canon844p3Exception { sharingAdministration844p3 with sacrament := .confirmation }) := by
  simp [Canon844p3Exception, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

open CanonLaw.Stage4.SacramentalFoundations in
example : Not (Canon844p3Exception { sharingAdministration844p3 with recipientSeeksOnOwnAccord := False }) := by
  simp [Canon844p3Exception]

open CanonLaw.Stage4.SacramentalFoundations in
example : Not (Canon844p3Exception { sharingAdministration844p3 with recipientProperlyDisposed := False }) := by
  simp [Canon844p3Exception]

open CanonLaw.Stage4.SacramentalFoundations in
example (a : SacramentalAccessByCanon844) (qualified : Canon844p3Exception a)
    (missing : Not a.ministerMayAdministerUnderCanon844p3) :
    Not (EasternChurchCatholicMinisterByCanon844p3 a) :=
  CanonLaw.Stage4.BookIVSubstantive.canon844p3_qualified_case_without_permission_fails a qualified missing

open CanonLaw.Stage4.SacramentalFoundations in
private def directoryEastern844p3 : EcumenicalDirectory1993AdministrationCase where
  sharing := sharingAdministration844p3
  directoryApplies := True
  owesDueConsiderationForEasternDisciplineOfOwnFaithful := True
  owesAvoidanceOfAnyAppearanceOfProselytism := True

open CanonLaw.Stage4.SacramentalFoundations in
example : EasternAdministrationDisciplineByEcumenicalDirectory1993n125 directoryEastern844p3 := by
  simp [EasternAdministrationDisciplineByEcumenicalDirectory1993n125, directoryEastern844p3,
    sharingAdministration844p3, sharingEastern844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.easternChurchWithoutFullCommunion]

open CanonLaw.Stage4.SacramentalFoundations in
example : Not (EasternAdministrationDisciplineByEcumenicalDirectory1993n125
    { directoryEastern844p3 with owesAvoidanceOfAnyAppearanceOfProselytism := False }) := by
  simp [EasternAdministrationDisciplineByEcumenicalDirectory1993n125, directoryEastern844p3,
    sharingAdministration844p3, sharingEastern844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.easternChurchWithoutFullCommunion]

open CanonLaw.Stage4.SacramentalFoundations in
example : EasternAdministrationDisciplineByEcumenicalDirectory1993n125
    { directoryEastern844p3 with directoryApplies := False, owesAvoidanceOfAnyAppearanceOfProselytism := False } := by
  simp [EasternAdministrationDisciplineByEcumenicalDirectory1993n125]

-- c844 p4: either urgency route must retain all other conditions, with a
-- distinct paragraph-specific permission independent of actual administration.
open CanonLaw.Stage4.SacramentalFoundations

private def sharingAdministration844p4 : SacramentalAccessByCanon844 :=
  { sharingOtherChristian844p1 with
    ministerMayAdministerUnderCanon844p4 := True
    ministerAdministersLicitly := False }

example : OtherChristianDangerReceptionByCanon844p4 sharingAdministration844p4 ∧
    Not sharingAdministration844p4.ministerAdministersLicitly := by
  simp [OtherChristianDangerReceptionByCanon844p4, Canon844p4Exception,
    sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : OtherChristianDangerReceptionByCanon844p4
    { sharingAdministration844p4 with
      dangerOfDeath := False
      graveNecessityJudgedByBishopOrConference := True } := by
  simp [OtherChristianDangerReceptionByCanon844p4, Canon844p4Exception,
    sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : Not (OtherChristianDangerReceptionByCanon844p4
    { sharingAdministration844p4 with dangerOfDeath := False }) := by
  simp [OtherChristianDangerReceptionByCanon844p4, Canon844p4Exception,
    sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1]

example : Not (Canon844p4Exception { sharingAdministration844p4 with isCatholicMinister := fun _ => False }) := by
  simp [Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister]

example : Not (Canon844p4Exception { sharingAdministration844p4 with sacrament := .confirmation }) := by
  simp [Canon844p4Exception, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing]

example : Not (Canon844p4Exception
    { sharingAdministration844p4 with isOtherChristianWithoutFullCommunionWithCatholicChurch := fun p => p = true }) := by
  simp [Canon844p4Exception, SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion,
    sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1]

example : Not (Canon844p4Exception { sharingAdministration844p4 with cannotApproachOwnCommunityMinister := False }) := by
  simp [Canon844p4Exception]

example : Not (Canon844p4Exception { sharingAdministration844p4 with recipientSeeksOnOwnAccord := False }) := by
  simp [Canon844p4Exception]

example : Not (Canon844p4Exception { sharingAdministration844p4 with recipientManifestsCatholicSacramentalFaith := False }) := by
  simp [Canon844p4Exception]

example : Not (Canon844p4Exception { sharingAdministration844p4 with recipientProperlyDisposed := False }) := by
  simp [Canon844p4Exception]

example (a : SacramentalAccessByCanon844) (qualified : Canon844p4Exception a)
    (missing : Not a.ministerMayAdministerUnderCanon844p4) :
    Not (OtherChristianDangerReceptionByCanon844p4 a) :=
  CanonLaw.Stage4.BookIVSubstantive.canon844p4_qualified_case_without_permission_fails a qualified missing

private def directoryOtherChristian844p4 : EcumenicalDirectory1993OtherChristianCase where
  sharing := sharingAdministration844p4
  directoryApplies := True
  isBaptized := fun p => p = false
  establishedNormsForThisCaseExist := True
  individualCaseConformsToEstablishedNorms := True
  individualCaseConformsToDirectoryNorms := False
  ministerJudgesIndividualCase := True
  ministerActuallyAdministersThisSacrament := True
  diocesanBishopStronglyRecommendedToEstablishGeneralNormsTakingRelevantNormsIntoAccount := False

example : OtherChristianAdministrationByEcumenicalDirectory1993nn130And131 directoryOtherChristian844p4 := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : Not (OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with
      individualCaseConformsToEstablishedNorms := False
      individualCaseConformsToDirectoryNorms := True }) := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with
      establishedNormsForThisCaseExist := False
      individualCaseConformsToEstablishedNorms := False
      individualCaseConformsToDirectoryNorms := True } := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : Not (OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with isBaptized := fun p => p = true }) := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with isBaptized := fun _ => False, ministerActuallyAdministersThisSacrament := False } := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : Not (OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with
      sharing := { sharingAdministration844p4 with
        dangerOfDeath := False
        graveNecessityJudgedByBishopOrConference := True } }) := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with
      sharing := { sharingAdministration844p4 with
        dangerOfDeath := False
        graveNecessityJudgedByBishopOrConference := True }
      diocesanBishopStronglyRecommendedToEstablishGeneralNormsTakingRelevantNormsIntoAccount := True } := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131, Directory1993n130IndividualCaseNormCompliance,
    directoryOtherChristian844p4, sharingAdministration844p4, sharingOtherChristian844p1, sharingCase844p1,
    Canon844p4Exception, SacramentalAccessByCanon844.catholicMinister, SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing,
    SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion]

example : OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    { directoryOtherChristian844p4 with directoryApplies := False, individualCaseConformsToEstablishedNorms := False } := by
  simp [OtherChristianAdministrationByEcumenicalDirectory1993nn130And131]

-- c844 p5: actual general norm, prior same-norm consultation with the
-- competent authority for every interested Church/community in the norm's scope.
private def generalSacramentalNorm844p5 : GeneralSacramentalNormByCanon844p5 where
  authority := Nat
  churchOrCommunity := Bool
  consultation := Bool
  issuingAuthority := 0
  isDiocesanBishop := fun a => a = 0
  isEpiscopalConference := fun a => a = 3
  normConcernsParagraph2 := True
  normConcernsParagraph3 := False
  normConcernsParagraph4 := False
  generalNormActuallyIssued := True
  issuanceSequence := 5
  isInterestedNonCatholicChurchOrCommunity := fun _ => True
  isAtLeastLocalCompetentAuthorityOf := fun a church => a = if church then 2 else 1
  consultationConcernsThisNorm := fun _ => True
  consultationActuallyOccurred := fun _ => True
  consultedAuthority := fun event => if event then 2 else 1
  consultedChurchOrCommunity := id
  consultationSequence := fun event => if event then 4 else 3

example : NonCatholicConsultationByCanon844p5 generalSacramentalNorm844p5 := by
  intro _ church _
  cases church
  · exact ⟨false, True.intro, True.intro, rfl, rfl, by decide⟩
  · exact ⟨true, True.intro, True.intro, rfl, rfl, by decide⟩

example : NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with
      issuingAuthority := (3 : Nat)
      normConcernsParagraph2 := False
      normConcernsParagraph4 := True } := by
  intro _ church _
  cases church
  · exact ⟨false, True.intro, True.intro, rfl, rfl, by decide⟩
  · exact ⟨true, True.intro, True.intro, rfl, rfl, by decide⟩

example : Not (NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with consultationSequence := fun _ => 5 }) := by
  intro rule
  have issued : ({ generalSacramentalNorm844p5 with consultationSequence := fun _ => 5 } : GeneralSacramentalNormByCanon844p5).issuedWithinScope := by
    simp [GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]
  have consulted := rule issued false True.intro
  simp [GeneralSacramentalNormByCanon844p5.priorConsultationWithInterestedAuthority,
    generalSacramentalNorm844p5] at consulted

example : Not (NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with consultationSequence := fun (event : Bool) => if event then 6 else 3 }) := by
  intro rule
  have issued : ({ generalSacramentalNorm844p5 with consultationSequence := fun (event : Bool) => if event then 6 else 3 } : GeneralSacramentalNormByCanon844p5).issuedWithinScope := by
    simp [GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]
  obtain ⟨event, _, _, church, _, prior⟩ := rule issued true True.intro
  cases event <;> simp [generalSacramentalNorm844p5] at church prior

example : Not (NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with consultedChurchOrCommunity := fun _ => false }) := by
  intro rule
  have issued : ({ generalSacramentalNorm844p5 with consultedChurchOrCommunity := fun _ => false } : GeneralSacramentalNormByCanon844p5).issuedWithinScope := by
    simp [GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]
  obtain ⟨_, _, _, church, _, _⟩ := rule issued true True.intro
  simp [generalSacramentalNorm844p5] at church

example : Not (NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with consultedAuthority := fun _ => (1 : Nat) }) := by
  intro rule
  have issued : ({ generalSacramentalNorm844p5 with consultedAuthority := fun _ => (1 : Nat) } : GeneralSacramentalNormByCanon844p5).issuedWithinScope := by
    simp [GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]
  obtain ⟨_, _, _, _, competent, _⟩ := rule issued true True.intro
  simpa [generalSacramentalNorm844p5] using competent

example : Not (NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with consultationConcernsThisNorm := fun _ => False }) := by
  intro rule
  have issued : ({ generalSacramentalNorm844p5 with consultationConcernsThisNorm := fun _ => False } : GeneralSacramentalNormByCanon844p5).issuedWithinScope := by
    simp [GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]
  obtain ⟨_, sameNorm, _, _, _, _⟩ := rule issued true True.intro
  exact sameNorm

example : Not (NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with consultationActuallyOccurred := fun _ => False }) := by
  intro rule
  have issued : ({ generalSacramentalNorm844p5 with consultationActuallyOccurred := fun _ => False } : GeneralSacramentalNormByCanon844p5).issuedWithinScope := by
    simp [GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]
  obtain ⟨_, _, actual, _, _, _⟩ := rule issued true True.intro
  exact actual

example : NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with
      generalNormActuallyIssued := False
      consultationActuallyOccurred := fun _ => False } := by
  simp [NonCatholicConsultationByCanon844p5, GeneralSacramentalNormByCanon844p5.issuedWithinScope]

example : NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with
      normConcernsParagraph2 := False
      consultationActuallyOccurred := fun _ => False } := by
  simp [NonCatholicConsultationByCanon844p5, GeneralSacramentalNormByCanon844p5.issuedWithinScope, generalSacramentalNorm844p5]

example : NonCatholicConsultationByCanon844p5
    { generalSacramentalNorm844p5 with
      isInterestedNonCatholicChurchOrCommunity := fun church => church = false
      consultationActuallyOccurred := fun event => event = false } := by
  intro _ church interested
  have isFalse : church = false := interested
  subst church
  exact ⟨false, True.intro, rfl, rfl, rfl, by decide⟩

example (n : GeneralSacramentalNormByCanon844p5) (issued : n.issuedWithinScope)
    (church : n.churchOrCommunity) (interest : n.isInterestedNonCatholicChurchOrCommunity church)
    (missing : Not (n.priorConsultationWithInterestedAuthority church)) :
    Not (NonCatholicConsultationByCanon844p5 n) :=
  CanonLaw.Stage4.BookIVSubstantive.canon844p5_general_norms_without_non_catholic_consultation_fail n issued church interest missing

-- c845 p1: prior character in the actual recipient and sacrament/degree.
private def characterBaptism845p1 : CharacterBearingSacramentByCanon845 where
  person := Bool
  recipient := true
  sacrament := .baptism
  orderDegree := .diaconate
  characterPreviouslyImprinted := fun p kind => p = true ∧ kind = .baptism
  repeated := False
  externalCelebrationAttempted := True
  diligentInquiryCompletedFor := fun _ _ => False
  prudentResidualDoubtOfActualPriorConferralFor := fun _ _ => False
  prudentResidualDoubtOfValidPriorConferralFor := fun _ _ => False
  conditionalConferralOwed := False
  conferralActuallyAttempted := False
  actualConferralAttemptUsesCondition := False

example : characterBaptism845p1.sacramentalCharacterImprinted ∧
    NonRepeatableSacramentByCanon845p1 characterBaptism845p1 ∧
    characterBaptism845p1.externalCelebrationAttempted := by
  simp [NonRepeatableSacramentByCanon845p1, characterBaptism845p1,
    CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind]

example : Not (NonRepeatableSacramentByCanon845p1 { characterBaptism845p1 with repeated := True }) := by
  simp [NonRepeatableSacramentByCanon845p1, CharacterBearingSacramentByCanon845.baptismConfirmationOrOrders,
    CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind, characterBaptism845p1]

example : Not ({ characterBaptism845p1 with recipient := false } : CharacterBearingSacramentByCanon845).sacramentalCharacterImprinted := by
  simp [CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind, characterBaptism845p1]

example : Not ({ characterBaptism845p1 with sacrament := .confirmation } : CharacterBearingSacramentByCanon845).sacramentalCharacterImprinted := by
  simp [CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind, characterBaptism845p1]

example : Not (NonRepeatableSacramentByCanon845p1
    { characterBaptism845p1 with
      sacrament := .confirmation
      characterPreviouslyImprinted := fun p kind => p = true ∧ kind = .confirmation
      repeated := True }) := by
  simp [NonRepeatableSacramentByCanon845p1, CharacterBearingSacramentByCanon845.baptismConfirmationOrOrders,
    CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind, characterBaptism845p1]

private def characterOrders845p1 : CharacterBearingSacramentByCanon845 :=
  { characterBaptism845p1 with
    sacrament := .orders
    orderDegree := .presbyterate
    characterPreviouslyImprinted := fun p kind => p = true ∧ kind = .orders .presbyterate }

example : Not (NonRepeatableSacramentByCanon845p1 { characterOrders845p1 with repeated := True }) := by
  simp [NonRepeatableSacramentByCanon845p1, CharacterBearingSacramentByCanon845.baptismConfirmationOrOrders,
    CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind, characterOrders845p1, characterBaptism845p1]

example : Not ({ characterOrders845p1 with orderDegree := .episcopate } : CharacterBearingSacramentByCanon845).sacramentalCharacterImprinted := by
  simp [CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted,
    CharacterBearingSacramentByCanon845.characterKind, characterOrders845p1, characterBaptism845p1]

example : NonRepeatableSacramentByCanon845p1 { characterBaptism845p1 with sacrament := .eucharist, repeated := True } := by
  simp [NonRepeatableSacramentByCanon845p1, CharacterBearingSacramentByCanon845.baptismConfirmationOrOrders,
    CharacterBearingSacramentByCanon845.characterKind]

-- c845 p2: completed inquiry and either kind of residual prudent doubt,
-- about the same recipient and character-bearing sacrament.
private def doubtfulConferral845p2 : CharacterBearingSacramentByCanon845 :=
  { characterBaptism845p1 with
    characterPreviouslyImprinted := fun _ _ => False
    diligentInquiryCompletedFor := fun p kind => p = true ∧ kind = .baptism
    prudentResidualDoubtOfActualPriorConferralFor := fun p kind => p = true ∧ kind = .baptism
    conditionalConferralOwed := True
    externalCelebrationAttempted := False }

example : doubtfulConferral845p2.prudentDoubtAfterDiligentInquiry ∧
    ConditionalConferralByCanon845p2 doubtfulConferral845p2 ∧
    Not doubtfulConferral845p2.conferralActuallyAttempted := by
  simp [ConditionalConferralByCanon845p2, CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : ({ doubtfulConferral845p2 with
      prudentResidualDoubtOfActualPriorConferralFor := fun _ _ => False
      prudentResidualDoubtOfValidPriorConferralFor := fun p kind => p = true ∧ kind = .baptism } :
    CharacterBearingSacramentByCanon845).prudentDoubtAfterDiligentInquiry := by
  simp [CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : ConditionalConferralByCanon845p2
    { doubtfulConferral845p2 with
      conferralActuallyAttempted := True
      actualConferralAttemptUsesCondition := True } := by
  simp [ConditionalConferralByCanon845p2, CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : Not (ConditionalConferralByCanon845p2
    { doubtfulConferral845p2 with conferralActuallyAttempted := True }) := by
  simp [ConditionalConferralByCanon845p2, CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : Not (ConditionalConferralByCanon845p2
    { doubtfulConferral845p2 with conditionalConferralOwed := False }) := by
  simp [ConditionalConferralByCanon845p2, CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : Not ({ doubtfulConferral845p2 with diligentInquiryCompletedFor := fun _ _ => False } :
    CharacterBearingSacramentByCanon845).prudentDoubtAfterDiligentInquiry := by
  simp [CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry]

example : Not ({ doubtfulConferral845p2 with prudentResidualDoubtOfActualPriorConferralFor := fun _ _ => False } :
    CharacterBearingSacramentByCanon845).prudentDoubtAfterDiligentInquiry := by
  simp [CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry, doubtfulConferral845p2, characterBaptism845p1]

example : Not ({ doubtfulConferral845p2 with recipient := false } :
    CharacterBearingSacramentByCanon845).prudentDoubtAfterDiligentInquiry := by
  simp [CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : Not ({ doubtfulConferral845p2 with sacrament := .confirmation } :
    CharacterBearingSacramentByCanon845).prudentDoubtAfterDiligentInquiry := by
  simp [CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind, doubtfulConferral845p2, characterBaptism845p1]

example : Not ({ doubtfulConferral845p2 with sacrament := .eucharist } :
    CharacterBearingSacramentByCanon845).prudentDoubtAfterDiligentInquiry := by
  simp [CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry,
    CharacterBearingSacramentByCanon845.characterKind]

example (s : CharacterBearingSacramentByCanon845) (doubt : s.prudentDoubtAfterDiligentInquiry)
    (missing : Not s.conditionalConferralOwed) : Not (ConditionalConferralByCanon845p2 s) :=
  CanonLaw.Stage4.BookIVSubstantive.canon845p2_missing_conditional_conferral_duty_blocks_doubt_route s doubt missing

-- c846 p1: all applicable approved books, and no person's alteration on
-- their own authority, independent of whether that person is the minister.
private def approvedRitual846p1 : ApprovedRitualByCanon846 where
  person := Bool
  liturgicalBook := Bool
  rite := Bool
  minister := true
  sacrament := .eucharist
  actualCelebratedRite := false
  isOwnRiteOf := fun p rite => p = rite
  celebrationConformsToRite := fun _ => True
  actualSacramentalCelebration := True
  governingBook := fun _ => True
  approvedByCompetentAuthority := fun _ => True
  observedFaithfully := fun _ => True
  addsOnOwnAuthority := fun _ _ => False
  omitsOnOwnAuthority := fun _ _ => False
  changesOnOwnAuthority := fun _ _ => False

example : ApprovedBooksAndNoPrivateAlterationByCanon846p1 approvedRitual846p1 := by
  intro _
  exact ⟨⟨false, True.intro⟩, fun _ _ => ⟨True.intro, True.intro, fun _ => ⟨id, id, id⟩⟩⟩

example : Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with approvedByCompetentAuthority := fun book => book = true }) := by
  intro h
  have approved := ((h True.intro).2 false True.intro).1
  simp [approvedRitual846p1] at approved

example : Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with observedFaithfully := fun book => book = true }) := by
  intro h
  have observed := ((h True.intro).2 false True.intro).2.1
  simp [approvedRitual846p1] at observed

example : Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with addsOnOwnAuthority := fun p book => p = false ∧ book = true }) := by
  intro h
  exact (((h True.intro).2 true True.intro).2.2 false).1 ⟨rfl, rfl⟩

example : Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with omitsOnOwnAuthority := fun p book => p = false ∧ book = true }) := by
  intro h
  exact (((h True.intro).2 true True.intro).2.2 false).2.1 ⟨rfl, rfl⟩

example : Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with changesOnOwnAuthority := fun p book => p = true ∧ book = false }) := by
  intro h
  exact (((h True.intro).2 false True.intro).2.2 true).2.2 ⟨rfl, rfl⟩

example : Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with governingBook := fun _ => False }) := by
  intro h
  obtain ⟨_, impossible⟩ := (h True.intro).1
  exact impossible

example : ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with
      governingBook := fun book => book = true
      approvedByCompetentAuthority := fun book => book = true
      observedFaithfully := fun book => book = true
      addsOnOwnAuthority := fun _ book => book = false } := by
  intro _
  refine ⟨⟨true, rfl⟩, ?_⟩
  intro book governs
  have eq : book = true := governs
  subst book
  exact ⟨rfl, rfl, fun _ => ⟨by simp, id, id⟩⟩

example : ApprovedBooksAndNoPrivateAlterationByCanon846p1
    { approvedRitual846p1 with
      actualSacramentalCelebration := False
      governingBook := fun _ => False
      addsOnOwnAuthority := fun _ _ => True } := by
  simp [ApprovedBooksAndNoPrivateAlterationByCanon846p1]

-- c846 p2: the actual minister's own rite and the actual performance of it.
private def ownRite846p2 : ApprovedRitualByCanon846 :=
  { approvedRitual846p1 with actualCelebratedRite := true }

example : MinisterUsesProperRiteByCanon846p2 ownRite846p2 := by
  simp [MinisterUsesProperRiteByCanon846p2, ApprovedRitualByCanon846.properRiteObserved,
    ownRite846p2, approvedRitual846p1]

example : Not (MinisterUsesProperRiteByCanon846p2
    { ownRite846p2 with minister := false }) := by
  simp [MinisterUsesProperRiteByCanon846p2, ApprovedRitualByCanon846.properRiteObserved,
    ownRite846p2, approvedRitual846p1]

example : Not (MinisterUsesProperRiteByCanon846p2
    { ownRite846p2 with celebrationConformsToRite := fun rite => rite = false }) := by
  simp [MinisterUsesProperRiteByCanon846p2, ApprovedRitualByCanon846.properRiteObserved,
    ownRite846p2, approvedRitual846p1]

example : MinisterUsesProperRiteByCanon846p2
    { approvedRitual846p1 with actualSacramentalCelebration := False } := by
  simp [MinisterUsesProperRiteByCanon846p2]

example : ApprovedBooksAndNoPrivateAlterationByCanon846p1 approvedRitual846p1 ∧
    Not (MinisterUsesProperRiteByCanon846p2 approvedRitual846p1) := by
  constructor
  · intro _
    exact ⟨⟨false, True.intro⟩, fun _ _ => ⟨True.intro, True.intro, fun _ => ⟨id, id, id⟩⟩⟩
  · simp [MinisterUsesProperRiteByCanon846p2, ApprovedRitualByCanon846.properRiteObserved, approvedRitual846p1]

example : MinisterUsesProperRiteByCanon846p2
    { ownRite846p2 with approvedByCompetentAuthority := fun _ => False } ∧
    Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1
      { ownRite846p2 with approvedByCompetentAuthority := fun _ => False }) := by
  constructor
  · simp [MinisterUsesProperRiteByCanon846p2, ApprovedRitualByCanon846.properRiteObserved,
      ownRite846p2, approvedRitual846p1]
  · intro h
    exact ((h True.intro).2 false True.intro).1

-- Distinct reviewed supplementary authority for actual biritual grants;
-- a grant does not change the minister's own rite or certify full liceity.
private def biritualRite846p2 : BiritualCelebrationByDicastery2024 where
  celebration := approvedRitual846p1
  grant := Bool
  supplementarySourceApplies := True
  actualIndividualGrantFromApostolicSee := fun g => g = false
  grantHolder := fun _ => true
  grantedAdditionalRite := fun _ => false
  grantCoversSacrament := fun _ s => s = .eucharist
  grantTermNoMoreThanFiveYears := fun _ => True
  grantInEffectAtThisCelebration := fun _ => True
  otherReviewedApplicableLawAuthorizesThisCelebration := False

example : OwnOrAuthorizedRiteByBiritualGuidance2024 biritualRite846p2 ∧
    Not (MinisterUsesProperRiteByCanon846p2 biritualRite846p2.celebration) := by
  constructor
  · intro _
    exact ⟨Or.inr (Or.inl ⟨false, rfl, rfl, rfl, rfl, True.intro, True.intro⟩), True.intro⟩
  · simp [MinisterUsesProperRiteByCanon846p2, ApprovedRitualByCanon846.properRiteObserved,
      biritualRite846p2, approvedRitual846p1]

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with actualIndividualGrantFromApostolicSee := fun _ => False }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant,
    biritualRite846p2, approvedRitual846p1]

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with grantHolder := fun _ => false }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant,
    biritualRite846p2, approvedRitual846p1]

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with grantedAdditionalRite := fun _ => true }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant,
    biritualRite846p2, approvedRitual846p1]

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with grantCoversSacrament := fun _ s => s = .confirmation }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant,
    biritualRite846p2, approvedRitual846p1]

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with grantInEffectAtThisCelebration := fun _ => False }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant,
    biritualRite846p2, approvedRitual846p1]

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with grantTermNoMoreThanFiveYears := fun _ => False }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant,
    biritualRite846p2, approvedRitual846p1]

example : OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with
      actualIndividualGrantFromApostolicSee := fun g => g = true
      grantInEffectAtThisCelebration := fun g => g = true } := by
  intro _
  exact ⟨Or.inr (Or.inl ⟨true, rfl, rfl, rfl, rfl, True.intro, rfl⟩), True.intro⟩

example : OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with
      actualIndividualGrantFromApostolicSee := fun _ => False
      otherReviewedApplicableLawAuthorizesThisCelebration := True } := by
  intro _
  exact ⟨Or.inr (Or.inr True.intro), True.intro⟩

example : Not (OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with
      celebration := { approvedRitual846p1 with celebrationConformsToRite := fun _ => False } }) := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024, biritualRite846p2, approvedRitual846p1]

example : OwnOrAuthorizedRiteByBiritualGuidance2024
    { biritualRite846p2 with
      supplementarySourceApplies := False
      actualIndividualGrantFromApostolicSee := fun _ => False } := by
  simp [OwnOrAuthorizedRiteByBiritualGuidance2024]

-- c847 p1: actual oil used, actual blessing/consecration authority,
-- recency of the qualifying action, and separate older-oil necessity.
private def recentOil847p1 : SacredOilUseByCanon847 where
  person := Bool
  oil := Bool
  minister := false
  sacrament := .confirmation
  actualSacramentAdministered := True
  sacredOilRequiredForThisSacrament := True
  ministerUsesOil := fun p oil => p = false ∧ oil = true
  oilPressedFromOlivesOrOtherPlants := fun oil => oil = true
  isBishop := fun p => p = true
  isPresbyter := fun p => p = false
  isLegallyEquivalentToDiocesanBishop := fun _ => False
  consecratesOil := fun p oil => p = true ∧ oil = true
  blessesOil := fun _ _ => False
  blessesOilDuringThisSacramentalCelebration := fun _ _ => False
  necessityForPresbyterAnointingOilBlessing := False
  qualifyingConsecrationOrBlessingIsRecent := fun p oil => p = true ∧ oil = true
  oilIsOld := fun _ => False
  necessityForOlderOil := fun _ => False

example : SacredOilUseByCanon847p1 recentOil847p1 := by
  intro _
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  intro oil used
  have eq : oil = true := used.2
  subst oil
  exact ⟨rfl, ⟨true, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl⟩⟩, id⟩

example : Not (SacredOilUseByCanon847p1 { recentOil847p1 with oilPressedFromOlivesOrOtherPlants := fun oil => oil = false }) := by
  intro h
  have plant := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).1
  simp [recentOil847p1] at plant

example : Not (SacredOilUseByCanon847p1 { recentOil847p1 with ministerUsesOil := fun _ _ => False }) := by
  intro h
  obtain ⟨_, impossible⟩ := (h ⟨True.intro, True.intro⟩).1
  exact impossible

example : Not (SacredOilUseByCanon847p1 { recentOil847p1 with consecratesOil := fun p oil => p = true ∧ oil = false }) := by
  intro h
  obtain ⟨actor, route, _⟩ := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.1
  cases actor <;> simp [SacredOilUseByCanon847.authorizedOilConsecrationOrBlessing,
    SacredOilUseByCanon847.bishopConsecratesOrBlesses, SacredOilUseByCanon847.authorityEquivalentBlessesAnointingOilByCanon999n1,
    SacredOilUseByCanon847.presbyterBlessesAnointingOilByCanon999n2, recentOil847p1] at route

private def necessityAnointingOil847p1 : SacredOilUseByCanon847 :=
  { recentOil847p1 with
    sacrament := .anointing
    consecratesOil := fun _ _ => False
    blessesOil := fun p oil => p = false ∧ oil = true
    blessesOilDuringThisSacramentalCelebration := fun p oil => p = false ∧ oil = true
    necessityForPresbyterAnointingOilBlessing := True
    qualifyingConsecrationOrBlessingIsRecent := fun p oil => p = false ∧ oil = true }

example : SacredOilUseByCanon847p1 necessityAnointingOil847p1 := by
  intro _
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  intro oil used
  have eq : oil = true := used.2
  subst oil
  exact ⟨rfl, ⟨false, Or.inr (Or.inr ⟨rfl, True.intro, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩),
    fun _ => ⟨rfl, rfl⟩⟩, id⟩

example : Not (SacredOilUseByCanon847p1 { necessityAnointingOil847p1 with sacrament := .confirmation }) := by
  intro h
  obtain ⟨actor, route, _⟩ := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.1
  cases actor <;> simp [SacredOilUseByCanon847.authorizedOilConsecrationOrBlessing,
    SacredOilUseByCanon847.bishopConsecratesOrBlesses, SacredOilUseByCanon847.authorityEquivalentBlessesAnointingOilByCanon999n1,
    SacredOilUseByCanon847.presbyterBlessesAnointingOilByCanon999n2, necessityAnointingOil847p1, recentOil847p1] at route

example : Not (SacredOilUseByCanon847p1 { necessityAnointingOil847p1 with necessityForPresbyterAnointingOilBlessing := False }) := by
  intro h
  obtain ⟨actor, route, _⟩ := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.1
  cases actor <;> simp [SacredOilUseByCanon847.authorizedOilConsecrationOrBlessing,
    SacredOilUseByCanon847.bishopConsecratesOrBlesses, SacredOilUseByCanon847.authorityEquivalentBlessesAnointingOilByCanon999n1,
    SacredOilUseByCanon847.presbyterBlessesAnointingOilByCanon999n2, necessityAnointingOil847p1, recentOil847p1] at route

example : Not (SacredOilUseByCanon847p1 { necessityAnointingOil847p1 with blessesOilDuringThisSacramentalCelebration := fun _ _ => False }) := by
  intro h
  obtain ⟨actor, route, _⟩ := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.1
  cases actor <;> simp [SacredOilUseByCanon847.authorizedOilConsecrationOrBlessing,
    SacredOilUseByCanon847.bishopConsecratesOrBlesses, SacredOilUseByCanon847.authorityEquivalentBlessesAnointingOilByCanon999n1,
    SacredOilUseByCanon847.presbyterBlessesAnointingOilByCanon999n2, necessityAnointingOil847p1, recentOil847p1] at route

example : SacredOilUseByCanon847p1
    { necessityAnointingOil847p1 with
      necessityForPresbyterAnointingOilBlessing := False
      isLegallyEquivalentToDiocesanBishop := fun p => p = false } := by
  intro _
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  intro oil used
  have eq : oil = true := used.2
  subst oil
  exact ⟨rfl, ⟨false, Or.inr (Or.inl ⟨rfl, rfl, ⟨rfl, rfl⟩⟩), fun _ => ⟨rfl, rfl⟩⟩, id⟩

example : SacredOilUseByCanon847p1
    { recentOil847p1 with
      oilIsOld := fun _ => True
      necessityForOlderOil := fun _ => True
      qualifyingConsecrationOrBlessingIsRecent := fun _ _ => False } := by
  intro _
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  intro oil used
  have eq : oil = true := used.2
  subst oil
  exact ⟨rfl, ⟨true, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun notOld => notOld True.intro⟩, fun _ => True.intro⟩

example : Not (SacredOilUseByCanon847p1 { recentOil847p1 with oilIsOld := fun _ => True }) := by
  intro h
  exact ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.2 True.intro

example : Not (SacredOilUseByCanon847p1
    { recentOil847p1 with qualifyingConsecrationOrBlessingIsRecent := fun p oil => p = false ∧ oil = true }) := by
  intro h
  obtain ⟨actor, route, recent⟩ := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.1
  have isRecent := recent id
  cases actor <;> simp [SacredOilUseByCanon847.authorizedOilConsecrationOrBlessing,
    SacredOilUseByCanon847.bishopConsecratesOrBlesses, SacredOilUseByCanon847.authorityEquivalentBlessesAnointingOilByCanon999n1,
    SacredOilUseByCanon847.presbyterBlessesAnointingOilByCanon999n2, recentOil847p1] at route isRecent

example : SacredOilUseByCanon847p1
    { recentOil847p1 with
      sacredOilRequiredForThisSacrament := False
      ministerUsesOil := fun _ _ => False } := by
  simp [SacredOilUseByCanon847p1, SacredOilUseByCanon847.administrationWithinScope]

-- c847 p2: the actual pastor, own bishop and the same sacred oils procured
-- and entrusted to the pastor's care, with duties separate from acquisition.
private def sacredOilCustody847p2 : SacredOilCustodyCaseByCanon847p2 where
  person := Bool
  oil := Bool
  pastor := false
  isPastor := fun p => p = false
  isOwnBishopOf := fun p bishop => p = false ∧ bishop = true
  sacredOilNeededByPastor := fun p oil => p = false ∧ oil = true
  owesProcurementFrom := fun p oil bishop => p = false ∧ oil = true ∧ bishop = true
  actuallyObtainsSacredOilFrom := fun p oil bishop => p = false ∧ oil = true ∧ bishop = true
  sacredOilStillRequiresCustodyBy := fun p oil => p = false ∧ oil = true
  owesDecentCustody := fun p oil => p = false ∧ oil = true
  owesDiligentPreservation := fun p oil => p = false ∧ oil = true
  actuallyMaintainsDecentCustody := fun p oil => p = false ∧ oil = true
  actuallyPreservesDiligently := fun p oil => p = false ∧ oil = true

example : SacredOilCustodyByCanon847p2 sacredOilCustody847p2 := by
  intro _
  refine ⟨?_, ?_, ?_⟩
  · intro oil needed
    exact ⟨true, ⟨rfl, rfl⟩, ⟨rfl, needed.2, rfl⟩⟩
  · intro oil bishop obtained
    exact ⟨⟨rfl, obtained.2.2⟩, ⟨rfl, obtained.2.1⟩, ⟨rfl, obtained.2.1⟩⟩
  · intro oil required
    exact ⟨required, required, required, required⟩

example : SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with
      actuallyObtainsSacredOilFrom := fun _ _ _ => False
      sacredOilStillRequiresCustodyBy := fun _ _ => False
      actuallyMaintainsDecentCustody := fun _ _ => False
      actuallyPreservesDiligently := fun _ _ => False } := by
  intro _
  refine ⟨?_, ?_, ?_⟩
  · intro oil needed
    exact ⟨true, ⟨rfl, rfl⟩, ⟨rfl, needed.2, rfl⟩⟩
  · intro _ _ impossible
    exact False.elim impossible
  · intro _ impossible
    exact False.elim impossible

example : Not (SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with owesProcurementFrom := fun _ _ bishop => bishop = false }) := by
  intro h
  obtain ⟨bishop, own, duty⟩ := (h rfl).1 true ⟨rfl, rfl⟩
  cases bishop <;> simp [sacredOilCustody847p2] at own duty

example : Not (SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with actuallyObtainsSacredOilFrom := fun _ _ bishop => bishop = false }) := by
  intro h
  have own := ((h rfl).2.1 true false rfl).1
  simp [sacredOilCustody847p2] at own

example : Not (SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with owesDecentCustody := fun p oil => p = false ∧ oil = false }) := by
  intro h
  have duty := ((h rfl).2.1 true true ⟨rfl, rfl, rfl⟩).2.1
  simp [sacredOilCustody847p2] at duty

example : Not (SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with actuallyMaintainsDecentCustody := fun _ _ => False }) := by
  intro h
  exact ((h rfl).2.2 true ⟨rfl, rfl⟩).2.2.1

example : Not (SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with actuallyPreservesDiligently := fun p oil => p = false ∧ oil = false }) := by
  intro h
  have diligence := ((h rfl).2.2 true ⟨rfl, rfl⟩).2.2.2
  simp [sacredOilCustody847p2] at diligence

example : SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with
      sacredOilStillRequiresCustodyBy := fun _ _ => False
      actuallyMaintainsDecentCustody := fun _ _ => False
      actuallyPreservesDiligently := fun _ _ => False } := by
  intro _
  refine ⟨?_, ?_, ?_⟩
  · intro oil needed
    exact ⟨true, ⟨rfl, rfl⟩, ⟨rfl, needed.2, rfl⟩⟩
  · intro oil bishop obtained
    exact ⟨⟨rfl, obtained.2.2⟩, ⟨rfl, obtained.2.1⟩, ⟨rfl, obtained.2.1⟩⟩
  · intro _ impossible
    exact False.elim impossible

example : SacredOilCustodyByCanon847p2
    { sacredOilCustody847p2 with
      pastor := true
      actuallyObtainsSacredOilFrom := fun _ _ _ => False } := by
  simp [SacredOilCustodyByCanon847p2, sacredOilCustody847p2]

-- c848: exact actual requests, aggregate offering boundary and the
-- independent precaution/poverty-deprivation requirements.
private def sacramentalOffering848 : SacramentalOfferingByCanon848 where
  person := Bool
  request := Bool
  minister := true
  recipient := false
  sacrament := .baptism
  actuallyRequestsForSacramentalAdministration := fun m p s r => m = true ∧ p = false ∧ s = .baptism ∧ r = true
  requestWithinCompetentAuthorityDefinition := fun r => r = true
  completeDemandBundleWithinCompetentAuthorityDefinition := True
  takesCareToPreventNeedyDeprivationBecauseOfPoverty := True
  personIsPoor := fun p => p = false
  deniedSacramentalAidBecauseOfPoverty := fun _ _ => False

example : SacramentalOfferingRule sacramentalOffering848 := by
  exact ⟨fun _ requested => requested.2.2.2, fun _ => True.intro, True.intro, fun _ => id⟩

example : Not (SacramentalOfferingRule
    { sacramentalOffering848 with requestWithinCompetentAuthorityDefinition := fun _ => False }) := by
  intro rule
  exact rule.1 true ⟨rfl, rfl, rfl, rfl⟩

example : Not (SacramentalOfferingRule
    { sacramentalOffering848 with
      actuallyRequestsForSacramentalAdministration := fun m p s _ => m = true ∧ p = false ∧ s = .baptism
      requestWithinCompetentAuthorityDefinition := fun _ => True
      completeDemandBundleWithinCompetentAuthorityDefinition := False }) := by
  intro rule
  exact rule.2.1 ⟨true, rfl, rfl, rfl⟩

example : SacramentalOfferingRule
    { sacramentalOffering848 with
      actuallyRequestsForSacramentalAdministration := fun m _ _ _ => m = false
      requestWithinCompetentAuthorityDefinition := fun _ => False
      completeDemandBundleWithinCompetentAuthorityDefinition := False } := by
  simp [SacramentalOfferingRule, SacramentalOfferingByCanon848.requestedInThisCase, sacramentalOffering848]

example : SacramentalOfferingRule
    { sacramentalOffering848 with
      actuallyRequestsForSacramentalAdministration := fun _ _ s _ => s = .confirmation
      requestWithinCompetentAuthorityDefinition := fun _ => False
      completeDemandBundleWithinCompetentAuthorityDefinition := False } := by
  simp [SacramentalOfferingRule, SacramentalOfferingByCanon848.requestedInThisCase, sacramentalOffering848]

example : SacramentalOfferingRule
    { sacramentalOffering848 with
      actuallyRequestsForSacramentalAdministration := fun _ p _ _ => p = true
      requestWithinCompetentAuthorityDefinition := fun _ => False
      completeDemandBundleWithinCompetentAuthorityDefinition := False } := by
  simp [SacramentalOfferingRule, SacramentalOfferingByCanon848.requestedInThisCase, sacramentalOffering848]

example : Not (SacramentalOfferingRule
    { sacramentalOffering848 with
      actuallyRequestsForSacramentalAdministration := fun _ _ _ _ => False
      takesCareToPreventNeedyDeprivationBecauseOfPoverty := False }) := by
  intro rule
  exact rule.2.2.1

example : Not (SacramentalOfferingRule
    { sacramentalOffering848 with deniedSacramentalAidBecauseOfPoverty := fun p s => p = false ∧ s = .baptism }) := by
  intro rule
  exact rule.2.2.2 rfl ⟨rfl, rfl⟩

example : SacramentalOfferingRule
    { sacramentalOffering848 with deniedSacramentalAidBecauseOfPoverty := fun p _ => p = true } := by
  simp [SacramentalOfferingRule, SacramentalOfferingByCanon848.requestedInThisCase, sacramentalOffering848]

example : SacramentalOfferingRule
    { sacramentalOffering848 with
      actuallyRequestsForSacramentalAdministration := fun _ _ _ _ => False
      requestWithinCompetentAuthorityDefinition := fun _ => False
      completeDemandBundleWithinCompetentAuthorityDefinition := False } := by
  simp [SacramentalOfferingRule, SacramentalOfferingByCanon848.requestedInThisCase, sacramentalOffering848]

-- c849: doctrinal description and separate necessary validity conditions.
open CanonLaw.Stage4.BaptismAndConfirmation

private def baptism849 : BaptismConferralByCanon849 where
  person := Bool
  conferral := Bool
  recipient := false
  minister := true
  baptism := true
  baptismGatewayToSacraments := True
  baptismNecessaryForSalvationInFactOrVoto := True
  baptismFreesFromSins := True
  baptismRegeneratesAsChildOfGod := True
  baptismConfiguresToChristByIndelibleCharacter := True
  baptismIncorporatesIntoChurch := True
  validlyConferred := fun event p => event = true ∧ p = false
  actuallyWashWithWater := fun event p => event = true ∧ p = false
  washingUsesTrueWater := fun event p => event = true ∧ p = false
  conferralUsesDueVerbalForm := fun event p => event = true ∧ p = false
  ministerIntendsToDoWhatChurchDoes := fun minister event => minister = true ∧ event = true

example : BaptismNatureByCanon849 baptism849 := by
  simp [BaptismNatureByCanon849, BaptismConferralByCanon849.matterAndFormRequiredForValidity, baptism849]

example : Not (BaptismNatureByCanon849 { baptism849 with baptismGatewayToSacraments := False }) := by
  simp [BaptismNatureByCanon849]

example : Not (BaptismNatureByCanon849 { baptism849 with baptismNecessaryForSalvationInFactOrVoto := False }) := by
  simp [BaptismNatureByCanon849]

example : Not (BaptismNatureByCanon849 { baptism849 with baptismConfiguresToChristByIndelibleCharacter := False }) := by
  simp [BaptismNatureByCanon849]

example : Not (BaptismNatureByCanon849 { baptism849 with actuallyWashWithWater := fun _ _ => False }) := by
  simp [BaptismNatureByCanon849, BaptismConferralByCanon849.matterAndFormRequiredForValidity, baptism849]

example : Not (BaptismNatureByCanon849 { baptism849 with washingUsesTrueWater := fun event p => event = false ∧ p = false }) := by
  simp [BaptismNatureByCanon849, BaptismConferralByCanon849.matterAndFormRequiredForValidity, baptism849]

example : Not (BaptismNatureByCanon849 { baptism849 with conferralUsesDueVerbalForm := fun event p => event = true ∧ p = true }) := by
  simp [BaptismNatureByCanon849, BaptismConferralByCanon849.matterAndFormRequiredForValidity, baptism849]

example : let b := { baptism849 with validlyConferred := fun _ _ => False }
  BaptismNatureByCanon849 b ∧ b.matterAndFormRequiredForValidity ∧ Not (b.validlyConferred b.baptism b.recipient) := by
  simp [BaptismNatureByCanon849, BaptismConferralByCanon849.matterAndFormRequiredForValidity, baptism849]

example (b : BaptismConferralByCanon849) (rule : BaptismNatureByCanon849 b)
    (missing : Not b.matterAndFormRequiredForValidity) : Not (b.validlyConferred b.baptism b.recipient) :=
  CanonLaw.Stage4.BookIVSubstantive.canon849_missing_true_water_or_verbal_form_blocks_baptism_model b rule missing

private def baptismAuthority849 : BaptismSupplementaryAuthorityCaseByCanon849 where
  conferral := baptism849
  gestisVerbisque2024Applies := True
  matterOrFormAlteredInThisCelebration := False
  validityOfAlteredCelebrationIsDoubtful := False
  alteredCelebrationDiscernmentWithinDDFCompetence := False
  responsum2008Applies := True
  responsum2020Applies := True
  actualCelebrationAttempted := fun event p => event = true ∧ p = false
  identifiedFormulaUsed := fun _ _ => .other
  absoluteBaptismRequiredFollowingAttempt := fun _ _ => False

example : BaptismValidityRequiresIntentionByGestisVerbisque2024 baptismAuthority849 := by
  simp [BaptismValidityRequiresIntentionByGestisVerbisque2024, baptismAuthority849, baptism849]

example : Not (BaptismValidityRequiresIntentionByGestisVerbisque2024
    { baptismAuthority849 with
      conferral := { baptism849 with ministerIntendsToDoWhatChurchDoes := fun minister event => minister = false ∧ event = true } }) := by
  simp [BaptismValidityRequiresIntentionByGestisVerbisque2024, baptismAuthority849, baptism849]

example : BaptismValidityRequiresIntentionByGestisVerbisque2024
    { baptismAuthority849 with
      conferral := { baptism849 with
        validlyConferred := fun _ _ => False
        ministerIntendsToDoWhatChurchDoes := fun _ _ => False } } := by
  simp [BaptismValidityRequiresIntentionByGestisVerbisque2024]

private def rejectedBaptism849 : BaptismSupplementaryAuthorityCaseByCanon849 :=
  { baptismAuthority849 with
    conferral := { baptism849 with
      validlyConferred := fun _ _ => False
      conferralUsesDueVerbalForm := fun _ _ => False }
    identifiedFormulaUsed := fun _ _ => .creatorRedeemerSanctifier
    absoluteBaptismRequiredFollowingAttempt := fun event p => event = true ∧ p = false }

example : BaptismFormulaRejectedByCDFResponsa rejectedBaptism849 ∧ BaptismFormulaResponsesByCDF2008And2020 rejectedBaptism849 := by
  simp [BaptismFormulaResponsesByCDF2008And2020, BaptismFormulaRejectedByCDFResponsa,
    rejectedBaptism849, baptismAuthority849, baptism849]

example : BaptismFormulaRejectedByCDFResponsa
    { rejectedBaptism849 with identifiedFormulaUsed := fun _ _ => .creatorLiberatorSustainer } ∧
    BaptismFormulaResponsesByCDF2008And2020
    { rejectedBaptism849 with identifiedFormulaUsed := fun _ _ => .creatorLiberatorSustainer } := by
  simp [BaptismFormulaResponsesByCDF2008And2020, BaptismFormulaRejectedByCDFResponsa,
    rejectedBaptism849, baptismAuthority849, baptism849]

example : BaptismFormulaRejectedByCDFResponsa
    { rejectedBaptism849 with identifiedFormulaUsed := fun _ _ => .weBaptizeTrinitarian } ∧
    BaptismFormulaResponsesByCDF2008And2020
    { rejectedBaptism849 with identifiedFormulaUsed := fun _ _ => .weBaptizeTrinitarian } := by
  simp [BaptismFormulaResponsesByCDF2008And2020, BaptismFormulaRejectedByCDFResponsa,
    rejectedBaptism849, baptismAuthority849, baptism849]

example : Not (BaptismFormulaResponsesByCDF2008And2020
    { rejectedBaptism849 with absoluteBaptismRequiredFollowingAttempt := fun _ _ => False }) := by
  simp [BaptismFormulaResponsesByCDF2008And2020, BaptismFormulaRejectedByCDFResponsa,
    rejectedBaptism849, baptismAuthority849, baptism849]

example : Not (BaptismFormulaResponsesByCDF2008And2020
    { rejectedBaptism849 with conferral := baptism849 }) := by
  simp [BaptismFormulaResponsesByCDF2008And2020, BaptismFormulaRejectedByCDFResponsa,
    rejectedBaptism849, baptismAuthority849, baptism849]

example : Not (BaptismFormulaRejectedByCDFResponsa
    { rejectedBaptism849 with
      identifiedFormulaUsed := fun (event : Bool) _ => if event then .other else .creatorRedeemerSanctifier }) := by
  simp [BaptismFormulaRejectedByCDFResponsa, rejectedBaptism849, baptismAuthority849, baptism849]

example : Not (BaptismFormulaRejectedByCDFResponsa
    { rejectedBaptism849 with responsum2008Applies := False }) := by
  simp [BaptismFormulaRejectedByCDFResponsa, rejectedBaptism849, baptismAuthority849, baptism849]

example : Not (BaptismFormulaRejectedByCDFResponsa
    { rejectedBaptism849 with actualCelebrationAttempted := fun _ _ => False }) := by
  simp [BaptismFormulaRejectedByCDFResponsa]

example : DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024
    { baptismAuthority849 with
      matterOrFormAlteredInThisCelebration := True
      validityOfAlteredCelebrationIsDoubtful := True
      alteredCelebrationDiscernmentWithinDDFCompetence := True } := by
  simp [DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024]

example : Not (DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024
    { baptismAuthority849 with
      matterOrFormAlteredInThisCelebration := True
      validityOfAlteredCelebrationIsDoubtful := True }) := by
  simp [DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024, baptismAuthority849]

example : DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024
    { baptismAuthority849 with matterOrFormAlteredInThisCelebration := True } := by
  simp [DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024, baptismAuthority849]

-- c850: ordinary approved order, or urgent necessity with the essential
-- requirements retained. Observing a permitted optional ceremony is not barred.
private def baptismOrder850 : BaptismalOrderCaseByCanon850 where
  conferral := baptism849
  book := Bool
  actualBaptismalAdministrationAttempted := True
  urgentNecessity := False
  governingBaptismalBook := fun book => book = true
  bookApprovedByCompetentAuthority := fun book => book = true
  actualAdministrationFollowsOrderPrescribedBy := fun book => book = true
  otherReviewedValidityRequirementsObserved := True
  nonessentialCeremoniesObligatoryInThisCase := True
  permittedNonessentialCeremoniesObserved := True

example : BaptismalOrderByCanon850 baptismOrder850 := by
  intro _
  refine ⟨?_, fun impossible => False.elim impossible⟩
  intro _
  exact ⟨⟨true, rfl⟩, fun _ governs => ⟨governs, governs⟩⟩

example : Not (BaptismalOrderByCanon850
    { baptismOrder850 with bookApprovedByCompetentAuthority := fun book => book = false }) := by
  intro rule
  have approved := (((rule True.intro).1 id).2 true rfl).1
  simp [baptismOrder850] at approved

example : Not (BaptismalOrderByCanon850
    { baptismOrder850 with actualAdministrationFollowsOrderPrescribedBy := fun _ => False }) := by
  intro rule
  exact (((rule True.intro).1 id).2 true rfl).2

example : Not (BaptismalOrderByCanon850
    { baptismOrder850 with governingBaptismalBook := fun _ => False }) := by
  intro rule
  obtain ⟨_, impossible⟩ := ((rule True.intro).1 id).1
  exact impossible

private def urgentBaptismOrder850 : BaptismalOrderCaseByCanon850 :=
  { baptismOrder850 with
    conferral := { baptism849 with validlyConferred := fun _ _ => False }
    urgentNecessity := True
    actualAdministrationFollowsOrderPrescribedBy := fun _ => False
    nonessentialCeremoniesObligatoryInThisCase := False
    permittedNonessentialCeremoniesObserved := False }

example : BaptismalOrderByCanon850 urgentBaptismOrder850 ∧
    Not (urgentBaptismOrder850.conferral.validlyConferred urgentBaptismOrder850.conferral.baptism urgentBaptismOrder850.conferral.recipient) := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    BaptismConferralByCanon849.matterAndFormRequiredForValidity, urgentBaptismOrder850, baptismOrder850, baptism849]

example : BaptismalOrderByCanon850 { urgentBaptismOrder850 with permittedNonessentialCeremoniesObserved := True } := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    BaptismConferralByCanon849.matterAndFormRequiredForValidity, urgentBaptismOrder850, baptismOrder850, baptism849]

example : Not (BaptismalOrderByCanon850
    { urgentBaptismOrder850 with conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False } }) := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    BaptismConferralByCanon849.matterAndFormRequiredForValidity, urgentBaptismOrder850, baptismOrder850, baptism849]

example : Not (BaptismalOrderByCanon850
    { urgentBaptismOrder850 with conferral := { baptism849 with washingUsesTrueWater := fun _ _ => False } }) := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    BaptismConferralByCanon849.matterAndFormRequiredForValidity, urgentBaptismOrder850, baptismOrder850, baptism849]

example : Not (BaptismalOrderByCanon850
    { urgentBaptismOrder850 with conferral := { baptism849 with conferralUsesDueVerbalForm := fun _ _ => False } }) := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    BaptismConferralByCanon849.matterAndFormRequiredForValidity, urgentBaptismOrder850, baptismOrder850, baptism849]

example : Not (BaptismalOrderByCanon850
    { urgentBaptismOrder850 with conferral := { baptism849 with ministerIntendsToDoWhatChurchDoes := fun _ _ => False } }) := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    BaptismConferralByCanon849.matterAndFormRequiredForValidity, urgentBaptismOrder850, baptismOrder850, baptism849]

example : Not (BaptismalOrderByCanon850
    { urgentBaptismOrder850 with otherReviewedValidityRequirementsObserved := False }) := by
  simp [BaptismalOrderByCanon850, BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved,
    urgentBaptismOrder850, baptismOrder850]

example : Not (BaptismalOrderByCanon850
    { urgentBaptismOrder850 with nonessentialCeremoniesObligatoryInThisCase := True }) := by
  simp [BaptismalOrderByCanon850, urgentBaptismOrder850, baptismOrder850]

example : BaptismalOrderByCanon850
    { urgentBaptismOrder850 with
      actualBaptismalAdministrationAttempted := False
      otherReviewedValidityRequirementsObserved := False } := by
  simp [BaptismalOrderByCanon850]

-- c851 heading: preparation is owed for the intended or actual celebration,
-- independently of actual execution and without imposing both age-specific routes.
private def baptismPreparation851 : BaptismPreparationCaseByCanon851 where
  conferral := baptism849
  celebrationIntended := True
  actualCelebrationAttempted := False
  properPreparationOwed := True
  actualPreparationProvidedAsDueInCircumstances := False

example : BaptismPreparationByCanon851 baptismPreparation851 ∧
    Not baptismPreparation851.actualCelebrationAttempted := by
  simp [BaptismPreparationByCanon851, baptismPreparation851]

example : Not (BaptismPreparationByCanon851
    { baptismPreparation851 with properPreparationOwed := False }) := by
  simp [BaptismPreparationByCanon851, baptismPreparation851]

example : BaptismPreparationByCanon851
    { baptismPreparation851 with
      actualCelebrationAttempted := True
      actualPreparationProvidedAsDueInCircumstances := True } := by
  simp [BaptismPreparationByCanon851, baptismPreparation851]

example : Not (BaptismPreparationByCanon851
    { baptismPreparation851 with actualCelebrationAttempted := True }) := by
  simp [BaptismPreparationByCanon851, baptismPreparation851]

example : Not (BaptismPreparationByCanon851
    { baptismPreparation851 with
      celebrationIntended := False
      actualCelebrationAttempted := True
      properPreparationOwed := False }) := by
  simp [BaptismPreparationByCanon851, baptismPreparation851]

example : BaptismPreparationByCanon851
    { baptismPreparation851 with celebrationIntended := False, properPreparationOwed := False } := by
  simp [BaptismPreparationByCanon851, baptismPreparation851]

-- c851 n1: the actual intending adult and each possible prescribed stage,
-- with the applicable conference's own adapted order and special norms.
private def adultPreparation851i1 : AdultCatechumenateCaseByCanon851maini1 where
  preparation := baptismPreparation851
  stage := Bool
  conference := Bool
  relevantConference := true
  adultBaptismNormsApplyTo := fun p => p = false
  intendsToReceiveBaptism := fun p => p = false
  catechumenateAdmissionOwed := fun p => p = false
  admissionDueAtAssessment := False
  actuallyAdmittedToCatechumenate := fun _ => False
  stagePrescribedByAdaptedOrderOf := fun conference _ => conference = true
  stagePossibleFor := fun p stage => p = false ∧ stage = true
  stageDueAtAssessment := fun _ => False
  progressionOwed := fun p stage => p = false ∧ stage = true
  actuallyLedThroughStage := fun _ _ => False
  actualProgressionConformsToAdaptedOrderOf := fun p _ conference => p = false ∧ conference = true
  actualProgressionConformsToApplicableSpecialNormsOf := fun p _ conference => p = false ∧ conference = true

example : AdultCatechumenateByCanon851maini1 adultPreparation851i1 ∧
    Not (adultPreparation851i1.actuallyAdmittedToCatechumenate adultPreparation851i1.preparation.conferral.recipient) := by
  constructor
  · intro _
    refine ⟨rfl, id, ?_, ?_⟩
    · intro stage _ possible
      exact ⟨possible, id⟩
    · intro _ impossible
      exact False.elim impossible
  · exact id

example : Not (AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with catechumenateAdmissionOwed := fun _ => False }) := by
  intro h
  exact (h ⟨rfl, rfl⟩).1

example : AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with
      intendsToReceiveBaptism := fun p => p = true
      catechumenateAdmissionOwed := fun _ => False } := by
  simp [AdultCatechumenateByCanon851maini1, AdultCatechumenateCaseByCanon851maini1.intendingAdult,
    adultPreparation851i1, baptismPreparation851, baptism849]

example : AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with
      adultBaptismNormsApplyTo := fun p => p = true
      catechumenateAdmissionOwed := fun _ => False } := by
  simp [AdultCatechumenateByCanon851maini1, AdultCatechumenateCaseByCanon851maini1.intendingAdult,
    adultPreparation851i1, baptismPreparation851, baptism849]

example : Not (AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with admissionDueAtAssessment := True }) := by
  intro h
  exact (h ⟨rfl, rfl⟩).2.1 True.intro

example : AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with
      stagePossibleFor := fun _ _ => False
      progressionOwed := fun _ _ => False } := by
  intro _
  refine ⟨rfl, id, ?_, ?_⟩
  · intro _ _ impossible
    exact False.elim impossible
  · intro _ impossible
    exact False.elim impossible

example : Not (AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with progressionOwed := fun p stage => p = true ∧ stage = true }) := by
  intro h
  have owed := ((h ⟨rfl, rfl⟩).2.2.1 true rfl ⟨rfl, rfl⟩).1
  simp [adultPreparation851i1, baptismPreparation851, baptism849] at owed

example : Not (AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with stageDueAtAssessment := fun stage => stage = true }) := by
  intro h
  exact ((h ⟨rfl, rfl⟩).2.2.1 true rfl ⟨rfl, rfl⟩).2 rfl

example : AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with
      admissionDueAtAssessment := True
      actuallyAdmittedToCatechumenate := fun p => p = false
      stageDueAtAssessment := fun stage => stage = true
      actuallyLedThroughStage := fun p stage => p = false ∧ stage = true } := by
  intro _
  refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
  · intro _ _ possible
    exact ⟨possible, fun _ => possible⟩
  · intro _ _
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

example : Not (AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with
      actuallyLedThroughStage := fun p stage => p = false ∧ stage = true
      actualProgressionConformsToAdaptedOrderOf := fun _ _ conference => conference = false }) := by
  intro h
  have conforms := ((h ⟨rfl, rfl⟩).2.2.2 true ⟨rfl, rfl⟩).1
  simp [adultPreparation851i1] at conforms

example : Not (AdultCatechumenateByCanon851maini1
    { adultPreparation851i1 with
      actuallyLedThroughStage := fun p stage => p = false ∧ stage = true
      actualProgressionConformsToApplicableSpecialNormsOf := fun _ _ conference => conference = false }) := by
  intro h
  have conforms := ((h ⟨rfl, rfl⟩).2.2.2 true ⟨rfl, rfl⟩).2
  simp [adultPreparation851i1] at conforms

-- c851 n2: distinct infant, parent, sponsor, pastor, delegate and family.
private def infantBaptism851i2 : BaptismConferralByCanon849 where
  person := Nat
  conferral := Bool
  recipient := 0
  minister := 1
  baptism := true
  baptismGatewayToSacraments := True
  baptismNecessaryForSalvationInFactOrVoto := True
  baptismFreesFromSins := True
  baptismRegeneratesAsChildOfGod := True
  baptismConfiguresToChristByIndelibleCharacter := True
  baptismIncorporatesIntoChurch := True
  validlyConferred := fun _ _ => False
  actuallyWashWithWater := fun _ _ => False
  washingUsesTrueWater := fun _ _ => False
  conferralUsesDueVerbalForm := fun _ _ => False
  ministerIntendsToDoWhatChurchDoes := fun _ _ => False

private def infantPreparation851i2 : InfantPreparationCaseByCanon851maini2 where
  preparation := { baptismPreparation851 with conferral := infantBaptism851i2 }
  family := Bool
  pastor := (1 : Nat)
  infantBaptismRouteApplies := True
  isResponsiblePastorFor := fun (pastor recipient : Nat) => pastor = 1 ∧ recipient = 0
  isParentOf := fun (p recipient : Nat) => p = 2 ∧ recipient = 0
  willUndertakeSponsorFor := fun (p recipient : Nat) => p = 3 ∧ recipient = 0
  owesInstructionInMeaning := fun (p : Nat) => p = 2 ∨ p = 3
  owesInstructionInObligations := fun (p : Nat) => p = 2 ∨ p = 3
  instructionDueAtAssessment := fun _ => True
  properlyTaughtMeaning := fun (p : Nat) => p = 2 ∨ p = 3
  properlyTaughtObligations := fun (p : Nat) => p = 2 ∨ p = 3
  pastorOwesCareForParent := fun (pastor parent : Nat) => pastor = 1 ∧ parent = 2
  entrustedByPastorForPreparation := fun (pastor actor : Nat) => pastor = 1 ∧ actor = 4
  actualPastoralAdviceProvidedTo := fun (actor parent : Nat) => actor = 4 ∧ parent = 2
  actualCommonPrayerProvidedWith := fun (actor parent : Nat) => actor = 1 ∧ parent = 2
  pastorOwesGatheringSeveralFamilies := fun (pastor : Nat) => pastor = 1
  familyGatheringDueAtAssessment := True
  actuallyGatheredSeveralFamiliesForPreparation := fun (actor : Nat) => actor = 4
  familyConcernedInPreparation := fun _ => True
  visitingFamilyIsPossible := fun family => family = true
  familyVisitDueAtAssessment := fun _ => True
  pastorOwesFamilyVisit := fun (pastor : Nat) family => pastor = 1 ∧ family = true
  actuallyVisitedFamilyForPreparation := fun (actor : Nat) family => actor = 4 ∧ family = true

example : InfantPreparationByCanon851maini2 infantPreparation851i2 := by
  intro _
  refine ⟨?_, ⟨⟨rfl, rfl⟩, ?_, rfl, ?_, ?_⟩⟩
  · intro p relevant
    have membership : p = (2 : Nat) ∨ p = (3 : Nat) := relevant.elim (fun parent => Or.inl parent.1) (fun sponsor => Or.inr sponsor.1)
    exact ⟨membership, membership, fun _ => ⟨membership, membership⟩⟩
  · intro parent isParent
    exact ⟨⟨rfl, isParent.1⟩, fun _ =>
      ⟨⟨(4 : Nat), Or.inr ⟨rfl, rfl⟩, ⟨rfl, isParent.1⟩⟩, ⟨(1 : Nat), Or.inl rfl, ⟨rfl, isParent.1⟩⟩⟩⟩
  · intro _
    exact ⟨(4 : Nat), Or.inr ⟨rfl, rfl⟩, rfl⟩
  · intro family _ possible
    exact ⟨⟨rfl, possible⟩, fun _ => ⟨(4 : Nat), Or.inr ⟨rfl, rfl⟩, ⟨rfl, possible⟩⟩⟩

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with properlyTaughtMeaning := fun (p : Nat) => p = 2 }) := by
  intro h
  have taught := (((h True.intro).1 (3 : Nat) (Or.inr ⟨rfl, rfl⟩)).2.2 True.intro).1
  simp [infantPreparation851i2] at taught

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with properlyTaughtObligations := fun (p : Nat) => p = 3 }) := by
  intro h
  have taught := (((h True.intro).1 (2 : Nat) (Or.inl ⟨rfl, rfl⟩)).2.2 True.intro).2
  simp [infantPreparation851i2] at taught

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with pastor := (5 : Nat) }) := by
  intro h
  have pastor := (h True.intro).2.1.1
  simp [infantPreparation851i2] at pastor

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with actualPastoralAdviceProvidedTo := fun (actor parent : Nat) => actor = 5 ∧ parent = 2 }) := by
  intro h
  obtain ⟨actor, authorized, advice⟩ := (((h True.intro).2.2.1 (2 : Nat) ⟨rfl, rfl⟩).2 True.intro).1
  have wrong : actor = (5 : Nat) := advice.1
  subst actor
  simp [InfantPreparationCaseByCanon851maini2.pastorOrEntrustedByPastor, infantPreparation851i2] at authorized
  exact (by decide : (5 : Nat) ≠ 1) authorized

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with actualCommonPrayerProvidedWith := fun _ _ => False }) := by
  intro h
  obtain ⟨_, _, missing⟩ := (((h True.intro).2.2.1 (2 : Nat) ⟨rfl, rfl⟩).2 True.intro).2
  exact missing

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with actuallyGatheredSeveralFamiliesForPreparation := fun _ => False }) := by
  intro h
  obtain ⟨_, _, missing⟩ := (h True.intro).2.2.2.2.1 True.intro
  exact missing

example : Not (InfantPreparationByCanon851maini2
    { infantPreparation851i2 with actuallyVisitedFamilyForPreparation := fun _ _ => False }) := by
  intro h
  obtain ⟨_, _, missing⟩ := ((h True.intro).2.2.2.2.2 true True.intro rfl).2 True.intro
  exact missing

example : InfantPreparationByCanon851maini2
    { infantPreparation851i2 with infantBaptismRouteApplies := False, owesInstructionInMeaning := fun _ => False } := by
  simp [InfantPreparationByCanon851maini2]

example : InfantPreparationByCanon851maini2
    { infantPreparation851i2 with
      instructionDueAtAssessment := fun _ => False
      properlyTaughtMeaning := fun _ => False
      properlyTaughtObligations := fun _ => False
      actualPastoralAdviceProvidedTo := fun _ _ => False
      actualCommonPrayerProvidedWith := fun _ _ => False
      familyGatheringDueAtAssessment := False
      actuallyGatheredSeveralFamiliesForPreparation := fun _ => False
      familyVisitDueAtAssessment := fun _ => False
      actuallyVisitedFamilyForPreparation := fun _ _ => False } := by
  intro _
  refine ⟨?_, ⟨⟨rfl, rfl⟩, ?_, rfl, fun impossible => False.elim impossible, ?_⟩⟩
  · intro p relevant
    have membership : p = (2 : Nat) ∨ p = (3 : Nat) := relevant.elim (fun parent => Or.inl parent.1) (fun sponsor => Or.inr sponsor.1)
    exact ⟨membership, membership, fun impossible => False.elim impossible⟩
  · intro parent isParent
    exact ⟨⟨rfl, isParent.1⟩, fun impossible => False.elim impossible⟩
  · intro family _ possible
    exact ⟨⟨rfl, possible⟩, fun impossible => False.elim impossible⟩


-- c.852 §1: the same recipient's completed years and attained use of reason.
example (b : BaptismalDiscipline) : AdultNormsByCanon852p1
    { b with recipientCompletedYears := 7, recipientHasAttainedUseOfReason := True, adultNormsApplied := True } := by
  simp [AdultNormsByCanon852p1]

example (b : BaptismalDiscipline) : AdultNormsByCanon852p1
    { b with recipientCompletedYears := 13, recipientHasAttainedUseOfReason := True, adultNormsApplied := True } := by
  simp [AdultNormsByCanon852p1]

example (b : BaptismalDiscipline) : Not (AdultNormsByCanon852p1
    { b with recipientCompletedYears := 7, recipientHasAttainedUseOfReason := True, adultNormsApplied := False }) := by
  simp [AdultNormsByCanon852p1, BaptismalDiscipline.adultRecipient]

example (b : BaptismalDiscipline) : Not (AdultNormsByCanon852p1
    { b with recipientCompletedYears := 12, recipientHasAttainedUseOfReason := True, adultNormsApplied := False }) := by
  simp [AdultNormsByCanon852p1, BaptismalDiscipline.adultRecipient]

example (b : BaptismalDiscipline) : AdultNormsByCanon852p1
    { b with recipientCompletedYears := 6, recipientHasAttainedUseOfReason := True, adultNormsApplied := False } := by
  simp [AdultNormsByCanon852p1, BaptismalDiscipline.adultRecipient]

example (b : BaptismalDiscipline) : AdultNormsByCanon852p1
    { b with recipientCompletedYears := 7, recipientHasAttainedUseOfReason := False, adultNormsApplied := False } := by
  simp [AdultNormsByCanon852p1, BaptismalDiscipline.adultRecipient]

example (b : BaptismalDiscipline) : AdultNormsByCanon852p1
    { b with recipientCompletedYears := 40, recipientHasAttainedUseOfReason := False, adultNormsApplied := False } := by
  simp [AdultNormsByCanon852p1, BaptismalDiscipline.adultRecipient]

example (b : BaptismalDiscipline) (h : AdultNormsByCanon852p1 b)
    (pastInfancy : 7 ≤ b.recipientCompletedYears) (reason : b.recipientHasAttainedUseOfReason) :
    b.adultNormsApplied := canon852p1_adult_baptism_norms_apply_after_infancy_and_rational_use b h ⟨pastInfancy, reason⟩


-- c.852 p2: the supplied juridical non-sui-compos finding determines the
-- infant assimilation for baptism at any age; no inference from age alone.
example (b : BaptismalDiscipline) : IncapableAssimilationByCanon852p2
    { b with recipientCompletedYears := 40, notSuiCompos := True, treatedAsInfantForBaptism := True } := by
  simp [IncapableAssimilationByCanon852p2]

example (b : BaptismalDiscipline) : Not (IncapableAssimilationByCanon852p2
    { b with recipientCompletedYears := 40, notSuiCompos := True, treatedAsInfantForBaptism := False }) := by
  simp [IncapableAssimilationByCanon852p2]

example (b : BaptismalDiscipline) : IncapableAssimilationByCanon852p2
    { b with recipientCompletedYears := 7, notSuiCompos := True, treatedAsInfantForBaptism := True } := by
  simp [IncapableAssimilationByCanon852p2]

example (b : BaptismalDiscipline) : IncapableAssimilationByCanon852p2
    { b with recipientCompletedYears := 40, notSuiCompos := False, treatedAsInfantForBaptism := False } := by
  simp [IncapableAssimilationByCanon852p2]

example (b : BaptismalDiscipline) : IncapableAssimilationByCanon852p2
    { b with recipientCompletedYears := 40, recipientHasAttainedUseOfReason := False, notSuiCompos := False, treatedAsInfantForBaptism := False } := by
  simp [IncapableAssimilationByCanon852p2]

example (b : BaptismalDiscipline) (h : IncapableAssimilationByCanon852p2 b)
    (reviewedNonSuiCompos : b.notSuiCompos) : b.treatedAsInfantForBaptism :=
  canon852p2_not_sui_compos_person_is_assimilated_to_infant_for_baptism b h reviewedNonSuiCompos


-- c.853: the actual/designated water, reviewed necessity, and governing books.
private def baptismalWater853 : BaptismalWaterCaseByCanon853 where
  conferral := baptism849
  water := Bool
  necessityInConferral := fun _ _ => False
  waterDesignatedForBaptism := fun e p w => e = true /\ p = false /\ w = true
  waterActuallyUsedForBaptism := fun e p w => e = true /\ p = false /\ w = true
  owesBlessingAccordingToLiturgicalBooks := fun e p w => e = true /\ p = false /\ w = true
  waterBlessed := fun w => w = true
  blessingConformsToApplicableLiturgicalBooks := fun e p w => e = true /\ p = false /\ w = true

example : BaptismalWaterByCanon853 baptismalWater853 := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with waterBlessed := fun _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with waterBlessed := fun w => w = false }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with blessingConformsToApplicableLiturgicalBooks := fun _ _ _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with blessingConformsToApplicableLiturgicalBooks := fun e _ _ => e = false }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with owesBlessingAccordingToLiturgicalBooks := fun _ _ _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : BaptismalWaterByCanon853
    { baptismalWater853 with necessityInConferral := fun e p => e = true /\ p = false,
                             waterBlessed := fun _ => False,
                             blessingConformsToApplicableLiturgicalBooks := fun _ _ _ => False,
                             owesBlessingAccordingToLiturgicalBooks := fun _ _ _ => False } := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with necessityInConferral := fun e _ => e = false,
                             waterBlessed := fun _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : BaptismalWaterByCanon853
    { baptismalWater853 with conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False, validlyConferred := fun _ _ => False },
                             waterActuallyUsedForBaptism := fun _ _ _ => False,
                             waterBlessed := fun _ => False } := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False, validlyConferred := fun _ _ => False },
                             waterActuallyUsedForBaptism := fun _ _ _ => False,
                             owesBlessingAccordingToLiturgicalBooks := fun _ _ _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with waterDesignatedForBaptism := fun _ _ _ => False,
                             waterBlessed := fun _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]

example : Not (BaptismalWaterByCanon853
    { baptismalWater853 with waterActuallyUsedForBaptism := fun _ _ _ => False }) := by
  simp [BaptismalWaterByCanon853, BaptismalWaterCaseByCanon853.coherentActualWater, baptismalWater853, baptism849]


-- c.854: either source method in the same baptism and every applicable
-- prescript of the actual competent conference.
private def baptismMode854 : BaptismModeCaseByCanon854 where
  conferral := baptism849
  conference := Bool
  prescript := Bool
  competentConference := true
  celebrationIntended := True
  actualAdministrationAttempted := True
  owesImmersionOrPouring := True
  actualImmersion := fun e p => e = true /\ p = false
  actualPouring := fun _ _ => False
  applicableModePrescript := fun c e p _ => c = true /\ e = true /\ p = false
  owesObservanceOfModePrescript := fun c e p _ => c = true /\ e = true /\ p = false
  actualObservanceOfModePrescript := fun c e p _ => c = true /\ e = true /\ p = false

example : BaptismalModeByCanon854 baptismMode854 := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : BaptismalModeByCanon854
    { baptismMode854 with actualImmersion := fun _ _ => False,
                          actualPouring := fun e p => e = true /\ p = false } := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : BaptismalModeByCanon854
    { baptismMode854 with actualPouring := fun e p => e = true /\ p = false } := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with actualImmersion := fun _ _ => False }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with actualImmersion := fun e p => e = true /\ p = true }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with actualObservanceOfModePrescript := fun _ _ _ (q : Bool) => q = false }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with actualObservanceOfModePrescript := fun c _ _ _ => c = false }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with owesObservanceOfModePrescript := fun _ _ _ _ => False }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with owesImmersionOrPouring := False }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

private def baptismModeIntended854 : BaptismModeCaseByCanon854 :=
  { baptismMode854 with conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False, validlyConferred := fun _ _ => False },
                        actualAdministrationAttempted := False,
                        actualImmersion := fun _ _ => False,
                        actualObservanceOfModePrescript := fun _ _ _ _ => False }

example : BaptismalModeByCanon854 baptismModeIntended854 := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismModeIntended854, baptismMode854, baptism849]

example : BaptismalModeByCanon854
    { baptismModeIntended854 with celebrationIntended := False, owesImmersionOrPouring := False,
                                  owesObservanceOfModePrescript := fun _ _ _ _ => False } := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismModeIntended854, baptismMode854, baptism849]

example : Not (BaptismalModeByCanon854
    { baptismMode854 with celebrationIntended := False, actualAdministrationAttempted := False,
                          actualImmersion := fun _ _ => False }) := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]

example : BaptismalModeByCanon854
    { baptismMode854 with applicableModePrescript := fun _ _ _ _ => False,
                          owesObservanceOfModePrescript := fun _ _ _ _ => False,
                          actualObservanceOfModePrescript := fun _ _ _ _ => False } := by
  simp [BaptismalModeByCanon854, BaptismModeCaseByCanon854.actualBaptismModeRelevant, baptismMode854, baptism849]


-- c.855: actual parent, actual sponsor and pastor each owe care against
-- an alien name; the outcome is separate from their actual due care.
private def baptismName855 : BaptismalNameCaseByCanon855 where
  conferral := infantBaptism851i2
  name := Bool
  pastor := (1 : Nat)
  namingInBaptismRelevant := True
  isParentOfCandidate := fun (a p : Nat) => a = 2 /\ p = 0
  isSponsorForCandidate := fun (a p : Nat) e => a = 3 /\ p = 0 /\ e = true
  owesCareToAvoidAlienName := fun (a p : Nat) e => (a = 2 /\ p = 0) \/ (a = 3 /\ p = 0 /\ e = true) \/ a = 1
  careDueAtAssessment := fun _ => True
  actualDueCareProvided := fun (a p : Nat) e => (a = 2 /\ p = 0) \/ (a = 3 /\ p = 0 /\ e = true) \/ a = 1
  nameActuallyGiven := fun e (p : Nat) n => e = true /\ p = 0 /\ n = false
  alienToChristianSensibility := fun n => n = true

example : BaptismalNameByCanon855 baptismName855 := by
  intro _ actor responsible
  exact And.intro responsible (fun _ => responsible)

example : BaptismalNameOutcomeByCanon855 baptismName855 := by
  simp [BaptismalNameOutcomeByCanon855, baptismName855, infantBaptism851i2]

example : Not (BaptismalNameByCanon855
    { baptismName855 with owesCareToAvoidAlienName := fun (a : Nat) _ _ => a = 3 \/ a = 1 }) := by
  intro h
  have missing := (h (Or.inl True.intro) (2 : Nat) (Or.inl (And.intro rfl rfl))).1
  simp at missing

example : Not (BaptismalNameByCanon855
    { baptismName855 with owesCareToAvoidAlienName := fun (a : Nat) _ _ => a = 2 \/ a = 1 }) := by
  intro h
  have missing := (h (Or.inl True.intro) (3 : Nat) (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl))))).1
  simp at missing

example : Not (BaptismalNameByCanon855
    { baptismName855 with owesCareToAvoidAlienName := fun (a : Nat) _ _ => a = 2 \/ a = 3 }) := by
  intro h
  have missing := (h (Or.inl True.intro) (1 : Nat) (Or.inr (Or.inr rfl))).1
  simp at missing

example : Not (BaptismalNameByCanon855
    { baptismName855 with actualDueCareProvided := fun (a : Nat) _ _ => a = 2 \/ a = 1 }) := by
  intro h
  have missing := (h (Or.inl True.intro) (3 : Nat) (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl))))).2 True.intro
  simp at missing

example : BaptismalNameByCanon855
    { baptismName855 with careDueAtAssessment := fun _ => False, actualDueCareProvided := fun _ _ _ => False } := by
  intro _ actor responsible
  exact And.intro responsible (fun impossible => False.elim impossible)

example : Not (BaptismalNameOutcomeByCanon855
    { baptismName855 with nameActuallyGiven := fun e (p : Nat) n => e = true /\ p = 0 /\ n = true }) := by
  simp [BaptismalNameOutcomeByCanon855, baptismName855, infantBaptism851i2]

example : BaptismalNameByCanon855
    { baptismName855 with nameActuallyGiven := fun e (p : Nat) n => e = true /\ p = 0 /\ n = true } := by
  intro _ actor responsible
  exact And.intro responsible (fun _ => responsible)

example : BaptismalNameOutcomeByCanon855
    { baptismName855 with nameActuallyGiven := fun e (p : Nat) n => e = false /\ p = 0 /\ n = true } := by
  simp [BaptismalNameOutcomeByCanon855, baptismName855, infantBaptism851i2]

example : Not (BaptismalNameByCanon855
    { baptismName855 with namingInBaptismRelevant := False, owesCareToAvoidAlienName := fun _ _ _ => False }) := by
  intro h
  exact (h (Or.inr (Exists.intro false (And.intro rfl (And.intro rfl rfl)))) (1 : Nat) (Or.inr (Or.inr rfl))).1

example : BaptismalNameByCanon855
    { baptismName855 with namingInBaptismRelevant := False, nameActuallyGiven := fun _ _ _ => False,
                          owesCareToAvoidAlienName := fun _ _ _ => False } := by
  simp [BaptismalNameByCanon855]


-- c.856: the day permission includes weekdays; recommendations are not
-- scheduling conditions. Here true denotes Sunday and false another day.
private def baptismDay856 : BaptismalDayCaseByCanon856 where
  day := Bool
  permittedAsFarAsDayCriterion := fun _ => True
  ordinarySundayCelebrationRecommended := True
  easterVigilCelebrationPossible := True
  easterVigilCelebrationRecommended := True

example : BaptismalDayByCanon856 baptismDay856 := by
  simp [BaptismalDayByCanon856, baptismDay856]

example : baptismDay856.permittedAsFarAsDayCriterion false :=
  canon856_any_day_permitted_as_far_as_day_criterion baptismDay856 (by
    simp [BaptismalDayByCanon856, baptismDay856]) false

example : Not (BaptismalDayByCanon856
    { baptismDay856 with permittedAsFarAsDayCriterion := fun (d : Bool) => d = true }) := by
  simp [BaptismalDayByCanon856, baptismDay856]

example : Not (BaptismalDayByCanon856
    { baptismDay856 with ordinarySundayCelebrationRecommended := False }) := by
  simp [BaptismalDayByCanon856, baptismDay856]

example : Not (BaptismalDayByCanon856
    { baptismDay856 with easterVigilCelebrationRecommended := False }) := by
  simp [BaptismalDayByCanon856, baptismDay856]

example : BaptismalDayByCanon856
    { baptismDay856 with easterVigilCelebrationPossible := False,
                         easterVigilCelebrationRecommended := False } := by
  simp [BaptismalDayByCanon856, baptismDay856]

example : BaptismalDayByCanon856
    { baptismDay856 with easterVigilCelebrationPossible := False } := by
  simp [BaptismalDayByCanon856, baptismDay856]

example : Not (BaptismalDayByCanon856
    { baptismDay856 with ordinarySundayCelebrationRecommended := False,
                         easterVigilCelebrationPossible := False }) := by
  simp [BaptismalDayByCanon856, baptismDay856]


-- c.857 p1: proper-place category outside necessity, separate from the
-- authorization of particular sites and other source-specific alternatives.
private def baptismPlace857p1 : BaptismalPlaceCaseByCanon857p1 where
  conferral := baptism849
  place := Nat
  celebrationPlace := (1 : Nat)
  necessityInConferral := fun _ _ => False
  isChurch := fun (p : Nat) => p = 1
  isOratory := fun (p : Nat) => p = 2
  isProperPlaceCategoryByCanon857p1 := fun (p : Nat) => p = 1 \/ p = 2

example : BaptismalPlaceByCanon857p1 baptismPlace857p1 := by
  simp [BaptismalPlaceByCanon857p1, baptismPlace857p1]

example : baptismPlace857p1.isProperPlaceCategoryByCanon857p1 (2 : Nat) :=
  (canon857p1_proper_baptism_place_is_church_or_oratory_except_necessity baptismPlace857p1
    (by simp [BaptismalPlaceByCanon857p1, baptismPlace857p1]) (fun impossible => impossible) (2 : Nat)).mpr (Or.inr rfl)

example : baptismPlace857p1.isProperPlaceCategoryByCanon857p1 baptismPlace857p1.celebrationPlace :=
  Or.inl rfl

example : Not (BaptismalPlaceByCanon857p1
    { baptismPlace857p1 with isProperPlaceCategoryByCanon857p1 := fun (p : Nat) => p = 1 }) := by
  intro h
  have wrong := (h (fun impossible => impossible) (2 : Nat)).mpr (Or.inr rfl)
  simp at wrong

example : Not (BaptismalPlaceByCanon857p1
    { baptismPlace857p1 with isProperPlaceCategoryByCanon857p1 := fun _ => True }) := by
  intro h
  have wrong := (h (fun impossible => impossible) (3 : Nat)).mp True.intro
  simp [baptismPlace857p1] at wrong

example : BaptismalPlaceByCanon857p1
    { baptismPlace857p1 with necessityInConferral := fun e p => e = true /\ p = false,
                             isProperPlaceCategoryByCanon857p1 := fun _ => True } := by
  simp [BaptismalPlaceByCanon857p1, baptismPlace857p1, baptism849]

example : Not (BaptismalPlaceByCanon857p1
    { baptismPlace857p1 with necessityInConferral := fun e _ => e = false,
                             isProperPlaceCategoryByCanon857p1 := fun _ => True }) := by
  intro h
  have wrong := (h (by simp [baptismPlace857p1, baptism849]) (3 : Nat)).mp True.intro
  simp [baptismPlace857p1] at wrong

example : BaptismalPlaceByCanon857p1 { baptismPlace857p1 with celebrationPlace := (3 : Nat) } := by
  simp [BaptismalPlaceByCanon857p1, baptismPlace857p1]

example : Not (baptismPlace857p1.isProperPlaceCategoryByCanon857p1 (3 : Nat)) := by
  simp [baptismPlace857p1]


-- c.857 p2: positive reviewed adult/infant classification, c.852 p2
-- assimilation, different own/parental parish and same-place just cause.
private def baptismParish857p2 (d : BaptismalDiscipline) : BaptismalParishCaseByCanon857p2 where
  discipline := d
  site := baptismPlace857p1
  ownParishChurchOf := fun p (site : Nat) => p = false /\ site = 1
  parentsProperParishChurchOf := fun p (site : Nat) => p = false /\ site = 2
  justCauseSuggestsDifferentPlace := fun _ _ _ => False

private def adultParish857p2 (d : BaptismalDiscipline) : BaptismalParishCaseByCanon857p2 :=
  baptismParish857p2 { d with recipientCompletedYears := 7, recipientHasAttainedUseOfReason := True, notSuiCompos := False }

private def infantParish857p2 (d : BaptismalDiscipline) : BaptismalParishCaseByCanon857p2 :=
  { baptismParish857p2 { d with recipientCompletedYears := 6, recipientHasAttainedUseOfReason := True, notSuiCompos := False } with
    site := { baptismPlace857p1 with celebrationPlace := (2 : Nat) } }

private def assimilatedParish857p2 (d : BaptismalDiscipline) : BaptismalParishCaseByCanon857p2 :=
  { baptismParish857p2 { d with recipientCompletedYears := 40, recipientHasAttainedUseOfReason := True, notSuiCompos := True } with
    site := { baptismPlace857p1 with celebrationPlace := (2 : Nat) } }

example (d : BaptismalDiscipline) : BaptismalParishByCanon857p2 (adultParish857p2 d) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (BaptismalParishByCanon857p2
    { adultParish857p2 d with site := { baptismPlace857p1 with celebrationPlace := (2 : Nat) } }) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : BaptismalParishByCanon857p2
    { adultParish857p2 d with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat) }, justCauseSuggestsDifferentPlace := fun e p (site : Nat) => e = true /\ p = false /\ site = 3 } := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (BaptismalParishByCanon857p2
    { adultParish857p2 d with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat) }, justCauseSuggestsDifferentPlace := fun _ _ (site : Nat) => site = 2 }) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : BaptismalParishByCanon857p2 (infantParish857p2 d) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, infantParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (BaptismalParishByCanon857p2
    { infantParish857p2 d with site := baptismPlace857p1 }) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, infantParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : BaptismalParishByCanon857p2 (assimilatedParish857p2 d) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, assimilatedParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (BaptismalParishByCanon857p2
    { assimilatedParish857p2 d with site := baptismPlace857p1 }) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, assimilatedParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (BaptismalParishByCanon857p2
    { adultParish857p2 d with discipline := { d with recipientCompletedYears := 8,
                                                     recipientHasAttainedUseOfReason := False, notSuiCompos := False } }) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : BaptismalParishByCanon857p2
    { infantParish857p2 d with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat) }, justCauseSuggestsDifferentPlace := fun e p (site : Nat) => e = true /\ p = false /\ site = 3 } := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, infantParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (BaptismalParishByCanon857p2
    { infantParish857p2 d with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat) }, justCauseSuggestsDifferentPlace := fun _ p _ => p = true }) := by
  simp [BaptismalParishByCanon857p2, BaptismalDiscipline.adultRouteForBaptism, BaptismalDiscipline.infantRouteForBaptism,
    BaptismalDiscipline.adultRecipient, infantParish857p2, baptismParish857p2, baptismPlace857p1, baptism849]

example (d : BaptismalDiscipline) : Not (d.adultRouteForBaptism /\ d.infantRouteForBaptism) :=
  canon857p2_reviewed_baptism_routes_are_disjoint d


-- c.858 p1: two parish churches; two other churches with acquired rights,
-- even without present fonts; another church merely possessing a font.
private def parishFont858p1 : ParishFontCaseByCanon858p1 where
  church := Nat
  font := Nat
  right := Bool
  isParishChurch := fun (c : Nat) => c = 1 \/ c = 2
  owesBaptismalFont := fun (c : Nat) => c = 1 \/ c = 2
  hasBaptismalFont := fun (c f : Nat) => ((c = 1 \/ c = 2) \/ c = 4) /\ f = c
  cumulativeFontRightAlreadyAcquiredByOtherChurch := fun (c : Nat) (r : Bool) => (c = 3 /\ r = false) \/ (c = 5 /\ r = true)
  acquiredCumulativeFontRightPreserved := fun (c : Nat) (r : Bool) => (c = 3 /\ r = false) \/ (c = 5 /\ r = true)

example : ParishFontByCanon858p1 parishFont858p1 := by
  constructor
  · intro c parish
    exact And.intro parish (Exists.intro c (And.intro (Or.inl parish) rfl))
  · intro c r acquired
    exact acquired

example : Not (ParishFontByCanon858p1
    { parishFont858p1 with hasBaptismalFont := fun (c f : Nat) => c = 1 /\ f = 1 }) := by
  intro h
  rcases (h.1 (2 : Nat) (Or.inr rfl)).2 with ⟨f, missing⟩
  simp at missing

example : Not (ParishFontByCanon858p1
    { parishFont858p1 with owesBaptismalFont := fun (c : Nat) => c = 1 }) := by
  intro h
  have missing := (h.1 (2 : Nat) (Or.inr rfl)).1
  simp at missing

example : Not (ParishFontByCanon858p1
    { parishFont858p1 with acquiredCumulativeFontRightPreserved := fun (c : Nat) (r : Bool) => c = 3 /\ r = false }) := by
  intro h
  have missing := h.2 (5 : Nat) true (Or.inr (And.intro rfl rfl))
  simp at missing

example : Not (ParishFontByCanon858p1
    { parishFont858p1 with acquiredCumulativeFontRightPreserved := fun (c : Nat) (r : Bool) => c = 5 /\ r = true }) := by
  intro h
  have missing := h.2 (3 : Nat) false (Or.inl (And.intro rfl rfl))
  simp at missing

example : ParishFontByCanon858p1
    { parishFont858p1 with cumulativeFontRightAlreadyAcquiredByOtherChurch := fun _ _ => False,
                           acquiredCumulativeFontRightPreserved := fun _ _ => False } := by
  constructor
  · intro c parish
    exact And.intro parish (Exists.intro c (And.intro (Or.inl parish) rfl))
  · intro c r impossible
    exact False.elim impossible

example : ParishFontByCanon858p1
    { parishFont858p1 with isParishChurch := fun _ => False, owesBaptismalFont := fun _ => False,
                           hasBaptismalFont := fun _ _ => False } := by
  constructor
  · intro c impossible
    exact False.elim impossible
  · intro c r acquired
    exact acquired

example : Not (ParishFontByCanon858p1
    { parishFont858p1 with isParishChurch := fun _ => False, hasBaptismalFont := fun _ _ => False,
                           acquiredCumulativeFontRightPreserved := fun _ _ => False }) := by
  intro h
  exact h.2 (3 : Nat) false (Or.inl (And.intro rfl rfl))

example : Not (ParishFontByCanon858p1
    { parishFont858p1 with acquiredCumulativeFontRightPreserved := fun (c : Nat) (r : Bool) => (c = 3 /\ r = true) \/ (c = 5 /\ r = false) }) := by
  intro h
  have wrongRight := h.2 (3 : Nat) false (Or.inl (And.intro rfl rfl))
  simp at wrongRight


-- c.858 p2: the reviewed ordinary, pastor, parish, additional site and
-- prior hearing on the same decision; faculty does not require exercise.
private def additionalFont858p2 : AdditionalFontCaseByCanon858p2 where
  person := Nat
  parish := Bool
  site := Nat
  decisionActor := (1 : Nat)
  localPastor := (2 : Nat)
  affectedParish := true
  parishChurch := (1 : Nat)
  additionalSite := (2 : Nat)
  decisionTime := 2
  isLocalOrdinaryFor := fun (a : Nat) p => a = 1 /\ p = true
  isLocalPastorFor := fun (a : Nat) p => a = 2 /\ p = true
  isParishChurchOf := fun (s : Nat) p => s = 1 /\ p = true
  isChurch := fun (s : Nat) => s = 1 \/ s = 2
  isOratory := fun (s : Nat) => s = 3
  withinParishBoundaries := fun (s : Nat) p => (s = 1 \/ s = 2 \/ s = 3) /\ p = true
  forConvenienceOfFaithful := fun (a : Nat) p (s : Nat) => a = 1 /\ p = true /\ (s = 2 \/ s = 3)
  heardPastorForThisSite := fun (a q : Nat) p (s : Nat) t => a = 1 /\ q = 2 /\ p = true /\ (s = 2 \/ s = 3) /\ t = 1
  facultyToPermitFontByThisCanon := True
  facultyToOrderFontByThisCanon := True
  actuallyPermitsFontUnderThisCanon := True
  actuallyOrdersFontUnderThisCanon := False

example : AdditionalFontByCanon858p2 additionalFont858p2 := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : AdditionalFontByCanon858p2
    { additionalFont858p2 with actuallyPermitsFontUnderThisCanon := False, actuallyOrdersFontUnderThisCanon := True } := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : AdditionalFontByCanon858p2
    { additionalFont858p2 with actuallyPermitsFontUnderThisCanon := False } := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : AdditionalFontByCanon858p2
    { additionalFont858p2 with additionalSite := (3 : Nat) } := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with facultyToPermitFontByThisCanon := False }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with facultyToOrderFontByThisCanon := False }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with decisionActor := (3 : Nat) }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ (q : Nat) _ _ t => q = 3 /\ t = 1 }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ _ _ (s : Nat) t => s = 3 /\ t = 1 }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ _ _ _ t => t = 2 }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ _ _ _ t => t = 3 }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with forConvenienceOfFaithful := fun _ _ _ => False }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with withinParishBoundaries := fun _ _ => False }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with additionalSite := (1 : Nat) }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with isChurch := fun _ => False, isOratory := fun _ => False }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ _ _ _ _ => False,
                               facultyToPermitFontByThisCanon := False, facultyToOrderFontByThisCanon := False,
                               actuallyPermitsFontUnderThisCanon := False } := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ _ _ _ _ => False,
                               actuallyPermitsFontUnderThisCanon := False }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]

example : Not (AdditionalFontByCanon858p2
    { additionalFont858p2 with heardPastorForThisSite := fun _ _ _ _ _ => False,
                               facultyToPermitFontByThisCanon := False, facultyToOrderFontByThisCanon := False,
                               actuallyPermitsFontUnderThisCanon := False, actuallyOrdersFontUnderThisCanon := True }) := by
  simp [AdditionalFontByCanon858p2, AdditionalFontCaseByCanon858p2.facultyConditions, additionalFont858p2]


-- c859: parish reference 1 and qualifying additional reference 4; both
-- inaccessible. Nearer oratory 2 and fitting other site 3 are alternatives.
private def baptismAccess859 (actualSite : Nat) : BaptismAccessCaseByCanon859 where
  site := { baptismPlace857p1 with celebrationPlace := actualSite }
  parishChurchReferenceFor := fun p (s : Nat) => p = false /\ s = 1
  qualifyingCanon858p2ReferenceFor := fun p (s : Nat) => p = false /\ s = 4
  distanceCausesGraveAccessInconvenience := fun p _ => p = false
  otherCircumstancesCauseGraveAccessInconvenience := fun _ _ => False
  canGoWithoutGraveInconvenience := fun _ _ => False
  canBeBroughtWithoutGraveInconvenience := fun _ _ => False
  nearerThanReference := fun (s ref : Nat) => s = 2 /\ ref = 1
  fittingOtherLocationFor := fun p (s : Nat) => p = false /\ s = 3
  owesBaptismAtQualifyingAlternative := True
  alternativeBaptismDueAtAssessment := True
  actualBaptismAdministrationAttempted := True
  actualBaptismAdministrationPerformed := True
  permittedByThisLocationRule := fun (s : Nat) => s = 2 \/ s = 3

private theorem accessTrigger859 (s : Nat) : (baptismAccess859 s).graveAccessTrigger := by
  constructor
  · exact Exists.intro (1 : Nat) (Or.inl (And.intro rfl rfl))
  · intro p reference
    simp [baptismAccess859, baptismPlace857p1, baptism849]

private theorem alternative859 (s p : Nat) : Iff ((baptismAccess859 s).qualifyingAlternative p) (p = 2 \/ p = 3) := by
  constructor
  · intro h
    rcases h.2 with nearer | fitting
    · rcases nearer.2 with ⟨ref, _, nearerThan⟩
      exact Or.inl nearerThan.1
    · exact Or.inr fitting.2
  · intro h
    rcases h with rfl | rfl
    · refine ⟨?_, Or.inl ⟨Or.inr rfl, Exists.intro (1 : Nat) ⟨Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩⟩
      simp [BaptismAccessCaseByCanon859.ordinaryReference, baptismAccess859, baptismPlace857p1, baptism849]
    · refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
      simp [BaptismAccessCaseByCanon859.ordinaryReference, baptismAccess859, baptismPlace857p1, baptism849]

private theorem correctAccess859 (s : Nat) (valid : s = 2 \/ s = 3) : InconvenientDistanceByCanon859 (baptismAccess859 s) := by
  constructor
  · intro _
    exact ⟨True.intro, fun _ => True.intro, fun _ => (alternative859 s s).mpr valid⟩
  · intro p
    exact ⟨fun permitted => ⟨accessTrigger859 s, (alternative859 s p).mpr permitted⟩,
      fun required => (alternative859 s p).mp required.2⟩

example : InconvenientDistanceByCanon859 (baptismAccess859 2) := correctAccess859 2 (Or.inl rfl)

example : InconvenientDistanceByCanon859 (baptismAccess859 3) := correctAccess859 3 (Or.inr rfl)

example : Not (InconvenientDistanceByCanon859 { baptismAccess859 2 with owesBaptismAtQualifyingAlternative := False }) := by
  intro h
  exact (h.1 (accessTrigger859 2)).1

example : Not (InconvenientDistanceByCanon859 { baptismAccess859 2 with actualBaptismAdministrationPerformed := False }) := by
  intro h
  exact (h.1 (accessTrigger859 2)).2.1 True.intro

example : InconvenientDistanceByCanon859
    { baptismAccess859 2 with site := { baptismPlace857p1 with celebrationPlace := (2 : Nat), conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False, validlyConferred := fun _ _ => False } }, alternativeBaptismDueAtAssessment := False, actualBaptismAdministrationAttempted := False, actualBaptismAdministrationPerformed := False } := by
  constructor
  · intro _
    exact ⟨True.intro, fun impossible => False.elim impossible, fun impossible => impossible.elim False.elim (fun h => h.elim False.elim False.elim)⟩
  · exact (correctAccess859 2 (Or.inl rfl)).2

example : Not (InconvenientDistanceByCanon859 (baptismAccess859 1)) := by
  intro h
  have bad := (h.1 (accessTrigger859 1)).2.2 (Or.inl True.intro)
  exact bad.1 (Or.inl ⟨rfl, rfl⟩)

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with canGoWithoutGraveInconvenience := fun _ (s : Nat) => s = 4 }) := by
  intro h
  have trigger := ((h.2 (2 : Nat)).mp (Or.inl rfl)).1
  exact (trigger.2 (4 : Nat) (Or.inr ⟨rfl, rfl⟩)).2.1 rfl

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with canBeBroughtWithoutGraveInconvenience := fun _ (s : Nat) => s = 1 }) := by
  intro h
  have trigger := ((h.2 (2 : Nat)).mp (Or.inl rfl)).1
  exact (trigger.2 (1 : Nat) (Or.inl ⟨rfl, rfl⟩)).2.2 rfl

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with parishChurchReferenceFor := fun _ _ => False,
                              qualifyingCanon858p2ReferenceFor := fun _ _ => False }) := by
  intro h
  rcases ((h.2 (2 : Nat)).mp (Or.inl rfl)).1.1 with ⟨p, reference⟩
  exact reference.elim False.elim False.elim

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with distanceCausesGraveAccessInconvenience := fun _ _ => False }) := by
  intro h
  have trigger := ((h.2 (2 : Nat)).mp (Or.inl rfl)).1
  exact (trigger.2 (1 : Nat) (Or.inl ⟨rfl, rfl⟩)).1.elim False.elim False.elim

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with permittedByThisLocationRule := fun _ => False }) := by
  intro h
  exact (h.2 (2 : Nat)).mpr ⟨accessTrigger859 2, (alternative859 2 2).mpr (Or.inl rfl)⟩

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with nearerThanReference := fun (s r : Nat) => s = 2 /\ r = 5 }) := by
  intro h
  have bad := ((h.2 (2 : Nat)).mp (Or.inl rfl)).2
  rcases bad.2 with nearer | fitting
  · rcases nearer.2 with ⟨ref, reference, closer⟩
    have same : ref = (5 : Nat) := closer.2
    subst ref
    simp [BaptismAccessCaseByCanon859.ordinaryReference, baptismAccess859, baptismPlace857p1, baptism849] at reference
  · simp [baptismAccess859, baptismPlace857p1, baptism849] at fitting

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 2 with permittedByThisLocationRule := fun _ => True }) := by
  intro h
  have bad := ((h.2 (1 : Nat)).mp True.intro).2
  exact bad.1 (Or.inl ⟨rfl, rfl⟩)

example : ({ baptismAccess859 2 with distanceCausesGraveAccessInconvenience := fun _ _ => False, otherCircumstancesCauseGraveAccessInconvenience := fun p _ => p = false } : BaptismAccessCaseByCanon859).graveAccessTrigger := by
  constructor
  · exact Exists.intro (1 : Nat) (Or.inl (And.intro rfl rfl))
  · intro p reference
    simp [baptismAccess859, baptismPlace857p1, baptism849]

example : ({ baptismAccess859 2 with canGoWithoutGraveInconvenience := fun p _ => p = true } : BaptismAccessCaseByCanon859).graveAccessTrigger := by
  constructor
  · exact Exists.intro (1 : Nat) (Or.inl (And.intro rfl rfl))
  · intro p reference
    simp [baptismAccess859, baptismPlace857p1, baptism849]

example : Not (InconvenientDistanceByCanon859
    { baptismAccess859 1 with actualBaptismAdministrationAttempted := False, actualBaptismAdministrationPerformed := False, alternativeBaptismDueAtAssessment := False }) := by
  intro h
  have bad := (h.1 (accessTrigger859 1)).2.2 (Or.inr (Or.inr (And.intro rfl rfl)))
  exact bad.1 (Or.inl (And.intro rfl rfl))


-- c860 p1: actual private house; source necessity exception OR operative
-- prior same-case permission of the local ordinary for grave cause.
private def homeBaptism860p1 : PrivateHomeBaptismCaseByCanon860p1 where
  site := { baptismPlace857p1 with celebrationPlace := (3 : Nat) }
  administrationTime := 2
  actualAdministrationAttempted := True
  actualAdministrationPerformed := True
  isPrivateHouse := fun (s : Nat) => s = 3
  localOrdinaryAtGrantForPlace := fun ordinary (s : Nat) _ => ordinary = true /\ s = 3
  actuallyIssuedApplicablePermission := fun ordinary event recipient (s : Nat) t =>
    ordinary = true /\ event = true /\ recipient = false /\ s = 3 /\ t = 1
  graveCauseForThisPermission := fun ordinary event recipient (s : Nat) t =>
    ordinary = true /\ event = true /\ recipient = false /\ s = 3 /\ t = 1

example : PrivateHomeBaptismByCanon860p1 homeBaptism860p1 := by
  intro _
  exact Or.inr (Exists.intro true (Exists.intro (1 : Nat) ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩))

example : PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat), necessityInConferral := fun e p => e = true /\ p = false }, actuallyIssuedApplicablePermission := fun _ _ _ _ _ => False } := by
  intro _
  exact Or.inl ⟨rfl, rfl⟩

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun _ _ _ _ _ => False }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with graveCauseForThisPermission := fun _ _ _ _ _ => False }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun ordinary _ _ _ _ => ordinary = false }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun _ _ _ (s : Nat) _ => s = 4 }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun _ _ p _ _ => p = true }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun _ e _ _ _ => e = false }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun _ _ _ _ t => t = 2,
                              graveCauseForThisPermission := fun _ _ _ _ t => t = 2 }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actuallyIssuedApplicablePermission := fun _ _ _ _ t => t = 3,
                              graveCauseForThisPermission := fun _ _ _ _ t => t = 3 }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with graveCauseForThisPermission := fun _ _ _ _ t => t = 0 }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat), necessityInConferral := fun e _ => e = false }, actuallyIssuedApplicablePermission := fun _ _ _ _ _ => False }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat), conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False, validlyConferred := fun _ _ => False } }, actualAdministrationAttempted := False, actualAdministrationPerformed := False, actuallyIssuedApplicablePermission := fun _ _ _ _ _ => False } := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : Not (PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with actualAdministrationAttempted := False, actualAdministrationPerformed := False,
                              actuallyIssuedApplicablePermission := fun _ _ _ _ _ => False }) := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]

example : PrivateHomeBaptismByCanon860p1
    { homeBaptism860p1 with site := baptismPlace857p1, actuallyIssuedApplicablePermission := fun _ _ _ _ _ => False } := by
  simp [PrivateHomeBaptismByCanon860p1, PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration,
    PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission, homeBaptism860p1, baptismPlace857p1, baptism849]


-- c860 p2: actual hospital administration, two operative determinations
-- and the distinct default necessity/compelling-pastoral-reason route.
private def hospitalBaptism860p2 : HospitalBaptismCaseByCanon860p2 where
  site := { baptismPlace857p1 with celebrationPlace := (3 : Nat) }
  determination := Bool
  administrationTime := 2
  actualAdministrationAttempted := True
  actualAdministrationPerformed := True
  isHospital := fun (s : Nat) => s = 3
  compellingPastoralReasonFor := fun _ _ _ => False
  bishopCompetentForSiteAtIssue := fun bishop (s : Nat) _ => bishop = true /\ s = 3
  actuallyIssuedOtherwiseDetermination := fun _ bishop t => bishop = true /\ t = 1
  determinationOperativeFor := fun _ event recipient (s : Nat) t => event = true /\ recipient = false /\ s = 3 /\ t = 2
  actualAdministrationConformsToDetermination := fun _ event recipient (s : Nat) => event = true /\ recipient = false /\ s = 3

private theorem applicableHospital860p2 (d : Bool) : hospitalBaptism860p2.applicableDetermination d :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, Exists.intro true (Exists.intro (1 : Nat) ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)⟩

example : HospitalBaptismByCanon860p2 hospitalBaptism860p2 := by
  intro _
  exact ⟨fun absent => False.elim (absent (Exists.intro false (applicableHospital860p2 false))), fun _ _ => ⟨rfl, rfl, rfl⟩⟩

private def hospitalDefault860p2 : HospitalBaptismCaseByCanon860p2 :=
  { hospitalBaptism860p2 with determinationOperativeFor := fun _ _ _ _ _ => False, actualAdministrationConformsToDetermination := fun _ _ _ _ => False }

example : HospitalBaptismByCanon860p2
    { hospitalDefault860p2 with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat), necessityInConferral := fun e p => e = true /\ p = false } } := by
  intro _
  exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ applicable => False.elim applicable.1⟩

example : HospitalBaptismByCanon860p2
    { hospitalDefault860p2 with compellingPastoralReasonFor := fun e p (s : Nat) => e = true /\ p = false /\ s = 3 } := by
  intro _
  exact ⟨fun _ => Or.inr ⟨rfl, rfl, rfl⟩, fun _ applicable => False.elim applicable.1⟩

example : Not (HospitalBaptismByCanon860p2 hospitalDefault860p2) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalDefault860p2, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with compellingPastoralReasonFor := fun _ _ _ => True, actualAdministrationConformsToDetermination := fun _ _ _ _ => False }) := by
  intro h
  exact (h ⟨rfl, Or.inl True.intro⟩).2 false (applicableHospital860p2 false)

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with actualAdministrationConformsToDetermination := fun d _ _ _ => d = false }) := by
  intro h
  have forbidden := (h ⟨rfl, Or.inl True.intro⟩).2 true (applicableHospital860p2 true)
  simp at forbidden

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with actuallyIssuedOtherwiseDetermination := fun _ bishop _ => bishop = false }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with bishopCompetentForSiteAtIssue := fun _ (s : Nat) _ => s = 4 }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with actuallyIssuedOtherwiseDetermination := fun _ _ t => t = 2 }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with actuallyIssuedOtherwiseDetermination := fun _ _ t => t = 3 }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with determinationOperativeFor := fun _ _ _ (s : Nat) _ => s = 4 }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with determinationOperativeFor := fun _ _ p _ _ => p = true }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalDefault860p2 with compellingPastoralReasonFor := fun _ _ (s : Nat) => s = 4 }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalDefault860p2, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : HospitalBaptismByCanon860p2
    { hospitalDefault860p2 with site := { baptismPlace857p1 with celebrationPlace := (3 : Nat), conferral := { baptism849 with actuallyWashWithWater := fun _ _ => False, validlyConferred := fun _ _ => False } }, actualAdministrationAttempted := False, actualAdministrationPerformed := False } := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalDefault860p2, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : Not (HospitalBaptismByCanon860p2
    { hospitalDefault860p2 with actualAdministrationAttempted := False, actualAdministrationPerformed := False }) := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalDefault860p2, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : HospitalBaptismByCanon860p2 { hospitalDefault860p2 with site := baptismPlace857p1 } := by
  simp [HospitalBaptismByCanon860p2, HospitalBaptismCaseByCanon860p2.actualHospitalAdministration,
    HospitalBaptismCaseByCanon860p2.applicableDetermination, hospitalDefault860p2, hospitalBaptism860p2, baptismPlace857p1, baptism849]

example : HospitalBaptismByCanon860p2
    { hospitalBaptism860p2 with determinationOperativeFor := fun d _ _ _ _ => d = false, actualAdministrationConformsToDetermination := fun d _ _ _ => d = false } := by
  intro _
  constructor
  · intro absent
    exact False.elim (absent (Exists.intro false ⟨rfl, (applicableHospital860p2 false).2⟩))
  · intro d applicable
    exact applicable.1


-- c861 p1: all three orders independently, with c530 n.1 entrustment
-- to the actual pastor of the relevant parish and no exclusive execution.
private def ordinaryBaptism861p1 : OrdinaryBaptismMinisterCaseByCanon861p1 where
  conferral := infantBaptism851i2
  parish := Bool
  isBishop := fun (a : Nat) => a = 1
  isPresbyter := fun (a : Nat) => a = 2
  isDeacon := fun (a : Nat) => a = 3
  ordinaryMinisterForBaptism := fun (a : Nat) => a = 1 \/ a = 2 \/ a = 3
  relevantParishForBaptism := fun e (p : Nat) parish => e = true /\ p = 0 /\ parish = true
  isPastorForParish := fun (a : Nat) parish => (a = 2 /\ parish = true) \/ (a = 5 /\ parish = false)
  baptismAdministrationEspeciallyEntrustedTo := fun (a : Nat) parish => a = 2 /\ parish = true

private theorem ordinaryBaptism861p1Rule : OrdinaryBaptismMinisterByCanon861p1 ordinaryBaptism861p1 := by
  simp [OrdinaryBaptismMinisterByCanon861p1, OrdinaryBaptismMinisterCaseByCanon861p1.hasListedOrder,
    ordinaryBaptism861p1, infantBaptism851i2]

example : OrdinaryBaptismMinisterByCanon861p1 ordinaryBaptism861p1 := ordinaryBaptism861p1Rule

example : ordinaryBaptism861p1.ordinaryMinisterForBaptism (1 : Nat) :=
  (ordinaryBaptism861p1Rule.1 (1 : Nat)).mpr (Or.inl rfl)

example : ordinaryBaptism861p1.ordinaryMinisterForBaptism (2 : Nat) :=
  (ordinaryBaptism861p1Rule.1 (2 : Nat)).mpr (Or.inr (Or.inl rfl))

example : ordinaryBaptism861p1.ordinaryMinisterForBaptism (3 : Nat) :=
  (ordinaryBaptism861p1Rule.1 (3 : Nat)).mpr (Or.inr (Or.inr rfl))

example : Not (ordinaryBaptism861p1.ordinaryMinisterForBaptism (4 : Nat)) := by
  simp [ordinaryBaptism861p1]

example : ordinaryBaptism861p1.ordinaryMinisterForBaptism ordinaryBaptism861p1.conferral.minister /\
    ordinaryBaptism861p1.baptismAdministrationEspeciallyEntrustedTo (2 : Nat) true /\
    Not (ordinaryBaptism861p1.conferral.minister = (2 : Nat)) := by
  refine ⟨(ordinaryBaptism861p1Rule.1 (1 : Nat)).mpr (Or.inl rfl), ?_, ?_⟩
  · exact ordinaryBaptism861p1Rule.2 true (2 : Nat) ⟨rfl, rfl, rfl⟩ (Or.inl ⟨rfl, rfl⟩)
  · simp [ordinaryBaptism861p1, infantBaptism851i2]

example : OrdinaryBaptismMinisterByCanon861p1
    { ordinaryBaptism861p1 with conferral := { infantBaptism851i2 with minister := (4 : Nat) } } :=
  ordinaryBaptism861p1Rule

example : Not (OrdinaryBaptismMinisterByCanon861p1
    { ordinaryBaptism861p1 with ordinaryMinisterForBaptism := fun _ => True }) := by
  intro h
  have disorder := (h.1 (4 : Nat)).mp True.intro
  simp [OrdinaryBaptismMinisterCaseByCanon861p1.hasListedOrder, ordinaryBaptism861p1] at disorder

example : Not (OrdinaryBaptismMinisterByCanon861p1
    { ordinaryBaptism861p1 with ordinaryMinisterForBaptism := fun (a : Nat) => a = 1 \/ a = 2 }) := by
  intro h
  have missing := (h.1 (3 : Nat)).mpr (Or.inr (Or.inr rfl))
  simp at missing

example : Not (OrdinaryBaptismMinisterByCanon861p1
    { ordinaryBaptism861p1 with baptismAdministrationEspeciallyEntrustedTo := fun _ _ => False }) := by
  intro h
  exact h.2 true (2 : Nat) ⟨rfl, rfl, rfl⟩ (Or.inl ⟨rfl, rfl⟩)

example : Not (OrdinaryBaptismMinisterByCanon861p1
    { ordinaryBaptism861p1 with baptismAdministrationEspeciallyEntrustedTo := fun (a : Nat) parish => a = 2 /\ parish = false }) := by
  intro h
  have wrong := h.2 true (2 : Nat) ⟨rfl, rfl, rfl⟩ (Or.inl ⟨rfl, rfl⟩)
  simp at wrong

example : OrdinaryBaptismMinisterByCanon861p1 ordinaryBaptism861p1 /\
    Not (ordinaryBaptism861p1.baptismAdministrationEspeciallyEntrustedTo (5 : Nat) false) := by
  exact And.intro ordinaryBaptism861p1Rule (by simp [ordinaryBaptism861p1])


-- c861 p2: ordinary bishop absent, presbyter impeded, catechist 4 and
-- another person 5 each designated by competent local ordinary 6.
private def substitute861p2 (minister : Nat) : SubstituteBaptismCaseByCanon861p2 where
  ordinaryCase := { ordinaryBaptism861p1 with conferral := { infantBaptism851i2 with minister := minister } }
  administrationTime := 2
  ordinaryMinisterAvailabilityReviewed := True
  relevantOrdinaryMinister := fun (m : Nat) _ _ => m = 1 \/ m = 2
  absentForBaptism := fun (m : Nat) e (p : Nat) => m = 1 /\ e = true /\ p = 0
  impededForBaptism := fun (m : Nat) e (p : Nat) => m = 2 /\ e = true /\ p = 0
  isHuman := fun _ => True
  isCatechist := fun (m : Nat) => m = 4
  necessityForBaptism := fun _ _ => False
  localOrdinaryCompetentAtDeputation := fun (ordinary : Nat) e _ => ordinary = 6 /\ e = true
  issuedApplicableDeputationTo := fun (ordinary m : Nat) e (p : Nat) t =>
    ordinary = 6 /\ (m = 4 \/ m = 5) /\ e = true /\ p = 0 /\ t = 1
  grantConcededInHabitualForm := fun _ _ _ => False
  sourcePermissionFor := fun (m : Nat) => m = 4 \/ m = 5
  actualAdministrationClaimedUnderCanon861p2 := True
  article11Of1997InstructionApplies := True
  isNonOrdainedFaithful := fun (m : Nat) => m = 4 \/ m = 5
  isChristianFaithful := fun (p : Nat) => p = 0
  pastorOfSoulsFor := fun (a p : Nat) => a = 7 /\ p = 0
  parishPastorFor := fun (a p : Nat) => a = 2 /\ p = 0
  owesCareForCorrectBaptismInstruction := fun (a p : Nat) => (a = 7 /\ p = 0) \/ (a = 2 /\ p = 0)
  instructionCareDueAtAssessment := fun _ _ => True
  actualDueCareForCorrectBaptismInstruction := fun (a p : Nat) => (a = 7 /\ p = 0) \/ (a = 2 /\ p = 0)

private theorem unavailable861p2 (m : Nat) : (substitute861p2 m).ordinaryUnavailable := by
  refine And.intro True.intro ?_
  intro actor _ relevant
  rcases relevant with same | same
  · exact Or.inl (And.intro same (And.intro rfl rfl))
  · exact Or.inr (And.intro same (And.intro rfl rfl))

private theorem deputation861p2 (minister holder : Nat) (proper : holder = 4 \/ holder = 5) :
    (substitute861p2 minister).qualifyingDeputation holder (6 : Nat) 1 :=
  ⟨by change 1 < 2; decide, ⟨rfl, rfl⟩, ⟨rfl, proper, rfl, rfl, rfl⟩⟩

private theorem properCare861p2 (m : Nat) : BaptismInstructionCareByCanon861p2 (substitute861p2 m) := by
  intro pastor faithful _ role
  exact And.intro role (fun _ => role)

private theorem substituteRule861p2 (minister : Nat) (proper : minister = 4 \/ minister = 5) :
    SubstituteBaptismMinisterByCanon861p2 (substitute861p2 minister) .bothCatechistAndOther := by
  refine ⟨?_, fun _ => proper, properCare861p2 minister⟩
  intro m
  constructor
  · intro allowed
    exact Or.inl ⟨unavailable861p2 minister, True.intro, Exists.intro (6 : Nat) (Exists.intro 1 (deputation861p2 minister m allowed))⟩
  · intro route
    rcases route with substitute | necessity
    · rcases substitute.2.2 with ⟨ordinary, t, grant⟩
      exact grant.2.2.2.1
    · exact False.elim necessity.2.2.1

example : SubstituteBaptismMinisterByCanon861p2 (substitute861p2 4) .bothCatechistAndOther :=
  substituteRule861p2 4 (Or.inl rfl)

example : SubstituteBaptismMinisterByCanon861p2 (substitute861p2 5) .bothCatechistAndOther :=
  substituteRule861p2 5 (Or.inr rfl)

example : SubstituteBaptismMinisterByCanon861p2
    { substitute861p2 4 with actualAdministrationClaimedUnderCanon861p2 := False } .bothCatechistAndOther := by
  exact ⟨(substituteRule861p2 4 (Or.inl rfl)).1, fun no => False.elim no, properCare861p2 4⟩

example : NonOrdainedDeputationByEcclesiaeDeMysterioArticle11 (substitute861p2 4) := by
  intro _ _ m _ permit
  exact ⟨unavailable861p2 4, Exists.intro (6 : Nat) (Exists.intro 1 ⟨deputation861p2 4 m permit, fun no => no⟩)⟩

private def undeputedCatechist861p2 : SubstituteBaptismCaseByCanon861p2 :=
  { substitute861p2 4 with issuedApplicableDeputationTo := fun _ _ _ _ _ => False, sourcePermissionFor := fun (m : Nat) => m = 4 }

example : SubstituteBaptismMinisterByCanon861p2 undeputedCatechist861p2 .otherPersonOnly := by
  refine ⟨?_, fun _ => rfl, properCare861p2 4⟩
  intro m
  constructor
  · intro catechist
    exact Or.inl ⟨unavailable861p2 4, True.intro, Or.inl catechist⟩
  · intro route
    rcases route with ordinary | necessity
    · rcases ordinary.2.2 with catechist | deputed
      · exact catechist
      · rcases deputed with ⟨_, _, grant⟩
        exact False.elim grant.2.2
    · exact False.elim necessity.2.2.1

example : Not (SubstituteBaptismMinisterByCanon861p2 undeputedCatechist861p2 .bothCatechistAndOther) := by
  intro h
  rcases (h.1 (4 : Nat)).mp rfl with ordinary | necessity
  · rcases ordinary.2.2 with ⟨_, _, grant⟩
    exact grant.2.2
  · exact necessity.2.2.1

example : Not (NonOrdainedDeputationByEcclesiaeDeMysterioArticle11 undeputedCatechist861p2) := by
  intro h
  rcases (h True.intro (fun no => no) (4 : Nat) (Or.inl rfl) rfl).2 with ⟨_, _, grant, _⟩
  exact grant.2.2


private def necessityBaptism861p2 : SubstituteBaptismCaseByCanon861p2 :=
  { substitute861p2 8 with
    ordinaryCase := { ordinaryBaptism861p1 with
      conferral := { infantBaptism851i2 with minister := (8 : Nat), ministerIntendsToDoWhatChurchDoes := fun (m : Nat) e => m = 8 /\ e = true } }
    isCatechist := fun _ => False
    issuedApplicableDeputationTo := fun _ _ _ _ _ => False
    necessityForBaptism := fun e (p : Nat) => e = true /\ p = 0
    sourcePermissionFor := fun (m : Nat) => m = 8 }

example : SubstituteBaptismMinisterByCanon861p2 necessityBaptism861p2 .bothCatechistAndOther := by
  refine ⟨?_, fun _ => rfl, properCare861p2 8⟩
  intro m
  constructor
  · intro intends
    exact Or.inr ⟨unavailable861p2 8, True.intro, ⟨rfl, rfl⟩, ⟨intends, rfl⟩⟩
  · intro route
    rcases route with substitute | necessary
    · rcases substitute.2.2 with ⟨_, _, grant⟩
      exact False.elim grant.2.2
    · exact necessary.2.2.2.1

example : Not (SubstituteBaptismMinisterByCanon861p2
    { necessityBaptism861p2 with ordinaryCase := { ordinaryBaptism861p1 with
      conferral := { infantBaptism851i2 with minister := (8 : Nat), ministerIntendsToDoWhatChurchDoes := fun (m : Nat) _ => m = 4 } } } .bothCatechistAndOther) := by
  intro h
  rcases (h.1 (8 : Nat)).mp rfl with substitute | necessary
  · rcases substitute.2.2 with ⟨_, _, grant⟩
    exact grant.2.2
  · have wrong := necessary.2.2.2
    simp at wrong

example : Not (SubstituteBaptismMinisterByCanon861p2
    { necessityBaptism861p2 with necessityForBaptism := fun _ _ => False } .bothCatechistAndOther) := by
  intro h
  rcases (h.1 (8 : Nat)).mp rfl with substitute | necessary
  · rcases substitute.2.2 with ⟨_, _, grant⟩
    exact grant.2.2
  · exact necessary.2.2.1

example : Not (SubstituteBaptismMinisterByCanon861p2
    { substitute861p2 4 with ordinaryMinisterAvailabilityReviewed := False } .bothCatechistAndOther) := by
  intro h
  exact ((h.1 (4 : Nat)).mp (Or.inl rfl)).elim (fun x => x.1.1) (fun x => x.1.1)

example : Not (({ substitute861p2 4 with absentForBaptism := fun _ _ _ => False } : SubstituteBaptismCaseByCanon861p2).ordinaryUnavailable) := by
  intro noMinister
  have notAbsentOrImpeded := noMinister.2 (1 : Nat) (Or.inl rfl) (Or.inl rfl)
  rcases notAbsentOrImpeded with absent | impeded
  · exact absent
  · have wrong := impeded.1
    simp at wrong

example : Not (({ substitute861p2 4 with issuedApplicableDeputationTo := fun _ _ _ (p : Nat) _ => p = 1 } : SubstituteBaptismCaseByCanon861p2).wasDeputized (4 : Nat)) := by
  rintro ⟨_, _, grant⟩
  have wrong := grant.2.2
  simp [substitute861p2, ordinaryBaptism861p1, infantBaptism851i2] at wrong

example : Not (({ substitute861p2 4 with issuedApplicableDeputationTo := fun _ _ _ _ t => t = 2 } : SubstituteBaptismCaseByCanon861p2).wasDeputized (4 : Nat)) := by
  rintro ⟨_, t, grant⟩
  have time : t = 2 := grant.2.2
  subst t
  have early := grant.1
  simp [substitute861p2] at early

example : Not (SubstituteBaptismMinisterByCanon861p2 (substitute861p2 8) .bothCatechistAndOther) := by
  intro h
  have wrong := h.2.1 True.intro
  simp [substitute861p2, ordinaryBaptism861p1, infantBaptism851i2] at wrong

example : Not (NonOrdainedDeputationByEcclesiaeDeMysterioArticle11
    { substitute861p2 4 with grantConcededInHabitualForm := fun _ _ _ => True }) := by
  intro h
  rcases (h True.intro (fun no => no) (4 : Nat) (Or.inl rfl) (Or.inl rfl)).2 with ⟨_, _, _, notHabitual⟩
  exact notHabitual True.intro

example : NonOrdainedDeputationByEcclesiaeDeMysterioArticle11 necessityBaptism861p2 := by
  intro _ noNecessity
  exact False.elim (noNecessity ⟨rfl, rfl⟩)

example : Not (SubstituteBaptismMinisterByCanon861p2
    { substitute861p2 4 with actualAdministrationClaimedUnderCanon861p2 := False, owesCareForCorrectBaptismInstruction := fun _ _ => False } .bothCatechistAndOther) := by
  intro h
  exact (h.2.2 (2 : Nat) (0 : Nat) rfl (Or.inr ⟨rfl, rfl⟩)).1

example : Not (SubstituteBaptismMinisterByCanon861p2
    { substitute861p2 4 with actualDueCareForCorrectBaptismInstruction := fun _ _ => False } .bothCatechistAndOther) := by
  intro h
  exact (h.2.2 (7 : Nat) (0 : Nat) rfl (Or.inl ⟨rfl, rfl⟩)).2 True.intro

example : BaptismInstructionCareByCanon861p2
    { substitute861p2 4 with instructionCareDueAtAssessment := fun _ _ => False, actualDueCareForCorrectBaptismInstruction := fun _ _ => False } := by
  intro _ _ _ role
  exact And.intro role (fun impossible => impossible)


-- c862: the outside-territory limitation covers every recipient, including
-- the actual minister's own subject, subject 0 in this fixture.
private def territorial862 : TerritorialBaptismCaseByCanon862 where
  site := { baptismPlace857p1 with
    conferral := { infantBaptism851i2 with actuallyWashWithWater := fun e (p : Nat) => e = true /\ p = 0 }
    necessityInConferral := fun _ _ => False }
  territory := Bool
  administrationTime := 2
  actualAdministrationAttempted := True
  actualAdministrationPerformed := True
  territorialContextReviewed := True
  relevantTerritoryAtSite := fun (site : Nat) territory => site = 1 /\ territory = true
  isTerritoryOfAnotherFor := fun (m : Nat) territory => m = 1 /\ territory = true
  competentToGrantLicenseAt := fun (grantor : Nat) territory _ => grantor = 9 /\ territory = true
  actuallyIssuedApplicableLicense := fun (grantor minister : Nat) e (p : Nat) territory t =>
    grantor = 9 /\ minister = 1 /\ e = true /\ p = 0 /\ territory = true /\ t = 1

example : TerritorialFacultyByCanon862 territorial862 := by
  intro _ _
  refine And.intro True.intro ?_
  intro territory relevant _
  have same : territory = true := relevant.2
  subst territory
  exact Exists.intro (9 : Nat) (Exists.intro 1 ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)

private def isOwnSubjectInExample862 (minister subject : Nat) : Prop := minister = 1 /\ subject = 0

example : isOwnSubjectInExample862 territorial862.site.conferral.minister territorial862.site.conferral.recipient /\
    Not (TerritorialFacultyByCanon862 { territorial862 with actuallyIssuedApplicableLicense := fun _ _ _ _ _ _ => False }) := by
  refine And.intro ⟨rfl, rfl⟩ ?_
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun (grantor : Nat) _ _ _ _ _ => grantor = 7 }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun _ (minister : Nat) _ _ _ _ => minister = 2 }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun _ _ e _ _ _ => e = false }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun _ _ _ (p : Nat) _ _ => p = 2 }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun _ _ _ _ territory _ => territory = false }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun _ _ _ _ _ t => t = 2 }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actuallyIssuedApplicableLicense := fun _ _ _ _ _ t => t = 3 }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : TerritorialFacultyByCanon862
    { territorial862 with site := { territorial862.site with necessityInConferral := fun e (p : Nat) => e = true /\ p = 0 }, actuallyIssuedApplicableLicense := fun _ _ _ _ _ _ => False } := by
  simp [TerritorialFacultyByCanon862, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with site := { territorial862.site with necessityInConferral := fun e _ => e = false }, actuallyIssuedApplicableLicense := fun _ _ _ _ _ _ => False }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : TerritorialFacultyByCanon862
    { territorial862 with isTerritoryOfAnotherFor := fun _ _ => False, actuallyIssuedApplicableLicense := fun _ _ _ _ _ _ => False } := by
  simp [TerritorialFacultyByCanon862, territorial862]

example : TerritorialFacultyByCanon862
    { territorial862 with site := { territorial862.site with conferral := infantBaptism851i2 }, actualAdministrationAttempted := False, actualAdministrationPerformed := False, actuallyIssuedApplicableLicense := fun _ _ _ _ _ _ => False } := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration, territorial862, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with actualAdministrationAttempted := False, actualAdministrationPerformed := False, actuallyIssuedApplicableLicense := fun _ _ _ _ _ _ => False }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration,
    TerritorialBaptismCaseByCanon862.dueTerritorialLicense, territorial862, baptismPlace857p1, infantBaptism851i2]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with territorialContextReviewed := False }) := by
  simp [TerritorialFacultyByCanon862, TerritorialBaptismCaseByCanon862.actualAdministration, territorial862, baptismPlace857p1]

example : Not (TerritorialFacultyByCanon862
    { territorial862 with relevantTerritoryAtSite := fun _ _ => True, isTerritoryOfAnotherFor := fun _ _ => True }) := by
  intro h
  have missing := (h (Or.inl True.intro) (fun no => no)).2 false True.intro True.intro
  rcases missing with ⟨_, _, _, competence, _⟩
  cases competence.2


-- c863: a completed-fourteen adult-route candidate and the same diocesan
-- bishop, with timely referral and a separate operative positive judgment.
private def adultReferral863 (d : BaptismalDiscipline) : AdultReferralCaseByCanon863 where
  discipline := { d with recipientCompletedYears := 14, recipientHasAttainedUseOfReason := True, notSuiCompos := False }
  conferral := infantBaptism851i2
  diocesanBishop := (1 : Nat)
  administrationTime := 3
  intendedBaptism := True
  actualAdministrationAttempted := True
  actualAdministrationPerformed := True
  isCompetentDiocesanBishopFor := fun (b : Nat) e (p : Nat) => b = 1 /\ e = true /\ p = 0
  owesReferralTo := fun (b : Nat) e (p : Nat) => b = 1 /\ e = true /\ p = 0
  referralDueAtAssessment := True
  actualReferralMadeToAt := fun (b : Nat) e (p : Nat) t => b = 1 /\ e = true /\ p = 0 /\ t = 1
  operativeJudgmentOfPersonalExpediencyAt := fun (b : Nat) e (p : Nat) t => b = 1 /\ e = true /\ p = 0 /\ t = 2
  owesPersonalAdministrationBy := fun (b : Nat) e (p : Nat) => b = 1 /\ e = true /\ p = 0
  personalAdministrationDueAtAssessment := True

example (d : BaptismalDiscipline) : AdultReferralByCanon863 (adultReferral863 d) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with actualReferralMadeToAt := fun _ _ _ _ => False }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with owesReferralTo := fun _ _ _ => False }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with actualReferralMadeToAt := fun (b : Nat) _ _ _ => b = 2 }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with actualReferralMadeToAt := fun _ _ (p : Nat) _ => p = 2 }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with actualReferralMadeToAt := fun _ _ _ t => t = 3 }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

private def youngerAdultReferral863 (d : BaptismalDiscipline) : AdultReferralCaseByCanon863 :=
  { adultReferral863 d with discipline := { d with recipientCompletedYears := 13, recipientHasAttainedUseOfReason := True, notSuiCompos := False } }

example (d : BaptismalDiscipline) : AdultReferralByCanon863
    { youngerAdultReferral863 d with owesReferralTo := fun _ _ _ => False, actualReferralMadeToAt := fun _ _ _ _ => False } := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, youngerAdultReferral863, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { youngerAdultReferral863 d with conferral := { infantBaptism851i2 with minister := (2 : Nat) } }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, youngerAdultReferral863, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : AdultReferralByCanon863
    { adultReferral863 d with discipline := { d with recipientCompletedYears := 40, recipientHasAttainedUseOfReason := True, notSuiCompos := True }, actualReferralMadeToAt := fun _ _ _ _ => False } := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    BaptismalDiscipline.adultRouteForBaptism, adultReferral863]

example (d : BaptismalDiscipline) : AdultReferralByCanon863
    { adultReferral863 d with operativeJudgmentOfPersonalExpediencyAt := fun _ _ _ _ => False, owesPersonalAdministrationBy := fun _ _ _ => False } := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : AdultReferralByCanon863
    { adultReferral863 d with operativeJudgmentOfPersonalExpediencyAt := fun (b : Nat) _ _ _ => b = 2, owesPersonalAdministrationBy := fun _ _ _ => False } := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with owesPersonalAdministrationBy := fun _ _ _ => False }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with actualAdministrationPerformed := False }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : Not (AdultReferralByCanon863
    { adultReferral863 d with conferral := { infantBaptism851i2 with minister := (2 : Nat) }, personalAdministrationDueAtAssessment := False }) := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : AdultReferralByCanon863
    { adultReferral863 d with actualAdministrationAttempted := False, actualAdministrationPerformed := False, referralDueAtAssessment := False, personalAdministrationDueAtAssessment := False, actualReferralMadeToAt := fun _ _ _ _ => False } := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]

example (d : BaptismalDiscipline) : AdultReferralByCanon863
    { adultReferral863 d with operativeJudgmentOfPersonalExpediencyAt := fun _ _ _ t => t = 3, owesPersonalAdministrationBy := fun _ _ _ => False } := by
  simp [AdultReferralByCanon863, AdultReferralCaseByCanon863.adultBaptismRelevant,
    AdultReferralCaseByCanon863.actualAdministration, AdultReferralCaseByCanon863.timelyReferralToBishop,
    AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient, BaptismalDiscipline.adultRouteForBaptism,
    BaptismalDiscipline.adultRecipient, adultReferral863, infantBaptism851i2]


-- c864: capacity, actual prior valid baptism, and review of factual status.
private def candidateCapacity864 : BaptismCapacityCaseByCanon864 where
  conferral := baptism849
  assessmentTime := 2
  isHuman := fun p => p = false
  actualBaptismAdministrationAt := fun _ _ _ => False
  unbaptizedStatusEstablishedAt := fun p t => p = false /\ t = 2

example : CandidateEligibleByCanon864 candidateCapacity864 := by
  simp [CandidateEligibleByCanon864, BaptismCapacityCaseByCanon864.priorValidBaptism, candidateCapacity864, baptism849]

example : CandidateCapacityEstablishedByCanon864 candidateCapacity864 := by
  simp [CandidateCapacityEstablishedByCanon864, CandidateEligibleByCanon864,
    BaptismCapacityCaseByCanon864.priorValidBaptism, candidateCapacity864, baptism849]

example : Not (CandidateEligibleByCanon864 { candidateCapacity864 with isHuman := fun p => p = true }) := by
  simp [CandidateEligibleByCanon864, candidateCapacity864, baptism849]

private def previouslyBaptized864 : BaptismCapacityCaseByCanon864 :=
  { candidateCapacity864 with
    conferral := { baptism849 with validlyConferred := fun e p => e = false /\ p = false }
    actualBaptismAdministrationAt := fun e p t => e = false /\ p = false /\ t = 1 }

example : Not (CandidateEligibleByCanon864 previouslyBaptized864) := by
  apply CanonLaw.Stage4.BookIVSubstantive.canon864_already_baptized_candidate_is_excluded
  exact Exists.intro false (Exists.intro 1 ⟨by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩)

example : CandidateEligibleByCanon864
    { previouslyBaptized864 with conferral := { baptism849 with validlyConferred := fun _ _ => False } } := by
  simp [CandidateEligibleByCanon864, BaptismCapacityCaseByCanon864.priorValidBaptism, previouslyBaptized864, candidateCapacity864, baptism849]

example : CandidateEligibleByCanon864
    { previouslyBaptized864 with actualBaptismAdministrationAt := fun e p t => e = false /\ p = false /\ t = 2 } := by
  simp [CandidateEligibleByCanon864, BaptismCapacityCaseByCanon864.priorValidBaptism, previouslyBaptized864, candidateCapacity864, baptism849]

example : CandidateEligibleByCanon864
    { previouslyBaptized864 with conferral := { baptism849 with validlyConferred := fun e p => e = false /\ p = true }, actualBaptismAdministrationAt := fun e p t => e = false /\ p = true /\ t = 1 } := by
  simp [CandidateEligibleByCanon864, BaptismCapacityCaseByCanon864.priorValidBaptism, previouslyBaptized864, candidateCapacity864, baptism849]

example : Not (CandidateCapacityEstablishedByCanon864
    { candidateCapacity864 with unbaptizedStatusEstablishedAt := fun _ _ => False }) := by
  simp [CandidateCapacityEstablishedByCanon864]

example : Not (CandidateCapacityEstablishedByCanon864 previouslyBaptized864) := by
  intro h
  exact CanonLaw.Stage4.BookIVSubstantive.canon864_already_baptized_candidate_is_excluded previouslyBaptized864
    (Exists.intro false (Exists.intro 1 ⟨by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩)) h.1

example : Not (CandidateCapacityEstablishedByCanon864
    { candidateCapacity864 with unbaptizedStatusEstablishedAt := fun p _ => p = true }) := by
  simp [CandidateCapacityEstablishedByCanon864, candidateCapacity864, baptism849]

example : Not (CandidateCapacityEstablishedByCanon864
    { candidateCapacity864 with unbaptizedStatusEstablishedAt := fun _ t => t = 1 }) := by
  simp [CandidateCapacityEstablishedByCanon864, candidateCapacity864, baptism849]

example : CandidateEligibleByCanon864
    { previouslyBaptized864 with actualBaptismAdministrationAt := fun e p t => e = false /\ p = false /\ t = 3 } := by
  simp [CandidateEligibleByCanon864, BaptismCapacityCaseByCanon864.priorValidBaptism, previouslyBaptized864, candidateCapacity864, baptism849]
