import CanonLaw.Stage4.ReligiousFormationAndProfession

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
    (noBond : ¬ (c.boundByOtherConsecratedBond ∨ c.incorporatedInSocietyOfApostolicLife))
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
    (bond : c.boundByOtherConsecratedBond) (notTransfer : ¬ c.transferExceptionUnderCanon684) :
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
    (noRemainder : ¬ n.extensionHasRemainderBeyondCompletedMonths) :
    ProbationExtensionAuthorizedByCanon653p2 n :=
  ⟨ended, doubt, major, properLaw, Or.inr ⟨six, noRemainder⟩⟩

example (n : NoviceFormation) (six : n.extensionCompletedMonths = 6)
    (remainder : n.extensionHasRemainderBeyondCompletedMonths) :
    ¬ ProbationExtensionAuthorizedByCanon653p2 n := by
  intro h
  rcases h.2.2.2.2 with shorter | exactSix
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
