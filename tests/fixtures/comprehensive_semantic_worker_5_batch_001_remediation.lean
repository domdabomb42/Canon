import CanonLaw.Stage4.Matrimony
import CanonLaw.Stage4.DispensationCause
import CanonLaw.Stage4.BookIVSubstantive
import CanonLaw.Stage5.BooksIVVIIApplicability

open CanonLaw.Stage4.Matrimony
open CanonLaw.Stage4.BookIVSubstantive CanonLaw.Stage4.DispensationCause

-- c.1064: same pastoral assistance, local ordinary, conditional consultation.
example (m : MarriageAssistanceOrganizationCase) (h : OrganizedMarriageAssistanceByCanon1064 m)
    (scope : m.actorIsLocalOrdinary ∧ m.actorResponsibleForTheSameCanon1063Assistance m.assistance)
    (opportune : m.consultationSeemsOpportune m.assistance) :
    m.owesCareForDueOrganization m.assistance ∧ m.owesHearingExperiencedAndExpertMen m.assistance ∧
      m.owesHearingExperiencedAndExpertWomen m.assistance :=
  ⟨(h scope).1, (h scope).2 opportune⟩

example (m : MarriageAssistanceOrganizationCase) (h : OrganizedMarriageAssistanceByCanon1064 m)
    (scope : m.actorIsLocalOrdinary ∧ m.actorResponsibleForTheSameCanon1063Assistance m.assistance)
    (opportune : m.consultationSeemsOpportune m.assistance)
    (missing : Not (m.owesHearingExperiencedAndExpertWomen m.assistance)) :
    False := missing ((h scope).2 opportune).2

example (m : MarriageAssistanceOrganizationCase)
    (organization : m.owesCareForDueOrganization m.assistance)
    (notOpportune : Not (m.consultationSeemsOpportune m.assistance))
    (_noActualAssistance : Not (MarriagePastoralCareByCanon1063 m.assistance)) :
    OrganizedMarriageAssistanceByCanon1064 m :=
  fun _ => ⟨organization, fun opportune => False.elim (notOpportune opportune)⟩

-- c.1065 p1: duty before admission, only if possible without grave inconvenience.
example (m : ConfirmationBeforeMarriageCase) (h : ConfirmationBeforeMarriageByCanon1065p1 m)
    (unconfirmed : m.catholicPartyHasNotReceivedConfirmation)
    (possible : m.confirmationPossibleWithoutGraveInconvenience) :
    m.owesReceiptOfConfirmationBeforeAdmissionToMarriage :=
  h ⟨unconfirmed, possible⟩

example (m : ConfirmationBeforeMarriageCase) (unconfirmed : m.catholicPartyHasNotReceivedConfirmation)
    (possible : m.confirmationPossibleWithoutGraveInconvenience)
    (missing : ¬ m.owesReceiptOfConfirmationBeforeAdmissionToMarriage) :
    ¬ ConfirmationBeforeMarriageByCanon1065p1 m :=
  canon1065p1_missing_prior_confirmation_duty_fails m unconfirmed possible missing

example : ConfirmationBeforeMarriageByCanon1065p1
    { catholicPartyHasNotReceivedConfirmation := True, confirmationPossibleWithoutGraveInconvenience := False,
      owesReceiptOfConfirmationBeforeAdmissionToMarriage := False,
      confirmationActuallyReceivedBeforeAdmissionToMarriage := False } := by simp [ConfirmationBeforeMarriageByCanon1065p1]

example : ConfirmationBeforeMarriageByCanon1065p1
    { catholicPartyHasNotReceivedConfirmation := True, confirmationPossibleWithoutGraveInconvenience := True,
      owesReceiptOfConfirmationBeforeAdmissionToMarriage := True,
      confirmationActuallyReceivedBeforeAdmissionToMarriage := False } := by simp [ConfirmationBeforeMarriageByCanon1065p1]

-- c.1065 p2: both recommendations and the stated purpose, independent of actual reception.
example (m : MarriageSacramentsRecommendationCase) (h : MarriagePreparationSacramentsByCanon1065p2 m) :
    m.earnestRecommendationToApproachPenance ∧ m.earnestRecommendationToApproachMostHolyEucharist ∧
      m.recommendationDirectedToFruitfulReceptionOfMarriageSacrament := h

example (m : MarriageSacramentsRecommendationCase) (missing : ¬ m.earnestRecommendationToApproachMostHolyEucharist) :
    ¬ MarriagePreparationSacramentsByCanon1065p2 m := fun h => missing h.2.1

example : MarriagePreparationSacramentsByCanon1065p2
    { earnestRecommendationToApproachPenance := True, earnestRecommendationToApproachMostHolyEucharist := True,
      recommendationDirectedToFruitfulReceptionOfMarriageSacrament := True,
      actualReceptionOfPenanceAndEucharist := False } := by simp [MarriagePreparationSacramentsByCanon1065p2]

-- c.1066: evidence must establish both prerequisites before proceeding.
example (m : PreMarriageInvestigationCase) (h : PreMarriageInvestigationByCanon1066 m)
    (proceed : m.mayProceedUnderCanon1066) :
    m.noObstacleToValidCelebrationEstablishedBeforeCelebration ∧
      m.noObstacleToLicitCelebrationEstablishedBeforeCelebration := h proceed

example (m : PreMarriageInvestigationCase) (proceed : m.mayProceedUnderCanon1066)
    (_noKnown : m.noObstacleCurrentlyKnown)
    (missing : ¬ m.noObstacleToLicitCelebrationEstablishedBeforeCelebration) :
    ¬ PreMarriageInvestigationByCanon1066 m := canon1066_missing_established_liceity_blocks_proceeding m proceed missing

example : PreMarriageInvestigationByCanon1066
    { noObstacleToValidCelebrationEstablishedBeforeCelebration := False,
      noObstacleToLicitCelebrationEstablishedBeforeCelebration := False,
      noObstacleCurrentlyKnown := True, mayProceedUnderCanon1066 := False } := by
  simp [PreMarriageInvestigationByCanon1066]

-- c.1067: conference duty; observing applicable norms supplies permission under this route.
example (m : MarriageInvestigationProcedureCase) (h : InvestigationProcedureByCanon1067 m)
    (applicable : m.normsIssuedByCompetentEpiscopalConferenceApplyToThisInvestigation)
    (observed : m.applicableInvestigationNormsDiligentlyObserved) :
    m.conferenceOwesNormsOnExaminationOfFutureSpouses ∧
      m.conferenceOwesNormsOnBannsOrOtherSuitableInvestigationMeans ∧
      m.pastorMayProceedToAssistUnderCanon1067 := ⟨h.1, h.2.1, h.2.2 ⟨applicable, observed⟩⟩

example (m : MarriageInvestigationProcedureCase)
    (applicable : m.normsIssuedByCompetentEpiscopalConferenceApplyToThisInvestigation)
    (observed : m.applicableInvestigationNormsDiligentlyObserved)
    (missing : ¬ m.pastorMayProceedToAssistUnderCanon1067) :
    ¬ InvestigationProcedureByCanon1067 m := fun h => missing (h.2.2 ⟨applicable, observed⟩)

example : InvestigationProcedureByCanon1067
    { conferenceOwesNormsOnExaminationOfFutureSpouses := True,
      conferenceOwesNormsOnBannsOrOtherSuitableInvestigationMeans := True,
      normsIssuedByCompetentEpiscopalConferenceApplyToThisInvestigation := True,
      applicableInvestigationNormsDiligentlyObserved := False, pastorMayProceedToAssistUnderCanon1067 := False } := by
  simp [InvestigationProcedureByCanon1067]

-- c.1068: actual qualifying affirmation is sufficient evidence; not a duty to affirm.
example (m : DeathDangerMarriageProofCase) (h : DeathDangerMarriageProofByCanon1068 m)
    (qualified : QualifiedMarriageAffirmationByCanon1068 m) :
    m.affirmationSufficesAsEvidenceUnderCanon1068 := h.mpr qualified

example (m : DeathDangerMarriageProofCase) (qualified : QualifiedMarriageAffirmationByCanon1068 m)
    (missing : ¬ m.affirmationSufficesAsEvidenceUnderCanon1068) :
    ¬ DeathDangerMarriageProofByCanon1068 m := canon1068_qualified_affirmation_without_sufficiency_fails m qualified missing

example (m : DeathDangerMarriageProofCase)
    (warranted : m.circumstancesWarrantSwornAffirmation) (notSworn : ¬ m.affirmationSworn) :
    ¬ QualifiedMarriageAffirmationByCanon1068 m := by
  intro qualified
  exact notSworn (qualified.2.2.2.2.2 warranted)

example : DeathDangerMarriageProofByCanon1068
    { deathDanger := True, otherProofsCannotBeObtained := True, contraryIndicationsExist := False,
      contractingPartiesAffirmTheyAreBaptized := False, contractingPartiesAffirmTheyAreFreeOfImpediment := False,
      circumstancesWarrantSwornAffirmation := False, affirmationSworn := False,
      affirmationSufficesAsEvidenceUnderCanon1068 := False } := by
  simp [DeathDangerMarriageProofByCanon1068, QualifiedMarriageAffirmationByCanon1068]

example (m : DeathDangerMarriageProofCase) (h : DeathDangerMarriageProofByCanon1068 m)
    (contrary : m.contraryIndicationsExist) : Not m.affirmationSufficesAsEvidenceUnderCanon1068 :=
  canon1068_contrary_indications_exclude_source_specific_sufficiency m h contrary

-- Even with qualified affirmation facts except a contrary indication, the
-- c.1068 evidence route cannot be certified as sufficient.
example : Not (DeathDangerMarriageProofByCanon1068
    { deathDanger := True, otherProofsCannotBeObtained := True, contraryIndicationsExist := True,
      contractingPartiesAffirmTheyAreBaptized := True, contractingPartiesAffirmTheyAreFreeOfImpediment := True,
      circumstancesWarrantSwornAffirmation := True, affirmationSworn := True,
      affirmationSufficesAsEvidenceUnderCanon1068 := True }) := by
  simp [DeathDangerMarriageProofByCanon1068, QualifiedMarriageAffirmationByCanon1068]

example : DeathDangerMarriageProofByCanon1068
    { deathDanger := True, otherProofsCannotBeObtained := True, contraryIndicationsExist := False,
      contractingPartiesAffirmTheyAreBaptized := True, contractingPartiesAffirmTheyAreFreeOfImpediment := True,
      circumstancesWarrantSwornAffirmation := False, affirmationSworn := False,
      affirmationSufficesAsEvidenceUnderCanon1068 := True } := by
  simp [DeathDangerMarriageProofByCanon1068, QualifiedMarriageAffirmationByCanon1068]

-- c.1069: duty to disclose known impediment to either specified recipient before celebration.
example (m : MarriageImpedimentReportingCase) (h : ImpedimentReportingByCanon1069 m)
    (faithful : m.actorIsFaithful) (known : m.actorKnowsImpedimentToThisMarriage) :
    m.owesDisclosureBeforeCelebration ∧
      m.disclosureToRecipientSatisfiesRecipientCondition .pastor ∧
      m.disclosureToRecipientSatisfiesRecipientCondition .localOrdinary :=
  ⟨(h ⟨faithful, known⟩).1,
    ((h ⟨faithful, known⟩).2 .pastor).mpr True.intro,
    ((h ⟨faithful, known⟩).2 .localOrdinary).mpr True.intro⟩

example (m : MarriageImpedimentReportingCase) (faithful : m.actorIsFaithful)
    (known : m.actorKnowsImpedimentToThisMarriage)
    (missing : Not m.owesDisclosureBeforeCelebration) :
    Not (ImpedimentReportingByCanon1069 m) := canon1069_known_impediment_without_report_fails m faithful known missing

example (m : MarriageImpedimentReportingCase) (h : ImpedimentReportingByCanon1069 m)
    (faithful : m.actorIsFaithful) (known : m.actorKnowsImpedimentToThisMarriage) :
    Not (m.disclosureToRecipientSatisfiesRecipientCondition .other) :=
  fun report => ((h ⟨faithful, known⟩).2 .other).mp report

example : ImpedimentReportingByCanon1069
    { actorIsFaithful := True, actorKnowsImpedimentToThisMarriage := True,
      owesDisclosureBeforeCelebration := True,
      disclosureToRecipientSatisfiesRecipientCondition := EligibleDisclosureRecipientByCanon1069,
      revelationActuallyPerformed := False } := by
  simp [ImpedimentReportingByCanon1069]

-- c.1070: prompt authentic notice must convey the completed investigation's results to the same pastor.
example (m : MarriageInvestigationNoticeCase) (h : InvestigationNoticeByCanon1070 m)
    (other : m.investigationsCompletedByOtherThanAssistingPastor) :
    m.owesNoticeToSameAssistingPastor ∧ m.owesNoticeConveyingInvestigationResults ∧
      m.owesNoticeThroughAuthenticDocument ∧ m.owesNoticeAsSoonAsPossible := h other

example (m : MarriageInvestigationNoticeCase) (other : m.investigationsCompletedByOtherThanAssistingPastor)
    (noPromptDuty : ¬ m.owesNoticeAsSoonAsPossible) :
    ¬ InvestigationNoticeByCanon1070 m := fun h => noPromptDuty (h other).2.2.2

example : InvestigationNoticeByCanon1070
    { investigationsCompletedByOtherThanAssistingPastor := True, owesNoticeToSameAssistingPastor := True,
      owesNoticeConveyingInvestigationResults := True, owesNoticeThroughAuthenticDocument := True,
      owesNoticeAsSoonAsPossible := True, noticeActuallySent := False } := by simp [InvestigationNoticeByCanon1070]

-- c.1071 p1: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : MarriageAssistanceLicenseByCanon1071 m)
    (restricted : RestrictedMarriageCaseByCanon1071 m) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : RestrictedMarriageCaseByCanon1071 m)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ MarriageAssistanceLicenseByCanon1071 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    MarriageAssistanceLicenseByCanon1071 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n1: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : VagrantMarriageByCanon1071p1i1 m)
    (restricted : m.partiesAreVagrants) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.partiesAreVagrants)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ VagrantMarriageByCanon1071p1i1 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    VagrantMarriageByCanon1071p1i1 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n2: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : CivillyBarredMarriageByCanon1071p1i2 m)
    (restricted : m.civilLawBarsOrDoesNotRecognizeMarriage) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.civilLawBarsOrDoesNotRecognizeMarriage)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ CivillyBarredMarriageByCanon1071p1i2 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    CivillyBarredMarriageByCanon1071p1i2 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n3: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : PriorNaturalObligationsByCanon1071p1i3 m)
    (restricted : m.naturalObligationsToPriorPartnerOrChildren) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.naturalObligationsToPriorPartnerOrChildren)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ PriorNaturalObligationsByCanon1071p1i3 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    PriorNaturalObligationsByCanon1071p1i3 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n4: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : PublicApostateMarriageByCanon1071p1i4 m)
    (restricted : m.partyNotoriouslyAbandonedCatholicFaith) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.partyNotoriouslyAbandonedCatholicFaith)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ PublicApostateMarriageByCanon1071p1i4 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    PublicApostateMarriageByCanon1071p1i4 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n5: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : CensuredPartyMarriageByCanon1071p1i5 m)
    (restricted : m.partyBoundByCensure) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.partyBoundByCensure)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ CensuredPartyMarriageByCanon1071p1i5 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    CensuredPartyMarriageByCanon1071p1i5 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n6: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : MinorMarriageByCanon1071p1i6 m)
    (restricted : m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ MinorMarriageByCanon1071p1i6 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    MinorMarriageByCanon1071p1i6 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p1 n7: the exact listed case restricts assistance, independent of a mandatory grant.
example (m : RestrictedMarriageAssistanceCase) (h : ProxyMarriageByCanon1071p1i7 m)
    (restricted : m.marriageByProxyDescribedByCanon1105) (licit : m.assistanceLicitUnderCanon1071) :
    AssistanceLicenseConditionByCanon1071 m := h ⟨restricted, licit⟩

example (m : RestrictedMarriageAssistanceCase) (restricted : m.marriageByProxyDescribedByCanon1105)
    (licit : m.assistanceLicitUnderCanon1071)
    (noLicense : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) (noNecessity : ¬ m.necessityForThisAssistance) :
    ¬ ProxyMarriageByCanon1071p1i7 m := fun h => (h ⟨restricted, licit⟩).elim noLicense noNecessity

example (m : RestrictedMarriageAssistanceCase) (notAssisting : ¬ m.assistanceLicitUnderCanon1071) :
    ProxyMarriageByCanon1071p1i7 m := fun h => False.elim (notAssisting h.2)

-- c.1071 p2: source conditions restrict a grant, not a requirement to grant.
example (m : RestrictedMarriageAssistanceCase) (h : MarriageOfApostateLicenseByCanon1071p2 m)
    (apostate : m.partyNotoriouslyAbandonedCatholicFaith) (grant : m.localOrdinaryGrantedLicenseForThisAssistance) :
    m.applicableCanon1125NormsObservedWithNecessaryAdaptations := h ⟨apostate, grant⟩

example (m : RestrictedMarriageAssistanceCase) (apostate : m.partyNotoriouslyAbandonedCatholicFaith)
    (grant : m.localOrdinaryGrantedLicenseForThisAssistance)
    (noAdaptedNorms : ¬ m.applicableCanon1125NormsObservedWithNecessaryAdaptations) :
    ¬ MarriageOfApostateLicenseByCanon1071p2 m := fun h => noAdaptedNorms (h ⟨apostate, grant⟩)

example (m : RestrictedMarriageAssistanceCase) (noGrant : ¬ m.localOrdinaryGrantedLicenseForThisAssistance) :
    MarriageOfApostateLicenseByCanon1071p2 m := fun h => False.elim (noGrant h.2)

-- c.1072: pastoral care, not guaranteed success of dissuasion.
example (m : PrematureMarriagePastoralCounselCase) (h : PrematureMarriagePastoralCounselByCanon1072 m)
    (pastor : m.actorIsPastorOfSouls) (youth : m.youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom) :
    m.owesCareToDissuadeYouthFromCelebratingMarriage := h ⟨pastor, youth⟩

example (m : PrematureMarriagePastoralCounselCase) (pastor : m.actorIsPastorOfSouls)
    (youth : m.youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom)
    (missing : ¬ m.owesCareToDissuadeYouthFromCelebratingMarriage) :
    ¬ PrematureMarriagePastoralCounselByCanon1072 m := fun h => missing (h ⟨pastor, youth⟩)

example : PrematureMarriagePastoralCounselByCanon1072
    { actorIsPastorOfSouls := True, youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom := True,
      owesCareToDissuadeYouthFromCelebratingMarriage := True, youthActuallyDissuaded := False } := by
  simp [PrematureMarriagePastoralCounselByCanon1072]

-- c.1073: diriment impediment causes incapacity; lack of one is not proof of capacity.
example (m : DirimentMarriageImpedimentCase) (h : DirimentEffectByCanon1073 m)
    (impediment : m.thisPartyHasDirimentImpediment) :
    m.thisPartyIncapableOfContractingMarriageValidly := h impediment

example (m : DirimentMarriageImpedimentCase) (impediment : m.thisPartyHasDirimentImpediment)
    (missing : ¬ m.thisPartyIncapableOfContractingMarriageValidly) :
    ¬ DirimentEffectByCanon1073 m :=
  canon1073_diriment_impediment_without_incapacity_fails m impediment missing

example : DirimentEffectByCanon1073
    { thisPartyHasDirimentImpediment := False, thisPartyIncapableOfContractingMarriageValidly := True } := by
  simp [DirimentEffectByCanon1073]

-- c.1074: complement classification, not merely absence of public status.
example (m : MarriagePreparation) (provable : m.impedimentCanBeProvedInExternalForum) :
    PublicImpedimentByCanon1074 m := provable

example (m : MarriagePreparation) (notProvable : ¬ m.impedimentCanBeProvedInExternalForum) :
    OccultImpedimentByCanon1074 m := notProvable

example (m : MarriagePreparation) (pub : PublicImpedimentByCanon1074 m) :
    ¬ OccultImpedimentByCanon1074 m := fun occult => occult pub

-- c.1075 p1 and p2: exclusive source competence, both divine-law declaration domains.
example (m : MarriageImpedimentAuthorityCase) (rule : DivineProhibitionDeclarationByCanon1075p1 m)
    (actor : m.authority) (supreme : m.isSupremeEcclesiasticalAuthority actor) :
    m.canAuthenticallyDeclareWhenDivineLawProhibitsMarriage actor ∧
      m.canAuthenticallyDeclareWhenDivineLawDirimentsMarriage actor :=
  ⟨(rule actor).1.mpr supreme, (rule actor).2.mpr supreme⟩

example (m : MarriageImpedimentAuthorityCase) (rule : DivineProhibitionDeclarationByCanon1075p1 m)
    (actor : m.authority) (notSupreme : ¬ m.isSupremeEcclesiasticalAuthority actor) :
    ¬ m.canAuthenticallyDeclareWhenDivineLawProhibitsMarriage actor ∧
      ¬ m.canAuthenticallyDeclareWhenDivineLawDirimentsMarriage actor :=
  ⟨fun h => notSupreme ((rule actor).1.mp h), fun h => notSupreme ((rule actor).2.mp h)⟩

example (m : MarriageImpedimentAuthorityCase) (actor : m.authority)
    (supreme : m.isSupremeEcclesiasticalAuthority actor)
    (missingDiriment : ¬ m.canAuthenticallyDeclareWhenDivineLawDirimentsMarriage actor) :
    ¬ DivineProhibitionDeclarationByCanon1075p1 m :=
  fun h => missingDiriment ((h actor).2.mpr supreme)

example (m : MarriageImpedimentAuthorityCase) (rule : NewBaptizedImpedimentByCanon1075p2 m)
    (actor : m.authority) (supreme : m.isSupremeEcclesiasticalAuthority actor) :
    m.canEstablishAdditionalImpedimentsForBaptized actor := (rule actor).mpr supreme

example (m : MarriageImpedimentAuthorityCase) (rule : NewBaptizedImpedimentByCanon1075p2 m)
    (actor : m.authority) (notSupreme : ¬ m.isSupremeEcclesiasticalAuthority actor) :
    ¬ m.canEstablishAdditionalImpedimentsForBaptized actor := fun h => notSupreme ((rule actor).mp h)

example (m : MarriageImpedimentAuthorityCase) (actor : m.authority)
    (otherAuthority : ¬ m.isSupremeEcclesiasticalAuthority actor)
    (permission : m.canEstablishAdditionalImpedimentsForBaptized actor) :
    ¬ NewBaptizedImpedimentByCanon1075p2 m := fun rule => otherAuthority ((rule actor).mp permission)

-- c.1077 p1: particular, temporary, grave and persisting cause, own subject or presence.
example (m : TemporaryMarriageProhibitionCase) (h : TemporaryMarriageProhibitionByCanon1077p1 m)
    (localOrdinary : m.actorIsLocalOrdinary) (ownSubject : m.partyIsOwnSubjectWhereverResiding)
    (particular : m.particularMarriageCase) (grave : m.graveCause) (persists : m.graveCausePersists)
    (duration : m.prohibitionLimitedInTimeToDurationOfCause) :
    m.ordinaryMayProhibitThisMarriageUnderCanon1077p1 :=
  h.mpr ⟨localOrdinary, Or.inl ownSubject, particular, grave, persists, duration⟩

example (m : TemporaryMarriageProhibitionCase) (h : TemporaryMarriageProhibitionByCanon1077p1 m)
    (localOrdinary : m.actorIsLocalOrdinary) (present : m.partyActuallyPresentInOwnTerritory)
    (particular : m.particularMarriageCase) (grave : m.graveCause) (persists : m.graveCausePersists)
    (duration : m.prohibitionLimitedInTimeToDurationOfCause) :
    m.ordinaryMayProhibitThisMarriageUnderCanon1077p1 :=
  h.mpr ⟨localOrdinary, Or.inr present, particular, grave, persists, duration⟩

example (m : TemporaryMarriageProhibitionCase) (h : TemporaryMarriageProhibitionByCanon1077p1 m)
    (ceased : ¬ m.graveCausePersists) : ¬ m.ordinaryMayProhibitThisMarriageUnderCanon1077p1 :=
  fun faculty => ceased (h.mp faculty).2.2.2.2.1

example (m : TemporaryMarriageProhibitionCase) (h : TemporaryMarriageProhibitionByCanon1077p1 m)
    (general : ¬ m.particularMarriageCase) : ¬ m.ordinaryMayProhibitThisMarriageUnderCanon1077p1 :=
  fun faculty => general (h.mp faculty).2.2.1

example : TemporaryMarriageProhibitionByCanon1077p1
    { actorIsLocalOrdinary := True, partyIsOwnSubjectWhereverResiding := True,
      partyActuallyPresentInOwnTerritory := False, particularMarriageCase := True,
      graveCause := True, graveCausePersists := True, prohibitionLimitedInTimeToDurationOfCause := True,
      ordinaryMayProhibitThisMarriageUnderCanon1077p1 := True, prohibitionActuallyIssued := False } := by
  simp [TemporaryMarriageProhibitionByCanon1077p1]

-- c.1077 p2: a separate supreme-authority faculty.
example (m : MarriageImpedimentAuthorityCase) (h : DirimentClauseAuthorityByCanon1077p2 m)
    (actor : m.authority) (supreme : m.isSupremeEcclesiasticalAuthority actor) :
    m.canAddDirimentClauseToMarriageProhibition actor := (h actor).mpr supreme

example (m : MarriageImpedimentAuthorityCase) (h : DirimentClauseAuthorityByCanon1077p2 m)
    (actor : m.authority) (notSupreme : ¬ m.isSupremeEcclesiasticalAuthority actor) :
    ¬ m.canAddDirimentClauseToMarriageProhibition actor := fun grant => notSupreme ((h actor).mp grant)

example (m : MarriageImpedimentAuthorityCase) (actor : m.authority)
    (notSupreme : ¬ m.isSupremeEcclesiasticalAuthority actor)
    (grant : m.canAddDirimentClauseToMarriageProhibition actor) :
    ¬ DirimentClauseAuthorityByCanon1077p2 m := fun h => notSupreme ((h actor).mp grant)

-- c.1078 p1: the faculty scope, independent of cause-specific and other exercise requirements.
example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (actor : m.actorIsLocalOrdinary) (ownSubject : m.partyIsOwnSubjectWhereverResiding)
    (ecclesiastical : m.impedimentOfEcclesiasticalLaw)
    (notReserved : Not (ReservedMarriageImpedimentsByCanon1078p2 m))
    (dispensable : Not (ConsanguinityExcludedFromDispensationByCanon1078p3 m)) :
    m.ordinaryHasDispensingFacultyUnderCanon1078p1 :=
  h.mpr (And.intro actor (And.intro (Or.inl ownSubject) (And.intro ecclesiastical (And.intro notReserved dispensable))))

example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (actor : m.actorIsLocalOrdinary) (present : m.partyActuallyPresentInOwnTerritory)
    (ecclesiastical : m.impedimentOfEcclesiasticalLaw)
    (notReserved : Not (ReservedMarriageImpedimentsByCanon1078p2 m))
    (dispensable : Not (ConsanguinityExcludedFromDispensationByCanon1078p3 m)) :
    m.ordinaryHasDispensingFacultyUnderCanon1078p1 :=
  h.mpr (And.intro actor (And.intro (Or.inr present) (And.intro ecclesiastical (And.intro notReserved dispensable))))

example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (notSubject : Not m.partyIsOwnSubjectWhereverResiding) (notPresent : Not m.partyActuallyPresentInOwnTerritory) :
    Not m.ordinaryHasDispensingFacultyUnderCanon1078p1 :=
  fun faculty => (h.mp faculty).2.1.elim notSubject notPresent

example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (reserved : ReservedMarriageImpedimentsByCanon1078p2 m) :
    Not m.ordinaryHasDispensingFacultyUnderCanon1078p1 :=
  canon1078p1_reserved_impediment_blocks_ordinary_dispensation m h reserved

-- The same faculty classification persists if an actual grant is illicit.
example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m) :
    OrdinaryDispensationScopeByCanon1078p1
      { m with
        actorMayLawfullyGrantDispensationFromThisImpediment := False
        dispensationActuallyGranted := True } :=
  (canon1078p1_faculty_scope_independent_of_actual_or_lawful_grant m False True).mpr h

-- The c.90 facts refer to the separately reviewed grant; the local c.1078
-- faculty scope does not certify its exercise or same-act legal applicability.
example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (faculty : m.ordinaryHasDispensingFacultyUnderCanon1078p1) (c : CauseCase)
    (sufficient : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .sufficient) :
    And m.ordinaryHasDispensingFacultyUnderCanon1078p1 (JustReasonableCauseAssessed c) :=
  And.intro (h.mpr (h.mp faculty)) (sufficient_status_in_coherent_assessment_includes_context c sufficient)

example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (faculty : m.ordinaryHasDispensingFacultyUnderCanon1078p1) (c : CauseCase)
    (insufficient : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .insufficient) :
    And m.ordinaryHasDispensingFacultyUnderCanon1078p1 (IllicitForInsufficientCauseByCanon90p1 c) :=
  And.intro (h.mpr (h.mp faculty)) (.insufficient insufficient)

example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (faculty : m.ordinaryHasDispensingFacultyUnderCanon1078p1) (c : CauseCase)
    (doubt : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .doubtOfSufficiency) :
    And m.ordinaryHasDispensingFacultyUnderCanon1078p1 (ValidAndLicitUnderDoubtByCanon90p2 c) :=
  And.intro (h.mpr (h.mp faculty)) (adjudicated_doubt_gives_valid_and_licit_canon90_route c doubt)

example (m : MarriageImpedimentDispensationCase) (h : OrdinaryDispensationScopeByCanon1078p1 m)
    (faculty : m.ordinaryHasDispensingFacultyUnderCanon1078p1) (c : CauseCase)
    (unknown : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .unknown) :
    And m.ordinaryHasDispensingFacultyUnderCanon1078p1
      (And (Not (IllicitForInsufficientCauseByCanon90p1 c)) (Not (ValidAndLicitUnderDoubtByCanon90p2 c))) :=
  And.intro (h.mpr (h.mp faculty)) (unknown_cause_does_not_create_insufficient_cause_finding c unknown)

-- c.1078 p2 and its two items: this same reservation excludes ordinary competence.
example (m : MarriageImpedimentDispensationCase)
    (order : m.impedimentArisesFromSacredOrders) : ReservedMarriageImpedimentsByCanon1078p2 m :=
  Or.inl (Or.inl order)

example (m : MarriageImpedimentDispensationCase)
    (vow : m.impedimentArisesFromPublicPerpetualVowOfChastity)
    (institute : m.vowMadeInReligiousInstituteOfPontificalRight) : ReservedImpedimentByCanon1078p2i1 m :=
  Or.inr ⟨vow, institute⟩

example (m : MarriageImpedimentDispensationCase) (noOrders : ¬ m.impedimentArisesFromSacredOrders)
    (notPontifical : ¬ m.vowMadeInReligiousInstituteOfPontificalRight) :
    ¬ ReservedImpedimentByCanon1078p2i1 m :=
  fun h => h.elim noOrders (fun vow => notPontifical vow.2)

example (m : MarriageImpedimentDispensationCase)
    (sameCrime : m.impedimentIsCrimeImpedimentForThoseSameFacts)
    (crime : m.crimeFactsForThisMarriage.causedSpouseDeathToMarrySpecificPerson ∨
      m.crimeFactsForThisMarriage.mutuallyCooperatedInSpouseDeath) :
    ReservedMarriageImpedimentsByCanon1078p2 m := Or.inr ⟨sameCrime, crime⟩

example (m : MarriageImpedimentDispensationCase)
    (sameCrime : m.impedimentIsCrimeImpedimentForThoseSameFacts)
    (noDeath : ¬ m.crimeFactsForThisMarriage.causedSpouseDeathToMarrySpecificPerson)
    (noCooperation : ¬ m.crimeFactsForThisMarriage.mutuallyCooperatedInSpouseDeath) :
    ¬ ReservedImpedimentByCanon1078p2i2 m :=
  fun h => h.2.elim noDeath noCooperation

example (m : MarriageImpedimentDispensationCase)
    (notSameCrime : ¬ m.impedimentIsCrimeImpedimentForThoseSameFacts) :
    ¬ ReservedImpedimentByCanon1078p2i2 m := fun h => notSameCrime h.1

example (m : MarriageImpedimentDispensationCase)
    (none1 : ¬ ReservedImpedimentByCanon1078p2i1 m)
    (none2 : ¬ ReservedImpedimentByCanon1078p2i2 m) :
    ¬ ReservedMarriageImpedimentsByCanon1078p2 m := fun h => h.elim none1 none2

-- c.1078 p3: absolute legal non-dispensability, separate from occurrence of an attempted grant.
example (m : MarriageImpedimentDispensationCase) (h : NonDispensableConsanguinityByCanon1078p3 m)
    (direct : m.consanguinityDirectLine) : ¬ m.actorMayLawfullyGrantDispensationFromThisImpediment :=
  h (Or.inl direct)

example (m : MarriageImpedimentDispensationCase) (h : NonDispensableConsanguinityByCanon1078p3 m)
    (collateral : m.consanguinityCollateralSecondDegree)
    (_actualGrant : m.dispensationActuallyGranted) : ¬ m.actorMayLawfullyGrantDispensationFromThisImpediment :=
  h (Or.inr collateral)

example (m : MarriageImpedimentDispensationCase)
    (other : ¬ ConsanguinityExcludedFromDispensationByCanon1078p3 m) :
    NonDispensableConsanguinityByCanon1078p3 m := fun kinship => False.elim (other kinship)

-- c.1079 p3: plain danger of death and occult classification, either forum variant.
example (m : EmergencyMarriageDispensationCase) (h : ConfessorEmergencyDispensationByCanon1079p3 m)
    (danger : m.dangerOfDeath) (_notUrgent : ¬ m.urgentDangerOfDeath)
    (confessor : m.confessor) (occult : m.occultImpediment)
    (ecclesiastical : m.impedimentIsEcclesiasticalPublicOrOccult)
    (dispensable : Not m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    m.confessorHasCanon1079p3InternalFacultyWithinConfession ∧
      m.confessorHasCanon1079p3InternalFacultyOutsideConfession :=
  ⟨h.1.mpr ⟨danger, confessor, occult, ecclesiastical, dispensable⟩,
    h.2.mpr ⟨danger, confessor, occult, ecclesiastical, dispensable⟩⟩

example (m : EmergencyMarriageDispensationCase) (h : ConfessorEmergencyDispensationByCanon1079p3 m)
    (publicProof : m.impedimentCanBeProvedInExternalForum) :
    ¬ m.confessorHasCanon1079p3InternalFacultyWithinConfession :=
  fun faculty => (h.1.mp faculty).2.2.1 publicProof

example (m : EmergencyMarriageDispensationCase) (h : ConfessorEmergencyDispensationByCanon1079p3 m)
    (noDanger : ¬ m.dangerOfDeath) :
    ¬ m.confessorHasCanon1079p3InternalFacultyOutsideConfession :=
  fun faculty => noDanger (h.2.mp faculty).1

-- c.1079 p1: urgent danger preserves both ordinary faculties within their scopes.
example (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p1 m)
    (danger : m.urgentDangerOfDeath)
    (scope : Or m.partyIsLocalOrdinarySubject m.partyActuallyPresentInOrdinaryTerritory)
    (ecclesiastical : m.impedimentIsEcclesiasticalPublicOrOccult)
    (noAbsoluteBar : Not m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity)
    (notPresbyterate : Not m.impedimentArisesFromPresbyterate) :
    And m.localOrdinaryHasCanon1079p1FormFaculty m.localOrdinaryHasCanon1079p1ImpedimentFaculty :=
  And.intro (h.1.mpr (And.intro danger scope)) (h.2.mpr (And.intro danger (And.intro scope
    (And.intro ecclesiastical (And.intro noAbsoluteBar notPresbyterate)))))

example (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p1 m)
    (danger : m.urgentDangerOfDeath) (scope : Or m.partyIsLocalOrdinarySubject m.partyActuallyPresentInOrdinaryTerritory)
    (_absoluteBar : m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    m.localOrdinaryHasCanon1079p1FormFaculty := h.1.mpr (And.intro danger scope)

-- c.1079 p2: the same impediment scope is retained for the source-named alternative minister.
example (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p2 m)
    (danger : m.urgentDangerOfDeath) (unreachable : m.localOrdinaryCannotBeReached)
    (scope : Or m.partyIsLocalOrdinarySubject m.partyActuallyPresentInOrdinaryTerritory)
    (pastor : m.ministerIsParishPastor) (ecclesiastical : m.impedimentIsEcclesiasticalPublicOrOccult)
    (noAbsoluteBar : Not m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity)
    (notPresbyterate : Not m.impedimentArisesFromPresbyterate) :
    m.ministerHasCanon1079p2ImpedimentFaculty :=
  h.2.mpr (And.intro danger (And.intro unreachable (And.intro scope (And.intro (Or.inl pastor)
    (And.intro ecclesiastical (And.intro noAbsoluteBar notPresbyterate))))))

example (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p2 m)
    (danger : m.urgentDangerOfDeath) (unreachable : m.localOrdinaryCannotBeReached)
    (scope : Or m.partyIsLocalOrdinarySubject m.partyActuallyPresentInOrdinaryTerritory)
    (pastor : m.ministerIsParishPastor)
    (_absoluteBar : m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    m.ministerHasCanon1079p2FormFaculty :=
  h.1.mpr (And.intro danger (And.intro unreachable (And.intro scope (Or.inl pastor))))

-- The absolute c.1078 p3 non-dispensability remains a boundary in c.1079.
example (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p1 m)
    (kinship : m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    Not m.localOrdinaryHasCanon1079p1ImpedimentFaculty :=
  fun faculty => (h.2.mp faculty).2.2.2.1 kinship

example (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p2 m)
    (kinship : m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    Not m.ministerHasCanon1079p2ImpedimentFaculty :=
  fun faculty => (h.2.mp faculty).2.2.2.2.2.1 kinship

example (m : EmergencyMarriageDispensationCase) (h : ConfessorEmergencyDispensationByCanon1079p3 m)
    (kinship : m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    Not m.confessorHasCanon1079p3InternalFacultyOutsideConfession :=
  fun faculty => (h.2.mp faculty).2.2.2.2 kinship

-- c.1080 p1: fully prepared, grave delay, named actor, and dispensable impediment.
example (m : ImmediateMarriageDispensationCase) (h : ImmediateMarriageDispensationByCanon1080p1 m)
    (prepared : m.impedimentDiscoveredWhenAllPreparedForWedding)
    (danger : m.delayRisksProbableGraveEvil) (unavailable : m.cannotObtainDispensationFromCompetentAuthorityInTime)
    (localOrdinary : m.impediment.actorIsLocalOrdinary)
    (subject : m.impediment.partyIsOwnSubjectWhereverResiding)
    (dispensable : DispensableImpedimentByCanon1080 m) :
    m.immediateMarriageDispensationFacultyUnderCanon1080p1 :=
  h.mpr ⟨prepared, danger, unavailable, Or.inl ⟨localOrdinary, Or.inl subject⟩, dispensable⟩

example (m : ImmediateMarriageDispensationCase) (h : ImmediateMarriageDispensationByCanon1080p1 m)
    (prepared : m.impedimentDiscoveredWhenAllPreparedForWedding)
    (danger : m.delayRisksProbableGraveEvil) (unavailable : m.cannotObtainDispensationFromCompetentAuthorityInTime)
    (occult : m.isOccultCase) (confessor : m.actorIsConfessor)
    (conditions : m.prescribedCanon1079p3ConditionsForThisConfessorInCanon1080CaseObserved)
    (dispensable : DispensableImpedimentByCanon1080 m) (_noActualGrant : ¬ m.dispensationActuallyGranted) :
    m.immediateMarriageDispensationFacultyUnderCanon1080p1 :=
  h.mpr ⟨prepared, danger, unavailable, Or.inr ⟨occult, Or.inr ⟨confessor, conditions⟩⟩, dispensable⟩

example (m : ImmediateMarriageDispensationCase) (h : ImmediateMarriageDispensationByCanon1080p1 m)
    (reserved : ReservedImpedimentByCanon1078p2i1 m.impediment) :
    ¬ m.immediateMarriageDispensationFacultyUnderCanon1080p1 :=
  fun faculty => (h.mp faculty).2.2.2.2.2.1 reserved

example (m : ImmediateMarriageDispensationCase) (h : ImmediateMarriageDispensationByCanon1080p1 m)
    (notOrdinary : ¬ m.impediment.actorIsLocalOrdinary) (notOccult : ¬ m.isOccultCase) :
    ¬ m.immediateMarriageDispensationFacultyUnderCanon1080p1 := by
  intro faculty
  rcases (h.mp faculty).2.2.2.1 with ordinary | other
  · exact notOrdinary ordinary.1
  · exact notOccult other.1

-- c.1080 p2: convalidation has same scope but different triggering facts.
example (m : ImmediateMarriageDispensationCase) (h : MarriageConvalidationDispensationByCanon1080p2 m)
    (danger : m.delayRisksProbableGraveEvil)
    (recourseUnavailable : NoTimelyCompetentRecourseByCanon1080p2 m)
    (actor : CompetentActorByCanon1080 m) (dispensable : DispensableImpedimentByCanon1080 m)
    (_notPrepared : ¬ m.impedimentDiscoveredWhenAllPreparedForWedding) :
    m.convalidationDispensationFacultyUnderCanon1080p2 := h.mpr ⟨danger, recourseUnavailable, actor, dispensable⟩

example (m : ImmediateMarriageDispensationCase) (h : MarriageConvalidationDispensationByCanon1080p2 m)
    (reserved : ReservedImpedimentByCanon1078p2i1 m.impediment) :
    ¬ m.convalidationDispensationFacultyUnderCanon1080p2 :=
  fun faculty => (h.mp faculty).2.2.2.2.1 reserved

example (m : ImmediateMarriageDispensationCase) (h : MarriageConvalidationDispensationByCanon1080p2 m)
    (timely : ¬ NoTimelyCompetentRecourseByCanon1080p2 m) :
    ¬ m.convalidationDispensationFacultyUnderCanon1080p2 :=
  fun faculty => timely (h.mp faculty).2.1

-- Recourse to a local Ordinary without competence for the same impediment
-- is not an available competent route, but a timely competent route blocks it.
example (m : ImmediateMarriageDispensationCase)
    (noSeeRecourse : m.noTimeForRecourseToApostolicSee)
    (ordinaryNotCompetent : Not m.localOrdinaryCompetentToDispenseThisImpediment)
    (_ordinaryReachable : Not m.noTimeForRecourseToLocalOrdinary) :
    NoTimelyCompetentRecourseByCanon1080p2 m :=
  And.intro noSeeRecourse (fun ordinaryCompetent => False.elim (ordinaryNotCompetent ordinaryCompetent))

example (m : ImmediateMarriageDispensationCase)
    (ordinaryCompetent : m.localOrdinaryCompetentToDispenseThisImpediment)
    (ordinaryReachable : Not m.noTimeForRecourseToLocalOrdinary) :
    Not (NoTimelyCompetentRecourseByCanon1080p2 m) :=
  fun unavailable => ordinaryReachable (unavailable.2 ordinaryCompetent)

example (m : ImmediateMarriageDispensationCase) (h : MarriageConvalidationDispensationByCanon1080p2 m)
    (ordinaryCompetent : m.localOrdinaryCompetentToDispenseThisImpediment)
    (ordinaryReachable : Not m.noTimeForRecourseToLocalOrdinary) :
    Not m.convalidationDispensationFacultyUnderCanon1080p2 :=
  fun faculty => ordinaryReachable ((h.mp faculty).2.1.2 ordinaryCompetent)

-- c.1081: duty attaches to actual external-forum grant by named actor.
example (m : ExternalMarriageDispensationRecordCase) (h : DispensationRecordByCanon1081 m)
    (actor : m.actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2)
    (grant : m.externalForumDispensationActuallyGrantedByActor) :
    m.owesImmediateNotificationToLocalOrdinaryOfDispensation ∧
      m.dispensationMustBeEnteredInMarriageRegister := h ⟨actor, grant⟩

example (m : ExternalMarriageDispensationRecordCase)
    (scope : m.actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2 ∧
      m.externalForumDispensationActuallyGrantedByActor)
    (missing : ¬ m.dispensationMustBeEnteredInMarriageRegister) :
    ¬ DispensationRecordByCanon1081 m := fun h => missing (h scope).2

example : DispensationRecordByCanon1081
    { actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2 := True,
      externalForumDispensationActuallyGrantedByActor := True,
      owesImmediateNotificationToLocalOrdinaryOfDispensation := True,
      dispensationMustBeEnteredInMarriageRegister := True, reportActuallySent := False,
      recordActuallyMade := False } := by simp [DispensationRecordByCanon1081]

-- c.1082: nonsacramental internal forum and independently scoped rescript exceptions.
example (m : InternalMarriageDispensationRecordCase) (h : InternalForumDispensationRecordByCanon1082 m)
    (dispensed : m.dispensationActuallyGrantedFromOccultImpediment)
    (forum : m.forumIsNonsacramentalInternalForum)
    (noRegisterOverride : Not m.penitentiaryRescriptOverridesSecretRegisterRequirement)
    (noExternalOverride : Not m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect)
    (publicLater : m.formerlyOccultImpedimentLaterBecomesPublic) :
    And m.dispensationMustBeRecordedInBookKeptInSecretCuriaArchive
      (Not m.furtherExternalForumDispensationNeededForThatSameImpediment) :=
  And.intro (canon1082_nonsacramental_internal_dispensation_requires_secret_register m h dispensed forum noRegisterOverride)
    (canon1082_later_publicity_needs_no_additional_external_grant_absent_applicable_override
      m h dispensed forum noExternalOverride publicLater)

example (m : InternalMarriageDispensationRecordCase) (h : InternalForumDispensationRecordByCanon1082 m)
    (scope : And m.dispensationActuallyGrantedFromOccultImpediment m.forumIsNonsacramentalInternalForum)
    (noExternalOverride : Not m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect)
    (publicLater : m.formerlyOccultImpedimentLaterBecomesPublic)
    (need : m.furtherExternalForumDispensationNeededForThatSameImpediment) :
    False := (h scope).2 (And.intro noExternalOverride publicLater) need

-- An external-effect-only override cannot eliminate the register duty.
example (m : InternalMarriageDispensationRecordCase) (h : InternalForumDispensationRecordByCanon1082 m)
    (scope : And m.dispensationActuallyGrantedFromOccultImpediment m.forumIsNonsacramentalInternalForum)
    (_externalOverride : m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect)
    (noRegisterOverride : Not m.penitentiaryRescriptOverridesSecretRegisterRequirement) :
    m.dispensationMustBeRecordedInBookKeptInSecretCuriaArchive := (h scope).1 noRegisterOverride

-- A register-only override cannot eliminate the later publicity consequence.
example (m : InternalMarriageDispensationRecordCase) (h : InternalForumDispensationRecordByCanon1082 m)
    (scope : And m.dispensationActuallyGrantedFromOccultImpediment m.forumIsNonsacramentalInternalForum)
    (_registerOverride : m.penitentiaryRescriptOverridesSecretRegisterRequirement)
    (noExternalOverride : Not m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect)
    (publicLater : m.formerlyOccultImpedimentLaterBecomesPublic) :
    Not m.furtherExternalForumDispensationNeededForThatSameImpediment :=
  (h scope).2 (And.intro noExternalOverride publicLater)

example (m : InternalMarriageDispensationRecordCase)
    (registerOverride : m.penitentiaryRescriptOverridesSecretRegisterRequirement)
    (externalOverride : m.penitentiaryRescriptOverridesNoFurtherExternalDispensationEffect) :
    InternalForumDispensationRecordByCanon1082 m :=
  fun _ => And.intro (fun absent => False.elim (absent registerOverride))
    (fun scope => False.elim (scope.1 externalOverride))

example (m : InternalMarriageDispensationRecordCase) (notNonsacramental : Not m.forumIsNonsacramentalInternalForum) :
    InternalForumDispensationRecordByCanon1082 m := fun scope => False.elim (notNonsacramental scope.2)

-- c.1083 p1: each unmet threshold requires its own applicable dispensation.
example (m : MarriageAgeRuleCase) (h : MarriageAgeByCanon1083p1 m)
    (allowed : m.ageRuleAllowsValidContracting)
    (noMaleDispensation : Not m.lawfulApplicableDispensationFromMalePartyAgeImpediment)
    (noFemaleDispensation : Not m.lawfulApplicableDispensationFromFemalePartyAgeImpediment) :
    MarriageAgeThresholdMetByCanon1083p1 m :=
  canon1083p1_minimum_age_thresholds_are_separate_by_sex m h allowed noMaleDispensation noFemaleDispensation

example (m : MarriageAgeRuleCase) (h : MarriageAgeByCanon1083p1 m)
    (underAge : m.femalePartyCompletedAge < 14) (noDispensation : Not m.lawfulApplicableDispensationFromFemalePartyAgeImpediment) :
    Not m.ageRuleAllowsValidContracting :=
  fun allowed => (h allowed).2.elim (Nat.not_le_of_lt underAge) noDispensation

example : MarriageAgeByCanon1083p1
    { malePartyCompletedAge := 15, femalePartyCompletedAge := 14,
      lawfulApplicableDispensationFromMalePartyAgeImpediment := True,
      lawfulApplicableDispensationFromFemalePartyAgeImpediment := False,
      ageRuleAllowsValidContracting := True } := by
  simp [MarriageAgeByCanon1083p1]

example : MarriageAgeThresholdMetByCanon1083p1
    { malePartyCompletedAge := 16, femalePartyCompletedAge := 14,
      lawfulApplicableDispensationFromMalePartyAgeImpediment := False,
      lawfulApplicableDispensationFromFemalePartyAgeImpediment := False,
      ageRuleAllowsValidContracting := False } := by
  simp [MarriageAgeThresholdMetByCanon1083p1]

example : Not (MarriageAgeByCanon1083p1
    { malePartyCompletedAge := 15, femalePartyCompletedAge := 13,
      lawfulApplicableDispensationFromMalePartyAgeImpediment := True,
      lawfulApplicableDispensationFromFemalePartyAgeImpediment := False,
      ageRuleAllowsValidContracting := True }) := by
  simp [MarriageAgeByCanon1083p1]

example : MarriageAgeByCanon1083p1
    { malePartyCompletedAge := 15, femalePartyCompletedAge := 13,
      lawfulApplicableDispensationFromMalePartyAgeImpediment := True,
      lawfulApplicableDispensationFromFemalePartyAgeImpediment := True,
      ageRuleAllowsValidContracting := True } := by
  simp [MarriageAgeByCanon1083p1]

-- c.1083 p2: authority's capability and licit-age requirement, not proof of actual issuance.
example (m : ConferenceMarriageAgeRuleCase) (h : HigherMarriageAgeByCanon1083p2 m)
    (conference : m.authorityIsCompetentEpiscopalConference) :
    m.conferenceMayEstablishHigherAgeForLicitCelebration := h.1.mpr conference

example (m : ConferenceMarriageAgeRuleCase) (h : HigherMarriageAgeByCanon1083p2 m)
    (notConference : ¬ m.authorityIsCompetentEpiscopalConference) :
    ¬ m.conferenceMayEstablishHigherAgeForLicitCelebration := fun faculty => notConference (h.1.mp faculty)

example (m : ConferenceMarriageAgeRuleCase) (h : HigherMarriageAgeByCanon1083p2 m)
    (issued : m.applicableHigherAgeEstablishedByConference)
    (missing : ¬ m.partiesMeetApplicableHigherAge) (noException : ¬ m.lawfulExceptionToHigherAgeRuleApplies) :
    ¬ m.ageRuleAllowsLicitCelebration := fun allowed => (h.2 ⟨issued, allowed⟩).elim missing noException

example : HigherMarriageAgeByCanon1083p2
    { authorityIsCompetentEpiscopalConference := True, conferenceMayEstablishHigherAgeForLicitCelebration := True,
      applicableHigherAgeEstablishedByConference := False, partiesMeetApplicableHigherAge := False,
      lawfulExceptionToHigherAgeRuleApplies := False, ageRuleAllowsLicitCelebration := False } := by
  simp [HigherMarriageAgeByCanon1083p2]

-- c.1084 p1: specific coeundi condition, antecedent and perpetual, both alternatives.
example (m : MarriageImpotenceCase) (h : ImpotenceByCanon1084p1 m)
    (party : m.affectedPersonIsEitherParty) (coeundi : m.impotenceToHaveIntercourse)
    (antecedent : m.impotenceAntecedentToMarriage) (perpetual : m.impotencePerpetual)
    (relative : m.impotenceRelative) : m.marriageInvalidDueToThisImpotence :=
  h ⟨party, coeundi, antecedent, perpetual, Or.inr relative⟩

example (m : MarriageImpotenceCase) (h : ImpotenceByCanon1084p1 m)
    (party : m.affectedPersonIsEitherParty) (coeundi : m.impotenceToHaveIntercourse)
    (antecedent : m.impotenceAntecedentToMarriage) (perpetual : m.impotencePerpetual)
    (absolute : m.impotenceAbsolute) : m.marriageInvalidDueToThisImpotence :=
  h ⟨party, coeundi, antecedent, perpetual, Or.inl absolute⟩

example (m : MarriageImpotenceCase) (missing : ¬ m.impotenceToHaveIntercourse) :
    ¬ QualifiedDirimentImpotenceByCanon1084p1 m := fun h => missing h.2.1

example (m : MarriageImpotenceCase) (missing : ¬ m.impotencePerpetual) :
    ImpotenceByCanon1084p1 m := fun h => False.elim (missing h.2.2.2.1)

-- c.1084 p2: each kind of persisting doubt prohibits action on that ground alone.
example (m : MarriageImpotenceCase) (h : DoubtfulImpotenceByCanon1084p2 m)
    (legal : m.impotenceImpedimentDoubtOfLaw) (persists : m.suchDoubtStillPersists) :
    ¬ m.marriageMayBeImpededOnGroundOfThisDoubtAlone ∧ ¬ m.marriageMayBeDeclaredNullOnGroundOfThisDoubtAlone :=
  h ⟨Or.inl legal, persists⟩

example (m : MarriageImpotenceCase) (h : DoubtfulImpotenceByCanon1084p2 m)
    (factual : m.impotenceImpedimentDoubtOfFact) (persists : m.suchDoubtStillPersists)
    (_independentGround : m.marriageNullityDeclaredForOtherProvenGround) :
    ¬ m.marriageMayBeDeclaredNullOnGroundOfThisDoubtAlone := (h ⟨Or.inr factual, persists⟩).2

example (m : MarriageImpotenceCase) (ended : ¬ m.suchDoubtStillPersists) :
    DoubtfulImpotenceByCanon1084p2 m := fun scope => False.elim (ended scope.2)

-- c.1084 p3: sterility itself has no diriment/prohibitive effect; c.1098 remains distinct.
example (m : MarriageSterilityCase) (h : SterilityByCanon1084p3 m) (sterile : m.sterility) :
    ¬ m.sterilityInItselfProhibitsMarriage ∧ ¬ m.sterilityInItselfInvalidatesMarriage := h sterile

example (m : MarriageSterilityCase) (sterile : m.sterility) (prohibited : m.sterilityInItselfProhibitsMarriage) :
    ¬ SterilityByCanon1084p3 m := fun rule => (rule sterile).1 prohibited

example (m : MarriageSterilityCase) (h : SterilityByCanon1084p3 m)
    (sterile : m.sterility)
    (dolus : DolusByCanon1098 m.marriageFactsForIndependentLegalGrounds)
    (deception : m.marriageFactsForIndependentLegalGrounds.deceivedByDolusToObtainConsent ∧
      m.marriageFactsForIndependentLegalGrounds.otherPartyQualityGravelyPerturbsConjugalLife) :
    ¬ m.sterilityInItselfInvalidatesMarriage ∧ m.marriageFactsForIndependentLegalGrounds.marriageInvalid :=
  ⟨(h sterile).2, dolus deception⟩

-- c.1085 p1: an established prior bond precludes a valid new attempt.
example (m : MarriagePreparation) (rule : PriorBondByCanon1085p1 m)
    (bond : m.priorMarriageBond) : m.marriageInvalid :=
  canon1085p1_prior_bond_precludes_valid_marriage_attempt m rule bond

example (m : MarriagePreparation) (bond : m.priorMarriageBond) (missing : Not m.marriageInvalid) :
    Not (PriorBondByCanon1085p1 m) := fun rule => missing (rule bond)

example (m : MarriagePreparation) (_noBond : Not m.priorMarriageBond)
    (otherInvalidity : m.marriageInvalid) : PriorBondByCanon1085p1 m := fun _ => otherInvalidity

-- The downstream reviewed route requires the same assistance scope and cannot
-- trigger from a restricted marriage classification alone.
open CanonLaw.Stage5.BooksIVVIIApplicability in
example (c : CanonLaw.Stage5.LegislativeApplicability.Case) (m : RestrictedMarriageAssistanceCase)
    (route : Canon1071ReviewedRoute c m)
    (restricted : RestrictedMarriageCaseByCanon1071 m) :
    AssistanceLicenseConditionByCanon1071 m :=
  canon1071_restricted_case_needs_license_or_necessity c m route restricted

open CanonLaw.Stage5.BooksIVVIIApplicability in
example (c : CanonLaw.Stage5.LegislativeApplicability.Case) (m : RestrictedMarriageAssistanceCase)
    (notLicit : Not m.assistanceLicitUnderCanon1071) : Not (Canon1071ReviewedRoute c m) :=
  fun route => notLicit route.2.2.1

#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1064_missing_ordinary_assistance_blocks_marriage_care
#print axioms CanonLaw.Stage4.Matrimony.canon1064_ordinary_owes_due_organization_and_opportune_expert_hearing
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1065p1_missing_prior_confirmation_duty_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1065p1_owes_confirmation_before_admission_if_possible
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1065p2_missing_penitential_eucharistic_preparation_blocks_rule
#print axioms CanonLaw.Stage4.Matrimony.canon1065p2_penitential_and_eucharistic_preparation_is_commended
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1066_missing_established_liceity_blocks_proceeding
#print axioms CanonLaw.Stage4.Matrimony.canon1066_proceeding_requires_established_validity_and_liceity_clearance
#print axioms CanonLaw.Stage4.Matrimony.canon1067_conference_sets_marriage_investigation_procedure
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1067_missing_conference_procedure_blocks_investigation
#print axioms CanonLaw.Stage4.Matrimony.canon1068_death_danger_uses_party_affirmation_when_other_proof_absent
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1068_qualified_affirmation_without_sufficiency_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1068_contrary_indications_exclude_source_specific_sufficiency
#print axioms CanonLaw.Stage4.Matrimony.canon1069_faithful_owes_known_impediment_disclosure
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1069_known_impediment_without_report_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1070_investigator_owes_prompt_authentic_result_notice
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1070_non_assisting_investigator_without_notice_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1071_restricted_marriage_cases_require_ordinary_license_or_necessity
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1_any_restricted_case_without_license_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1_censured_party_without_route_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1_civilly_barred_marriage_without_route_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1_vagrant_marriage_without_license_or_necessity_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i1_vagrant_marriage_requires_license_or_necessity
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i2_civilly_unrecognized_marriage_requires_license_or_necessity
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i3_prior_natural_obligations_require_license_or_necessity
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1i3_prior_obligation_without_license_or_necessity_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1i4_public_apostasy_without_license_or_necessity_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i4_public_apostate_marriage_requires_license_or_necessity
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i5_censured_party_marriage_requires_license_or_necessity
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i6_minor_marriage_requires_license_or_necessity
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1i6_minor_marriage_without_license_or_necessity_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1071p1i7_proxy_marriage_assistance_needs_license_or_necessity
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p1i7_proxy_marriage_assistance_without_route_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1071p2_apostate_marriage_license_requires_adapted_canon1125_norms
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1071p2_license_granted_without_adapted_canon1125_norms_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1072_pastors_owe_care_to_dissuade_underage_youth
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1072_premature_marriage_without_discouragement_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1073_diriment_impediment_without_incapacity_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1073_diriment_impediment_renders_party_incapable_of_valid_contracting
#print axioms CanonLaw.Stage4.Matrimony.canon1074_impediment_not_provable_externally_is_occult
#print axioms CanonLaw.Stage4.Matrimony.canon1074_public_impediment_is_provable_externally
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1074_unprovable_impediment_is_not_public
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1075p1_missing_supreme_declaration_blocks_divine_prohibition
#print axioms CanonLaw.Stage4.Matrimony.canon1075p1_supreme_authority_alone_can_declare_divine_prohibition_or_diriment
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1075p2_missing_supreme_authority_blocks_new_impediment
#print axioms CanonLaw.Stage4.Matrimony.canon1075p2_only_supreme_authority_can_establish_other_baptized_impediments
#print axioms CanonLaw.Stage4.Matrimony.canon1076_custom_cannot_introduce_or_contradict_impediment
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1076_custom_impediment_without_rejection_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1077p1_ordinary_prohibition_is_temporary_and_grave_cause_limited
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1077p1_temporary_prohibition_without_grave_cause_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1077p2_missing_supreme_diriment_authority_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1077p2_only_supreme_authority_can_add_diriment_clause
#print axioms CanonLaw.Stage4.Matrimony.canon1078p1_ordinary_dispensing_power_excludes_reserved_impediments
#print axioms CanonLaw.Stage4.Matrimony.canon1078p1_faculty_scope_independent_of_actual_or_lawful_grant
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1078p1_reserved_impediment_blocks_ordinary_dispensation
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1078p2_missing_both_reserved_impediment_routes_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1078p2i1_missing_reserved_order_or_vow_route_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1078p2i1_orders_and_pontifical_vows_are_reserved
#print axioms CanonLaw.Stage4.Matrimony.canon1078p2i2_crime_impediment_is_reserved
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1078p2i2_missing_crime_impediment_route_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1078p3_consanguinity_with_dispensation_fails_non_dispensability
#print axioms CanonLaw.Stage4.Matrimony.canon1078p3_direct_and_second_degree_consanguinity_cannot_be_dispensed
#print axioms CanonLaw.Stage4.Matrimony.canon1079p1_faculty_scope_includes_form_and_nonpresbyterate_impediments
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1079p1_presbyterate_impediment_is_excluded_from_local_ordinary_faculty
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1079p2_missing_all_source_named_ministers_blocks_faculty
#print axioms CanonLaw.Stage4.Matrimony.canon1079p2_pastor_delegated_minister_or_c1116_assistant_has_scoped_faculty
#print axioms CanonLaw.Stage4.Matrimony.canon1079p3_confessor_faculty_is_internal_forum_for_occult_impediment
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1079p3_occult_internal_forum_faculty_requires_confessor_route
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1079p4_telegraph_or_telephone_only_means_ordinary_is_unreachable
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1080_prepared_delay_without_emergency_dispensation_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1080p1_qualified_prepared_danger_case_has_emergency_faculty
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1080p2_convalidation_danger_without_emergency_power_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1081_missing_dispensation_report_blocks_record
#print axioms CanonLaw.Stage4.Matrimony.canon1081_owes_immediate_external_dispensation_report_and_registration
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1082_internal_dispensation_without_secret_register_fails
#print axioms CanonLaw.Stage4.Matrimony.canon1082_nonsacramental_internal_dispensation_requires_secret_register
#print axioms CanonLaw.Stage4.Matrimony.canon1082_later_publicity_needs_no_additional_external_grant_absent_applicable_override
#print axioms CanonLaw.Stage4.Matrimony.canon1083p1_minimum_age_thresholds_are_separate_by_sex
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1083p1_underage_male_party_fails_marriage_age_rule
#print axioms CanonLaw.Stage4.Matrimony.canon1083p2_conference_higher_age_is_a_liceity_rule
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1083p2_higher_conference_age_without_requirement_fails
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1084p1_antecedent_perpetual_impotence_requires_invalidity
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1084p2_doubtful_impotence_does_not_support_impediment_or_nullity
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1084p3_sterility_does_not_prohibit_or_invalidate
#print axioms CanonLaw.Stage4.BookIVSubstantive.canon1085p1_prior_marriage_bond_requires_invalidity_of_attempt
#print axioms CanonLaw.Stage4.Matrimony.canon1078p2_reserved_impediment_is_one_of_the_listed_classes
#print axioms CanonLaw.Stage4.Matrimony.canon1080p2_qualified_convalidation_case_has_same_dispensation_faculty
#print axioms CanonLaw.Stage4.Matrimony.canon1084p1_qualified_antecedent_perpetual_impotence_diriments_marriage
#print axioms CanonLaw.Stage4.Matrimony.canon1084p2_persisting_legal_or_factual_impotence_doubt_blocks_action_on_that_ground
#print axioms CanonLaw.Stage4.Matrimony.canon1084p3_sterility_itself_neither_prohibits_nor_invalidates
#print axioms CanonLaw.Stage4.Matrimony.canon1084p3_preserves_independent_canon1098_invalidity_ground
#print axioms CanonLaw.Stage4.Matrimony.canon1085p1_prior_bond_precludes_valid_marriage_attempt
