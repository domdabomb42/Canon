import CanonLaw.Stage4.ParticularChurches
import CanonLaw.Stage4.SacramentalFoundations

/-! Book IV cc.1008-1054. This module captures ministerial authority,
ordination discipline, formation, candidate freedom, and documentary controls.
Questions of sacramental validity, irregularities, and dispensations remain
separate where the local review rules reserve them. -/
namespace CanonLaw.Stage4.HolyOrders

structure HolyOrdersDiscipline where
  orderIsEpiscopatePresbyterateOrDiaconate : Prop
  ordinationUsesImpositionAndConsecratoryPrayer : Prop
  bishopAndPresbyterActInPersonaChristi : Prop
  deaconServesWordLiturgyAndCharity : Prop
  ordinationWithinMassOnSundayOrHolyDay : Prop
  pastoralCauseForOtherDay : Prop
  ordinationInCathedral : Prop
  pastoralCauseForOtherChurchOrOratory : Prop
  clergyAndFaithfulInvited : Prop
  ordinationMinisterIsConsecratedBishop : Prop
  pontificalMandateEstablished : Prop
  twoOtherBishopsAssistPrincipalConsecrator : Prop
  apostolicDispensationFromOtherConsecrators : Prop
  candidateOrdainedByOwnBishopOrWithDimissorialLetters : Prop
  justCausePreventsOwnBishopOrdination : Prop
  candidateIsEasternRite : Prop
  apostolicIndultForEasternRiteOrdination : Prop
  dimissorialGrantorCanAlsoOrdain : Prop
  grantorHasEpiscopalCharacter : Prop
  diocesanBishopIsProperBishopForSecularCandidate : Prop
  foreignTerritoryDiocesanLicense : Prop
  dimissorialLettersIssuedByProperAuthority : Prop
  consultativeBodyConsentObtainedWhereRequired : Prop
  candidatePreviouslyDeniedOrdersByOrdinary : Prop
  denialHasBeenResolved : Prop
  pontificalReligiousSuperiorIssuesLettersToOwnSubjects : Prop
  requiredTestimoniesAndDocumentsObtained : Prop
  recipientBishopInCommunionWithApostolicSee : Prop
  candidateAndRecipientRiteCompatible : Prop
  dimissorialAuthenticityCertain : Prop
  grantorOrSuccessorMayLimitOrRevokeLetters : Prop
  grantedLettersSurviveGrantorRightEnding : Prop
  candidateLegitimateAndFree : Prop
  candidateCoercedToReceiveOrders : Prop
  suitableCandidateObstructedFromOrders : Prop
  candidateCompletesCarefulFormation : Prop
  candidateInstructedAboutOrderAndObligations : Prop
  candidateHasIntegralFaithAndRightIntention : Prop
  candidateHasKnowledgeAndGoodCharacter : Prop
  candidateHasPhysicalAndPsychologicalFitness : Prop
  candidateHasOtherQualitiesForMinistry : Prop
  bishopJudgesCandidateUsefulToChurch : Prop
  canonicalCauseForPromotionDenial : Prop
  candidateCanSeekRecourse : Prop
  presbyterateCandidateAgeAtLeastTwentyFive : Prop
  presbyterateCandidateSufficientlyMature : Prop
  sixMonthsBetweenDiaconateAndPresbyterate : Prop
  episcopalConferenceSetsHigherAge : Prop
  higherAgeRequirementMet : Prop
  apostolicSeeDispensesAgeOverOneYear : Prop
  permanentDeaconUnmarriedAgeAtLeastTwentyFive : Prop
  permanentDeaconMarriedAgeAtLeastThirtyFive : Prop
  permanentDeaconCandidateMarried : Prop
  permanentDeaconCandidateHasWifeConsent : Prop
  fiveYearsPhilosophyTheologyBeforeTransitionalDiaconate : Prop
  diaconalPastoralServiceForRequiredPeriod : Prop
  permanentDeaconFormationCompleted : Prop
  candidateHasReceivedConfirmation : Prop
  candidateAdmittedByLiturgicalRiteAfterWrittenPetition : Prop
  candidateJoinedClericalInstituteByVows : Prop
  candidateExemptFromCandidateAdmissionRiteByVows : Prop
  lectorAndAcolyteReceivedAndExercised : Prop
  sixMonthsBetweenAcolyteAndDiaconate : Prop
  candidateSignedFreeAndPerpetualDeclaration : Prop
  celibacyObligationPubliclyAssumed : Prop
  candidateDeclinesPresbyterate : Prop
  deaconProhibitedFromMinistry : Prop
  canonicalImpedimentOrGraveCauseToRestrictDeacon : Prop
  fiveDaySpiritualRetreatCompleted : Prop
  retreatPlaceAndMannerSetByOrdinary : Prop
  requiredStudiesDocumented : Prop
  diaconateDocumentedForPresbyterate : Prop
  baptismConfirmationAndMinistriesDocumentedForDiaconate : Prop
  rectorTestifiesCandidateQuality : Prop
  bishopUsesAdditionalSuitableScrutinyMeans : Prop
  ownCandidateDocumentsAndScrutinyComplete : Prop
  dimissorialLettersCertifyDocumentsAndScrutiny : Prop
  bishopHasDoubtAboutCandidateSuitability : Prop
  ordinationProceedsDespiteDoubt : Prop
  ordinationNamesMinisterPlaceAndDateRecorded : Prop
  authenticOrdinationCertificateIssued : Prop
  externallyOrdainedCandidateShowsCertificateToOwnOrdinary : Prop
  ordinationNoticeSentToBaptismParish : Prop
  ordinationEnteredInBaptismRegister : Prop

def OrderDegreesByCanon1009p1 (o : HolyOrdersDiscipline) : Prop :=
  o.orderIsEpiscopatePresbyterateOrDiaconate

def OrdinationRiteByCanon1009p2 (o : HolyOrdersDiscipline) : Prop :=
  o.ordinationUsesImpositionAndConsecratoryPrayer

def MinisterialMissionByCanon1009p3 (o : HolyOrdersDiscipline) : Prop :=
  (o.bishopAndPresbyterActInPersonaChristi /\ o.deaconServesWordLiturgyAndCharity)

def OrdinationDayByCanon1010 (o : HolyOrdersDiscipline) : Prop :=
  o.ordinationWithinMassOnSundayOrHolyDay \/ o.pastoralCauseForOtherDay

def OrdinationPlaceAndParticipationByCanon1011 (o : HolyOrdersDiscipline) : Prop :=
  (o.ordinationInCathedral \/ o.pastoralCauseForOtherChurchOrOratory) /\ o.clergyAndFaithfulInvited

def OrdinationMinisterByCanon1012 (o : HolyOrdersDiscipline) : Prop :=
  o.ordinationMinisterIsConsecratedBishop

def EpiscopalMandateByCanon1013 (o : HolyOrdersDiscipline) : Prop :=
  o.pontificalMandateEstablished

def EpiscopalCoConsecratorsByCanon1014 (o : HolyOrdersDiscipline) : Prop :=
  o.twoOtherBishopsAssistPrincipalConsecrator \/ o.apostolicDispensationFromOtherConsecrators

def CandidateOrdinationAuthorityByCanon1015p1 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateOrdainedByOwnBishopOrWithDimissorialLetters

def EasternRiteOrdinationByCanon1015p2 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateIsEasternRite -> o.apostolicIndultForEasternRiteOrdination

def DimissorialGrantorOrdinationByCanon1015p3 (o : HolyOrdersDiscipline) : Prop :=
  o.dimissorialGrantorCanAlsoOrdain /\ o.grantorHasEpiscopalCharacter

def ProperBishopByCanon1016 (o : HolyOrdersDiscipline) : Prop :=
  o.diocesanBishopIsProperBishopForSecularCandidate

def ForeignTerritoryOrdinationByCanon1017 (o : HolyOrdersDiscipline) : Prop :=
  o.foreignTerritoryDiocesanLicense

def SecularDimissorialAuthorityByCanon1018 (o : HolyOrdersDiscipline) : Prop :=
  o.dimissorialLettersIssuedByProperAuthority /\ o.consultativeBodyConsentObtainedWhereRequired

def DeniedCandidateDimissorialBarByCanon1018p2 (o : HolyOrdersDiscipline) : Prop :=
  o.candidatePreviouslyDeniedOrdersByOrdinary -> o.denialHasBeenResolved

def ReligiousDimissorialAuthorityByCanon1019 (o : HolyOrdersDiscipline) : Prop :=
  o.pontificalReligiousSuperiorIssuesLettersToOwnSubjects

def DimissorialEvidenceByCanon1020 (o : HolyOrdersDiscipline) : Prop :=
  o.requiredTestimoniesAndDocumentsObtained

def DimissorialRecipientByCanon1021 (o : HolyOrdersDiscipline) : Prop :=
  o.recipientBishopInCommunionWithApostolicSee /\ o.candidateAndRecipientRiteCompatible

def DimissorialAuthenticityByCanon1022 (o : HolyOrdersDiscipline) : Prop :=
  o.dimissorialAuthenticityCertain

def DimissorialPersistenceByCanon1023 (o : HolyOrdersDiscipline) : Prop :=
  o.grantorOrSuccessorMayLimitOrRevokeLetters /\ o.grantedLettersSurviveGrantorRightEnding

def CandidateFreedomByCanon1026 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateLegitimateAndFree /\ Not o.candidateCoercedToReceiveOrders /\ Not o.suitableCandidateObstructedFromOrders

def FormationByCanon1027 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateCompletesCarefulFormation

def OrderInstructionByCanon1028 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateInstructedAboutOrderAndObligations

def CandidateQualitiesByCanon1029 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateHasIntegralFaithAndRightIntention /\ o.candidateHasKnowledgeAndGoodCharacter /\
    o.candidateHasPhysicalAndPsychologicalFitness /\ o.candidateHasOtherQualitiesForMinistry

def CandidateFitnessForChurchByCanon1025p2 (o : HolyOrdersDiscipline) : Prop :=
  o.bishopJudgesCandidateUsefulToChurch

def RestrictionToPresbyterateByCanon1030 (o : HolyOrdersDiscipline) : Prop :=
  o.canonicalCauseForPromotionDenial /\ o.candidateCanSeekRecourse

def PresbyterAgeByCanon1031p1 (o : HolyOrdersDiscipline) : Prop :=
  o.presbyterateCandidateAgeAtLeastTwentyFive /\ o.presbyterateCandidateSufficientlyMature /\
    o.sixMonthsBetweenDiaconateAndPresbyterate

def PermanentDeaconAgeByCanon1031p2 (o : HolyOrdersDiscipline) : Prop :=
  (o.permanentDeaconCandidateMarried ->
    (o.permanentDeaconMarriedAgeAtLeastThirtyFive /\ o.permanentDeaconCandidateHasWifeConsent)) /\
    (Not o.permanentDeaconCandidateMarried -> o.permanentDeaconUnmarriedAgeAtLeastTwentyFive)

/-! Numeric boundary model for the c.1031 §2 age thresholds. It models only
the stated age and wife-consent conditions; other promotion requirements and
the separate dispensation rule in §4 remain independent. -/
structure PermanentDeaconAgeProfile where
  ageYears : Nat
  married : Bool
  wifeConsent : Bool

def MeetsPermanentDeaconAgeByCanon1031p2 (c : PermanentDeaconAgeProfile) : Prop :=
  (c.married = true /\ c.ageYears >= 35 /\ c.wifeConsent = true) \/
    (c.married = false /\ c.ageYears >= 25)

theorem canon1031p2_married_candidate_meets_age_and_consent
    (c : PermanentDeaconAgeProfile) (eligible : MeetsPermanentDeaconAgeByCanon1031p2 c)
    (married : c.married = true) : c.ageYears >= 35 /\ c.wifeConsent = true := by
  rcases eligible with marriedRoute | unmarriedRoute
  · exact ⟨marriedRoute.2.1, marriedRoute.2.2⟩
  · have impossible : true = false := married.symm.trans unmarriedRoute.1
    cases impossible

theorem canon1031p2_unmarried_candidate_meets_age
    (c : PermanentDeaconAgeProfile) (eligible : MeetsPermanentDeaconAgeByCanon1031p2 c)
    (unmarried : c.married = false) : c.ageYears >= 25 := by
  rcases eligible with marriedRoute | unmarriedRoute
  · have impossible : true = false := marriedRoute.1.symm.trans unmarried
    cases impossible
  · exact unmarriedRoute.2

example : Not (MeetsPermanentDeaconAgeByCanon1031p2 ⟨34, true, true⟩) := by
  simp [MeetsPermanentDeaconAgeByCanon1031p2]

example : MeetsPermanentDeaconAgeByCanon1031p2 ⟨35, true, true⟩ := by
  simp [MeetsPermanentDeaconAgeByCanon1031p2]

example : Not (MeetsPermanentDeaconAgeByCanon1031p2 ⟨24, false, false⟩) := by
  simp [MeetsPermanentDeaconAgeByCanon1031p2]

example : MeetsPermanentDeaconAgeByCanon1031p2 ⟨25, false, false⟩ := by
  simp [MeetsPermanentDeaconAgeByCanon1031p2]

def ConferenceHigherAgeByCanon1031p3 (o : HolyOrdersDiscipline) : Prop :=
  o.episcopalConferenceSetsHigherAge -> o.higherAgeRequirementMet

def ReservedAgeDispensationByCanon1031p4 (o : HolyOrdersDiscipline) : Prop :=
  o.apostolicSeeDispensesAgeOverOneYear

def TransitionalFormationByCanon1032p1p2 (o : HolyOrdersDiscipline) : Prop :=
  o.fiveYearsPhilosophyTheologyBeforeTransitionalDiaconate /\ o.diaconalPastoralServiceForRequiredPeriod

def PermanentDeaconFormationByCanon1032p3 (o : HolyOrdersDiscipline) : Prop :=
  o.permanentDeaconFormationCompleted

def ConfirmationBeforeOrdersByCanon1033 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateHasReceivedConfirmation

def AdmissionToCandidatesByCanon1034p1 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateAdmittedByLiturgicalRiteAfterWrittenPetition

def VowedCandidateExceptionByCanon1034p2 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateJoinedClericalInstituteByVows -> o.candidateExemptFromCandidateAdmissionRiteByVows

def MinistriesBeforeDiaconateByCanon1035 (o : HolyOrdersDiscipline) : Prop :=
  o.lectorAndAcolyteReceivedAndExercised /\ o.sixMonthsBetweenAcolyteAndDiaconate

def CandidateDeclarationByCanon1036 (o : HolyOrdersDiscipline) : Prop :=
  o.candidateSignedFreeAndPerpetualDeclaration

def CelibacyCommitmentByCanon1037 (o : HolyOrdersDiscipline) : Prop :=
  o.celibacyObligationPubliclyAssumed

def DiaconalFreedomByCanon1038 (o : HolyOrdersDiscipline) : Prop :=
  o.deaconProhibitedFromMinistry -> o.canonicalImpedimentOrGraveCauseToRestrictDeacon

def OrdinationRetreatByCanon1039 (o : HolyOrdersDiscipline) : Prop :=
  o.fiveDaySpiritualRetreatCompleted /\ o.retreatPlaceAndMannerSetByOrdinary

def OrdersDocumentsByCanon1050 (o : HolyOrdersDiscipline) : Prop :=
  o.requiredStudiesDocumented /\ o.diaconateDocumentedForPresbyterate /\
    o.baptismConfirmationAndMinistriesDocumentedForDiaconate

def CandidateScrutinyByCanon1051 (o : HolyOrdersDiscipline) : Prop :=
  o.rectorTestifiesCandidateQuality /\ o.bishopUsesAdditionalSuitableScrutinyMeans

def OwnCandidateReadinessByCanon1052p1 (o : HolyOrdersDiscipline) : Prop :=
  o.ownCandidateDocumentsAndScrutinyComplete

def ExternalCandidateReadinessByCanon1052p2 (o : HolyOrdersDiscipline) : Prop :=
  o.dimissorialLettersCertifyDocumentsAndScrutiny

def DoubtPreventsOrdinationByCanon1052p3 (o : HolyOrdersDiscipline) : Prop :=
  o.bishopHasDoubtAboutCandidateSuitability -> Not o.ordinationProceedsDespiteDoubt

def OrdinationRegisterByCanon1053p1 (o : HolyOrdersDiscipline) : Prop :=
  o.ordinationNamesMinisterPlaceAndDateRecorded

def OrdinationCertificateByCanon1053p2 (o : HolyOrdersDiscipline) : Prop :=
  o.authenticOrdinationCertificateIssued /\ o.externallyOrdainedCandidateShowsCertificateToOwnOrdinary

def BaptismalParishNoticeByCanon1054 (o : HolyOrdersDiscipline) : Prop :=
  o.ordinationNoticeSentToBaptismParish /\ o.ordinationEnteredInBaptismRegister

theorem canon1009p1_three_degrees_of_order
    (o : HolyOrdersDiscipline) (h : OrderDegreesByCanon1009p1 o) :
    o.orderIsEpiscopatePresbyterateOrDiaconate := h

theorem canon1009p2_ordination_rite_uses_imposition_and_prayer
    (o : HolyOrdersDiscipline) (h : OrdinationRiteByCanon1009p2 o) :
    o.ordinationUsesImpositionAndConsecratoryPrayer := h

theorem canon1009p3_orders_have_distinct_ministerial_missions
    (o : HolyOrdersDiscipline) (h : MinisterialMissionByCanon1009p3 o) :
    o.bishopAndPresbyterActInPersonaChristi /\ o.deaconServesWordLiturgyAndCharity := h

theorem canon1010_ordination_day_observes_feast_default_or_pastoral_cause
    (o : HolyOrdersDiscipline) (h : OrdinationDayByCanon1010 o) :
    o.ordinationWithinMassOnSundayOrHolyDay \/ o.pastoralCauseForOtherDay := h

theorem canon1011_ordination_place_and_public_participation_are_provided
    (o : HolyOrdersDiscipline) (h : OrdinationPlaceAndParticipationByCanon1011 o) :
    (o.ordinationInCathedral \/ o.pastoralCauseForOtherChurchOrOratory) /\ o.clergyAndFaithfulInvited := h

theorem canon1012_ordination_minister_is_consecrated_bishop
    (o : HolyOrdersDiscipline) (h : OrdinationMinisterByCanon1012 o) :
    o.ordinationMinisterIsConsecratedBishop := h

theorem canon1013_episcopal_consecration_requires_pontifical_mandate
    (o : HolyOrdersDiscipline) (h : EpiscopalMandateByCanon1013 o) : o.pontificalMandateEstablished := h

theorem canon1014_principal_consecrator_has_two_bishops_unless_dispensed
    (o : HolyOrdersDiscipline) (h : EpiscopalCoConsecratorsByCanon1014 o) :
    o.twoOtherBishopsAssistPrincipalConsecrator \/ o.apostolicDispensationFromOtherConsecrators := h

theorem canon1015p1_candidate_ordination_requires_own_bishop_or_dimissorial_letters
    (o : HolyOrdersDiscipline) (h : CandidateOrdinationAuthorityByCanon1015p1 o) :
    o.candidateOrdainedByOwnBishopOrWithDimissorialLetters := h

theorem canon1015p2_eastern_rite_requires_apostolic_indult_for_other_bishop
    (o : HolyOrdersDiscipline) (h : EasternRiteOrdinationByCanon1015p2 o)
    (eastern : o.candidateIsEasternRite) : o.apostolicIndultForEasternRiteOrdination := h eastern

theorem canon1015p3_dimissorial_grantor_can_ordain_if_bishop
    (o : HolyOrdersDiscipline) (h : DimissorialGrantorOrdinationByCanon1015p3 o) :
    o.dimissorialGrantorCanAlsoOrdain /\ o.grantorHasEpiscopalCharacter := h

theorem canon1016_proper_bishop_is_tied_to_secular_candidate_diocese
    (o : HolyOrdersDiscipline) (h : ProperBishopByCanon1016 o) :
    o.diocesanBishopIsProperBishopForSecularCandidate := h

theorem canon1017_foreign_territory_ordination_requires_local_license
    (o : HolyOrdersDiscipline) (h : ForeignTerritoryOrdinationByCanon1017 o) :
    o.foreignTerritoryDiocesanLicense := h

theorem canon1018_secular_dimissorial_letters_have_proper_grant_and_required_consent
    (o : HolyOrdersDiscipline) (h : SecularDimissorialAuthorityByCanon1018 o) :
    o.dimissorialLettersIssuedByProperAuthority /\ o.consultativeBodyConsentObtainedWhereRequired := h

theorem canon1018p2_prior_denial_blocks_letters_until_resolved
    (o : HolyOrdersDiscipline) (h : DeniedCandidateDimissorialBarByCanon1018p2 o)
    (denied : o.candidatePreviouslyDeniedOrdersByOrdinary) : o.denialHasBeenResolved := h denied

theorem canon1019_pontifical_clerical_superior_issues_letters_to_subjects
    (o : HolyOrdersDiscipline) (h : ReligiousDimissorialAuthorityByCanon1019 o) :
    o.pontificalReligiousSuperiorIssuesLettersToOwnSubjects := h

theorem canon1020_dimissorial_letters_require_testimonies_and_documents
    (o : HolyOrdersDiscipline) (h : DimissorialEvidenceByCanon1020 o) :
    o.requiredTestimoniesAndDocumentsObtained := h

theorem canon1021_recipient_bishop_is_in_communion_and_rite_compatible
    (o : HolyOrdersDiscipline) (h : DimissorialRecipientByCanon1021 o) :
    o.recipientBishopInCommunionWithApostolicSee /\ o.candidateAndRecipientRiteCompatible := h

theorem canon1022_ordaining_bishop_verifies_letter_authenticity
    (o : HolyOrdersDiscipline) (h : DimissorialAuthenticityByCanon1022 o) :
    o.dimissorialAuthenticityCertain := h

theorem canon1023_letters_can_be_limited_but_survive_grantor_right_ending
    (o : HolyOrdersDiscipline) (h : DimissorialPersistenceByCanon1023 o) :
    o.grantorOrSuccessorMayLimitOrRevokeLetters /\ o.grantedLettersSurviveGrantorRightEnding := h

theorem canon1026_orders_are_free_from_coercion_and_unjust_obstruction
    (o : HolyOrdersDiscipline) (h : CandidateFreedomByCanon1026 o) :
    o.candidateLegitimateAndFree /\ Not o.candidateCoercedToReceiveOrders /\
      Not o.suitableCandidateObstructedFromOrders := h

theorem canon1027_aspirants_receive_careful_formation
    (o : HolyOrdersDiscipline) (h : FormationByCanon1027 o) : o.candidateCompletesCarefulFormation := h

theorem canon1028_candidates_learn_order_and_its_obligations_before_promotion
    (o : HolyOrdersDiscipline) (h : OrderInstructionByCanon1028 o) :
    o.candidateInstructedAboutOrderAndObligations := h

theorem canon1029_promotion_requires_integral_qualities
    (o : HolyOrdersDiscipline) (h : CandidateQualitiesByCanon1029 o) :
    o.candidateHasIntegralFaithAndRightIntention /\ o.candidateHasKnowledgeAndGoodCharacter /\
      o.candidateHasPhysicalAndPsychologicalFitness /\ o.candidateHasOtherQualitiesForMinistry := h

theorem canon1025p2_candidate_must_be_judged_useful_for_church_ministry
    (o : HolyOrdersDiscipline) (h : CandidateFitnessForChurchByCanon1025p2 o) :
    o.bishopJudgesCandidateUsefulToChurch := h

theorem canon1030_promotion_denial_has_canonical_cause_and_recoursable_route
    (o : HolyOrdersDiscipline) (h : RestrictionToPresbyterateByCanon1030 o) :
    o.canonicalCauseForPromotionDenial /\ o.candidateCanSeekRecourse := h

theorem canon1031p1_presbyterate_age_maturity_and_interval_are_separate
    (o : HolyOrdersDiscipline) (h : PresbyterAgeByCanon1031p1 o) :
    o.presbyterateCandidateAgeAtLeastTwentyFive /\ o.presbyterateCandidateSufficientlyMature /\
      o.sixMonthsBetweenDiaconateAndPresbyterate := h

theorem canon1031p2_permanent_deacon_age_depends_on_marital_status
    (o : HolyOrdersDiscipline) (h : PermanentDeaconAgeByCanon1031p2 o) :
    (o.permanentDeaconCandidateMarried ->
      (o.permanentDeaconMarriedAgeAtLeastThirtyFive /\ o.permanentDeaconCandidateHasWifeConsent)) /\
      (Not o.permanentDeaconCandidateMarried -> o.permanentDeaconUnmarriedAgeAtLeastTwentyFive) := h

theorem canon1031p3_conference_higher_age_rule_is_observed
    (o : HolyOrdersDiscipline) (h : ConferenceHigherAgeByCanon1031p3 o)
    (higher : o.episcopalConferenceSetsHigherAge) : o.higherAgeRequirementMet := h higher

theorem canon1032_transitional_and_permanent_deacons_complete_required_formation
    (o : HolyOrdersDiscipline) (h : TransitionalFormationByCanon1032p1p2 o) :
    o.fiveYearsPhilosophyTheologyBeforeTransitionalDiaconate /\ o.diaconalPastoralServiceForRequiredPeriod := h

theorem canon1033_confirmation_precedes_licit_promotion
    (o : HolyOrdersDiscipline) (h : ConfirmationBeforeOrdersByCanon1033 o) :
    o.candidateHasReceivedConfirmation := h

theorem canon1034p1_admission_uses_written_petition_and_liturgical_rite
    (o : HolyOrdersDiscipline) (h : AdmissionToCandidatesByCanon1034p1 o) :
    o.candidateAdmittedByLiturgicalRiteAfterWrittenPetition := h

theorem canon1034p2_vowed_institute_member_has_admission_exception
    (o : HolyOrdersDiscipline) (h : VowedCandidateExceptionByCanon1034p2 o) :
    o.candidateJoinedClericalInstituteByVows -> o.candidateExemptFromCandidateAdmissionRiteByVows := h

theorem canon1035_ministries_and_interval_precede_diaconate
    (o : HolyOrdersDiscipline) (h : MinistriesBeforeDiaconateByCanon1035 o) :
    o.lectorAndAcolyteReceivedAndExercised /\ o.sixMonthsBetweenAcolyteAndDiaconate := h

theorem canon1036_candidate_signs_free_perpetual_declaration
    (o : HolyOrdersDiscipline) (h : CandidateDeclarationByCanon1036 o) :
    o.candidateSignedFreeAndPerpetualDeclaration := h

theorem canon1037_public_celibacy_commitment_precedes_admission
    (o : HolyOrdersDiscipline) (h : CelibacyCommitmentByCanon1037 o) :
    o.celibacyObligationPubliclyAssumed := h

theorem canon1038_deacon_is_not_barred_from_ministry_without_ground
    (o : HolyOrdersDiscipline) (h : DiaconalFreedomByCanon1038 o)
    (barred : o.deaconProhibitedFromMinistry) : o.canonicalImpedimentOrGraveCauseToRestrictDeacon := h barred

theorem canon1039_candidate_completes_ordinary_set_spiritual_retreat
    (o : HolyOrdersDiscipline) (h : OrdinationRetreatByCanon1039 o) :
    o.fiveDaySpiritualRetreatCompleted /\ o.retreatPlaceAndMannerSetByOrdinary := h

theorem canon1050_orders_require_formation_and_prior_ministry_documents
    (o : HolyOrdersDiscipline) (h : OrdersDocumentsByCanon1050 o) :
    o.requiredStudiesDocumented /\ o.diaconateDocumentedForPresbyterate /\
      o.baptismConfirmationAndMinistriesDocumentedForDiaconate := h

theorem canon1051_candidate_scrutiny_uses_formation_testimony_and_other_means
    (o : HolyOrdersDiscipline) (h : CandidateScrutinyByCanon1051 o) :
    o.rectorTestifiesCandidateQuality /\ o.bishopUsesAdditionalSuitableScrutinyMeans := h

theorem canon1052p1_own_candidate_has_documents_and_completed_scrutiny
    (o : HolyOrdersDiscipline) (h : OwnCandidateReadinessByCanon1052p1 o) :
    o.ownCandidateDocumentsAndScrutinyComplete := h

theorem canon1052p2_external_candidate_has_certifying_dimissorial_letters
    (o : HolyOrdersDiscipline) (h : ExternalCandidateReadinessByCanon1052p2 o) :
    o.dimissorialLettersCertifyDocumentsAndScrutiny := h

theorem canon1052p3_doubt_about_suitability_stops_promotion
    (o : HolyOrdersDiscipline) (h : DoubtPreventsOrdinationByCanon1052p3 o)
    (doubt : o.bishopHasDoubtAboutCandidateSuitability) : Not o.ordinationProceedsDespiteDoubt := h doubt

theorem canon1053p1_ordination_register_records_names_minister_place_and_day
    (o : HolyOrdersDiscipline) (h : OrdinationRegisterByCanon1053p1 o) :
    o.ordinationNamesMinisterPlaceAndDateRecorded := h

theorem canon1053p2_authentic_ordination_certificate_is_issued_and_presented
    (o : HolyOrdersDiscipline) (h : OrdinationCertificateByCanon1053p2 o) :
    o.authenticOrdinationCertificateIssued /\ o.externallyOrdainedCandidateShowsCertificateToOwnOrdinary := h

theorem canon1054_ordaining_authority_notifies_baptism_parish_for_register
    (o : HolyOrdersDiscipline) (h : BaptismalParishNoticeByCanon1054 o) :
    o.ordinationNoticeSentToBaptismParish /\ o.ordinationEnteredInBaptismRegister := h

end CanonLaw.Stage4.HolyOrders
