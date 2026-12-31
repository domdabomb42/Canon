import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.BaptismAndConfirmation
import CanonLaw.Stage4.Eucharist
import CanonLaw.Stage4.PenanceAndAnointing
import CanonLaw.Stage4.HolyOrders
import CanonLaw.Stage4.Matrimony
import CanonLaw.Stage4.WorshipAndSacredPlaces

/-! Book IV clause witnesses whose existing declarations were only projections.
These theorems add non-vacuous failure tests for the operative conditions. -/
namespace CanonLaw.Stage4.BookIVSubstantive

open CanonLaw.Stage4.SacramentalFoundations
open CanonLaw.Stage4.BaptismAndConfirmation
open CanonLaw.Stage4.Eucharist
open CanonLaw.Stage4.PenanceAndAnointing
open CanonLaw.Stage4.HolyOrders
open CanonLaw.Stage4.Matrimony
open CanonLaw.Stage4.WorshipAndSacredPlaces

theorem canon838p1_missing_liturgical_authority_blocks_moderation
    (a : LiturgicalAuthorityByCanon838)
    (missing : Not a.liturgicalModerationDependsSolelyOnChurchAuthority) :
    Not (LiturgicalModerationByCanon838p1 a) := by
  intro h
  exact missing h.1

theorem canon838p2_missing_universal_see_authority_blocks_rule
    (a : UniversalLiturgicalAuthority2017Case)
    (missing : Not a.apostolicSeeHasCompetenceToOrderSacredLiturgyOfUniversalChurch) :
    Not (UniversalLiturgicalAuthorityByCanon838p2 a) := by
  intro h
  exact missing h.1

theorem canon838p3_missing_confirmation_blocks_regional_publication
    (a : ConferenceLiturgicalAuthority2017Case) (published : a.conferenceActuallyPublishesLiturgicalBook)
    (missing : Not a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication) :
    Not (ConferenceLiturgicalAuthorityByCanon838p3 a) :=
  fun rule => missing (rule.2.2.2.2 published).2.2.2.2

theorem canon838p4_missing_diocesan_norms_blocks_local_rule
    (a : DiocesanLiturgicalAuthorityCase) (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (missing : Not a.bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence) :
    Not (DiocesanLiturgicalAuthorityByCanon838p4 a) :=
  fun rule => missing (rule scope).1

theorem canon838p1_magnum_principium_2017_missing_liturgical_authority_blocks_moderation
    (a : LiturgicalAuthorityByCanon838)
    (missing : Not a.liturgicalModerationDependsSolelyOnChurchAuthority) :
    Not (LiturgicalModerationByCanon838p1 a) := by
  intro h
  exact missing h.1

theorem canon838p2_magnum_principium_2017_missing_universal_see_authority_blocks_rule
    (a : UniversalLiturgicalAuthority2017Case)
    (missing : Not a.apostolicSeeHasCompetenceToOrderSacredLiturgyOfUniversalChurch) :
    Not (UniversalLiturgicalAuthorityByCanon838p2_2017 a) := by
  intro h
  exact missing h.1

theorem canon838p3_magnum_principium_2017_missing_confirmation_blocks_regional_publication
    (a : ConferenceLiturgicalAuthority2017Case) (published : a.conferenceActuallyPublishesLiturgicalBook)
    (missing : Not a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication) :
    Not (ConferenceLiturgicalAuthorityByCanon838p3_2017 a) :=
  fun rule => missing (rule.2.2.2.2 published).2.2.2.2

theorem canon838p4_magnum_principium_2017_missing_diocesan_norms_blocks_local_rule
    (a : DiocesanLiturgicalAuthorityCase) (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (missing : Not a.bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence) :
    Not (DiocesanLiturgicalAuthorityByCanon838p4 a) :=
  fun rule => missing (rule scope).1

theorem canon849_missing_true_water_or_verbal_form_blocks_baptism_model
    (b : BaptismConferralByCanon849) (h : BaptismNatureByCanon849 b)
    (missing : Not b.matterAndFormRequiredForValidity) :
    Not (b.validlyConferred b.baptism b.recipient) :=
  fun valid => missing (canon849_recognized_valid_conferral_requires_washing_true_water_and_due_words b h valid)

theorem canon869p1_without_serious_investigation_doubt_route_fails
    (b : BaptismalDiscipline)
    (doubt : b.baptismValidityDoubtAfterSeriousInvestigation)
    (missing : Not b.conditionalBaptismConferred) :
    Not (ConditionalBaptismByCanon869p1 b) := by
  intro h
  exact missing (h doubt)

theorem canon869p2_conditional_action_requires_all_listed_checks
    (b : BaptismalDiscipline)
    (nonCatholic : b.baptizedInNonCatholicCommunity)
    (rule : NonCatholicConditionalBaptismByCanon869p2 b)
    (conditionalAction : b.conditionalBaptismConferred) :
    b.nonCatholicMatterExamined /\ b.nonCatholicFormExamined /\
      b.adultBaptizedIntentExamined /\ b.ministerBaptizingIntentExamined /\
      b.seriousReasonToDoubtNonCatholicValidity :=
  rule nonCatholic conditionalAction

theorem canon869p2_non_catholic_without_conditional_action_satisfies_boundary
    (b : BaptismalDiscipline)
    (nonCatholic : b.baptizedInNonCatholicCommunity)
    (noConditionalAction : Not b.conditionalBaptismConferred) :
    NonCatholicConditionalBaptismByCanon869p2 b := by
  intro _ conditionalAction
  exact False.elim (noConditionalAction conditionalAction)

theorem canon869p3_remaining_doubt_without_instruction_fails
    (b : BaptismalDiscipline)
    (doubt : b.baptismValidityDoubtAfterSeriousInvestigation)
    (missing : Not b.adultTaughtBaptismDoctrineBeforeConditionalBaptism) :
    Not (ConditionalBaptismInstructionByCanon869p3 b) := by
  intro h
  exact missing (h doubt).1

theorem canon877p2_unproven_parentage_is_not_entered
    (b : BaptismalDiscipline)
    (child : b.childOfUnmarriedMother)
    (notProven : Not (FatherPaternityProofByCanon877p2 b))
    (missing : Not b.fatherOrParentsNamesOmittedWhenUnproven) :
    Not (UnmarriedMotherRegisterByCanon877p2 b) := by
  intro h
  exact missing ((h child).2.2 notProven)

theorem canon877p2_mother_name_required_when_maternity_is_public_or_exact_request_is_made
    (b : BaptismalDiscipline)
    (child : b.childOfUnmarriedMother)
    (condition : MotherNameEntryConditionByCanon877p2 b)
    (rule : UnmarriedMotherRegisterByCanon877p2 b) :
    b.motherNameEntered :=
  (rule child).1 condition

theorem canon877p2_mother_request_requires_written_form_or_two_witnesses
    (b : BaptismalDiscipline)
    (request : b.motherVoluntarilyRequestsNameEntry)
    (writtenOrWitnessed : b.motherRequestInWriting \/ b.motherRequestBeforeTwoWitnesses) :
    MotherNameEntryConditionByCanon877p2 b := by
  exact Or.inr ⟨request, writtenOrWitnessed⟩

theorem canon877p2_father_name_only_when_paternity_is_proved_by_stated_route
    (b : BaptismalDiscipline)
    (child : b.childOfUnmarriedMother)
    (proof : FatherPaternityProofByCanon877p2 b)
    (rule : UnmarriedMotherRegisterByCanon877p2 b) :
    b.fatherNameEntered :=
  ((rule child).2.1) proof

theorem canon879_missing_confirmation_character_blocks_confirmation_model
    (c : ConfirmationDiscipline)
    (missing : Not c.confirmationImprintsCharacter) :
    Not (ConfirmationNatureByCanon879 c) := by
  intro h
  exact missing h.1

theorem canon880p1_missing_confirmation_form_blocks_chrism_form
    (c : ConfirmationDiscipline)
    (missing : Not c.confirmationUnctionOnForehead) :
    Not (ConfirmationChrismAndFormByCanon880p1 c) := by
  intro h
  exact missing h.1

theorem canon889p1_unbaptized_or_previously_confirmed_candidate_is_excluded
    (c : ConfirmationDiscipline)
    (missing : Not c.candidateBaptized) :
    Not (ConfirmationCapacityByCanon889p1 c) := by
  intro h
  exact missing h.1

theorem canon834p1_missing_signs_blocks_liturgy
    (l : SanctifyingLiturgyByCanon834p1)
    (missing : Not l.sanctificationSignifiedByVisibleSigns) :
    Not (SanctifyingLiturgy l) := by
  intro h
  exact missing h.2.1

theorem canon834p2_missing_deputation_blocks_public_worship
    (a : PublicLiturgicalAct)
    (missing : Not a.personsLegitimatelyDeputated) :
    Not (PublicWorshipByCanon834p2 a) := by
  intro h
  exact missing h.1

theorem canon835p1_missing_episcopal_moderation_blocks_role
    (m : SanctifyingMinistryByCanon835)
    (missing : Not m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch) :
    Not (BishopLiturgicalModerationByCanon835p1 m) := fun rule => missing rule.1

theorem canon835p2_missing_bishop_relation_blocks_presbyteral_role
    (m : SanctifyingMinistryByCanon835)
    (missing : Not m.presbyterServesUnderBishopAuthority) :
    Not (PresbyterSanctifyingMinistryByCanon835p2 m) := fun rule => missing rule.1

theorem canon835p3_missing_legal_participation_blocks_deacon_route
    (m : SanctifyingMinistryByCanon835)
    (missing : Not m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts) :
    Not (DeaconSanctifyingParticipationByCanon835p3 m) := missing

theorem canon835p4_missing_parental_formation_blocks_joint_route
    (m : SanctifyingMinistryByCanon835)
    (missing : Not m.parentsProvideChristianEducationOfChildren) :
    Not (FaithfulSanctifyingParticipationByCanon835p4 m) :=
  fun h => missing h.2.2.2

theorem canon836_missing_faith_basis_blocks_worship_model
    (w : FaithGroundedWorshipByCanon836)
    (missing : Not w.worshipRestsOnFaith) :
    Not (FaithGroundedWorship w) := by
  intro h
  exact missing h.2.1

theorem canon837p1_private_only_celebration_blocks_ecclesial_nature
    (a : LiturgicalAssemblyByCanon837)
    (privateOnly : Not a.celebrationIsEcclesialNotPrivate) :
    Not (EcclesialNatureByCanon837p1 a) := by
  intro h
  exact privateOnly h.1

theorem canon837p2_missing_common_celebration_blocks_participation
    (a : LiturgicalAssemblyByCanon837)
    (scope : a.liturgicalActionByNatureEntailsCommonCelebration ∧ a.commonCelebrationPossible)
    (missing : Not a.boundToCelebrateWithPresenceOfFaithful) :
    Not (CommonParticipationByCanon837p2 a) := fun rule => missing (rule scope).1

theorem canon839p1_missing_ecclesial_prayer_blocks_sanctifying_means
    (m : OtherSanctifyingMeansByCanon839)
    (missing : Not m.churchSanctifiesByPrayersPetitioningGodForFaithfulToBeSanctifiedInTruth) :
    Not (OtherSanctifyingMeansByCanon839p1 m) := by
  intro h
  exact missing h.1

theorem canon839p2_missing_ordinary_oversight_blocks_devotion_route
    (m : DevotionalNormOversightCase) (ordinary : m.ordinary) (devotion : m.devotion)
    (oversight : m.localOrdinaryHasOversightOf ordinary devotion)
    (covered : m.isPrayerOfChristianPeople devotion ∨ m.isPiousExerciseOfChristianPeople devotion ∨
      m.isSacredExerciseOfChristianPeople devotion)
    (missing : Not (m.chargedToEnsureFullConformityWithChurchNorms ordinary devotion)) :
    Not (DevotionalNormOversightByCanon839p2 m) :=
  fun h => missing (h ordinary devotion oversight covered)

theorem canon840_missing_ecclesial_communion_blocks_sacramental_model
    (s : NewCovenantSacramentByCanon840)
    (missing : Not s.contributeGreatlyToManifestEcclesialCommunion) :
    Not (SacramentalCelebrationByCanon840 s) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, manifest, _⟩
  exact missing manifest

theorem canon842p2_missing_baptism_blocks_full_initiation
    (a : SacramentalAccessByCanon842) (rule : InitiationSacramentsByCanon842p2 a)
    (missing : Not a.baptismReceived) :
    Not (FullInitiation a) :=
  fun h => missing (rule.2 h).1

theorem canon843p2_missing_preparation_blocks_pastoral_duty
    (r : SacramentalPreparationCaseByCanon843)
    (actor : r.actor) (request : r.request)
    (covered : r.pastorOfSouls actor ∨ r.otherChristianFaithful actor)
    (office : r.careWithinRespectiveEcclesiasticalFunction actor request)
    (seeks : r.seeksSacrament request)
    (missing : Not (r.owesCareForCatecheticalPreparation actor request)) :
    Not (SacramentalPreparationDuty r) :=
  fun h => missing (h actor request covered office seeks).2.1

theorem canon844p1_non_catholic_route_is_not_licit_under_default_rule
    (a : SacramentalAccessByCanon844) (minister : a.catholicMinister)
    (administers : a.ministerAdministersLicitly)
    (notCatholicRecipient : Not a.catholicFaithfulRecipient)
    (noP3 : Not (Canon844p3Exception a)) (noP4 : Not (Canon844p4Exception a))
    (noBaptismRecipient : Not (PreservedBaptismRecipientRouteByCanon844p1 a))
    (noMarriage : Not (PreservedMixedMarriageRouteByCanon844p1 a)) :
    Not (CatholicOnlySacramentalLiceityByCanon844p1 a) := by
  intro rule
  rcases rule.1 ⟨minister, administers⟩ with catholic | p3 | p4 | baptismRecipient | marriage
  · exact notCatholicRecipient catholic
  · exact noP3 p3
  · exact noP4 p4
  · exact noBaptismRecipient baptismRecipient
  · exact noMarriage marriage

theorem canon844p2_non_catholic_reception_requires_necessity_and_valid_sacrament
    (a : SacramentalAccessByCanon844)
    (case : Canon844p2Exception a)
    (missing : Not a.recipientMayReceiveUnderCanon844p2) :
    Not (NonCatholicMinisterReceptionByCanon844p2 a) :=
  fun rule => missing (rule case)

theorem canon844p3_eastern_nonfull_communion_route_requires_own_request_and_disposition
    (a : SacramentalAccessByCanon844)
    (rule : EasternChurchCatholicMinisterByCanon844p3 a)
    (permitted : a.ministerMayAdministerUnderCanon844p3) :
    a.recipientSeeksOnOwnAccord ∧ a.recipientProperlyDisposed :=
  (rule.mp permitted).2.2.2

theorem canon844p3_qualified_case_without_permission_fails
    (a : SacramentalAccessByCanon844) (qualified : Canon844p3Exception a)
    (missing : Not a.ministerMayAdministerUnderCanon844p3) :
    Not (EasternChurchCatholicMinisterByCanon844p3 a) :=
  fun rule => missing (rule.mpr qualified)

theorem canon844p4_other_christian_route_requires_necessity_faith_and_disposition
    (a : SacramentalAccessByCanon844)
    (rule : OtherChristianDangerReceptionByCanon844p4 a)
    (permitted : a.ministerMayAdministerUnderCanon844p4) :
    (a.dangerOfDeath ∨ a.graveNecessityJudgedByBishopOrConference) ∧
      a.cannotApproachOwnCommunityMinister ∧ a.recipientSeeksOnOwnAccord ∧
      a.recipientManifestsCatholicSacramentalFaith ∧ a.recipientProperlyDisposed :=
  (rule.mp permitted).2.2.2

theorem canon844p4_qualified_case_without_permission_fails
    (a : SacramentalAccessByCanon844) (qualified : Canon844p4Exception a)
    (missing : Not a.ministerMayAdministerUnderCanon844p4) :
    Not (OtherChristianDangerReceptionByCanon844p4 a) := by
  intro rule
  exact missing (rule.mpr qualified)

theorem canon844p5_general_norms_without_non_catholic_consultation_fail
    (n : GeneralSacramentalNormByCanon844p5) (issued : n.issuedWithinScope)
    (church : n.churchOrCommunity) (interested : n.isInterestedNonCatholicChurchOrCommunity church)
    (missing : Not (n.priorConsultationWithInterestedAuthority church)) :
    Not (NonCatholicConsultationByCanon844p5 n) := by
  intro rule
  exact missing (rule issued church interested)

theorem canon845p1_repetition_blocks_nonrepeatable_character_route
    (s : CharacterBearingSacramentByCanon845)
    (character : s.baptismConfirmationOrOrders /\
      s.sacramentalCharacterImprinted)
    (repeated : s.repeated) :
    Not (NonRepeatableSacramentByCanon845p1 s) := by
  intro h
  exact (h character) repeated

theorem canon845p2_unconditional_conferral_blocks_doubt_route
    (s : CharacterBearingSacramentByCanon845)
    (doubt : s.prudentDoubtAfterDiligentInquiry)
    (attempt : s.conferralActuallyAttempted)
    (notConditional : Not s.actualConferralAttemptUsesCondition) :
    Not (ConditionalConferralByCanon845p2 s) := by
  intro h
  exact notConditional ((h doubt).2 attempt)

theorem canon845p2_missing_conditional_conferral_duty_blocks_doubt_route
    (s : CharacterBearingSacramentByCanon845) (doubt : s.prudentDoubtAfterDiligentInquiry)
    (missing : Not s.conditionalConferralOwed) :
    Not (ConditionalConferralByCanon845p2 s) := fun h => missing (h doubt).1

theorem canon846p1_private_addition_blocks_approved_rite
    (r : ApprovedRitualByCanon846) (actual : r.actualSacramentalCelebration)
    (book : r.liturgicalBook) (governs : r.governingBook book) (person : r.person)
    (added : r.addsOnOwnAuthority person book) :
    Not (ApprovedBooksAndNoPrivateAlterationByCanon846p1 r) := by
  intro h
  exact (((h actual).2 book governs).2.2 person).1 added

theorem canon846p2_wrong_rite_blocks_proper_rite_route
    (r : ApprovedRitualByCanon846) (actual : r.actualSacramentalCelebration)
    (wrong : Not r.properRiteObserved) :
    Not (MinisterUsesProperRiteByCanon846p2 r) := fun h => wrong (h actual)

theorem canon847p2_missing_oil_custody_blocks_custody_rule
    (c : SacredOilCustodyCaseByCanon847p2) (pastor : c.isPastor c.pastor)
    (oil : c.oil) (requiresCustody : c.sacredOilStillRequiresCustodyBy c.pastor oil)
    (missing : Not (c.actuallyMaintainsDecentCustody c.pastor oil ∧ c.actuallyPreservesDiligently c.pastor oil)) :
    Not (SacredOilCustodyByCanon847p2 c) := by
  intro h
  exact missing ((h pastor).2.2 oil requiresCustody).2.2

theorem canon850_missing_approved_order_blocks_default_route
    (b : BaptismalOrderCaseByCanon850) (actual : b.actualBaptismalAdministrationAttempted)
    (notUrgent : Not b.urgentNecessity)
    (missing : Not b.approvedBaptismalOrderObserved) :
    Not (BaptismalOrderByCanon850 b) := by
  intro h
  exact missing ((h actual).1 notUrgent)

theorem canon851_actual_celebration_missing_due_preparation_fails
    (b : BaptismPreparationCaseByCanon851) (actual : b.actualCelebrationAttempted)
    (missing : Not b.actualPreparationProvidedAsDueInCircumstances) :
    Not (BaptismPreparationByCanon851 b) := by
  intro h
  exact missing ((h (Or.inr actual)).2 actual)

theorem canon851maini1_missing_initiation_stage_blocks_adult_route
    (c : AdultCatechumenateCaseByCanon851maini1) (adult : c.intendingAdult)
    (stage : c.stage) (prescribed : c.stagePrescribedByAdaptedOrderOf c.relevantConference stage)
    (possible : c.stagePossibleFor c.preparation.conferral.recipient stage)
    (due : c.stageDueAtAssessment stage)
    (missing : Not (c.actuallyLedThroughStage c.preparation.conferral.recipient stage)) :
    Not (AdultCatechumenateByCanon851maini1 c) := by
  intro h
  exact missing (((h adult).2.2.1 stage prescribed possible).2 due)

theorem canon851maini2_missing_parent_instruction_blocks_infant_route
    (c : InfantPreparationCaseByCanon851maini2) (infant : c.infantBaptismRouteApplies)
    (person : c.preparation.conferral.person) (relevant : c.parentOrFutureSponsor person)
    (due : c.instructionDueAtAssessment person)
    (missing : Not (c.properlyTaughtMeaning person ∧ c.properlyTaughtObligations person)) :
    Not (InfantPreparationByCanon851maini2 c) := by
  intro h
  exact missing (((h infant).1 person relevant).2.2 due)

theorem canon852p1_missing_adult_norms_blocks_adult_route
    (b : BaptismalDiscipline)
    (adult : b.adultRecipient)
    (missing : Not b.adultNormsApplied) :
    Not (AdultNormsByCanon852p1 b) := by
  intro h
  exact missing (h adult)

theorem canon852p2_missing_infant_assimilation_blocks_incapacity_route
    (b : BaptismalDiscipline)
    (notSui : b.notSuiCompos)
    (missing : Not b.treatedAsInfantForBaptism) :
    Not (IncapableAssimilationByCanon852p2 b) := by
  intro h
  exact missing (h notSui)

theorem canon853_unblessed_or_improperly_blessed_water_violates_nonnecessity_rule
    (b : BaptismalWaterCaseByCanon853)
    (ordinary : Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient))
    (w : b.water) (used : b.waterActuallyUsedForBaptism b.conferral.baptism b.conferral.recipient w)
    (missing : Not (b.waterBlessed w /\
      b.blessingConformsToApplicableLiturgicalBooks b.conferral.baptism b.conferral.recipient w)) :
    Not (BaptismalWaterByCanon853 b) := by
  intro h
  exact missing (canon853_water_is_blessed_outside_necessity b h ordinary w used)

theorem canon854_missing_baptismal_mode_blocks_mode_rule
    (b : BaptismModeCaseByCanon854) (actual : b.actualBaptismModeRelevant)
    (missing : Not (b.actualImmersion b.conferral.baptism b.conferral.recipient \/
      b.actualPouring b.conferral.baptism b.conferral.recipient)) :
    Not (BaptismalModeByCanon854 b) := by
  intro h
  exact missing (canon854_immersion_or_infusion_observes_conference_prescripts b h actual).1

theorem canon854_missing_applicable_conference_prescript_blocks_mode_rule
    (b : BaptismModeCaseByCanon854) (actual : b.actualBaptismModeRelevant)
    (p : b.prescript)
    (applicable : b.applicableModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p)
    (missing : Not (b.actualObservanceOfModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p)) :
    Not (BaptismalModeByCanon854 b) := by
  intro h
  exact missing ((canon854_immersion_or_infusion_observes_conference_prescripts b h actual).2 p applicable)

theorem canon855_missing_responsible_person_care_violates_name_care_rule
    (b : BaptismalNameCaseByCanon855)
    (relevant : b.namingInBaptismRelevant \/ Exists (fun n => b.nameActuallyGiven b.conferral.baptism b.conferral.recipient n))
    (actor : b.conferral.person) (responsible : b.responsibleForName actor)
    (missing : Not (b.owesCareToAvoidAlienName actor b.conferral.recipient b.conferral.baptism /\
      (b.careDueAtAssessment actor -> b.actualDueCareProvided actor b.conferral.recipient b.conferral.baptism))) :
    Not (BaptismalNameByCanon855 b) := by
  intro h
  exact missing (h relevant actor responsible)

theorem canon855_alien_actual_name_fails_stated_objective
    (b : BaptismalNameCaseByCanon855) (n : b.name)
    (given : b.nameActuallyGiven b.conferral.baptism b.conferral.recipient n)
    (alien : b.alienToChristianSensibility n) : Not (BaptismalNameOutcomeByCanon855 b) := by
  intro h
  exact h n given alien

theorem canon856_day_restriction_contradicts_day_permission
    (b : BaptismalDayCaseByCanon856) (d : b.day)
    (restricted : Not (b.permittedAsFarAsDayCriterion d)) :
    Not (BaptismalDayByCanon856 b) := by
  intro h
  exact restricted (h.1 d)

theorem canon856_missing_recommendation_fails_source_model
    (b : BaptismalDayCaseByCanon856)
    (missing : Not (b.ordinarySundayCelebrationRecommended /\
      (b.easterVigilCelebrationPossible -> b.easterVigilCelebrationRecommended))) :
    Not (BaptismalDayByCanon856 b) := by
  intro h
  exact missing h.2

theorem canon857p1_mislabeled_proper_place_category_fails_source_rule
    (b : BaptismalPlaceCaseByCanon857p1)
    (ordinary : Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient)) (p : b.place)
    (misclassified : Not (Iff (b.isProperPlaceCategoryByCanon857p1 p) (b.isChurch p \/ b.isOratory p))) :
    Not (BaptismalPlaceByCanon857p1 b) := by
  intro h
  exact misclassified (h ordinary p)

theorem canon857p2_adult_without_parish_or_cause_blocks_place_route
    (b : BaptismalParishCaseByCanon857p2)
    (adult : b.discipline.adultRouteForBaptism)
    (notParish : Not (b.ownParishChurchOf b.site.conferral.recipient b.site.celebrationPlace))
    (notCause : Not (b.justCauseSuggestsDifferentPlace b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace)) :
    Not (BaptismalParishByCanon857p2 b) := by
  intro h
  exact (h.2.1 adult).elim notParish notCause

theorem canon857p2_infant_without_parents_parish_or_cause_blocks_place_route
    (b : BaptismalParishCaseByCanon857p2)
    (infant : b.discipline.infantRouteForBaptism)
    (notParish : Not (b.parentsProperParishChurchOf b.site.conferral.recipient b.site.celebrationPlace))
    (notCause : Not (b.justCauseSuggestsDifferentPlace b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace)) :
    Not (BaptismalParishByCanon857p2 b) := by
  intro h
  exact (h.2.2 infant).elim notParish notCause


theorem canon858p1_missing_parish_font_blocks_font_rule
    (b : ParishFontCaseByCanon858p1) (c : b.church) (parish : b.isParishChurch c)
    (missing : Not (Exists (fun f => b.hasBaptismalFont c f))) :
    Not (ParishFontByCanon858p1 b) := by
  intro h
  exact missing (h.1 c parish).2

theorem canon858p1_failure_to_preserve_acquired_right_blocks_font_rule
    (b : ParishFontCaseByCanon858p1) (c : b.church) (r : b.right)
    (acquired : b.cumulativeFontRightAlreadyAcquiredByOtherChurch c r)
    (missing : Not (b.acquiredCumulativeFontRightPreserved c r)) :
    Not (ParishFontByCanon858p1 b) := by
  intro h
  exact missing (h.2 c r acquired)


theorem canon858p2_missing_faculty_under_conditions_fails_source_model
    (b : AdditionalFontCaseByCanon858p2) (basis : b.facultyConditions)
    (missing : Not (b.facultyToPermitFontByThisCanon /\ b.facultyToOrderFontByThisCanon)) :
    Not (AdditionalFontByCanon858p2 b) := by
  intro h
  exact missing (h.1 basis)

theorem canon858p2_actual_permit_or_order_without_conditions_fails_source_route
    (b : AdditionalFontCaseByCanon858p2)
    (actual : b.actuallyPermitsFontUnderThisCanon \/ b.actuallyOrdersFontUnderThisCanon)
    (missing : Not b.facultyConditions) : Not (AdditionalFontByCanon858p2 b) := by
  intro h
  exact missing (canon858p2_actual_source_route_requires_conditions b h actual)


theorem canon859_no_nearer_decent_place_blocks_inconvenience_route
    (b : BaptismAccessCaseByCanon859) (inconvenience : b.graveAccessTrigger)
    (actual : b.actualBaptismAdministrationAttempted \/ b.actualBaptismAdministrationPerformed \/
      b.site.conferral.actuallyWashWithWater b.site.conferral.baptism b.site.conferral.recipient)
    (notAlternative : Not (b.qualifyingAlternative b.site.celebrationPlace)) :
    Not (InconvenientDistanceByCanon859 b) := by
  intro h
  exact notAlternative (canon859_serious_access_inconvenience_routes_to_nearer_decent_place b h inconvenience actual)

theorem canon859_missing_obligation_violates_inconvenience_rule
    (b : BaptismAccessCaseByCanon859) (inconvenience : b.graveAccessTrigger)
    (missing : Not b.owesBaptismAtQualifyingAlternative) : Not (InconvenientDistanceByCanon859 b) := by
  intro h
  exact missing (h.1 inconvenience).1


theorem canon860p1_home_baptism_without_necessity_or_grave_cause_permission_fails_rule
    (b : PrivateHomeBaptismCaseByCanon860p1) (home : b.actualPrivateHomeAdministration)
    (ordinary : Not (b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient))
    (missing : Not b.priorGraveCausePermission) : Not (PrivateHomeBaptismByCanon860p1 b) := by
  intro h
  exact missing (canon860p1_nonnecessity_home_baptism_requires_ordinary_permission_for_grave_cause b h home ordinary)


theorem canon860p2_hospital_without_exception_blocks_hospital_route
    (b : HospitalBaptismCaseByCanon860p2) (hospital : b.actualHospitalAdministration)
    (noDetermination : Not (Exists (fun d => b.applicableDetermination d)))
    (ordinary : Not (b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient))
    (noPastoral : Not (b.compellingPastoralReasonFor b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace)) :
    Not (HospitalBaptismByCanon860p2 b) := by
  intro h
  exact ((h hospital).1 noDetermination).elim ordinary noPastoral

theorem canon860p2_hospital_nonconformity_to_applicable_determination_fails_rule
    (b : HospitalBaptismCaseByCanon860p2) (hospital : b.actualHospitalAdministration)
    (d : b.determination) (applicable : b.applicableDetermination d)
    (missing : Not (b.actualAdministrationConformsToDetermination d b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace)) :
    Not (HospitalBaptismByCanon860p2 b) := by
  intro h
  exact missing ((h hospital).2 d applicable)


theorem canon861p1_ordinary_claim_without_listed_order_fails_classification
    (b : OrdinaryBaptismMinisterCaseByCanon861p1) (actor : b.conferral.person)
    (claim : b.ordinaryMinisterForBaptism actor) (missing : Not (b.hasListedOrder actor)) :
    Not (OrdinaryBaptismMinisterByCanon861p1 b) := by
  intro h
  exact missing ((h.1 actor).mp claim)

theorem canon861p1_pastor_entrustment_omission_fails_saving_clause
    (b : OrdinaryBaptismMinisterCaseByCanon861p1) (parish : b.parish) (pastor : b.conferral.person)
    (relevant : b.relevantParishForBaptism b.conferral.baptism b.conferral.recipient parish)
    (office : b.isPastorForParish pastor parish)
    (missing : Not (b.baptismAdministrationEspeciallyEntrustedTo pastor parish)) :
    Not (OrdinaryBaptismMinisterByCanon861p1 b) := by
  intro h
  exact missing (h.2 parish pastor relevant office)

theorem canon862_missing_territorial_license_blocks_other_territory
    (b : TerritorialBaptismCaseByCanon862) (actual : b.actualAdministration)
    (ordinary : Not (b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient))
    (territory : b.territory) (relevant : b.relevantTerritoryAtSite b.site.celebrationPlace territory)
    (outside : b.isTerritoryOfAnotherFor b.site.conferral.minister territory)
    (missing : Not (b.dueTerritorialLicense territory)) : Not (TerritorialFacultyByCanon862 b) := by
  intro h
  exact missing ((h actual ordinary).2 territory relevant outside)


theorem canon864_already_baptized_candidate_is_excluded
    (b : BaptismCapacityCaseByCanon864) (already : b.priorValidBaptism) :
    Not (CandidateEligibleByCanon864 b) := by
  intro h
  exact h.2 already

theorem canon864_nonhuman_candidate_is_excluded
    (b : BaptismCapacityCaseByCanon864) (nonhuman : Not (b.isHuman b.conferral.recipient)) :
    Not (CandidateEligibleByCanon864 b) := by
  intro h
  exact nonhuman h.1

theorem canon865p1_missing_adult_will_blocks_preparation
    (b : BaptismalDiscipline)
    (adult : b.adultRecipient)
    (missing : Not b.adultExpressesWill) :
    Not (AdultPreparationByCanon865p1 b) := by
  intro h
  exact missing (h adult).1

theorem canon865p2_missing_principal_truth_blocks_danger_route
    (b : BaptismalDiscipline)
    (adult : b.adultRecipient)
    (danger : b.adultInDangerOfDeath)
    (missing : Not b.adultKnowsSomePrincipalTruths) :
    Not (AdultDangerPreparationByCanon865p2 b) := by
  intro h
  exact missing (h ⟨adult, danger⟩).1

theorem canon866_missing_confirmation_blocks_immediate_initiation
    (b : BaptismalDiscipline)
    (adult : b.adultBaptized)
    (noGraveReason : Not b.graveReasonAgainstImmediateInitiation)
    (missing : Not b.confirmedImmediatelyAfterAdultBaptism) :
    Not (AdultInitiationAfterBaptismByCanon866 b) := by
  intro h
  exact missing (h ⟨adult, noGraveReason⟩).1

theorem canon867p1_missing_parental_care_blocks_baptism_duty
    (b : BaptismalDiscipline)
    (missing : Not b.parentsFulfillBaptismalCareDuty) :
    Not (ParentalBaptismDutyByCanon867p1 b) := by
  intro h
  exact missing h.1

theorem canon867p2_danger_without_immediate_baptism_fails
    (b : BaptismalDiscipline)
    (missing : Not b.infantInImmediateDangerBaptizedWithoutDelay) :
    Not (ImmediateInfantBaptismByCanon867p2 b) := missing

theorem canon868p1_missing_parental_consent_blocks_liceity
    (b : BaptismalDiscipline)
    (missing : Not b.parentalConsent) :
    Not (InfantBaptismLiceityByCanon868p1 b) := by
  intro h
  exact missing h.1

theorem canon868p1i1_missing_parental_consent_blocks_consent_route
    (b : BaptismalDiscipline)
    (missing : Not b.parentalConsent) :
    Not (InfantBaptismConsentByCanon868p1i1 b) := missing

theorem canon868p1i2_missing_founded_hope_routes_blocks_hope_rule
    (b : BaptismalDiscipline)
    (missingHope : Not b.foundedHopeOfCatholicUpbringing)
    (missingDeferral : Not (b.foundedHopeWhollyAbsent /\ b.baptismDeferredUnderParticularLaw)) :
    Not (InfantBaptismHopeByCanon868p1i2 b) := by
  intro h
  rcases h with hope | deferral
  · exact missingHope hope
  · exact missingDeferral deferral

theorem canon868p2_danger_without_licit_baptism_fails
    (b : BaptismalDiscipline)
    (danger : b.infantInDangerOfDeath)
    (missing : Not b.infantBaptismIsLicit) :
    Not (InfantBaptismDangerByCanon868p2 b) := by
  intro h
  exact missing (h danger)

theorem canon868p3_missing_petition_blocks_non_catholic_route
    (b : BaptismalDiscipline)
    (missing : Not b.nonCatholicParentsPetition) :
    Not (NonCatholicInfantBaptismByCanon868p3 b) := by
  intro h
  exact missing h.1

theorem canon870_unknown_baptism_without_baptism_fails
    (b : BaptismalDiscipline)
    (unknown : b.foundlingBaptismUnknownAfterDiligentInquiry)
    (missing : Not b.foundlingBaptized) :
    Not (UnknownBaptismByCanon870 b) := by
  intro h
  exact missing (h unknown)

theorem canon871_living_fetus_without_baptism_fails
    (b : BaptismalDiscipline)
    (alive : b.abortedFetusAlive)
    (missing : Not b.baptismAsFarAsPossible) :
    Not (LivingAbortedFetusByCanon871 b) := by
  intro h
  exact missing (h alive)

theorem canon872_missing_sponsor_support_blocks_sponsor_office
    (b : BaptismalDiscipline)
    (assigned : b.sponsorAssigned)
    (missing : Not b.sponsorSupportsChristianLife) :
    Not (SponsorOfficeByCanon872 b) := by
  intro h
  exact missing (h assigned).2.2

theorem canon873_missing_single_sponsor_blocks_sponsor_count
    (b : BaptismalDiscipline)
    (missing : Not (b.sponsorCount = 1)) :
    Not (SponsorNumberByCanon873 b) := by
  intro h
  exact missing h.1

theorem canon874p1i1_missing_designation_blocks_sponsor_appointment
    (b : BaptismalDiscipline)
    (missing : Not b.sponsorDesignatedByCandidateOrParents) :
    Not (SponsorAppointmentByCanon874p1i1 b) := by
  intro h
  exact missing h.1

theorem canon874p1i2_missing_age_exception_blocks_sponsor_age_route
    (b : BaptismalDiscipline)
    (notAge : Not b.sponsorAgeAtLeastSixteen)
    (notOtherAge : Not (b.diocesanBishopSetsOtherAge /\ b.otherAgeRequirementMet))
    (notCause : Not b.pastorAdmitsJustCauseAgeException) :
    Not (SponsorAgeByCanon874p1i2 b) := by
  intro h
  rcases h with age | other | cause
  · exact notAge age
  · exact notOtherAge other
  · exact notCause cause

theorem canon874p1i3_missing_sponsor_status_blocks_status_route
    (b : BaptismalDiscipline)
    (missing : Not b.sponsorCatholicConfirmedAndCommunicated) :
    Not (SponsorCatholicStatusByCanon874p1i3 b) := by
  intro h
  exact missing h.1

theorem canon874p1i4_penalty_blocks_sponsor_qualification
    (b : BaptismalDiscipline)
    (penalized : b.sponsorHasLegitimatelyImposedOrDeclaredPenalty) :
    Not (SponsorPenaltyAndParentBarByCanon874p1i4 b) := by
  intro h
  exact h penalized

theorem canon874p1i5_parent_blocks_sponsor_qualification
    (b : BaptismalDiscipline)
    (parent : b.sponsorIsCandidateMotherOrFather) :
    Not (SponsorParentBarByCanon874p1i5 b) := by
  intro h
  exact h parent

theorem canon874p2_missing_witness_blocks_non_catholic_route
    (b : BaptismalDiscipline)
    (nonCatholic : b.nonCatholicSponsor)
    (missing : Not b.nonCatholicSponsorAccompaniesCatholicSponsorAsWitness) :
    Not (NonCatholicSponsorWitnessByCanon874p2 b) := by
  intro h
  exact missing (h nonCatholic)

theorem canon875_missing_baptismal_witness_blocks_proof_route
    (b : BaptismalDiscipline)
    (missing : Not b.baptismalWitnessPresentWhenNoSponsor) :
    Not (BaptismProofByCanon875 b) := missing

theorem canon876_missing_reliable_evidence_blocks_proof_route
    (b : BaptismalDiscipline)
    (missing : Not b.nonprejudicialReliableWitnessOrAdultOath) :
    Not (BaptismEvidenceByCanon876 b) := missing

theorem canon877p1_missing_register_identity_blocks_baptism_record
    (b : BaptismalDiscipline)
    (missing : Not b.recordContainsMinisterParentsSponsorsAndWitnesses) :
    Not (BaptismRegisterByCanon877p1 b) := by
  intro h
  exact missing h.1

theorem canon877p3_missing_adoption_record_blocks_adoption_route
    (b : BaptismalDiscipline)
    (missing : Not b.adoptionActRecordedAccordingToCivilAndConferenceNorms) :
    Not (AdoptionRecordByCanon877p3 b) := by
  intro h
  exact missing h.1

theorem canon878_missing_register_entry_blocks_notification_rule
    (b : BaptismalDiscipline)
    (missing : Not b.baptismEnteredInParishRegister) :
    Not (OutsideMinisterNotificationByCanon878 b) := by
  intro h
  exact missing h.2

theorem canon880p2_missing_bishop_chrism_blocks_confirmation
    (c : ConfirmationDiscipline)
    (missing : Not c.chrismConsecratedByBishop) :
    Not (ConfirmationChrismRule c) := missing

theorem canon881_missing_ordinary_confirmation_setting_blocks_celebration
    (c : ConfirmationDiscipline)
    (notOrdinary : Not c.confirmationCelebratedInChurchWithinMass)
    (notException : Not (c.justAndReasonableCauseForOtherPlaceOrTime /\ c.otherPlaceIsDignified)) :
    Not (ConfirmationCelebrationRule c) := by
  intro h
  rcases h with ordinary | exception
  · exact notOrdinary ordinary
  · exact notException exception

theorem canon882_missing_confirmation_minister_route_fails
    (c : ConfirmationDiscipline)
    (notBishop : Not c.confirmationMinisterIsBishop)
    (notFaculty : Not c.presbyterHasFacultyByLawOrCompetentGrant) :
    Not (ConfirmationMinisterByCanon882 c) := by
  intro h
  rcases h with bishop | presbyter
  · exact notBishop bishop
  · exact notFaculty presbyter

theorem canon883maini1_missing_equivalent_authority_blocks_route
    (c : ConfirmationDiscipline)
    (missing : Not c.authorityEquivalentToDiocesanBishopWithinJurisdiction) :
    Not (DiocesanEquivalentAuthorityByCanon883maini1 c) := missing

theorem canon883maini2_missing_adult_initiation_basis_blocks_route
    (c : ConfirmationDiscipline)
    (notBaptism : Not c.presbyterBaptizesAdultByOfficeOrBishopMandate)
    (notCommunion : Not c.presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate) :
    Not (AdultInitiationFacultyByCanon883maini2 c) := by
  intro h
  rcases h with baptism | communion
  · exact notBaptism baptism
  · exact notCommunion communion

theorem canon883maini3_missing_danger_route_blocks_faculty
    (c : ConfirmationDiscipline)
    (notPastor : Not c.pastorConfirmsPersonInDangerOfDeath)
    (notPresbyter : Not c.anyPresbyterConfirmsPersonInDangerOfDeath) :
    Not (DangerConfirmationFacultyByCanon883maini3 c) := by
  intro h
  rcases h with pastor | presbyter
  · exact notPastor pastor
  · exact notPresbyter presbyter

theorem canon883_missing_all_confirmation_faculty_routes_fails
    (c : ConfirmationDiscipline)
    (notEquivalent : Not (DiocesanEquivalentAuthorityByCanon883maini1 c))
    (notAdult : Not (AdultInitiationFacultyByCanon883maini2 c))
    (notDanger : Not (DangerConfirmationFacultyByCanon883maini3 c)) :
    Not (ConfirmationFacultiesByCanon883 c) := by
  intro h
  rcases h with equivalent | adult | danger
  · exact notEquivalent equivalent
  · exact notAdult adult
  · exact notDanger danger

theorem canon884p1_missing_bishop_provision_and_necessity_blocks_route
    (c : ConfirmationDiscipline)
    (notProvision : Not c.diocesanBishopPersonallyOrThroughOtherBishopProvides)
    (notNecessity : Not c.necessityAllowsDelegationToPresbyter) :
    Not (ConfirmationProvisionByCanon884p1 c) := by
  intro h
  rcases h with provision | necessity
  · exact notProvision provision
  · exact notNecessity necessity

theorem canon884p2_missing_grave_cause_blocks_delegation
    (c : ConfirmationDiscipline)
    (missing : Not c.graveCauseAllowsCaseSpecificDelegation) :
    Not (ConfirmationDelegationByCanon884p2 c) := by
  intro h
  exact missing h.1

theorem canon885p1_missing_bishop_duty_blocks_confirmation_provision
    (c : ConfirmationDiscipline)
    (missing : Not c.diocesanBishopOwesProvisionForSubjects) :
    Not (BishopConfirmationDutyByCanon885p1 c) := missing

theorem canon885p2_missing_presbyter_faculty_use_blocks_duty
    (c : ConfirmationDiscipline)
    (missing : Not c.facultiedPresbyterUsesFacultyForBeneficiaries) :
    Not (PresbyterConfirmationDutyByCanon885p2 c) := missing

theorem canon886p1_express_prohibition_blocks_within_diocese_route
    (c : ConfirmationDiscipline)
    (prohibition : Not c.ownDioceseNonSubjectHasNoExpressOrdinaryProhibition) :
    Not (WithinDioceseConfirmationByCanon886p1 c) := prohibition

theorem canon886p2_missing_outside_diocese_license_blocks_route
    (c : ConfirmationDiscipline)
    (outside : c.bishopAdministersConfirmationOutsideOwnDiocese)
    (notOwnSubject : Not c.recipientIsBishopsOwnSubject)
    (missing : Not c.outsideDioceseHasPresumedOrExpressLicense) :
    Not (OutsideDioceseConfirmationByCanon886p2 c) := by
  intro rule
  rcases rule outside with ownSubject | license
  · exact notOwnSubject ownSubject
  · exact missing license

theorem canon887_missing_designated_territory_blocks_presbyter_liceity
    (c : ConfirmationDiscipline)
    (missing : Not c.designatedTerritory) :
    Not (PresbyterTerritorialLiceityByCanon887 c) := by
  intro h
  exact missing h.1

theorem canon888_missing_exempt_territory_blocks_exempt_place_route
    (c : ConfirmationDiscipline)
    (missing : Not c.exemptPlaceWithinTerritory) :
    Not (ExemptPlaceConfirmationByCanon888 c) := by
  intro h
  exact missing h.2

theorem canon889p2_reasonable_recipient_without_preparation_fails
    (c : ConfirmationDiscipline)
    (reasonable : c.candidateOfReason)
    (missingPreparation : Not (c.candidateProperlyInstructed /\ c.candidateProperlyDisposed /\
      c.candidateRenewsBaptismalPromises))
    (notDanger : Not c.dangerOfDeath) :
    Not (ConfirmationRecipientLiceityByCanon889p2 c) := by
  intro h
  rcases h with prepared | danger
  · exact missingPreparation (prepared reasonable)
  · exact notDanger danger

theorem canon890_missing_timely_formation_blocks_confirmation_duty
    (c : ConfirmationDiscipline)
    (missing : Not c.candidateReceivesTimelyFormation) :
    Not (TimelyConfirmationDutyByCanon890 c) := missing

theorem canon891_missing_confirmation_age_route_fails
    (c : ConfirmationDiscipline)
    (different : c.conferenceSetsDifferentAge)
    (missingAge : Not c.conferenceAgeRequirementMet)
    (notOrdinary : Not (c.candidateAtAgeOfDiscretion \/ c.dangerOfDeath \/
      c.ministerJudgesEarlierAgePrudent)) :
    Not (ConfirmationAgeRuleByCanon891 c) := by
  intro h
  rcases h with conference | ordinary
  · exact missingAge (conference different)
  · exact notOrdinary ordinary.2

theorem canon892_missing_sponsor_support_blocks_confirmation_sponsor
    (c : ConfirmationDiscipline)
    (possible : c.sponsorPresentWhenPossible)
    (missing : Not c.sponsorFulfillsWitnessAndSupportRole) :
    Not (ConfirmationSponsorByCanon892 c) := by
  intro h
  exact missing (h possible)

theorem canon893p1_missing_canon874_conformity_blocks_sponsor
    (c : ConfirmationDiscipline)
    (missing : Not c.sponsorsConformToCanon874) :
    Not (ConfirmationSponsorEligibilityByCanon893p1 c) := missing

theorem canon893p2_missing_baptismal_sponsor_preference_blocks_preference
    (c : ConfirmationDiscipline)
    (missing : Not c.baptismalSponsorPreferred) :
    Not (BaptismalSponsorPreferenceByCanon893p2 c) := missing

theorem canon894_missing_confirmation_proof_blocks_proof_route
    (c : ConfirmationDiscipline)
    (missing : Not c.confirmationProvedUnderCanon876) :
    Not (ConfirmationProofByCanon894 c) := missing

theorem canon895_missing_confirmation_register_identity_blocks_register
    (c : ConfirmationDiscipline)
    (missing : Not c.recordContainsMinisterParentsSponsors) :
    Not (ConfirmationRegisterByCanon895 c) := by
  intro h
  exact missing h.1

theorem canon895_missing_baptism_parish_notice_blocks_complete_register
    (c : ConfirmationDiscipline)
    (missing : Not c.baptismPlaceParishNotifiedForRegisterAnnotation) :
    Not (ConfirmationRegisterByCanon895 c) := by
  intro h
  exact missing h.2.2.2

theorem canon896_missing_prompt_notice_blocks_confirmation_notice
    (c : ConfirmationDiscipline)
    (missing : Not c.absentPastorNotifiedPromptly) :
    Not (ConfirmationNoticeByCanon896 c) := missing

theorem canon897_missing_eucharistic_presence_blocks_culmen_model
    (e : EucharisticDiscipline)
    (missing : Not e.christContainedOfferedReceived) :
    Not (EucharisticCulmenAndSourceByCanon897 e) := by
  intro h
  exact missing h.1

theorem canon899p1_missing_christic_offering_condition_blocks_celebration_model
    (e : EucharisticDiscipline)
    (missing : Not e.celebrationChristActionThroughPriest) :
    Not (EucharisticChristActionByCanon899p1 e) := by
  intro h
  exact missing h.1

theorem canon900p1_nonpriest_cannot_be_eucharistic_minister
    (e : EucharisticDiscipline)
    (missing : Not e.validlyOrdainedPriestMinister) :
    Not (ValidlyOrdainedEucharisticMinisterByCanon900p1 e) := missing

theorem canon905p1_unpermitted_multiple_celebration_fails
    (e : EucharisticDiscipline)
    (multiple : e.priestCelebratesMoreThanOnceToday)
    (missing : Not e.multipleCelebrationPermittedByLaw) :
    Not (MultipleMassLimitByCanon905p1 e) := by
  intro h
  exact missing (h multiple)

theorem canon905p2_priest_shortage_is_required_for_exception
    (e : EucharisticDiscipline)
    (missing : Not e.priestShortage) :
    Not (MultipleMassExceptionByCanon905p2 e) := by
  intro h
  rcases h with twice | three
  · exact missing twice.2.1
  · exact missing three.2.1

theorem canon908_non_catholic_concelebration_is_forbidden
    (e : EucharisticDiscipline)
    (nonCatholic : e.catholicConcelebrationWithNonCatholicMinister) :
    Not (EucharisticConcelebrationBoundaryByCanon908 e) := by
  intro h
  exact h nonCatholic

theorem canon909_missing_prayer_preparation_blocks_priestly_route
    (e : EucharisticDiscipline)
    (missing : Not e.priestPreparesByPrayer) :
    Not (PriestEucharisticPreparationByCanon909 e) := by
  intro h
  exact missing h.1

theorem canon911p1_unqualified_viaticum_minister_lacks_route
    (e : EucharisticDiscipline)
    (missing : Not e.viaticumMinisterHasPastorVicarChaplainOrSuperiorOffice) :
    Not (ViaticumOrdinaryMinisterByCanon911p1 e) := by
  intro h
  exact missing h.1

theorem canon915_penalized_recipient_is_excluded
    (e : EucharisticDiscipline)
    (penalty : e.recipientExcommunicatedOrInterdictedAfterPenalty) :
    Not (CommunionExclusionByCanon915 e) := by
  intro h
  exact h.1 penalty

theorem canon916_grave_sin_without_confession_or_exception_blocks_reception
    (e : EucharisticDiscipline)
    (grave : e.graveSinConscience)
    (missingConfession : Not e.priorSacramentalConfession)
    (missingReason : Not e.graveReasonForCommunionWithoutConfession)
    (missingOpportunity : Not e.noOpportunityForConfession)
    (missingContrition : Not e.recipientMakesActOfPerfectContrition) :
    Not (GraveSinCommunionByCanon916 e) := by
  intro h
  rcases h grave with confession | exception
  · exact missingConfession confession
  · exact missingReason exception.1

theorem canon919p1_missing_fast_or_exception_blocks_communion
    (e : EucharisticDiscipline)
    (missingFast : Not e.communionFastObservedForHour)
    (missingException : Not e.waterOrMedicineOnlyDuringFast) :
    Not (CommunionFastByCanon919p1 e) := by
  intro h
  rcases h with fast | exception
  · exact missingFast fast
  · exact missingException exception

theorem canon919p2_later_celebration_without_food_route_fails
    (e : EucharisticDiscipline)
    (later : e.priestCelebratesTwiceOrThreeTimesToday)
    (missing : Not e.foodBeforeLaterCelebration) :
    Not (CelebrantFastExceptionByCanon919p2 e) := by
  intro h
  exact missing (h later)

theorem canon919p3_health_exception_requires_admission
    (e : EucharisticDiscipline)
    (eligible : e.elderlyOrIllOrCaregiver /\ e.foodTakenWithinHour)
    (missing : Not e.recipientMayReceiveDespiteFast) :
    Not (HealthFastExceptionByCanon919p3 e) := by
  intro h
  exact missing (h eligible)

theorem canon924p1_missing_bread_or_water_blocks_matter
    (e : EucharisticDiscipline)
    (missingBread : Not e.breadAndWineUsed) :
    Not (EucharisticMatterByCanon924p1 e) := by
  intro h
  exact missingBread h.1

theorem canon924p2_nonwheat_or_stale_bread_blocks_matter
    (e : EucharisticDiscipline)
    (missingWheat : Not e.breadIsWheat) :
    Not (EucharisticBreadByCanon924p2 e) := by
  intro h
  exact missingWheat h.1

theorem canon924p3_non_grape_wine_blocks_matter
    (e : EucharisticDiscipline)
    (missingGrape : Not e.wineIsNaturalGrape) :
    Not (EucharisticWineByCanon924p3 e) := by
  intro h
  exact missingGrape h.1

theorem canon927_separate_or_outside_consecration_is_forbidden
    (e : EucharisticDiscipline)
    (missing : Not e.matterConsecratedTogetherWithinEucharisticCelebration) :
    Not (EucharisticConsecrationBoundaryByCanon927 e) := missing

theorem canon933_non_catholic_venue_without_license_fails
    (e : EucharisticDiscipline)
    (cause : e.nonCatholicChurchCelebrationCause)
    (missing : Not e.localOrdinaryExpressLicense) :
    Not (NonCatholicChurchVenueByCanon933 e) := by
  intro h
  exact missing (h cause).1

theorem canon934p1_missing_reservation_route_blocks_location
    (e : EucharisticDiscipline)
    (missingRequired : Not e.reservationRequiredAtCathedralParishOrReligiousChurch)
    (missingPermitted : Not e.reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace) :
    Not (ReservationLocationByCanon934p1 e) := by
  intro h
  rcases h with required | permitted
  · exact missingRequired required
  · exact missingPermitted permitted.1

theorem canon898_missing_eucharistic_honor_blocks_honor_rule
    (e : EucharisticDiscipline)
    (missing : Not e.faithfulHonorEucharist) :
    Not (EucharisticHonorByCanon898 e) := by
  intro h
  exact missing h.1.1

theorem canon898_missing_pastoral_instruction_blocks_complete_honor_rule
    (e : EucharisticDiscipline)
    (missing : Not e.pastorsDiligentlyTeachEucharistObligation) :
    Not (EucharisticHonorByCanon898 e) := by
  intro h
  exact missing h.2

theorem canon899p2_missing_assembly_leader_blocks_ordered_assembly
    (e : EucharisticDiscipline)
    (missing : Not (e.assemblyLedByBishop \/
      (e.assemblyLedByPresbyter /\ e.presbyterPresidesUnderBishopAuthority))) :
    Not (EucharisticAssemblyByCanon899p2 e) := by
  intro h
  exact missing h.2.1

theorem canon899p3_missing_fruitful_order_blocks_eucharistic_fruit
    (e : EucharisticDiscipline)
    (missing : Not e.celebrationOrderedForFruitfulParticipation) :
    Not (EucharisticFruitByCanon899p3 e) := missing

theorem canon900p2_missing_liceity_condition_blocks_priest_route
    (e : EucharisticDiscipline)
    (missing : Not e.priestNotCanonicallyImpeded) :
    Not (PriestCelebrationLiceityByCanon900p2 e) := by
  intro h
  exact missing h.1

theorem canon901_missing_mass_application_permission_blocks_application
    (e : EucharisticDiscipline)
    (missing : Not e.priestMayApplyMassForLivingOrDead) :
    Not (MassApplicationByCanon901 e) := missing

theorem canon902_faithful_welfare_exception_removes_general_permission
    (e : EucharisticDiscipline)
    (exception : e.faithfulWelfareRequiresOrAdvisesOtherwiseForConcelebration)
    (h : ConcelebrationByCanon902 e) :
    Not e.concelebrationPermitted := by
  intro permitted
  exact (h.1.mp permitted) exception

theorem canon903_unknown_celebrant_without_credentials_blocks_admission
    (e : EucharisticDiscipline)
    (unknown : e.celebrantUnknownToChurchRector)
    (missingLetter : Not e.celebrantHasRecentCommendatoryLetter)
    (missingKnowledge : Not e.celebrantKnownReliableByRector) :
    Not (UnfamiliarCelebrantAdmissionByCanon903 e) := by
  intro h
  rcases h with notUnknown | letter | known
  · exact notUnknown unknown
  · exact missingLetter letter
  · exact missingKnowledge known

theorem canon904_missing_frequent_celebration_blocks_frequency_rule
    (e : EucharisticDiscipline)
    (missing : Not e.priestCelebratesFrequently) :
    Not (FrequentCelebrationByCanon904 e) := by
  intro h
  exact missing h.1

theorem canon906_without_faithful_requires_reasonable_cause
    (e : EucharisticDiscipline)
    (noFaithful : Not e.atLeastOneFaithfulParticipates)
    (missingCause : Not e.justAndReasonableCauseWithoutFaithful) :
    Not (EucharistWithFaithfulByCanon906 e) := by
  intro h
  rcases h with faithful | cause
  · exact noFaithful faithful
  · exact missingCause cause

theorem canon907_deacon_or_lay_reserved_act_blocks_route
    (e : EucharisticDiscipline)
    (deaconOrLay : e.deaconOrLayperson)
    (reserved : e.actReservedToCelebratingPriest) :
    Not (ReservedPriestlyActionsByCanon907 e) := by
  intro h
  exact (h deaconOrLay) reserved

theorem canon910p1_missing_ordinary_minister_blocks_communion_route
    (e : EucharisticDiscipline)
    (missing : Not e.ministerIsBishopPresbyterOrDeacon) :
    Not (CommunionMinisterByCanon910p1 e) := missing

theorem canon910p2_missing_deputation_blocks_extraordinary_ministry
    (e : EucharisticDiscipline)
    (missing : Not e.extraordinaryMinisterDulyDeputized) :
    Not (ExtraordinaryCommunionMinisterByCanon910p2 e) := missing

theorem canon911p2_necessity_without_notice_blocks_viaticum_route
    (e : EucharisticDiscipline)
    (missingNotice : Not e.laterNoticeToResponsiblePastorOrSuperior) :
    Not (ViaticumNecessityByCanon911p2 e) := by
  intro h
  exact missingNotice h.2

theorem canon912_unbaptized_recipient_is_excluded
    (e : EucharisticDiscipline)
    (missing : Not e.recipientBaptized) :
    Not (CommunionRecipientByCanon912 e) := by
  intro h
  exact missing h.1

theorem canon912_prohibited_recipient_is_excluded
    (e : EucharisticDiscipline)
    (prohibited : Not e.recipientNotProhibitedByLaw) :
    Not (CommunionRecipientByCanon912 e) := by
  intro h
  exact prohibited h.2

theorem canon913p1_missing_child_knowledge_blocks_communion
    (e : EucharisticDiscipline)
    (missing : Not e.childHasSufficientKnowledge) :
    Not (ChildCommunionByCanon913p1 e) := by
  intro h
  exact missing h.1

theorem canon913p2_danger_without_reverence_blocks_exception
    (e : EucharisticDiscipline)
    (danger : e.childInDangerOfDeath)
    (missing : Not e.childReceivesReverently) :
    Not (ChildDangerCommunionByCanon913p2 e) := by
  intro h
  exact missing (h danger).2

theorem canon914_missing_preparation_blocks_first_communion_formation
    (e : EucharisticDiscipline)
    (missing : Not e.parentsAndPastorEnsurePreparation) :
    Not (FirstCommunionFormationByCanon914 e) := by
  intro h
  exact missing h.1

theorem canon917_repeated_reception_without_exception_fails
    (e : EucharisticDiscipline)
    (already : e.recipientAlreadyCommunicatedToday)
    (notParticipated : Not e.secondReceptionWithinMassParticipated)
    (notViaticum : Not e.viaticumExceptionApplies) :
    Not (SecondCommunionByCanon917 e) := by
  intro h
  rcases h already with participated | viaticum
  · exact notParticipated participated
  · exact notViaticum viaticum

theorem canon918_communion_outside_mass_requires_approved_rite
    (e : EucharisticDiscipline)
    (cause : e.justCauseForCommunionOutsideMass)
    (missing : Not e.liturgicalRiteObservedOutsideMass) :
    Not (CommunionOutsideMassByCanon918 e) := by
  intro h
  exact missing (h cause)

theorem canon920p1_missing_annual_communion_blocks_obligation
    (e : EucharisticDiscipline)
    (missing : Not e.faithfulCommunicatesAtLeastAnnually) :
    Not (AnnualCommunionByCanon920p1 e) := missing

theorem canon920p2_missing_paschal_time_or_cause_blocks_route
    (e : EucharisticDiscipline)
    (missingPaschal : Not e.paschalTimeObserved)
    (missingCause : Not e.justCauseForAnnualCommunionOutsidePaschalTime) :
    Not (PaschalCommunionTimeByCanon920p2 e) := by
  intro h
  rcases h with paschal | cause
  · exact missingPaschal paschal
  · exact missingCause cause

theorem canon921p1_danger_without_viaticum_fails
    (e : EucharisticDiscipline)
    (danger : e.recipientInDangerOfDeath)
    (missing : Not e.recipientReceivesViaticum) :
    Not (ViaticumReceptionByCanon921p1 e) := by
  intro h
  exact missing (h danger)

theorem canon921p2_missing_repeated_viaticum_recommendation_fails
    (e : EucharisticDiscipline)
    (received : e.viaticumCommunionReceivedToday)
    (missingRenewal : Not e.renewedViaticumCommunionRecommended)
    :
    Not (RepeatedViaticumByCanon921p2p3 e) := by
  intro h
  exact missingRenewal (h.1 received)

theorem canon921p3_missing_distinct_day_recommendation_fails
    (e : EucharisticDiscipline)
    (dangerPersists : e.dangerPersists)
    (missingDistinctDays : Not e.viaticumOnDistinctDaysRecommended) :
    Not (RepeatedViaticumByCanon921p2p3 e) := by
  intro h
  exact missingDistinctDays (h.2 dangerPersists)

theorem canon922_missing_timely_viaticum_or_consciousness_care_fails
    (e : EucharisticDiscipline)
    (missingTiming : Not e.viaticumNotUndulyDelayed) :
    Not (TimelyViaticumByCanon922 e) := by
  intro h
  exact missingTiming h.1

theorem canon923_missing_rite_permission_blocks_communion_rite
    (e : EucharisticDiscipline)
    (missing : Not e.recipientMayCommunicateInAnyCatholicRite) :
    Not (CommunionRiteByCanon923 e) := by
  intro h
  exact missing h.1

theorem canon925_missing_all_communion_species_routes_fails
    (e : EucharisticDiscipline)
    (notBread : Not e.communionUnderBreadSpecies)
    (notBoth : Not e.communionUnderBothSpeciesAllowedByLiturgicalLaw)
    (notWine : Not e.necessityCommunionUnderWineSpecies) :
    Not (CommunionSpeciesByCanon925 e) := by
  intro h
  rcases h with bread | both | wine
  · exact notBread bread
  · exact notBoth both
  · exact notWine wine

theorem canon926_missing_unleavened_bread_blocks_latin_route
    (e : EucharisticDiscipline)
    (missing : Not e.latinRiteUsesUnleavenedBread) :
    Not (UnleavenedBreadByCanon926 e) := missing

theorem canon928_missing_approved_text_blocks_language_rule
    (e : EucharisticDiscipline)
    (missing : Not e.approvedLiturgicalTextUsed) :
    Not (ApprovedLanguageByCanon928 e) := by
  intro h
  exact missing h.1

theorem canon929_missing_rubrical_vestment_blocks_celebration
    (e : EucharisticDiscipline)
    (missing : Not e.clericWearsRubricalVestments) :
    Not (RubricalVestmentByCanon929 e) := missing

theorem canon930p1_infirm_priest_without_seated_route_fails
    (e : EucharisticDiscipline)
    (infirm : e.priestCannotStand)
    (missing : Not e.priestCelebratesSeated) :
    Not (IllPriestCelebrationByCanon930p1 e) := by
  intro h
  exact missing (h infirm).1

theorem canon930p2_infirm_priest_without_approved_text_fails
    (e : EucharisticDiscipline)
    (infirm : e.priestHasVisualOrOtherIllness)
    (missing : Not e.approvedMissalTextUsed) :
    Not (IllPriestTextByCanon930p2 e) := by
  intro h
  exact missing (h infirm).1

theorem canon931_missing_permitted_time_blocks_eucharistic_time
    (e : EucharisticDiscipline)
    (missing : Not e.celebrationAtPermittedDayAndHour) :
    Not (EucharisticTimeByCanon931 e) := missing

theorem canon932p1_missing_sacred_place_or_honest_exception_fails
    (e : EucharisticDiscipline)
    (notSacred : Not e.celebrationAtSacredPlace)
    (notException : Not (e.particularNecessityOutsideSacredPlace /\ e.outsidePlaceIsHonest)) :
    Not (EucharisticPlaceByCanon932p1 e) := by
  intro h
  rcases h with sacred | exception
  · exact notSacred sacred
  · exact notException exception

theorem canon932p2_missing_dedicated_altar_or_valid_exception_fails
    (e : EucharisticDiscipline)
    (notDedicated : Not e.altarDedicatedOrBlessed)
    (notException : Not (e.particularNecessityOutsideSacredPlace /\
      e.suitableTableOutsideSacredPlace /\ e.altarClothAndCorporalUsed)) :
    Not (EucharisticAltarByCanon932p2 e) := by
  intro h
  rcases h with dedicated | exception
  · exact notDedicated dedicated
  · exact notException exception

theorem canon934p1i1_missing_required_reservation_blocks_route
    (e : EucharisticDiscipline)
    (missing : Not e.reservationRequiredAtCathedralParishOrReligiousChurch) :
    Not (RequiredReservationByCanon934p1i1 e) := missing

theorem canon934p1i2_missing_license_or_permission_blocks_reservation
    (e : EucharisticDiscipline)
    (missingLicense : Not e.reservationPermittedAtBishopChapelOrOtherOrdinaryLicensedPlace) :
    Not (PermittedReservationByCanon934p1i2 e) := by
  intro h
  exact missingLicense h.1

theorem canon934p2_missing_responsible_custody_blocks_reservation_care
    (e : EucharisticDiscipline)
    (missing : Not e.responsiblePersonAlwaysPresentWhenReserved) :
    Not (ReservationCareByCanon934p2 e) := by
  intro h
  exact missing h.1

theorem canon935_private_retention_without_pastoral_basis_fails
    (e : EucharisticDiscipline)
    (retained : e.personRetainsEucharistPrivatelyOrCarriesInTravel)
    (missing : Not e.pastoralNecessityForPrivateCarrying) :
    Not (PrivateEucharistRetentionByCanon935 e) := by
  intro h
  exact missing (h retained).1

theorem canon936_secondary_oratory_without_permission_fails
    (e : EucharisticDiscipline)
    (notPrincipal : Not e.religiousHouseUsesChurchOrPrincipalOratory)
    (notPermission : Not e.ordinaryPermitsSecondaryOratory) :
    Not (ReligiousHouseReservationByCanon936 e) := by
  intro h
  rcases h with principal | permission
  · exact notPrincipal principal
  · exact notPermission permission

theorem canon937_closed_church_without_grave_reason_fails
    (e : EucharisticDiscipline)
    (notOpen : Not e.reservedChurchOpenSeveralHoursDaily)
    (notReason : Not e.graveReasonPreventsDailyOpening) :
    Not (DailyChurchAccessByCanon937 e) := by
  intro h
  rcases h with access | reason
  · exact notOpen access.1
  · exact notReason reason

theorem canon937_open_church_without_prayer_access_fails
    (e : EucharisticDiscipline)
    (notPrayerAccess : Not e.faithfulCanPrayBeforeReservedSacrament)
    (notReason : Not e.graveReasonPreventsDailyOpening) :
    Not (DailyChurchAccessByCanon937 e) := by
  intro h
  rcases h with access | reason
  · exact notPrayerAccess access.2.2
  · exact notReason reason

theorem canon938p1_missing_single_tabernacle_blocks_rule
    (e : EucharisticDiscipline)
    (missing : Not e.oneTabernacleUsedHabitually) :
    Not (SingleTabernacleByCanon938p1 e) := missing

theorem canon938p2_missing_suitable_tabernacle_location_blocks_rule
    (e : EucharisticDiscipline)
    (missing : Not e.tabernacleProminentVisibleOrnateAndPrayerSuitable) :
    Not (SuitableTabernacleLocationByCanon938p2 e) := missing

theorem canon938p3_missing_tabernacle_security_condition_fails
    (e : EucharisticDiscipline)
    (missing : Not e.tabernacleIsInmovable) :
    Not (SecureTabernacleByCanon938p3 e) := by
  intro h
  exact missing h.1

theorem canon938p4_safer_storage_without_safe_decorous_place_fails
    (e : EucharisticDiscipline)
    (graveCause : e.graveCauseForSaferNightStorage)
    (missing : Not e.alternateStoragePlaceIsSafeAndDecorous) :
    Not (SafeNightStorageByCanon938p4 e) := by
  intro h
  exact missing (h graveCause)

theorem canon938p5_missing_key_custody_blocks_tabernacle_rule
    (e : EucharisticDiscipline)
    (missing : Not e.caretakerSafeguardsTabernacleKey) :
    Not (TabernacleKeyCustodyByCanon938p5 e) := missing

theorem canon939_missing_hosts_blocks_eucharistic_care
    (e : EucharisticDiscipline)
    (missing : Not e.hostsMeetFaithfulNeeds) :
    Not (HostsAndLampByCanon939p940 e) := by
  intro h
  exact missing h.1

theorem canon940_missing_presence_signal_blocks_eucharistic_care
    (e : EucharisticDiscipline)
    (missing : Not e.perpetualLampBurnsBeforeTabernacle) :
    Not (HostsAndLampByCanon939p940 e) := by
  intro h
  exact missing h.2.2

theorem canon941_exposition_during_mass_blocks_exposition_rule
    (e : EucharisticDiscipline)
    (duringMass : e.expositionDuringMassInSameNave) :
    Not (EucharisticExpositionByCanon941 e) := by
  intro h
  exact h.2 duringMass

theorem canon942_missing_solemn_exposition_recommendation_blocks_rule
    (e : EucharisticDiscipline)
    (missing : Not e.annualSolemnExpositionRecommended) :
    Not (SolemnExpositionByCanon942 e) := missing

theorem canon943_missing_exposition_minister_route_fails
    (e : EucharisticDiscipline)
    (notCleric : Not e.expositionMinisterIsPriestOrDeacon)
    (notSpecial : Not e.specialMinisterExposesAndReposesWithoutBenediction) :
    Not (ExpositionMinisterByCanon943 e) := by
  intro h
  rcases h with cleric | special
  · exact notCleric cleric
  · exact notSpecial special

theorem canon944_procession_without_regulation_fails
    (e : EucharisticDiscipline)
    (judgedFeasible : e.diocesanBishopJudgesPublicProcessionFeasible)
    (missing : Not e.diocesanBishopRegulatesProcession) :
    Not (EucharisticProcessionByCanon944 e) := by
  intro h
  exact missing (h judgedFeasible).2

theorem canon945p1_missing_mass_stipend_permission_blocks_acceptance
    (e : EucharisticDiscipline)
    (missing : Not e.priestMayReceiveOfferedStipendForSpecificIntention) :
    Not (StipendAcceptanceByCanon945p1 e) := missing

theorem canon945p2_missing_needy_mass_recommendation_blocks_rule
    (e : EucharisticDiscipline)
    (missing : Not e.unstipendedMassForNeedyCommended) :
    Not (UnstipendedMassByCanon945p2 e) := missing

theorem canon946_missing_ecclesial_stipend_purpose_blocks_rule
    (e : EucharisticDiscipline)
    (missing : Not e.faithfulStipendSupportsChurchAndMinisters) :
    Not (StipendEcclesialPurposeByCanon946 e) := missing

theorem canon947_commercial_exchange_blocks_stipend_rule
    (e : EucharisticDiscipline)
    (commercial : e.commercialExchangeForMassStipend) :
    Not (NoStipendCommerceByCanon947 e) := by
  intro h
  exact h commercial

theorem canon948_missing_separate_intention_application_blocks_rule
    (e : EucharisticDiscipline)
    (missing : Not e.separateStipendsAcceptedForSeparateIntentions) :
    Not (OneMassPerIntentionByCanon948 e) := missing

theorem canon949_unfulfilled_mass_without_stipend_loss_fails
    (e : EucharisticDiscipline)
    (unfulfilled : e.MassObligationUnfulfilled)
    (missing : Not e.receivedStipendLostWithoutPriestFault) :
    Not (LostStipendObligationByCanon949 e) := by
  intro h
  exact missing (h unfulfilled)

theorem canon950_unspecified_mass_without_rate_or_intention_fails
    (e : EucharisticDiscipline)
    (unspecified : e.numberOfMassesNotSpecified)
    (missingRate : Not e.unspecifiedStipendMassCountDeterminedByLocalRate)
    (missingIntention : Not e.contraryDonorIntentionLegitimatelyPresumed) :
    Not (UnspecifiedStipendCountByCanon950 e) := by
  intro h
  rcases h unspecified with rate | intention
  · exact missingRate rate
  · exact missingIntention intention

theorem canon951p1_multiple_stipends_without_single_stipend_exception_fails
    (e : EucharisticDiscipline)
    (multiple : e.priestCelebratesMultipleStipendedMassesToday)
    (notSingle : Not e.priestKeepsOnlyOneStipendExceptNativity)
    (notNativity : Not e.nativityExceptionApplies) :
    Not (MultipleStipendMassesByCanon951 e) := by
  intro h
  rcases h.1 multiple with single | nativity
  · exact notSingle single
  · exact notNativity nativity

theorem canon951p2_second_concelebration_with_stipend_fails
    (e : EucharisticDiscipline)
    (second : e.secondConcelebratedMassSameDay)
    (stipend : e.stipendReceivedForSecondConcelebration) :
    Not (MultipleStipendMassesByCanon951 e) := by
  intro h
  exact (h.2 second) stipend

theorem canon952p1_decree_rate_with_excess_demand_fails
    (e : EucharisticDiscipline)
    (decree : e.provincialBishopsSetStipendByDecree)
    (excess : e.priestDemandsMoreThanSetAmount) :
    Not (StipendRateByCanon952 e) := by
  intro h
  exact (h.1 decree) excess

theorem canon952p2_without_decree_missing_custom_rate_fails
    (e : EucharisticDiscipline)
    (notDecree : Not e.provincialBishopsSetStipendByDecree)
    (missing : Not e.diocesanCustomRateApplies) :
    Not (StipendRateByCanon952 e) := by
  intro h
  exact missing (h.2.1 notDecree)

theorem canon952p3_religious_member_without_observance_fails
    (e : EucharisticDiscipline)
    (missing : Not e.religiousMemberObservesDecreeOrCustom) :
    Not (StipendRateByCanon952 e) := by
  intro h
  exact missing h.2.2

theorem canon953_accepting_beyond_capacity_blocks_annual_capacity_rule
    (e : EucharisticDiscipline)
    (accepted : e.priestAcceptsMassesBeyondAnnualCapacity) :
    Not (AnnualCapacityByCanon953 e) := by
  intro h
  exact h accepted

theorem canon954_overloaded_mass_with_donor_objection_cannot_move
    (e : EucharisticDiscipline)
    (overloaded : e.overloadedMassesCelebratedElsewhere)
    (objection : e.donorObjectsToCelebrationElsewhere) :
    Not (OvercapacityCelebrationByCanon954 e) := by
  intro h
  exact (h overloaded) objection

theorem canon955p1_delegated_mass_without_suitable_priest_fails
    (e : EucharisticDiscipline)
    (missing : Not e.entrustedPriestIsSuitable) :
    Not (DelegatedMassStipendByCanon955p1 e) := by
  intro h
  exact missing h.1

theorem canon955p2_missing_receipt_date_blocks_fulfillment_period
    (e : EucharisticDiscipline)
    (missing : Not e.dateReceivedStartsFulfillmentPeriod) :
    Not (MassFulfillmentPeriodByCanon955p2 e) := missing

theorem canon955p3p4_missing_mass_record_blocks_registration
    (e : EucharisticDiscipline)
    (missing : Not e.delegationAndReceiptRecorded) :
    Not (MassRegistersByCanon955p3p4 e) := by
  intro h
  exact missing h.1

theorem canon956_unpaid_mass_without_transfer_to_ordinary_fails
    (e : EucharisticDiscipline)
    (missing : Not e.unpaidMassObligationsTransferredToOrdinary) :
    Not (OutstandingMassObligationsByCanon956 e) := missing

theorem canon957_missing_ordinary_oversight_blocks_mass_obligations
    (e : EucharisticDiscipline)
    (missing : Not e.ordinaryOrSuperiorOverseesMassObligations) :
    Not (MassObligationOversightByCanon957 e) := missing

theorem canon958_missing_stipend_ledger_blocks_review
    (e : EucharisticDiscipline)
    (missing : Not e.stipendRegisterRecordsNumberIntentionAmountAndCelebration) :
    Not (StipendLedgerByCanon958 e) := by
  intro h
  exact missing h.1

theorem canon959_missing_legitimate_minister_blocks_reconciliation
    (p : PenanceDiscipline)
    (missing : Not p.confessionMinisterIsLegitimate) :
    Not (SacramentalReconciliationByCanon959 p) := by
  intro h
  exact missing h.1

theorem canon961p1_without_exception_general_absolution_fails
    (p : PenanceDiscipline)
    (missingDanger : Not p.dangerOfDeathAndInsufficientTime)
    (missingNecessity : Not p.graveNecessityFromPenitentAndConfessorShortage) :
    Not (GeneralAbsolutionExceptionByCanon961p1 p) := by
  intro h
  rcases h.1 with danger | necessity
  · exact missingDanger danger
  · exact missingNecessity necessity

theorem canon962p1_missing_proper_disposition_blocks_general_absolution
    (p : PenanceDiscipline)
    (missing : Not p.penitentDisposedForGeneralAbsolution) :
    Not (GeneralAbsolutionValidityByCanon962p1 p) := by
  intro h
  exact missing h.1

theorem canon965_nonpriest_cannot_minister_penance
    (p : PenanceDiscipline)
    (missing : Not p.confessionMinisterIsPriest) :
    Not (PenanceMinisterByCanon965 p) := missing

theorem canon966p1_missing_priest_faculty_blocks_absolution
    (p : PenanceDiscipline)
    (missing : Not p.priestHasConfessionalFaculty) :
    Not (ConfessorFacultyByCanon966 p) := by
  intro h
  exact missing h.2.1

theorem canon966p2_unrecognized_faculty_grant_fails
    (p : PenanceDiscipline)
    (missingAuthority : Not p.facultyGivenByLawOrCompetentAuthority) :
    Not (FacultyGrantByCanon966p2 p) := by
  intro h
  exact missingAuthority h.1

theorem canon967p1_denied_diocesan_faculty_blocks_worldwide_route
    (p : PenanceDiscipline)
    (denied : Not p.diocesanBishopHasNotDeniedFaculty) :
    Not (CardinalOrBishopFacultyByCanon967p1 p) := by
  intro h
  exact denied h.2

theorem canon967p2_denied_habitual_faculty_blocks_worldwide_route
    (p : PenanceDiscipline)
    (missing : Not p.habitualFacultyWorldwideNotDenied) :
    Not (HabitualConfessorWorldwideFacultyByCanon967p2 p) := by
  intro h
  exact missing h.2

theorem canon967p3_denied_major_superior_route_blocks_house_faculty
    (p : PenanceDiscipline)
    (missing : Not p.majorSuperiorHasNotDeniedFacultyToSubjects) :
    Not (InstituteHouseConfessorFacultyByCanon967p3 p) := by
  intro h
  exact missing h.2

theorem canon968p1_office_faculty_without_jurisdiction_fails
    (p : PenanceDiscipline)
    (missing : Not p.officeFacultyWithinJurisdiction) :
    Not (OfficeConfessorFacultyByCanon968p1 p) := by
  intro h
  exact missing h.2

theorem canon968p2_superior_without_executive_governance_fails
    (p : PenanceDiscipline)
    (missing : Not p.superiorHasExecutiveGovernancePower) :
    Not (ReligiousSuperiorConfessorFacultyByCanon968p2 p) := by
  intro h
  exact missing h.2.1

theorem canon969p1_ordinary_grant_without_permission_boundary_fails
    (p : PenanceDiscipline)
    (missing : Not p.religiousPresbyterHasSuperiorPermission) :
    Not (OrdinaryConfessorGrantByCanon969p1 p) := by
  intro h
  exact missing h.2

theorem canon969p2_missing_religious_superior_grant_blocks_house_route
    (p : PenanceDiscipline)
    (missing : Not p.religiousSuperiorGrantsHouseFaculty) :
    Not (ReligiousSuperiorGrantByCanon969p2 p) := missing

theorem canon971_grant_without_prior_ordinary_consultation_fails
    (p : PenanceDiscipline)
    (habitual : p.habitualFacultyGranted)
    (missing : Not p.properOrdinaryHeardBeforeGrant) :
    Not (PriorOrdinaryConsultationByCanon971 p) := by
  intro h
  exact missing (h habitual)

theorem canon972_missing_faculty_duration_route_fails
    (p : PenanceDiscipline)
    (missingIndefinite : Not p.facultyGrantedForIndefinitePeriod)
    (missingDefinite : Not p.facultyGrantedForDefinitePeriod) :
    Not (FacultyDurationByCanon972 p) := by
  intro h
  rcases h with indefinite | definite
  · exact missingIndefinite indefinite
  · exact missingDefinite definite

theorem canon973_unwritten_habitual_faculty_fails
    (p : PenanceDiscipline)
    (habitual : p.habitualFacultyGranted)
    (missing : Not p.habitualFacultyGrantedInWriting) :
    Not (WrittenHabitualFacultyByCanon973 p) := by
  intro h
  exact missing (h habitual)

theorem canon974p1_revocation_without_grave_cause_fails
    (p : PenanceDiscipline)
    (revoked : p.facultyRevokedByGrantingOrdinary)
    (missing : Not p.graveCauseForFacultyRevocation) :
    Not (FacultyRevocationByCanon974p1 p) := by
  intro h
  exact missing (h revoked)

theorem canon974p2_revocation_without_territorial_effect_fails
    (p : PenanceDiscipline)
    (revoked : p.facultyRevokedByGrantingOrdinary)
    (missing : Not p.facultyLostEverywhereAfterGrantingOrdinaryRevocation) :
    Not (FacultyTerritorialEffectByCanon974p2 p) := by
  intro h
  exact missing ((h.1) revoked)

theorem canon974p3_revocation_without_notification_fails
    (p : PenanceDiscipline)
    (missing : Not p.revokingOrdinaryNotifiesProperOrdinaryOrSuperior) :
    Not (RevocationNotificationByCanon974p3 p) := missing

theorem canon974p4_superior_revocation_without_effect_fails
    (p : PenanceDiscipline)
    (revoked : p.facultyRevokedByProperMajorSuperior)
    (missing : Not p.facultyLostForInstituteSubjectsEverywhere) :
    Not (SuperiorRevocationByCanon974p4 p) := by
  intro h
  exact missing ((h.1) revoked)

theorem canon975_faculty_cessation_requires_a_recognized_route
    (p : PenanceDiscipline)
    (missingOffice : Not p.facultyCeasesByLossOfOffice)
    (missingExcardination : Not p.facultyCeasesByExcardination)
    (missingDomicile : Not p.facultyCeasesByLossOfDomicile) :
    Not (FacultyCessationByCanon975 p) := by
  intro h
  rcases h with office | excardination | domicile
  · exact missingOffice office
  · exact missingExcardination excardination
  · exact missingDomicile domicile

theorem canon976_danger_route_allows_absolution_without_faculty
    (p : PenanceDiscipline)
    (danger : p.priestInDangerOfDeath)
    (missing : Not p.priestWithoutFacultyCanAbsolveInDanger) :
    Not (DangerAbsolutionByCanon976 p) := by
  intro h
  exact missing (h danger)

theorem canon977_accomplice_absolution_requires_invalidity_or_danger_exception
    (p : PenanceDiscipline)
    (accomplice : p.accompliceAbsolutionInSixthCommandment)
    (missingInvalid : Not p.accompliceAbsolutionIsInvalid)
    (missingDanger : Not p.dangerOfDeathExceptionForAccomplice) :
    Not (AccompliceAbsolutionBoundaryByCanon977 p) := by
  intro h
  rcases h accomplice with invalid | danger
  · exact missingInvalid invalid
  · exact missingDanger danger

theorem canon978p1_confessor_without_judicial_and_medical_role_fails
    (p : PenanceDiscipline)
    (missing : Not p.confessorActsAsJudgeAndPhysician) :
    Not (ConfessorRoleByCanon978p1 p) := by
  intro h
  exact missing h.1

theorem canon978p2_confessor_without_magisterial_norms_fails
    (p : PenanceDiscipline)
    (missing : Not p.confessorFollowsMagisteriumDoctrine) :
    Not (ConfessorNormsByCanon978p2 p) := by
  intro h
  exact missing h.1

theorem canon982_false_denunciation_without_retraction_fails
    (p : PenanceDiscipline)
    (falseDenunciation : p.falseDenunciationOfInnocentConfessor)
    (missing : Not p.falseDenunciationFormallyRetracted) :
    Not (FalseDenunciationByCanon982 p) := by
  intro h
  exact missing (h falseDenunciation).1

theorem canon984p1_confessional_knowledge_cannot_harm_penitent
    (p : PenanceDiscipline)
    (harm : Not p.confessorDoesNotUseConfessionalKnowledgeToPenitentHarm) :
    Not (ConfessionalKnowledgeProtectionByCanon984p1 p) := harm

theorem canon984p2_confessional_knowledge_cannot_govern_externally
    (p : PenanceDiscipline)
    (governance : Not p.authorityDoesNotUseConfessionalKnowledgeInGovernance) :
    Not (ConfessionalGovernanceBoundaryByCanon984p2 p) := governance

theorem canon992_missing_indulgence_definition_condition_blocks_route
    (p : PenanceDiscipline)
    (missing : Not p.sinsGuiltAlreadyForgiven) :
    Not (IndulgenceDefinitionByCanon992 p) := by
  intro h
  exact missing h.2.1

theorem canon993_missing_partial_or_plenary_degree_blocks_route
    (p : PenanceDiscipline)
    (missing : Not p.indulgenceIsPartialOrPlenary) :
    Not (IndulgenceDegreeByCanon993 p) := by
  intro h
  exact missing h.1

theorem canon998_missing_oil_or_prescribed_words_blocks_anointing
    (p : PenanceDiscipline)
    (missingOil : Not p.anointingUsesOil) :
    Not (AnointingSacramentByCanon998 p) := by
  intro h
  exact missingOil h.2.2.1

theorem canon999_missing_oil_blessing_route_blocks_heading
    (p : PenanceDiscipline)
    (missingEquivalent : Not p.presbyterEquivalentToDiocesanBishopBlessesOil)
    (missingNecessity : Not p.presbyterInNecessityBlessesOilDuringAnointing) :
    Not (AnointingOilBlessingHeadingByCanon999 p) := by
  intro h
  rcases h with equivalent | necessity
  · exact missingEquivalent equivalent
  · exact missingNecessity necessity

theorem canon1000p1_missing_prescribed_anointing_form_blocks_ordinary_route
    (p : PenanceDiscipline)
    (missing : Not p.anointingFollowsPrescribedOrderAndManner)
    (missingNecessity : Not p.anointingNecessity) :
    Not (AnointingFormByCanon1000p1 p) := by
  intro h
  rcases h with ordinary | necessity
  · exact missing ordinary.1
  · exact missingNecessity necessity.1

theorem canon1000p2_instrument_without_grave_reason_fails
    (p : PenanceDiscipline)
    (instrument : Not p.ministerUsesOwnHand)
    (missing : Not p.graveReasonForInstrument) :
    Not (AnointingMinisterHandByCanon1000p2 p) := by
  intro h
  rcases h with hand | reason
  · exact instrument hand
  · exact missing reason

theorem canon1003p1_nonpriest_cannot_validly_anoint
    (p : PenanceDiscipline)
    (missing : Not p.anointingMinisterIsPriest) :
    Not (AnointingMinisterValidityByCanon1003p1 p) := missing

theorem canon1005_doubtful_condition_does_not_block_anointing
    (p : PenanceDiscipline)
    (missingDanger : Not p.recipientMayBeAtDangerOfDeath)
    (missingDead : Not p.recipientMayBeDead) :
    Not (DoubtfulAnointingByCanon1005 p) := by
  intro h
  rcases h with danger | dead
  · exact missingDanger danger
  · exact missingDead dead

theorem canon1007_manifest_grave_sin_blocks_anointing
    (p : PenanceDiscipline)
    (grave : p.recipientObstinatelyPersistsInManifestGraveSin) :
    Not (AnointingExclusionByCanon1007 p) := by
  intro h
  exact h grave

theorem canon960_missing_individual_confession_blocks_ordinary_route
    (p : PenanceDiscipline)
    (missing : Not p.confessionIndividualAndIntegral) :
    Not (IndividualConfessionByCanon960 p) := by
  intro h
  exact missing h.1

theorem canon961p1i1_missing_danger_exception_blocks_general_absolution
    (p : PenanceDiscipline)
    (missing : Not p.dangerOfDeathAndInsufficientTime) :
    Not (GeneralAbsolutionDangerByCanon961p1i1 p) := missing

theorem canon961p1i2_missing_penitent_risk_blocks_grave_necessity
    (p : PenanceDiscipline)
    (missing : Not p.graveNecessityWouldOtherwiseDeprivePenitentsOfGraceOrCommunionWithoutTheirFault) :
    Not (GeneralAbsolutionGraveNecessityByCanon961p1i2 p) := by
  intro h
  exact missing h.2

theorem canon961p2_missing_bishop_assessment_blocks_necessity_judgment
    (p : PenanceDiscipline)
    (missing : Not p.bishopAssessesPenitentCountAndConfessorAvailability) :
    Not (BishopNecessityJudgmentByCanon961p2 p) := by
  intro h
  exact missing h.1

theorem canon962p2_missing_general_absolution_instruction_blocks_route
    (p : PenanceDiscipline)
    (missing : Not p.faithfulInstructedAboutGeneralAbsolutionRequirements) :
    Not (InstructionForGeneralAbsolutionByCanon962p2 p) := by
  intro h
  exact missing h.1

theorem canon963_missing_later_confession_and_exception_blocks_route
    (p : PenanceDiscipline)
    (missingLater : Not p.laterIndividualConfessionBeforeAnotherGeneralAbsolution)
    (missingCause : Not p.justCausePreventsIndividualConfessionAfterGeneralAbsolution) :
    Not (LaterConfessionByCanon963 p) := by
  intro h
  rcases h with later | cause
  · exact missingLater later
  · exact missingCause cause

theorem canon964p1_missing_church_or_oratory_blocks_confession_place
    (p : PenanceDiscipline)
    (missing : Not p.confessionLocationChurchOrOratory) :
    Not (ConfessionPlaceDefaultByCanon964p1 p) := missing

theorem canon964p2_missing_visibility_norm_blocks_confessional_rule
    (p : PenanceDiscipline)
    (missing : Not p.confessionalIsVisibleAndGrilleProtectsFreedom) :
    Not (ConfessionalNormByCanon964p2 p) := by
  intro h
  exact missing h.2

theorem canon964p3_missing_just_cause_blocks_outside_confessional
    (p : PenanceDiscipline)
    (missing : Not p.confessionOutsideConfessionalOnlyForJustCause) :
    Not (ConfessionOutsideConfessionalByCanon964p3 p) := missing

theorem canon970_missing_suitable_confessor_blocks_faculty
    (p : PenanceDiscipline)
    (missing : Not p.confessorSuitableByExamOrOtherEvidence) :
    Not (SuitableConfessorByCanon970 p) := missing

theorem canon979_missing_prudent_confessor_questions_blocks_conduct
    (p : PenanceDiscipline)
    (missing : Not p.confessorUsesPrudentDiscreetQuestions) :
    Not (ConfessorPastoralConductByCanon979 p) := by
  intro h
  exact missing h.1

theorem canon980_clear_disposition_without_absolution_fails
    (p : PenanceDiscipline)
    (clear : p.priestHasNoDoubtOfDisposition /\ p.penitentRequestsAbsolution)
    (missing : Not p.absolutionNotDeniedOrDelayed) :
    Not (RequestedAbsolutionByCanon980 p) := by
  intro h
  exact missing (h clear)

theorem canon981_missing_proportionate_satisfaction_blocks_penance
    (p : PenanceDiscipline)
    (missing : Not p.satisfactionProportionateToSinsAndPenitent) :
    Not (PenitentialSatisfactionByCanon981 p) := by
  intro h
  exact missing h.1

theorem canon983p1_missing_inviolable_seal_blocks_confessional_seal
    (p : PenanceDiscipline)
    (missing : Not p.sacramentalSealKeptInviolable) :
    Not (ConfessionalSealByCanon983p1 p) := by
  intro h
  exact missing h.1

theorem canon983p2_missing_secret_by_interpreters_blocks_secrecy
    (p : PenanceDiscipline)
    (missing : Not p.interpreterAndOtherRecipientsKeepSecret) :
    Not (ConfessionalSealByCanon983p2 p) := missing

theorem canon985_household_confession_without_exception_fails
    (p : PenanceDiscipline)
    (notDirector : Not p.formationDirectorDoesNotHearHouseholdStudentConfessions)
    (notRequest : Not p.studentFreelyRequestsParticularException) :
    Not (StudentConfessionBoundaryByCanon985 p) := by
  intro h
  rcases h with director | request
  · exact notDirector director
  · exact notRequest request

theorem canon986p1_missing_requested_confession_blocks_pastoral_provision
    (p : PenanceDiscipline)
    (missing : Not p.pastoralMinisterProvidesRequestedConfession) :
    Not (ConfessionProvisionByCanon986p1 p) := by
  intro h
  exact missing h.1

theorem canon986p2_urgent_need_without_any_confessor_fails
    (p : PenanceDiscipline)
    (urgent : p.urgentNeed)
    (missing : Not p.anyConfessorHearsFaithful) :
    Not (EmergencyConfessionByCanon986p2 p) := by
  intro h
  exact missing (h.1 urgent)

theorem canon987_missing_penitent_disposition_blocks_reconciliation
    (p : PenanceDiscipline)
    (missing : Not p.penitentRejectsSinAndResolvesAmendment) :
    Not (PenitentDispositionByCanon987 p) := missing

theorem canon989_after_discretion_without_annual_confession_fails
    (p : PenanceDiscipline)
    (age : p.faithfulReachedAgeOfDiscretion)
    (missing : Not p.annualGraveConfessionDutyFulfilled) :
    Not (AnnualGraveConfessionByCanon989 p) := by
  intro h
  exact missing (h age)

theorem canon994_missing_indulgence_application_capacity_blocks_route
    (p : PenanceDiscipline)
    (missing : Not p.faithfulCanApplyIndulgenceToSelfOrDeceased) :
    Not (IndulgenceApplicationByCanon994 p) := missing

theorem canon995p1_missing_authority_blocks_indulgence_grant
    (p : PenanceDiscipline)
    (missing : Not p.indulgenceAuthorityRecognizedByLawOrGrantedByPope) :
    Not (IndulgenceGrantByCanon995p1 p) := missing

theorem canon995p2_subdelegation_without_holy_see_indult_fails
    (p : PenanceDiscipline)
    (subdelegated : p.lowerAuthoritySubdelegatesIndulgenceGrant)
    (missing : Not p.subdelegationExpresslyAllowedByHolySee) :
    Not (IndulgenceSubdelegationByCanon995p2 p) := by
  intro h
  exact missing (h subdelegated)

theorem canon996p1_unbaptized_person_cannot_gain_indulgence
    (p : PenanceDiscipline)
    (missing : Not p.baptizedFaithful) :
    Not (IndulgenceCapacityByCanon996p1 p) := by
  intro h
  exact missing h.1

theorem canon996p2_missing_indulgence_intention_blocks_acquisition
    (p : PenanceDiscipline)
    (missing : Not p.intentionToGainIndulgence) :
    Not (IndulgenceAcquisitionByCanon996p2 p) := by
  intro h
  exact missing h.1

theorem canon997_missing_particular_indulgence_law_blocks_route
    (p : PenanceDiscipline)
    (missing : Not p.particularIndulgenceLawObserved) :
    Not (IndulgenceParticularLawByCanon997 p) := missing

theorem canon999maini1_missing_equivalent_authority_blocks_oil_blessing
    (p : PenanceDiscipline)
    (missing : Not p.presbyterEquivalentToDiocesanBishopBlessesOil) :
    Not (OilBlessingByCanon999maini1 p) := missing

theorem canon999maini2_missing_necessity_blocks_oil_blessing
    (p : PenanceDiscipline)
    (missing : Not p.presbyterInNecessityBlessesOilDuringAnointing) :
    Not (OilBlessingByCanon999maini2 p) := missing

theorem canon990_interpreter_without_secrecy_safeguard_fails
    (p : PenanceDiscipline)
    (missing : Not p.interpreterAndOtherRecipientsKeepSecret) :
    Not (ConfessionByInterpreterByCanon990 p) := by
  intro h
  exact missing h.2.2

theorem canon991_alternate_rite_without_faculty_scope_fails
    (p : PenanceDiscipline)
    (missing : Not p.confessorExercisesFacultyWithinScope) :
    Not (AlternateRiteConfessorByCanon991 p) := by
  intro h
  exact missing h.2

theorem canon1001_missing_timely_anointing_blocks_pastoral_care
    (p : PenanceDiscipline)
    (missing : Not p.anointingPastoralCareProvidedTimely) :
    Not (TimelyAnointingByCanon1001 p) := missing

theorem canon1002_missing_group_preparation_blocks_common_anointing
    (p : PenanceDiscipline)
    (missing : Not p.groupAnointingRecipientsPreparedAndDisposed) :
    Not (GroupAnointingByCanon1002 p) := by
  intro h
  exact missing h.1

theorem canon1003p2_anointing_without_priest_or_authorized_cause_fails
    (p : PenanceDiscipline)
    (notPriest : Not p.anointingMinisterIsPriest) :
    Not (AnointingPastoralMinisterByCanon1003p2 p) := by
  intro h
  exact notPriest h.1

theorem canon1003p3_missing_blessed_oil_necessity_blocks_carry_route
    (p : PenanceDiscipline)
    (missing : Not p.priestCarriesBlessedOilForNecessity) :
    Not (CarryOilByCanon1003p3 p) := missing

theorem canon1004p1_recipient_without_reason_or_danger_fails
    (p : PenanceDiscipline)
    (missingReason : Not p.recipientHasUseOfReason) :
    Not (AnointingRecipientByCanon1004p1 p) := by
  intro h
  exact missingReason h.1

theorem canon1004p2_repeat_anointing_without_serious_recurrence_fails
    (p : PenanceDiscipline)
    (notRecurrence : Not p.recipientRecoveredThenSeriouslyIllAgain)
    (notWorsening : Not p.sameIllnessHasBecomeMoreGrave) :
    Not (RepeatAnointingByCanon1004p2 p) := by
  intro h
  rcases h with recurrence | worsening
  · exact notRecurrence recurrence
  · exact notWorsening worsening

theorem canon1006_missing_implicit_request_blocks_anointing_request
    (p : PenanceDiscipline)
    (missing : Not p.recipientAskedAtLeastImplicitlyWhileComposMentis) :
    Not (ImplicitAnointingRequestByCanon1006 p) := missing

theorem canon1008_missing_indelible_character_blocks_sacred_ministry
    (o : HolyOrdersDiscipline)
    (missing : Not o.orderCharacterIndelible) :
    Not (SacredMinistryByCanon1008 o) := by
  intro h
  exact missing h.1

theorem canon1008_omnium_in_mentem_2009_missing_indelible_character_blocks_sacred_ministry
    (o : HolyOrdersDiscipline)
    (missing : Not o.orderCharacterIndelible) :
    Not (SacredMinistryByCanon1008 o) := by
  intro h
  exact missing h.1

theorem canon1018p1i1_missing_own_bishop_authority_blocks_letters
    (o : HolyOrdersDiscipline)
    (missing : Not o.ownBishopIsDimissorialAuthority) :
    Not (OwnBishopDimissorialAuthorityByCanon1018p1i1 o) := missing

theorem canon1018p1i2_missing_consultative_consent_blocks_letters
    (o : HolyOrdersDiscipline)
    (missing : Not o.apostolicAdministratorHasRequiredConsultativeConsents) :
    Not (ApostolicAdministratorDimissorialAuthorityByCanon1018p1i2 o) := missing

theorem canon1019p2_superior_indult_not_revoked_route_fails
    (o : HolyOrdersDiscipline)
    (missing : Not o.superiorIndultForOtherCandidatesRevoked) :
    Not (SecularLawForOtherInstituteCandidatesByCanon1019p2 o) := by
  intro h
  exact missing h.2

theorem canon1024_unbaptized_or_female_candidate_is_excluded
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateIsBaptizedMale) :
    Not (BaptizedMaleCandidateByCanon1024 o) := missing

theorem canon1025p1_missing_probation_or_scrutiny_blocks_liceity
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateProbationCompleted) :
    Not (LicitOrdersCandidateByCanon1025p1 o) := by
  intro h
  exact missing h.1

theorem canon1025p3_missing_destination_attachment_blocks_assignment
    (o : HolyOrdersDiscipline)
    (assigned : o.ordinandAssignedToOtherDiocese)
    (missing : Not o.candidateWillBeAttachedToDestinationDiocese) :
    Not (DestinationDioceseAttachmentByCanon1025p3 o) := by
  intro h
  exact missing (h assigned)

theorem canon1031p4_missing_apostolic_dispensation_blocks_age_exception
    (o : HolyOrdersDiscipline)
    (missing : Not o.apostolicSeeDispensesAgeOverOneYear) :
    Not (ReservedAgeDispensationByCanon1031p4 o) := missing

theorem canon1032p3_missing_permanent_deacon_formation_blocks_promotion
    (o : HolyOrdersDiscipline)
    (missing : Not o.permanentDeaconFormationCompleted) :
    Not (PermanentDeaconFormationByCanon1032p3 o) := missing

theorem canon1050maini1_missing_required_studies_blocks_document_route
    (o : HolyOrdersDiscipline)
    (missing : Not o.requiredStudiesDocumented) :
    Not (OrdersDocumentsByCanon1050 o) := by
  intro h
  exact missing h.1

theorem canon1050maini2_missing_diaconate_document_blocks_document_route
    (o : HolyOrdersDiscipline)
    (missing : Not o.diaconateDocumentedForPresbyterate) :
    Not (OrdersDocumentsByCanon1050 o) := by
  intro h
  exact missing h.2.1

theorem canon1050maini3_missing_baptismal_record_blocks_document_route
    (o : HolyOrdersDiscipline)
    (missing : Not o.baptismConfirmationAndMinistriesDocumentedForDiaconate) :
    Not (OrdersDocumentsByCanon1050 o) := by
  intro h
  exact missing h.2.2

theorem canon1051maini1_missing_rector_testimony_blocks_scrutiny
    (o : HolyOrdersDiscipline)
    (missing : Not o.rectorTestifiesCandidateQuality) :
    Not (CandidateScrutinyByCanon1051 o) := by
  intro h
  exact missing h.1

theorem canon1051maini2_missing_additional_scrutiny_blocks_scrutiny
    (o : HolyOrdersDiscipline)
    (missing : Not o.bishopUsesAdditionalSuitableScrutinyMeans) :
    Not (CandidateScrutinyByCanon1051 o) := by
  intro h
  exact missing h.2

theorem canon1009p1_missing_order_degree_blocks_order_rule
    (o : HolyOrdersDiscipline)
    (missing : Not o.orderIsEpiscopatePresbyterateOrDiaconate) :
    Not (OrderDegreesByCanon1009p1 o) := missing

theorem canon1009p2_missing_imposition_or_prayer_blocks_ordination_rite
    (o : HolyOrdersDiscipline)
    (missing : Not o.ordinationUsesImpositionAndConsecratoryPrayer) :
    Not (OrdinationRiteByCanon1009p2 o) := missing

theorem canon1009p3_missing_distinct_ministerial_mission_blocks_order
    (o : HolyOrdersDiscipline)
    (missing : Not o.bishopAndPresbyterActInPersonaChristi) :
    Not (MinisterialMissionByCanon1009p3 o) := by
  intro h
  exact missing h.1

theorem canon1010_ordination_without_day_or_pastoral_cause_fails
    (o : HolyOrdersDiscipline)
    (notOrdinary : Not o.ordinationWithinMassOnSundayOrHolyDay)
    (notCause : Not o.pastoralCauseForOtherDay) :
    Not (OrdinationDayByCanon1010 o) := by
  intro h
  rcases h with ordinary | cause
  · exact notOrdinary ordinary
  · exact notCause cause

theorem canon1011_missing_cathedral_or_pastoral_cause_blocks_place
    (o : HolyOrdersDiscipline)
    (notCathedral : Not o.ordinationInCathedral)
    (notCause : Not o.pastoralCauseForOtherChurchOrOratory) :
    Not (OrdinationPlaceAndParticipationByCanon1011 o) := by
  intro h
  rcases h.1 with cathedral | cause
  · exact notCathedral cathedral
  · exact notCause cause

theorem canon1011_missing_public_invitation_blocks_ordination
    (o : HolyOrdersDiscipline)
    (missing : Not o.clergyAndFaithfulInvited) :
    Not (OrdinationPlaceAndParticipationByCanon1011 o) := by
  intro h
  exact missing h.2

theorem canon1012_nonconsecrated_ordination_minister_fails
    (o : HolyOrdersDiscipline)
    (missing : Not o.ordinationMinisterIsConsecratedBishop) :
    Not (OrdinationMinisterByCanon1012 o) := missing

theorem canon1013_missing_pontifical_mandate_blocks_consecration
    (o : HolyOrdersDiscipline)
    (missing : Not o.pontificalMandateEstablished) :
    Not (EpiscopalMandateByCanon1013 o) := missing

theorem canon1014_missing_co_consecrators_and_dispensation_fails
    (o : HolyOrdersDiscipline)
    (notBishops : Not o.twoOtherBishopsAssistPrincipalConsecrator)
    (notDispensation : Not o.apostolicDispensationFromOtherConsecrators) :
    Not (EpiscopalCoConsecratorsByCanon1014 o) := by
  intro h
  rcases h with bishops | dispensation
  · exact notBishops bishops
  · exact notDispensation dispensation

theorem canon1015p1_missing_own_bishop_or_dimissorial_letters_fails
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateOrdainedByOwnBishopOrWithDimissorialLetters) :
    Not (CandidateOrdinationAuthorityByCanon1015p1 o) := missing

theorem canon1015p2_eastern_rite_without_apostolic_indult_fails
    (o : HolyOrdersDiscipline)
    (eastern : o.candidateIsEasternRite)
    (missing : Not o.apostolicIndultForEasternRiteOrdination) :
    Not (EasternRiteOrdinationByCanon1015p2 o) := by
  intro h
  exact missing (h eastern)

theorem canon1015p3_dimissorial_grantor_without_episcopal_character_fails
    (o : HolyOrdersDiscipline)
    (missing : Not o.grantorHasEpiscopalCharacter) :
    Not (DimissorialGrantorOrdinationByCanon1015p3 o) := by
  intro h
  exact missing h.2

theorem canon1016_missing_proper_bishop_blocks_ordination_route
    (o : HolyOrdersDiscipline)
    (missing : Not o.diocesanBishopIsProperBishopForSecularCandidate) :
    Not (ProperBishopByCanon1016 o) := missing

theorem canon1017_missing_foreign_territory_license_blocks_ordination
    (o : HolyOrdersDiscipline)
    (missing : Not o.foreignTerritoryDiocesanLicense) :
    Not (ForeignTerritoryOrdinationByCanon1017 o) := missing

theorem canon1018p1_missing_dimissorial_authority_blocks_letters
    (o : HolyOrdersDiscipline)
    (missing : Not o.dimissorialLettersIssuedByProperAuthority) :
    Not (SecularDimissorialAuthorityByCanon1018 o) := by
  intro h
  exact missing h.1

theorem canon1018p2_prior_denial_without_resolution_blocks_letters
    (o : HolyOrdersDiscipline)
    (denied : o.candidatePreviouslyDeniedOrdersByOrdinary)
    (missing : Not o.denialHasBeenResolved) :
    Not (DeniedCandidateDimissorialBarByCanon1018p2 o) := by
  intro h
  exact missing (h denied)

theorem canon1019p1_missing_religious_superior_authority_blocks_letters
    (o : HolyOrdersDiscipline)
    (missing : Not o.pontificalReligiousSuperiorIssuesLettersToOwnSubjects) :
    Not (ReligiousDimissorialAuthorityByCanon1019 o) := missing

theorem canon1020_missing_testimonies_or_documents_blocks_letters
    (o : HolyOrdersDiscipline)
    (missing : Not o.requiredTestimoniesAndDocumentsObtained) :
    Not (DimissorialEvidenceByCanon1020 o) := missing

theorem canon1021_recipient_without_communion_with_see_fails
    (o : HolyOrdersDiscipline)
    (missing : Not o.recipientBishopInCommunionWithApostolicSee) :
    Not (DimissorialRecipientByCanon1021 o) := by
  intro h
  exact missing h.1

theorem canon1022_missing_dimissorial_authenticity_blocks_ordination
    (o : HolyOrdersDiscipline)
    (missing : Not o.dimissorialAuthenticityCertain) :
    Not (DimissorialAuthenticityByCanon1022 o) := missing

theorem canon1023_missing_letter_persistence_condition_fails
    (o : HolyOrdersDiscipline)
    (missing : Not o.grantedLettersSurviveGrantorRightEnding) :
    Not (DimissorialPersistenceByCanon1023 o) := by
  intro h
  exact missing h.2

theorem canon1025p2_missing_church_usefulness_judgment_blocks_promotion
    (o : HolyOrdersDiscipline)
    (missing : Not o.bishopJudgesCandidateUsefulToChurch) :
    Not (CandidateFitnessForChurchByCanon1025p2 o) := missing

theorem canon1026_coerced_candidate_cannot_follow_free_orders_route
    (o : HolyOrdersDiscipline)
    (coerced : o.candidateCoercedToReceiveOrders) :
    Not (CandidateFreedomByCanon1026 o) := by
  intro h
  exact h.2.1 coerced

theorem canon1027_missing_careful_formation_blocks_candidate_route
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateCompletesCarefulFormation) :
    Not (FormationByCanon1027 o) := missing

theorem canon1028_missing_instruction_blocks_order_promotion
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateInstructedAboutOrderAndObligations) :
    Not (OrderInstructionByCanon1028 o) := missing

theorem canon1029_missing_integral_faith_blocks_candidate_qualities
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateHasIntegralFaithAndRightIntention) :
    Not (CandidateQualitiesByCanon1029 o) := by
  intro h
  exact missing h.1

theorem canon1030_missing_recoursable_route_blocks_restriction_rule
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateCanSeekRecourse) :
    Not (RestrictionToPresbyterateByCanon1030 o) := by
  intro h
  exact missing h.2

theorem canon1031p1_missing_presbyterate_age_blocks_promotion
    (o : HolyOrdersDiscipline)
    (missing : Not o.presbyterateCandidateAgeAtLeastTwentyFive) :
    Not (PresbyterAgeByCanon1031p1 o) := by
  intro h
  exact missing h.1

theorem canon1031p3_higher_conference_age_without_requirement_fails
    (o : HolyOrdersDiscipline)
    (higher : o.episcopalConferenceSetsHigherAge)
    (missing : Not o.higherAgeRequirementMet) :
    Not (ConferenceHigherAgeByCanon1031p3 o) := by
  intro h
  exact missing (h higher)

theorem canon1032p1p2_missing_philosophy_theology_blocks_formation
    (o : HolyOrdersDiscipline)
    (missing : Not o.fiveYearsPhilosophyTheologyBeforeTransitionalDiaconate) :
    Not (TransitionalFormationByCanon1032p1p2 o) := by
  intro h
  exact missing h.1

theorem canon1033_missing_confirmation_blocks_promotion
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateHasReceivedConfirmation) :
    Not (ConfirmationBeforeOrdersByCanon1033 o) := missing

theorem canon1034p1_missing_written_petition_or_rite_blocks_admission
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateAdmittedByLiturgicalRiteAfterWrittenPetition) :
    Not (AdmissionToCandidatesByCanon1034p1 o) := missing

theorem canon1034p2_vowed_candidate_without_exception_fails
    (o : HolyOrdersDiscipline)
    (vowed : o.candidateJoinedClericalInstituteByVows)
    (missing : Not o.candidateExemptFromCandidateAdmissionRiteByVows) :
    Not (VowedCandidateExceptionByCanon1034p2 o) := by
  intro h
  exact missing (h vowed)

theorem canon1035p1_missing_ministries_blocks_diaconate
    (o : HolyOrdersDiscipline)
    (missing : Not o.lectorAndAcolyteReceivedAndExercised) :
    Not (MinistriesBeforeDiaconateByCanon1035 o) := by
  intro h
  exact missing h.1

theorem canon1035p2_missing_interval_blocks_diaconate
    (o : HolyOrdersDiscipline)
    (missing : Not o.sixMonthsBetweenAcolyteAndDiaconate) :
    Not (MinistriesBeforeDiaconateByCanon1035 o) := by
  intro h
  exact missing h.2

theorem canon1036_missing_free_perpetual_declaration_blocks_promotion
    (o : HolyOrdersDiscipline)
    (missing : Not o.candidateSignedFreeAndPerpetualDeclaration) :
    Not (CandidateDeclarationByCanon1036 o) := missing

theorem canon1037_missing_public_celibacy_commitment_blocks_admission
    (o : HolyOrdersDiscipline)
    (inScope : (o.candidateIsUnmarriedPermanentDiaconateCandidate \/ o.candidateIsPresbyterateCandidate) /\
      o.candidateAdmittedToDiaconate)
    (missing : Not (o.celibacyPubliclyAssumedInPrescribedRiteBeforeGodAndChurch \/
      o.perpetualVowsInReligiousInstitute)) :
    Not (CelibacyCommitmentByCanon1037 o) := by
  intro rule
  exact missing (rule inScope)

theorem canon1038_deacon_without_ground_cannot_be_restricted
    (o : HolyOrdersDiscipline)
    (prohibited : o.deaconProhibitedFromMinistry)
    (missing : Not o.canonicalImpedimentOrGraveCauseToRestrictDeacon) :
    Not (DiaconalFreedomByCanon1038 o) := by
  intro h
  exact missing (h prohibited)

theorem canon1039_missing_five_day_retreat_blocks_ordination
    (o : HolyOrdersDiscipline)
    (missing : Not o.fiveDaySpiritualRetreatCompleted) :
    Not (OrdinationRetreatByCanon1039 o) := by
  intro h
  exact missing h.1

theorem canon1050_missing_required_studies_blocks_orders_documents
    (o : HolyOrdersDiscipline)
    (missing : Not o.requiredStudiesDocumented) :
    Not (OrdersDocumentsByCanon1050 o) := by
  intro h
  exact missing h.1

theorem canon1051_missing_rector_testimony_blocks_candidate_scrutiny
    (o : HolyOrdersDiscipline)
    (missing : Not o.rectorTestifiesCandidateQuality) :
    Not (CandidateScrutinyByCanon1051 o) := by
  intro h
  exact missing h.1

theorem canon1052p1_missing_own_candidate_scrutiny_blocks_readiness
    (o : HolyOrdersDiscipline)
    (missing : Not o.ownCandidateDocumentsAndScrutinyComplete) :
    Not (OwnCandidateReadinessByCanon1052p1 o) := missing

theorem canon1052p2_missing_external_candidate_letters_blocks_readiness
    (o : HolyOrdersDiscipline)
    (missing : Not o.dimissorialLettersCertifyDocumentsAndScrutiny) :
    Not (ExternalCandidateReadinessByCanon1052p2 o) := missing

theorem canon1052p3_doubt_with_ordination_blocks_promotion
    (o : HolyOrdersDiscipline)
    (doubt : o.bishopHasDoubtAboutCandidateSuitability)
    (proceeds : o.ordinationProceedsDespiteDoubt) :
    Not (DoubtPreventsOrdinationByCanon1052p3 o) := by
  intro h
  exact (h doubt) proceeds

theorem canon1053p1_missing_ordination_register_blocks_record
    (o : HolyOrdersDiscipline)
    (missing : Not o.ordinationNamesMinisterPlaceAndDateRecorded) :
    Not (OrdinationRegisterByCanon1053p1 o) := missing

theorem canon1053p2_missing_authentic_certificate_blocks_documentation
    (o : HolyOrdersDiscipline)
    (missing : Not o.authenticOrdinationCertificateIssued) :
    Not (OrdinationCertificateByCanon1053p2 o) := by
  intro h
  exact missing h.1

theorem canon1053p2_foreign_external_ordinand_must_show_certificate_to_own_ordinary
    (o : HolyOrdersDiscipline) (h : OrdinationCertificateByCanon1053p2 o)
    (foreignWithDimissorialLetters : o.externallyOrdainedByForeignBishopWithDimissorialLetters) :
    o.externallyOrdainedCandidateShowsCertificateToOwnOrdinary := h.2 foreignWithDimissorialLetters

theorem canon1053p2_nonforeign_ordinand_is_not_required_by_this_clause_to_present_certificate
    (o : HolyOrdersDiscipline)
    (notForeignWithDimissorialLetters : Not o.externallyOrdainedByForeignBishopWithDimissorialLetters) :
    (o.externallyOrdainedByForeignBishopWithDimissorialLetters ->
      o.externallyOrdainedCandidateShowsCertificateToOwnOrdinary) := by
  intro foreignWithDimissorialLetters
  exact False.elim (notForeignWithDimissorialLetters foreignWithDimissorialLetters)

theorem canon1054_missing_baptismal_parish_notice_blocks_register_route
    (o : HolyOrdersDiscipline)
    (missing : Not o.ordinationNoticeSentToBaptismParish) :
    Not (BaptismalParishNoticeByCanon1054 o) := by
  intro h
  exact missing h.1

theorem canon1056_missing_unity_blocks_marriage_properties
    (m : MarriagePreparation)
    (missing : Not m.unityAndIndissolubilityProtected) :
    Not (MarriagePropertiesByCanon1056 m) := missing

theorem canon1058_prohibited_party_is_excluded_from_right_to_marry
    (m : MarriagePreparation)
    (prohibited : Not m.partiesNotProhibitedByLaw) :
    Not (RightToMarryByCanon1058 m) := prohibited

theorem canon1059_missing_canonical_governance_blocks_marriage_jurisdiction
    (m : MarriagePreparation)
    (missing : Not m.catholicMarriageGovernedByDivineAndCanonicalLaw) :
    Not (CatholicMarriageJurisdictionByCanon1059 m) := by
  intro h
  exact missing h.1

theorem canon1062p1_missing_sponsalia_particular_law_blocks_rule
    (m : MarriagePreparation)
    (missing : Not m.sponsaliaGovernedByParticularLaw) :
    Not (SponsaliaLawByCanon1062p1 m) := by
  intro h
  exact missing h.1

theorem canon1062p2_performance_action_available_blocks_sponsalia_remedy
    (m : MarriagePreparation)
    (available : m.marriagePerformanceActionAvailable) :
    Not (SponsaliaRemedyByCanon1062p2 m) := by
  intro h
  exact h.1 available

theorem canon1063_missing_community_pastoral_care_blocks_marriage_care
    (m : MarriagePreparation)
    (missing : Not m.communityProvidesMarriagePastoralCare) :
    Not (MarriagePastoralCareByCanon1063 m) := by
  intro h
  exact missing h.1

theorem canon1063maini1_missing_adapted_catechesis_blocks_preparation
    (m : MarriagePreparation)
    (missing : Not m.catechesisAdaptedByAgeAndCommunicationMeans) :
    Not (MarriageCatechesisByCanon1063maini1 m) := missing

theorem canon1063maini2_missing_personal_preparation_blocks_preparation
    (m : MarriagePreparation)
    (missing : Not m.personalPreparationForMarriage) :
    Not (PersonalMarriagePreparationByCanon1063maini2 m) := missing

theorem canon1063maini3_missing_liturgical_preparation_blocks_preparation
    (m : MarriagePreparation)
    (missing : Not m.fruitfulLiturgicalPreparation) :
    Not (LiturgicalMarriagePreparationByCanon1063maini3 m) := missing

theorem canon1063maini4_missing_spousal_support_blocks_pastoral_care
    (m : MarriagePreparation)
    (missing : Not m.postmaritalSupportForSpouses) :
    Not (SpousalPastoralSupportByCanon1063maini4 m) := missing

theorem canon1064_missing_ordinary_assistance_blocks_marriage_care
    (m : MarriageAssistanceOrganizationCase)
    (scope : m.actorIsLocalOrdinary ∧ m.actorResponsibleForTheSameCanon1063Assistance m.assistance)
    (missing : Not (m.owesCareForDueOrganization m.assistance)) :
    Not (OrganizedMarriageAssistanceByCanon1064 m) :=
  fun h => missing (h scope).1

theorem canon1065p1_missing_prior_confirmation_duty_fails
    (m : ConfirmationBeforeMarriageCase)
    (unconfirmed : m.catholicPartyHasNotReceivedConfirmation)
    (possible : m.confirmationPossibleWithoutGraveInconvenience)
    (missing : Not m.owesReceiptOfConfirmationBeforeAdmissionToMarriage) :
    Not (ConfirmationBeforeMarriageByCanon1065p1 m) :=
  fun h => missing (h ⟨unconfirmed, possible⟩)

theorem canon1065p2_missing_penitential_eucharistic_preparation_blocks_rule
    (m : MarriageSacramentsRecommendationCase)
    (missing : Not m.earnestRecommendationToApproachPenance) :
    Not (MarriagePreparationSacramentsByCanon1065p2 m) :=
  fun h => missing h.1

theorem canon1066_missing_established_liceity_blocks_proceeding
    (m : PreMarriageInvestigationCase)
    (proceed : m.mayProceedUnderCanon1066)
    (missing : Not m.noObstacleToLicitCelebrationEstablishedBeforeCelebration) :
    Not (PreMarriageInvestigationByCanon1066 m) :=
  fun h => missing (h proceed).2

theorem canon1067_missing_conference_procedure_blocks_investigation
    (m : MarriageInvestigationProcedureCase)
    (missing : Not m.conferenceOwesNormsOnExaminationOfFutureSpouses) :
    Not (InvestigationProcedureByCanon1067 m) :=
  fun h => missing h.1

theorem canon1068_qualified_affirmation_without_sufficiency_fails
    (m : DeathDangerMarriageProofCase)
    (qualified : QualifiedMarriageAffirmationByCanon1068 m)
    (missing : Not m.affirmationSufficesAsEvidenceUnderCanon1068) :
    Not (DeathDangerMarriageProofByCanon1068 m) :=
  fun h => missing (h.mpr qualified)

theorem canon1068_contrary_indications_exclude_source_specific_sufficiency
    (m : DeathDangerMarriageProofCase) (h : DeathDangerMarriageProofByCanon1068 m)
    (contrary : m.contraryIndicationsExist) : Not m.affirmationSufficesAsEvidenceUnderCanon1068 :=
  fun sufficient => (h.mp sufficient).2.2.1 contrary

theorem canon1069_known_impediment_without_report_fails
    (m : MarriageImpedimentReportingCase)
    (faithful : m.actorIsFaithful) (known : m.actorKnowsImpedimentToThisMarriage)
    (missing : Not m.owesDisclosureBeforeCelebration) :
    Not (ImpedimentReportingByCanon1069 m) :=
  fun h => missing (h ⟨faithful, known⟩).1

theorem canon1070_non_assisting_investigator_without_notice_fails
    (m : MarriageInvestigationNoticeCase)
    (notAssistant : m.investigationsCompletedByOtherThanAssistingPastor)
    (missing : Not m.owesNoticeConveyingInvestigationResults) :
    Not (InvestigationNoticeByCanon1070 m) :=
  fun h => missing (h notAssistant).2.1

theorem canon1071p1_vagrant_marriage_without_license_or_necessity_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.partiesAreVagrants)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (VagrantMarriageByCanon1071p1i1 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1071p1_any_restricted_case_without_license_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : RestrictedMarriageCaseByCanon1071 m)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (MarriageAssistanceLicenseByCanon1071 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1071p1_civilly_barred_marriage_without_route_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.civilLawBarsOrDoesNotRecognizeMarriage)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (CivillyBarredMarriageByCanon1071p1i2 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1071p1_censured_party_without_route_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.partyBoundByCensure)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (CensuredPartyMarriageByCanon1071p1i5 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1071p2_license_granted_without_adapted_canon1125_norms_fails
    (m : RestrictedMarriageAssistanceCase) (apostate : m.partyNotoriouslyAbandonedCatholicFaith)
    (license : m.localOrdinaryGrantedLicenseForThisAssistance)
    (missing : Not m.applicableCanon1125NormsObservedWithNecessaryAdaptations) :
    Not (MarriageOfApostateLicenseByCanon1071p2 m) :=
  fun h => missing (h ⟨apostate, license⟩)

theorem canon1072_premature_marriage_without_discouragement_fails
    (m : PrematureMarriagePastoralCounselCase) (pastor : m.actorIsPastorOfSouls)
    (young : m.youthBelowUsualMarriageAgeUnderAcceptedRegionalCustom)
    (missing : Not m.owesCareToDissuadeYouthFromCelebratingMarriage) :
    Not (PrematureMarriagePastoralCounselByCanon1072 m) :=
  fun h => missing (h ⟨pastor, young⟩)

theorem canon1073_diriment_impediment_without_incapacity_fails
    (m : DirimentMarriageImpedimentCase) (impediment : m.thisPartyHasDirimentImpediment)
    (missing : Not m.thisPartyIncapableOfContractingMarriageValidly) :
    Not (DirimentEffectByCanon1073 m) :=
  fun rule => missing (rule impediment)

theorem canon1074_unprovable_impediment_is_not_public
    (m : MarriagePreparation)
    (missing : Not m.impedimentCanBeProvedInExternalForum) :
    Not (PublicImpedimentByCanon1074 m) := missing

theorem canon1075p1_missing_supreme_declaration_blocks_divine_prohibition
    (m : MarriageImpedimentAuthorityCase) (actor : m.authority)
    (supreme : m.isSupremeEcclesiasticalAuthority actor)
    (missing : Not (m.canAuthenticallyDeclareWhenDivineLawProhibitsMarriage actor)) :
    Not (DivineProhibitionDeclarationByCanon1075p1 m) :=
  fun h => missing ((h actor).1.mpr supreme)

theorem canon1075p2_missing_supreme_authority_blocks_new_impediment
    (m : MarriageImpedimentAuthorityCase) (actor : m.authority)
    (rule : NewBaptizedImpedimentByCanon1075p2 m)
    (notSupreme : Not (m.isSupremeEcclesiasticalAuthority actor)) :
    Not (m.canEstablishAdditionalImpedimentsForBaptized actor) :=
  fun grant => notSupreme ((rule actor).mp grant)

theorem canon1076_custom_impediment_without_rejection_fails
    (m : MarriagePreparation)
    (introduced : m.customIntroducesNewImpediment)
    (missing : Not m.customImpedimentRejected) :
    Not (CustomCannotCreateImpedimentByCanon1076 m) := by
  intro h
  exact missing (h (Or.inl introduced))

theorem canon1077p1_temporary_prohibition_without_grave_cause_fails
    (m : TemporaryMarriageProhibitionCase) (rule : TemporaryMarriageProhibitionByCanon1077p1 m)
    (missing : Not m.graveCause) :
    Not m.ordinaryMayProhibitThisMarriageUnderCanon1077p1 :=
  fun faculty => missing (rule.mp faculty).2.2.2.1

theorem canon1077p2_missing_supreme_diriment_authority_fails
    (m : MarriageImpedimentAuthorityCase) (actor : m.authority)
    (rule : DirimentClauseAuthorityByCanon1077p2 m)
    (notSupreme : Not (m.isSupremeEcclesiasticalAuthority actor)) :
    Not (m.canAddDirimentClauseToMarriageProhibition actor) :=
  fun grant => notSupreme ((rule actor).mp grant)

theorem canon1078p1_reserved_impediment_blocks_ordinary_dispensation
    (m : MarriageImpedimentDispensationCase) (rule : OrdinaryDispensationScopeByCanon1078p1 m)
    (reserved : ReservedMarriageImpedimentsByCanon1078p2 m) :
    Not m.ordinaryHasDispensingFacultyUnderCanon1078p1 :=
  fun faculty => ((rule.mp faculty).2.2.2.1) reserved

theorem canon1078p2i1_missing_reserved_order_or_vow_route_fails
    (m : MarriageImpedimentDispensationCase)
    (noOrders : Not m.impedimentArisesFromSacredOrders)
    (noVow : Not (m.impedimentArisesFromPublicPerpetualVowOfChastity ∧ m.vowMadeInReligiousInstituteOfPontificalRight)) :
    Not (ReservedImpedimentByCanon1078p2i1 m) :=
  fun h => h.elim noOrders noVow

theorem canon1078p2i2_missing_crime_impediment_route_fails
    (m : MarriageImpedimentDispensationCase)
    (missing : Not m.impedimentIsCrimeImpedimentForThoseSameFacts) :
    Not (ReservedImpedimentByCanon1078p2i2 m) :=
  fun h => missing h.1

theorem canon1078p3_consanguinity_with_dispensation_fails_non_dispensability
    (m : MarriageImpedimentDispensationCase)
    (kinship : ConsanguinityExcludedFromDispensationByCanon1078p3 m)
    (permission : m.actorMayLawfullyGrantDispensationFromThisImpediment) :
    Not (NonDispensableConsanguinityByCanon1078p3 m) :=
  fun h => h kinship permission

theorem canon1079p1_presbyterate_impediment_is_excluded_from_local_ordinary_faculty
    (m : EmergencyMarriageDispensationCase) (h : EmergencyDispensationByCanon1079p1 m)
    (faculty : m.localOrdinaryHasCanon1079p1ImpedimentFaculty) :
    Not m.impedimentArisesFromPresbyterate := (h.2.mp faculty).2.2.2.2

theorem canon1079p2_pastor_delegated_minister_or_c1116_assistant_has_form_faculty
    (m : EmergencyMarriageDispensationCase)
    (h : EmergencyDispensationByCanon1079p2 m)
    (case : m.urgentDangerOfDeath /\ m.localOrdinaryCannotBeReached /\
      (m.partyIsLocalOrdinarySubject \/ m.partyActuallyPresentInOrdinaryTerritory) /\
      (m.ministerIsParishPastor \/ m.ministerIsProperlyDelegatedSacredMinister \/
        m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2)) :
    m.ministerHasCanon1079p2FormFaculty := h.1.mpr case

theorem canon1079p2_missing_all_source_named_ministers_blocks_faculty
    (m : EmergencyMarriageDispensationCase)
    (h : EmergencyDispensationByCanon1079p2 m)
    (notPastor : Not m.ministerIsParishPastor)
    (notDelegated : Not m.ministerIsProperlyDelegatedSacredMinister)
    (notCanon1116Assistant : Not m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2) :
    Not m.ministerHasCanon1079p2FormFaculty := by
  intro faculty
  rcases (h.1.mp faculty).2.2.2 with pastor | delegated | assistant
  · exact notPastor pastor
  · exact notDelegated delegated
  · exact notCanon1116Assistant assistant

theorem canon1079p3_occult_internal_forum_faculty_requires_confessor_route
    (m : EmergencyMarriageDispensationCase)
    (h : ConfessorEmergencyDispensationByCanon1079p3 m)
    (case : m.dangerOfDeath /\ m.confessor /\ m.occultImpediment /\
      m.impedimentIsEcclesiasticalPublicOrOccult /\
      Not m.impedimentIsDirectLineOrSecondDegreeCollateralConsanguinity) :
    m.confessorHasCanon1079p3InternalFacultyWithinConfession := h.1.mpr case

theorem canon1079p4_telegraph_or_telephone_only_means_ordinary_is_unreachable
    (m : EmergencyMarriageDispensationCase) (h : OrdinaryReachabilityByCanon1079p4 m)
    (danger : m.urgentDangerOfDeath)
    (scope : m.partyIsLocalOrdinarySubject \/ m.partyActuallyPresentInOrdinaryTerritory)
    (communication : m.communicationOnlyByTelegraphOrTelephone) :
    m.localOrdinaryCannotBeReached := h ⟨danger, scope, communication⟩

theorem canon1080_prepared_delay_without_emergency_dispensation_fails
    (m : ImmediateMarriageDispensationCase)
    (qualified : m.impedimentDiscoveredWhenAllPreparedForWedding ∧ m.delayRisksProbableGraveEvil ∧
      m.cannotObtainDispensationFromCompetentAuthorityInTime ∧
      CompetentActorByCanon1080 m ∧ DispensableImpedimentByCanon1080 m)
    (missing : Not m.immediateMarriageDispensationFacultyUnderCanon1080p1) :
    Not (ImmediateMarriageDispensationByCanon1080 m) :=
  fun h => missing (h.1.mpr qualified)

theorem canon1081_missing_dispensation_report_blocks_record
    (m : ExternalMarriageDispensationRecordCase)
    (scope : m.actorIsPastorOrPriestOrDeaconDescribedInCanon1079p2 ∧
      m.externalForumDispensationActuallyGrantedByActor)
    (missing : Not m.owesImmediateNotificationToLocalOrdinaryOfDispensation) :
    Not (DispensationRecordByCanon1081 m) :=
  fun h => missing (h scope).1

theorem canon1082_internal_dispensation_without_secret_register_fails
    (m : InternalMarriageDispensationRecordCase)
    (scope : m.dispensationActuallyGrantedFromOccultImpediment ∧ m.forumIsNonsacramentalInternalForum)
    (noRegisterOverride : Not m.penitentiaryRescriptOverridesSecretRegisterRequirement)
    (missing : Not m.dispensationMustBeRecordedInBookKeptInSecretCuriaArchive) :
    Not (InternalForumDispensationRecordByCanon1082 m) :=
  fun rule => missing ((rule scope).1 noRegisterOverride)

theorem canon1083p1_underage_male_party_fails_marriage_age_rule
    (m : MarriageAgeRuleCase) (rule : MarriageAgeByCanon1083p1 m)
    (underAge : Not (m.malePartyCompletedAge >= 16))
    (noDispensation : Not m.lawfulApplicableDispensationFromMalePartyAgeImpediment) :
    Not m.ageRuleAllowsValidContracting :=
  fun allowed => (rule allowed).1.elim underAge noDispensation

theorem canon1083p2_higher_conference_age_without_requirement_fails
    (m : ConferenceMarriageAgeRuleCase) (rule : HigherMarriageAgeByCanon1083p2 m)
    (higher : m.applicableHigherAgeEstablishedByConference)
    (missing : Not m.partiesMeetApplicableHigherAge)
    (noException : Not m.lawfulExceptionToHigherAgeRuleApplies) :
    Not m.ageRuleAllowsLicitCelebration :=
  fun allowed => (rule.2 ⟨higher, allowed⟩).elim missing noException

theorem canon1106_untrusted_interpreter_blocks_marriage_form
    (f : MarriageFormDiscipline)
    (used : f.interpreterUsedAtMarriage)
    (missing : Not f.pastorKnowsInterpreterTrustworthy) :
    Not (MarriageInterpreterByCanon1106 f) := by
  intro h
  exact missing (h used)

theorem canon1108p2_missing_marriage_assistant_blocks_consent_route
    (f : MarriageFormDiscipline)
    (missing : Not f.marriageAssistantPresent) :
    Not (AssistantMeaningByCanon1108p2 f) := by
  intro h
  exact missing h.1

theorem canon1110_missing_subject_within_territory_blocks_assistance
    (f : MarriageFormDiscipline)
    (missing : Not f.atLeastOneSpouseSubjectWithinTerritory) :
    Not (PersonalAssistantTerritoryByCanon1110 f) := by
  intro h
  exact missing h.2

theorem canon1111p1_missing_delegating_office_blocks_delegation
    (f : MarriageFormDiscipline)
    (missing : Not f.delegatingOrdinaryOrPastorValidlyInOffice) :
    Not (DelegatedAssistantByCanon1111p1 f) := by
  intro h
  exact missing h.1

theorem canon1111p2_missing_named_delegate_blocks_delegation_form
    (f : MarriageFormDiscipline)
    (missing : Not f.namedDelegateExpresslyIdentified) :
    Not (DelegationFormByCanon1111p2 f) := by
  intro h
  exact missing h.1

theorem canon1112p1_lay_delegation_without_clerical_scarcity_fails
    (f : MarriageFormDiscipline)
    (missing : Not f.noPriestOrDeaconAvailableForLayDelegation) :
    Not (LayAssistantDelegationByCanon1112p1 f) := by
  intro h
  exact missing h.1

theorem canon1112p2_missing_lay_delegate_suitability_blocks_delegation
    (f : MarriageFormDiscipline)
    (missing : Not f.layDelegateSuitableAndAbleToInstruct) :
    Not (LayAssistantQualificationByCanon1112p2 f) := by
  intro h
  exact missing h.1

theorem canon1113_missing_free_state_investigation_blocks_special_delegation
    (f : MarriageFormDiscipline)
    (missing : Not f.specialDelegateHasCheckedFreedomOfState) :
    Not (SpecialDelegationInvestigationByCanon1113 f) := missing

theorem canon1114_missing_free_state_verification_blocks_assistance
    (f : MarriageFormDiscipline)
    (missing : Not f.assistantHasVerifiedFreeState) :
    Not (AssistantLiceityByCanon1114 f) := by
  intro h
  exact missing h.1

theorem canon1115_missing_residential_parish_or_permission_blocks_place
    (f : MarriageFormDiscipline)
    (notResidence : Not (f.partyHasDomicileOrQuasiDomicileOrMonthResidence \/
      f.vagusPartyActuallyResidesInParish))
    (notPermission : Not f.properOrdinaryOrPastorPermissionForOtherParish) :
    Not (MarriagePlaceByCanon1115 f) := by
  intro h
  rcases h with residence | permission
  · exact notResidence residence
  · exact notPermission permission

theorem canon1116p2_available_cleric_not_called_blocks_emergency_assistance
    (f : MarriageFormDiscipline)
    (available : f.priestOrDeaconAvailableToAttendEmergencyMarriage)
    (missing : Not f.priestOrDeaconCalledToWitnessEmergencyMarriage) :
    Not (EmergencyMarriageAssistanceByCanon1116p2 f) := by
  intro h
  exact missing (h available)

theorem canon1118p1_catholic_or_baptized_pair_without_place_fails
    (f : MarriageFollowupDiscipline)
    (pair : f.bothPartiesCatholicOrOneCatholicAndOtherBaptized)
    (notParish : Not f.celebrationInParishChurch)
    (notLicensedOther : Not (f.celebrationElsewhereInChurchOrOratory /\
      f.ordinaryLicensedChurchOrOratory)) :
    Not (CatholicOrMixedBaptizedMarriagePlaceByCanon1118p1 f) := by
  intro h
  rcases h pair with parish | elsewhere
  · exact notParish parish
  · exact notLicensedOther elsewhere

theorem canon1118p2_other_place_without_permission_fails
    (f : MarriageFollowupDiscipline)
    (missing : Not f.ordinaryPermittedSuitableOtherPlace) :
    Not (OtherSuitableMarriagePlaceByCanon1118p2 f) := by
  intro h
  exact missing h.1

theorem canon1118p3_disparity_pair_without_place_fails
    (f : MarriageFollowupDiscipline)
    (pair : f.catholicAndUnbaptizedPair)
    (notParish : Not f.celebrationInParishChurch)
    (notElsewhere : Not f.celebrationElsewhereInChurchOrOratory)
    (notSuitable : Not f.suitableOtherPlace) :
    Not (DisparityOfCultMarriagePlaceByCanon1118p3 f) := by
  intro h
  rcases h pair with parish | elsewhere | suitable
  · exact notParish parish
  · exact notElsewhere elsewhere
  · exact notSuitable suitable

theorem canon1119_missing_approved_marriage_rite_blocks_celebration
    (f : MarriageFollowupDiscipline)
    (missing : Not f.celebrationUsesApprovedLiturgicalRiteOrLegitimateCustom) :
    Not (MarriageRiteByCanon1119 f) := missing

theorem canon1120_missing_holy_see_rite_recognition_blocks_adapted_rite
    (f : MarriageFollowupDiscipline)
    (missing : Not f.conferenceMarriageRiteRecognizedByHolySee) :
    Not (AdaptedMarriageRiteByCanon1120 f) := by
  intro h
  exact missing h.1

theorem canon1121p1_missing_marriage_register_blocks_record
    (f : MarriageFollowupDiscipline)
    (missing : Not f.marriageRegisterRecordsSpousesAssistantWitnessesPlaceDate) :
    Not (MarriageRegisterByCanon1121p1 f) := missing

theorem canon1121p2_emergency_marriage_without_reporter_fails
    (f : MarriageFollowupDiscipline)
    (notCleric : Not f.emergencyPriestOrDeaconReportsMarriage)
    (notWitness : Not f.emergencyWitnessesReportMarriage) :
    Not (EmergencyMarriageNoticeByCanon1121p2 f) := by
  intro h
  rcases h.1 with cleric | witness
  · exact notCleric cleric
  · exact notWitness witness

theorem canon1121p3_form_dispensation_without_register_entry_fails
    (f : MarriageFollowupDiscipline)
    (dispensed : f.canonicalFormDispensationGranted)
    (missing : Not f.dispensationAndCelebrationEnteredInMarriageRegister) :
    Not (FormDispensationRegisterByCanon1121p3 f) := by
  intro h
  exact missing (h dispensed)

theorem canon1122_missing_baptismal_register_entry_blocks_notice
    (f : MarriageFollowupDiscipline)
    (missing : Not f.marriageEnteredInBaptismalRegisters) :
    Not (BaptismRegisterByCanon1122 f) := by
  intro h
  exact missing h.1

theorem canon1123_status_change_without_register_update_fails
    (f : MarriageFollowupDiscipline)
    (status : f.marriageConvalidatedForExternalForum \/ f.marriageDeclaredNull \/
      f.marriageDissolvedLegitimatelyOtherThanByDeath)
    (missing : Not f.subsequentStatusChangeEnteredInMarriageRegister) :
    Not (MarriageStatusUpdateByCanon1123 f) := by
  intro h
  exact missing (h status)

theorem canon1125main_mixed_marriage_without_reasonable_cause_fails
    (f : MarriageFollowupDiscipline)
    (mixed : f.onePartyCatholicAndOtherBaptizedNonCatholic)
    (missing : Not f.justAndReasonableCauseForMixedMarriagePermission) :
    Not (MixedMarriageCauseByCanon1125main f) := by
  intro h
  exact missing (h mixed)

theorem canon1125maini1_missing_catholic_party_promise_blocks_license_route
    (f : MarriageFollowupDiscipline)
    (missing : Not f.catholicPartyPromisesAvoidFaithLossAndCatholicUpbringing) :
    Not (CatholicPromiseByCanon1125maini1 f) := missing

theorem canon1125maini2_missing_notice_of_promise_blocks_license_route
    (f : MarriageFollowupDiscipline)
    (missing : Not f.nonCatholicPartyInformedOfCatholicPromise) :
    Not (NoticeOfPromiseByCanon1125maini2 f) := missing

theorem canon1125maini3_missing_full_instruction_content_blocks_license_route
    (f : MarriageFollowupDiscipline)
    (missing : Not f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded) :
    Not (InstructionByCanon1125maini3 f) := missing

theorem canon1126_missing_conference_promise_procedure_blocks_mixed_marriage
    (f : MarriageFollowupDiscipline)
    (missing : Not f.conferenceSetsPromiseAndDeclarationMethod) :
    Not (MixedPromiseProcedureByCanon1126 f) := missing

theorem canon1127p2_grave_form_difficulty_without_case_dispensation_fails
    (f : MarriageFollowupDiscipline)
    (grave : f.marriageFormDifficultyIsGrave)
    (missing : Not f.localOrdinaryDispensesCanonicalFormCaseByCase) :
    Not (MixedFormDispensationByCanon1127p2 f) := by
  intro h
  exact missing (h grave).1

theorem canon1127p3_duplicate_religious_ceremony_without_prohibition_fails
    (f : MarriageFollowupDiscipline)
    (duplicate : f.secondReligiousConsentCeremonyOccurs)
    (missing : Not f.secondCeremonyIsForbidden) :
    Not (DoubleReligiousCeremonyByCanon1127p3 f) := by
  intro h
  exact missing (h duplicate)

theorem canon1128_missing_mixed_marriage_spiritual_aid_blocks_pastoral_care
    (f : MarriageFollowupDiscipline)
    (missing : Not f.spiritualAidProvidedToCatholicSpouseAndChildren) :
    Not (MixedMarriagePastoralCareByCanon1128 f) := by
  intro h
  exact missing h.1

theorem canon1129_missing_disparity_pastoral_aid_blocks_pastoral_care
    (f : MarriageFollowupDiscipline)
    (missing : Not f.spiritualAidProvidedToCatholicSpouseAndChildren) :
    Not (DisparityWorshipPastoralCareByCanon1129 f) := by
  intro h
  exact missing h.1

theorem canon1130_secret_marriage_without_ordinary_permission_fails
    (f : MarriageFollowupDiscipline)
    (cause : f.graveAndUrgentCauseForSecretMarriage)
    (missing : Not f.ordinaryPermitsSecretMarriage) :
    Not (SecretMarriageByCanon1130 f) := by
  intro h
  exact missing (h cause)

theorem canon1131_secret_marriage_without_confidential_investigation_fails
    (f : MarriageFollowupDiscipline)
    (missing : Not f.investigationDoneSecretly) :
    Not (SecretMarriageProcessByCanon1131 f) := by
  intro h
  exact missing h.1

theorem canon1132_scandal_without_ending_secret_duty_fails
    (f : MarriageFollowupDiscipline)
    (scandal : f.graveScandalOrInjuryThreatensMarriageSanctity)
    (missing : Not f.secretDutyCeasesByLawfulNotification) :
    Not (SecretDutyExceptionByCanon1132 f) := by
  intro h
  exact missing (h scandal)

theorem canon1133_missing_secret_curial_register_blocks_secret_marriage_record
    (f : MarriageFollowupDiscipline)
    (missing : Not f.secretMarriageEnteredInSecretCurialRegister) :
    Not (SecretMarriageRegisterByCanon1133 f) := missing

theorem canon1134_missing_exclusive_marital_bond_blocks_spousal_bond
    (f : MarriageFollowupDiscipline)
    (missing : Not f.validMarriageCreatesPerpetualExclusiveBond) :
    Not (SpousalBondByCanon1134 f) := by
  intro h
  exact missing h.1

theorem canon1135_missing_equal_spousal_rights_blocks_marital_life_rule
    (f : MarriageFollowupDiscipline)
    (missing : Not f.spousesHaveEqualRightsAndDutiesInLifePartnership) :
    Not (EqualSpousalRightsByCanon1135 f) := missing

theorem canon1136_missing_comprehensive_parental_education_blocks_duty
    (f : MarriageFollowupDiscipline)
    (missing : Not f.parentsProvidePhysicalSocialCulturalMoralReligiousEducation) :
    Not (ParentalEducationDutyByCanon1136 f) := missing

theorem canon1151_missing_common_life_right_blocks_common_life_rule
    (s : SeparationDiscipline)
    (missing : Not s.spousesHaveRightAndDutyToCommonLife) :
    Not (CommonLifeByCanon1151 s) := by
  intro h
  exact missing h.1

theorem canon1154_separation_without_child_safeguards_fails
    (s : SeparationDiscipline)
    (separated : s.separationEstablished)
    (missing : Not s.childrenSupportAndEducationSafeguarded) :
    Not (ChildSafeguardingByCanon1154 s) := by
  intro h
  exact missing (h separated)

theorem canon1155_readmission_without_renunciation_fails
    (s : SeparationDiscipline)
    (readmitted : s.innocentSpouseReadmitsOtherToCommonLife)
    (missing : Not s.separationRightRenounced) :
    Not (ReadmissionByCanon1155 s) := by
  intro h
  exact missing (h readmitted)

theorem canon1166_missing_spiritual_effect_blocks_sacramental
    (w : WorshipDiscipline)
    (missing : Not w.sacramentalSignifiesSpiritualEffect) :
    Not (SacramentalNatureByCanon1166 w) := by
  intro h
  exact missing h.2.1

theorem canon1167p1_missing_holy_see_constitution_blocks_sacramental
    (w : WorshipDiscipline)
    (missing : Not w.holySeeConstitutesOrAuthenticallyInterpretsSacramental) :
    Not (SacramentalAuthorityByCanon1167p1 w) := missing

theorem canon1167p2_missing_approved_formula_blocks_sacramental_rite
    (w : WorshipDiscipline)
    (missing : Not w.approvedChurchRitesAndFormulasObserved) :
    Not (SacramentalRiteByCanon1167p2 w) := missing

theorem canon1168_missing_authorized_or_permitted_minister_blocks_route
    (w : WorshipDiscipline)
    (missingCleric : Not w.sacramentalMinisterIsAuthorizedCleric)
    (missingLayRoute : Not (w.laySacramentalMinisterPermittedByLiturgicalBook /\
      w.localOrdinaryJudgesLayMinisterSuitable /\ w.layMinisterHasRequiredQualities)) :
    Not (SacramentalMinisterByCanon1168 w) := by
  intro h
  rcases h with cleric | lay
  · exact missingCleric cleric
  · exact missingLayRoute lay

theorem canon1169p1_missing_consecration_route_blocks_dedication
    (w : WorshipDiscipline)
    (missingEpiscopal : Not w.consecrationOrDedicationMinisterHasEpiscopalCharacter)
    (missingDelegation : Not w.presbyterHasLawfulConsecrationDelegation) :
    Not (ConsecrationMinisterByCanon1169p1 w) := by
  intro h
  rcases h with episcopal | delegated
  · exact missingEpiscopal episcopal
  · exact missingDelegation delegated

theorem canon1169p2_nonpresbyter_or_reserved_blessing_fails
    (w : WorshipDiscipline)
    (notPresbyter : Not w.ministerIsPresbyter)
    (reserved : w.blessingNotReservedToPopeOrBishop) :
    Not (PresbyterBlessingByCanon1169p2 w) := by
  intro h
  exact notPresbyter h.1

theorem canon1169p3_missing_deacon_permission_blocks_blessing
    (w : WorshipDiscipline)
    (missing : Not w.deaconBlessingExpresslyPermitted) :
    Not (DeaconBlessingByCanon1169p3 w) := missing

theorem canon1170_unrecognized_recipient_blocks_blessing_route
    (w : WorshipDiscipline)
    (notCatholic : Not w.blessingRecipientCatholic)
    (notCatechumen : Not w.blessingRecipientCatechumen)
    (notPermittedNonCatholic : Not
      (w.blessingRecipientNonCatholic /\ w.noChurchProhibitionToNonCatholicBlessing)) :
    Not (BlessingRecipientsByCanon1170 w) := by
  intro h
  rcases h with catholic | catechumen | nonCatholic
  · exact notCatholic catholic
  · exact notCatechumen catechumen
  · exact notPermittedNonCatholic nonCatholic

theorem canon1171_profane_use_blocks_sacred_object_route
    (w : WorshipDiscipline)
    (missing : Not w.sacredObjectNotPutToProfaneOrImproperUse) :
    Not (SacredObjectUseByCanon1171 w) := by
  intro h
  exact missing h.2

theorem canon1172p1_unlicensed_exorcism_fails
    (w : WorshipDiscipline)
    (performed : w.exorcismPerformed)
    (missing : Not w.localOrdinaryExpresslyLicensesExorcist) :
    Not (ExorcismLicenseByCanon1172p1 w) := by
  intro h
  exact missing (h performed)

theorem canon1172p2_unqualified_exorcist_fails
    (w : WorshipDiscipline)
    (missing : Not w.exorcistHasPietyKnowledgePrudenceIntegrity) :
    Not (ExorcistQualificationByCanon1172p2 w) := by
  intro h
  exact missing h.2

theorem canon1173_missing_hours_celebration_blocks_liturgy
    (w : WorshipDiscipline)
    (missing : Not w.churchCelebratesLiturgyOfHours) :
    Not (LiturgyOfHoursByCanon1173 w) := missing

theorem canon1174p1_missing_hours_obligation_blocks_route
    (w : WorshipDiscipline)
    (missing : Not w.clericBoundToHoursUnderCanon276) :
    Not (HoursObligationByCanon1174p1 w) := by
  intro h
  exact missing h.1

theorem canon1174p2_missing_invitation_blocks_faithful_participation
    (w : WorshipDiscipline)
    (circumstancesPermit : w.circumstancesPermitOtherFaithfulToParticipateInHours)
    (missing : Not w.otherFaithfulInvitedToHours) :
    Not (HoursParticipationByCanon1174p2 w) :=
  canon1174p2_missing_invitation_when_circumstances_permit_fails w circumstancesPermit missing

theorem canon1175_missing_true_time_blocks_hours_route
    (w : WorshipDiscipline)
    (missing : Not w.trueTimeOfEachHourObservedWhenPossible) :
    Not (HoursTimingByCanon1175 w) := missing

theorem canon1176_anti_christian_cremation_blocks_funeral_route
    (w : WorshipDiscipline)
    (cremation : w.cremationChosenForAntiChristianReason) :
    Not (FuneralEligibilityAndRiteByCanon1176 w) := by
  intro h
  exact h.2.2.2 cremation

theorem canon1177p1_missing_parish_or_selected_church_blocks_funeral
    (w : WorshipDiscipline)
    (missing : Not (w.generalFaithfulFuneralInOwnParish \/
      (w.otherFuneralChurchChosen /\ w.governingPersonConsentsToOtherChurch /\
        w.properPastorNotifiedOfOtherChurch))) :
    Not (FuneralPlaceByCanon1177p1 w) := by
  intro h
  exact missing h.1

theorem canon1178_missing_cathedral_or_choice_blocks_bishop_funeral
    (w : WorshipDiscipline)
    (notCathedral : Not w.diocesanBishopFuneralInCathedral)
    (notChosenChurch : Not w.diocesanBishopChoseDifferentChurch) :
    Not (BishopFuneralByCanon1178 w) := by
  intro h
  rcases h with cathedral | chosen
  · exact notCathedral cathedral
  · exact notChosenChurch chosen

theorem canon1179_missing_religious_funeral_place_blocks_route
    (w : WorshipDiscipline)
    (missing : Not w.religiousFuneralInHouseChurchOrOratory) :
    Not (ReligiousFuneralByCanon1179 w) := by
  intro h
  exact missing h.1

theorem canon1180p1_parish_cemetery_without_lawful_choice_fails
    (w : WorshipDiscipline)
    (hasParishCemetery : w.parishHasCemetery)
    (missing : Not (w.burialInParishCemetery \/ w.otherCemeteryLegitimatelyChosen)) :
    Not (ParishCemeteryDefaultByCanon1180p1 w) := by
  intro h
  exact missing (h hasParishCemetery)

theorem canon1180p2_prohibited_cemetery_choice_fails
    (w : WorshipDiscipline)
    (missing : Not w.cemeteryChoiceNotProhibitedByLaw) :
    Not (CemeteryChoiceByCanon1180p2 w) := missing

theorem canon1181_class_distinction_or_poverty_exclusion_blocks_offering_rule
    (w : WorshipDiscipline)
    (classDistinction : Not w.noClassDistinctionAtFuneral) :
    Not (FuneralOfferingByCanon1181 w) := by
  intro h
  exact classDistinction h.2.1

theorem canon1182_missing_burial_register_blocks_record
    (w : WorshipDiscipline)
    (completed : w.burialCompleted)
    (missing : Not (w.burialRegisterEntryMadeAfterCompletion /\
      w.burialRecordedUnderParticularLaw)) :
    Not (BurialRegisterByCanon1182 w) := by
  intro rule
  exact missing (rule completed)

theorem canon1183p1_no_qualifying_funeral_case_blocks_route
    (w : WorshipDiscipline)
    (missing : Not (w.deceasedIsCatechumen \/
      (w.deceasedChildParentsIntendedBaptism /\ w.ordinaryPermitsFuneralForUnbaptizedChild) \/
      (w.deceasedBaptizedNonCatholic /\ w.ordinaryPrudentlyPermitsNonCatholicFuneral /\
        Not w.contraryFuneralWishKnown /\ w.ownMinisterUnavailable))) :
    Not (FuneralForCatechumenByCanon1183p1 w) := missing

theorem canon1184p1_qualifying_exclusion_without_denial_fails
    (w : WorshipDiscipline)
    (condition : (w.notoriousApostasyHeresyOrSchism \/ w.antiChristianCremationChoice \/
      w.manifestSinnerWouldCausePublicScandalAtFuneral) /\ Not w.penanceSignBeforeDeath)
    (missing : Not w.ecclesiasticalFuneralDenied) :
    Not (FuneralExclusionByCanon1184p1 w) := by
  intro h
  exact missing (h condition)

theorem canon1186_missing_marian_veneration_blocks_saints_cult_model
    (d : DevotionalDiscipline)
    (missing : Not d.blessedMaryFilialVenerationPromoted) :
    Not (MarianAndSaintsCultByCanon1186 d) := by
  intro h
  exact missing h.1

theorem canon1184p1i1_funeral_denial_requires_no_penitence_sign
    (w : WorshipDiscipline)
    (condition : w.notoriousApostasyHeresyOrSchism /\ Not w.penanceSignBeforeDeath)
    (missing : Not w.ecclesiasticalFuneralDenied) :
    Not (ApostasyFuneralExclusionByCanon1184p1i1 w) := by
  intro h
  exact missing (h condition)

theorem canon1184p1i2_funeral_denial_requires_no_penitence_sign
    (w : WorshipDiscipline)
    (condition : w.antiChristianCremationChoice /\ Not w.penanceSignBeforeDeath)
    (missing : Not w.ecclesiasticalFuneralDenied) :
    Not (CremationFuneralExclusionByCanon1184p1i2 w) := by
  intro h
  exact missing (h condition)

theorem canon1184p1i3_funeral_denial_requires_no_penitence_sign
    (w : WorshipDiscipline)
    (condition : w.manifestSinnerWouldCausePublicScandalAtFuneral /\ Not w.penanceSignBeforeDeath)
    (missing : Not w.ecclesiasticalFuneralDenied) :
    Not (ScandalFuneralExclusionByCanon1184p1i3 w) := by
  intro h
  exact missing (h condition)

theorem canon1184p2_unreferred_funeral_exclusion_doubt_fails
    (w : WorshipDiscipline)
    (doubt : w.doubtAboutFuneralExclusion)
    (missing : Not w.localOrdinaryConsultedForDoubt) :
    Not (FuneralExclusionDoubtByCanon1184p2 w) := by
  intro h
  exact missing (h doubt)

theorem canon1185_denied_funeral_without_denied_mass_fails
    (w : WorshipDiscipline)
    (missing : Not w.funeralMassDeniedWhenFuneralDenied) :
    Not (FuneralMassByCanon1185 w) := missing

theorem canon988p1_missing_kind_or_number_blocks_grave_confession
    (p : PenanceDiscipline)
    (missing : Not p.graveSinsConfessedInKindAndNumber) :
    Not (GraveSinConfessionByCanon988p1 p) := by
  intro h
  exact missing h.2.2

theorem canon988p2_uncommended_venial_confession_fails
    (p : PenanceDiscipline)
    (missing : Not p.venialConfessionCommended) :
    Not (VenialConfessionByCanon988p2 p) := missing

theorem canon1071p1i3_prior_obligation_without_license_or_necessity_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.naturalObligationsToPriorPartnerOrChildren)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (PriorNaturalObligationsByCanon1071p1i3 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1071p1i4_public_apostasy_without_license_or_necessity_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.partyNotoriouslyAbandonedCatholicFaith)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (PublicApostateMarriageByCanon1071p1i4 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1071p1i6_minor_marriage_without_license_or_necessity_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (MinorMarriageByCanon1071p1i6 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1137_missing_legitimate_status_blocks_marriage_origin_route
    (c : MarriageChildStatus)
    (origin : c.conceivedOrBornFromValidOrPutativeMarriage)
    (missing : Not c.legitimateStatus) :
    Not (LegitimacyByCanon1137 c) := by
  intro h
  exact missing (h origin)

theorem canon1138p1_missing_fatherhood_presumption_route_fails
    (c : MarriageChildStatus)
    (marriage : c.justMarriageIndicatesFatherhood)
    (missing : Not (c.evidentContraryProof \/ c.fatherhoodPresumed)) :
    Not (PaternityPresumptionByCanon1138p1 c) := by
  intro h
  exact missing (h marriage)

theorem canon1138p2_missing_legitimacy_presumption_blocks_timing_route
    (c : MarriageChildStatus)
    (timing : c.bornAtLeast180DaysAfterCelebration \/ c.bornWithin300DaysAfterCommonLifeEnded)
    (missing : Not c.legitimateStatusPresumed) :
    Not (LegitimacyPresumptionByCanon1138p2 c) := by
  intro h
  exact missing (h timing)

theorem canon1139_missing_legitimation_status_blocks_route
    (c : MarriageChildStatus)
    (prior : c.childPreviouslyIllegitimate)
    (route : c.subsequentValidOrPutativeParentalMarriage \/ c.holySeeLegitimationRescript)
    (missing : Not c.legitimateStatusConferred) :
    Not (LegitimationByCanon1139 c) := by
  intro h
  exact missing (h prior route)

theorem canon1140_missing_equal_canonical_effects_blocks_route
    (c : MarriageChildStatus)
    (noException : Not c.expressLawException)
    (missing : Not c.canonicallyEqualToLegitimateChildren) :
    Not (CanonicalEffectsByCanon1140 c) := by
  intro h
  exact missing (h noException)

theorem canon874p1_missing_parent_bar_blocks_full_sponsor_qualification
    (b : BaptismalDiscipline)
    (missing : Not (SponsorParentBarByCanon874p1i5 b)) :
    Not (SponsorQualificationByCanon874p1 b) := by
  intro h
  exact missing h.2.2.2.2

theorem canon1187_missing_canonical_or_beatified_status_blocks_public_cult
    (d : DevotionalDiscipline)
    (missing : Not d.publicCultServantCanonizedOrBeatified) :
    Not (PublicSaintCultByCanon1187 d) := missing

theorem canon1188_misguided_devotion_blocks_sacred_image_display
    (d : DevotionalDiscipline)
    (missing : Not d.imagesAvoidUnhealthyWonderOrMisguidedDevotion) :
    Not (SacredImageDisplayByCanon1188 d) := by
  intro h
  exact missing h.2

theorem canon1189_missing_written_license_blocks_precious_image_restoration
    (d : DevotionalDiscipline)
    (missing : Not d.preciousImageRequiresWrittenOrdinaryRestorationLicense) :
    Not (PreciousImageRestorationByCanon1189 d) := missing

theorem canon1190p1_sacred_relic_sale_without_forbidden_status_fails
    (d : DevotionalDiscipline)
    (attempt : d.relicSaleAttempted)
    (missing : Not d.relicSaleForbidden) :
    Not (RelicSaleByCanon1190p1 d) := by
  intro h
  exact missing (h attempt)

theorem canon1190p2_relic_transfer_without_apostolic_license_fails
    (d : DevotionalDiscipline)
    (transfer : d.majorOrHighlyVeneratedRelicAlienatedOrTransferred)
    (missing : Not d.apostolicLicenseForRelicAlienationOrTransfer) :
    Not (RelicAlienationByCanon1190p2 d) := by
  intro h
  exact missing (h transfer)

theorem canon1190p3_venerated_image_transfer_without_apostolic_license_fails
    (d : DevotionalDiscipline)
    (transfer : d.highlyVeneratedImageAlienatedOrTransferred)
    (missing : Not d.apostolicLicenseForRelicAlienationOrTransfer) :
    Not (VeneratedImageAlienationByCanon1190p3 d) := by
  intro h
  exact missing (h transfer)

theorem canon1191p1_free_vow_without_fulfillment_fails
    (d : DevotionalDiscipline)
    (vow : d.vowDeliberateFreePromiseToGodOfPossibleBetterGood)
    (missing : Not d.vowFulfilled) :
    Not (VowDutyByCanon1191p1 d) := by
  intro h
  exact missing (h vow)

theorem canon1191p2_vow_without_reason_capacity_fails
    (d : DevotionalDiscipline)
    (missing : Not d.vowerHasUseOfReason) :
    Not (VowCapacityByCanon1191p2 d) := by
  intro h
  exact missing h.1

theorem canon1191p3_fear_or_fraud_without_nullity_fails
    (d : DevotionalDiscipline)
    (graveFearOrFraud : d.vowEmittedUnderGraveUnjustFearOrFraud)
    (missing : Not d.vowNullByLaw) :
    Not (VowInvalidityByCanon1191p3 d) := by
  intro h
  exact missing (h graveFearOrFraud)

theorem canon1192p1_public_vow_without_ecclesial_acceptance_fails
    (d : DevotionalDiscipline)
    (isPublic : d.vowPublic)
    (missing : Not d.vowAcceptedInChurchNameByLegitimateSuperior) :
    Not (VowPublicnessByCanon1192p1 d) := by
  intro h
  exact missing (h.mp isPublic)

theorem canon1192p2_solemn_vow_without_ecclesial_recognition_fails
    (d : DevotionalDiscipline)
    (solemn : d.vowIsSolemn)
    (missing : Not d.solemnVowRecognizedByChurch) :
    Not (VowSolemnityByCanon1192p2 d) := by
  intro h
  exact missing (h.mp solemn)

theorem canon1192p3_missing_vow_classification_blocks_route
    (d : DevotionalDiscipline)
    (missing : Not d.vowIsPersonalOrRealOrMixed) :
    Not (VowKindsByCanon1192p3 d) := missing

theorem canon1193_missing_vower_obligation_blocks_vow_rule
    (d : DevotionalDiscipline)
    (missing : Not d.vowObligationBindsVowerOnly) :
    Not (VowObligationByCanon1193 d) := missing

theorem canon1194_no_vow_cessation_route_blocks_cessation
    (d : DevotionalDiscipline)
    (missing : Not (d.vowTermExpired \/ d.vowMaterialSubstantiallyChanged \/
      d.vowConditionOrFinalCauseFailed \/ d.vowDispensed \/ d.vowCommuted)) :
    Not (VowCessationByCanon1194 d) := missing

theorem canon1195_prejudicial_vow_without_suspension_fails
    (d : DevotionalDiscipline)
    (control : d.vowerControlsVowSubjectMatter)
    (prejudice : d.vowFulfillmentWouldCausePrejudiceToVower)
    (missing : Not (d.suspensionPermittedByCanon1195 /\
      d.suspensionPermissionLimitedToPeriodOfPrejudice)) :
    Not (VowSuspensionByCanon1195 d) := by
  intro h
  exact missing (h ⟨control, prejudice⟩)

theorem canon1196_private_vow_harm_to_acquired_right_blocks_dispensation
    (d : DevotionalDiscipline)
    (harm : d.dispensationHarmsAcquiredRightOfAnother) :
    Not (PrivateVowDispensationByCanon1196 d) := by
  intro h
  exact h.2 harm

theorem canon1196_missing_dispensing_authority_blocks_route
    (d : DevotionalDiscipline)
    (missingOrdinary : Not d.ordinaryOrPastorDispensesSubjectOrTravelerVow)
    (missingSuperior : Not d.religiousSuperiorDispensesHouseholdSubjectVow)
    (missingDelegation : Not d.delegatedVowDispensationAuthority) :
    Not (VowDispensingAuthorityByCanon1196 d) := by
  intro h
  rcases h with ordinary | superior | delegated
  · exact missingOrdinary ordinary
  · exact missingSuperior superior
  · exact missingDelegation delegated

theorem canon1196maini1_missing_ordinary_or_pastor_authority_blocks_route
    (d : DevotionalDiscipline)
    (missing : Not d.ordinaryOrPastorDispensesSubjectOrTravelerVow) :
    Not (OrdinaryVowDispensationByCanon1196maini1 d) := missing

theorem canon1196maini2_missing_religious_superior_authority_blocks_route
    (d : DevotionalDiscipline)
    (missing : Not d.religiousSuperiorDispensesHouseholdSubjectVow) :
    Not (ReligiousSuperiorVowDispensationByCanon1196maini2 d) := missing

theorem canon1196maini3_missing_delegated_authority_blocks_route
    (d : DevotionalDiscipline)
    (missing : Not d.delegatedVowDispensationAuthority) :
    Not (DelegatedVowDispensationByCanon1196maini3 d) := missing

theorem canon1197_missing_equal_or_greater_commutation_blocks_route
    (d : DevotionalDiscipline)
    (missing : Not (d.vowerCommutatesToEqualOrGreaterGood \/ d.lowerGoodCommutationByDispensingAuthority)) :
    Not (VowCommutationByCanon1197 d) := missing

theorem canon1198_preprofession_vow_without_suspension_fails
    (d : DevotionalDiscipline)
    (prior : d.vowBeforeReligiousProfession /\ d.vowerRemainsInReligiousInstitute)
    (missing : Not d.preprofessionVowSuspended) :
    Not (VowSuspensionInInstituteByCanon1198 d) := by
  intro h
  exact missing (h prior)

theorem canon1199_missing_truthful_oath_blocks_oath_rule
    (d : DevotionalDiscipline)
    (missing : Not d.oathGivenInTruthJudgmentAndJustice) :
    Not (OathTruthByCanon1199 d) := by
  intro h
  exact missing h.2

theorem canon1199p2_proxy_oath_blocks_personal_oath_route
    (d : DevotionalDiscipline)
    (proxy : d.canonicallyRequiredOathByProxy) :
    Not (OathPersonalActByCanon1199p2 d) := by
  intro h
  exact h proxy

theorem canon1200p1_promissory_oath_without_fulfillment_fails
    (d : DevotionalDiscipline)
    (promissory : d.promissoryOathFreelyTaken)
    (missing : Not d.promissoryOathFulfilled) :
    Not (PromissoryOathByCanon1200p1 d) := by
  intro h
  exact missing (h promissory)

theorem canon1200p2_extorted_oath_without_nullity_fails
    (d : DevotionalDiscipline)
    (extorted : d.oathExtortedByFraudForceOrGraveFear)
    (missing : Not d.oathNullByLaw) :
    Not (ExtortedOathByCanon1200p2 d) := by
  intro h
  exact missing (h extorted)

theorem canon1201p1_missing_underlying_act_condition_blocks_oath
    (d : DevotionalDiscipline)
    (missing : Not d.oathFollowsNatureAndConditionsOfUnderlyingAct) :
    Not (OathTracksActByCanon1201p1 d) := missing

theorem canon1201p2_harmful_act_without_oath_limitation_fails
    (d : DevotionalDiscipline)
    (harm : d.underlyingActHarmsOthersOrPublicGoodOrEternalSalvation)
    (missing : Not d.oathConfersNoAdditionalStabilityOnHarmfulAct) :
    Not (HarmfulActOathByCanon1201p2 d) := by
  intro h
  exact missing (h harm)

theorem canon1202_no_oath_cessation_route_blocks_cessation
    (d : DevotionalDiscipline)
    (missing : Not (d.oathObligationRemittedByBeneficiary \/ d.swornMatterSubstantiallyChanged \/
      d.changedCircumstancesMakeOathEvilOrIndifferent \/ d.oathBlocksGreaterGood \/
      d.oathFinalCauseOrConditionFailed \/ d.oathDispensedOrCommuted)) :
    Not (PromissoryOathCessationByCanon1202 d) := missing

theorem canon1202maini1_missing_beneficiary_remission_blocks_route
    (d : DevotionalDiscipline)
    (missing : Not d.oathObligationRemittedByBeneficiary) :
    Not (OathRemissionByCanon1202maini1 d) := missing

theorem canon1202maini2_missing_oath_change_route_blocks_cessation
    (d : DevotionalDiscipline)
    (missing : Not (d.swornMatterSubstantiallyChanged \/ d.changedCircumstancesMakeOathEvilOrIndifferent \/
      d.oathBlocksGreaterGood)) :
    Not (OathChangeByCanon1202maini2 d) := missing

theorem canon1202maini3_missing_failed_cause_blocks_cessation
    (d : DevotionalDiscipline)
    (missing : Not d.oathFinalCauseOrConditionFailed) :
    Not (OathCauseFailureByCanon1202maini3 d) := missing

theorem canon1202maini4_missing_dispensation_or_commutation_blocks_cessation
    (d : DevotionalDiscipline)
    (missing : Not d.oathDispensedOrCommuted) :
    Not (OathDispensationByCanon1202maini4 d) := missing

theorem canon1203_missing_vow_holder_authority_blocks_oath_route
    (d : DevotionalDiscipline)
    (missing : Not d.holderCanSuspendOrDispenseVow) :
    Not (VowAuthorityAppliesToOathByCanon1203 d) := by
  intro h
  exact missing h.1

theorem canon1204_missing_strict_oath_interpretation_blocks_rule
    (d : DevotionalDiscipline)
    (missing : Not d.oathStrictlyInterpretedByLawAndIntent) :
    Not (OathInterpretationByCanon1204 d) := missing

theorem canon1205_missing_dedication_or_blessing_blocks_sacred_place
    (s : SacredPlaceDiscipline)
    (missing : Not s.placeDedicatedOrBlessedByPrescribedRite) :
    Not (SacredPlaceByCanon1205 s) := missing

theorem canon1206_missing_episcopal_dedication_authority_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.dedicationMinisterIsDiocesanBishopOrEquivalent) :
    Not (DedicationAuthorityByCanon1206 s) := by
  intro h
  exact missing h.1

theorem canon1207_missing_blessing_reservation_or_delegation_fails
    (s : SacredPlaceDiscipline)
    (missing : Not (s.ordinaryBlessesSacredPlace /\ s.churchBlessingReservedToDiocesanBishop /\
      s.priestDelegatedToBlessChurch)) :
    Not (BlessingAuthorityByCanon1207 s) := missing

theorem canon1208_missing_dedication_record_copy_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.curiaCopyAndChurchArchiveCopyKept) :
    Not (DedicationRecordByCanon1208 s) := by
  intro h
  exact missing h.2

theorem canon1209_harmful_dedication_proof_blocks_route
    (s : SacredPlaceDiscipline)
    (harm : Not s.noOtherPersonIsHarmedByProof) :
    Not (DedicationProofByCanon1209 s) := by
  intro h
  exact harm h.2

theorem canon1210_contradictory_other_use_blocks_sacred_place_route
    (s : SacredPlaceDiscipline)
    (otherUse : s.ordinaryPermitsOtherUseBySingleAct)
    (contradiction : Not s.otherUseDoesNotContradictSacredness) :
    Not (SacredPlaceUseByCanon1210 s) := by
  intro h
  exact contradiction (h.2 otherUse)

theorem canon1211_grave_profanation_without_worship_prohibition_fails
    (s : SacredPlaceDiscipline)
    (condition : s.graveProfanationWithScandalOccurred /\
      s.ordinaryJudgesActionGravelyContraryToSacredness)
    (missing : Not s.worshipProhibitedUntilReparation) :
    Not (SacredPlaceViolationByCanon1211 s) := by
  intro h
  exact missing (h condition)

theorem canon1212_status_loss_without_authoritative_decree_fails
    (s : SacredPlaceDiscipline)
    (condition : s.placeDestroyedInLargePart \/ s.placePermanentlyReducedToProfaneUse \/
      s.competentOrdinaryDecreedProfaneUse)
    (missing : Not s.sacredPlaceLosesDedicationOrBlessing) :
    Not (SacredPlaceStatusLossByCanon1212 s) := by
  intro h
  exact missing (h condition)

theorem canon1213_missing_ecclesiastical_authority_blocks_sacred_place_power
    (s : SacredPlaceDiscipline)
    (missing : Not s.ecclesiasticalAuthorityExercisesPowerInSacredPlace) :
    Not (SacredAuthorityExerciseByCanon1213 s) := missing

theorem canon1214_missing_public_worship_access_blocks_church_definition
    (s : SacredPlaceDiscipline)
    (missing : Not s.faithfulHaveAccessForPublicWorship) :
    Not (ChurchDefinitionByCanon1214 s) := by
  intro h
  exact missing h.2

theorem canon1215p1_proposed_church_without_written_bishop_consent_fails
    (s : SacredPlaceDiscipline)
    (proposed : s.newChurchConstructionProposed)
    (missing : Not s.bishopGivesExpressWrittenConsent) :
    Not (NewChurchConsentByCanon1215p1 s) := by
  intro h
  exact missing (h proposed)

theorem canon1215p2_missing_pastoral_need_or_consultation_blocks_church
    (s : SacredPlaceDiscipline)
    (missing : Not s.newChurchServesSoulsAndHasNecessaryMeans) :
    Not (NewChurchNeedByCanon1215p2 s) := by
  intro h
  exact missing h.2

theorem canon1215p3_religious_church_without_separate_site_license_fails
    (s : SacredPlaceDiscipline)
    (missing : Not s.religiousChurchHasSeparateSiteLicense) :
    Not (ReligiousChurchSiteByCanon1215p3 s) := by
  intro h
  exact missing h.2

theorem canon1216_missing_sacred_art_and_expert_norms_blocks_construction
    (s : SacredPlaceDiscipline)
    (missing : Not s.expertAdviceAndSacredArtNormsObserved) :
    Not (SacredArtConstructionByCanon1216 s) := missing

theorem canon1217p1_missing_dedication_or_blessing_blocks_new_church
    (s : SacredPlaceDiscipline)
    (missing : Not s.newChurchDedicatedOrBlessedPromptly) :
    Not (NewChurchRiteByCanon1217p1 s) := missing

theorem canon1217p2_cathedral_or_parish_without_solemn_dedication_fails
    (s : SacredPlaceDiscipline)
    (church : s.churchIsCathedralOrParish)
    (missing : Not s.churchDedicatedBySolemnRite) :
    Not (SolemnChurchRiteByCanon1217p2 s) := by
  intro h
  exact missing (h church)

theorem canon1218_title_change_blocks_dedicated_church_rule
    (s : SacredPlaceDiscipline)
    (changed : s.titleChangedAfterDedication) :
    Not (ChurchTitleByCanon1218 s) := by
  intro h
  exact h.2 changed

theorem canon1219_missing_parish_rights_blocks_church_worship
    (s : SacredPlaceDiscipline)
    (missing : Not s.parishRightsPreserved) :
    Not (ChurchWorshipByCanon1219 s) := by
  intro h
  exact missing h.2

theorem canon1220p1_unworthy_use_blocks_church_cleanliness
    (s : SacredPlaceDiscipline)
    (missing : Not s.unworthyUseExcludedFromChurch) :
    Not (ChurchCleanlinessByCanon1220p1 s) := by
  intro h
  exact missing h.2

theorem canon1220p2_missing_ordinary_maintenance_blocks_security
    (s : SacredPlaceDiscipline)
    (missing : Not s.churchMaintainedByOrdinaryConservationAndSecurity) :
    Not (ChurchSecurityByCanon1220p2 s) := by
  intro h
  exact missing h.2

theorem canon1221_missing_free_entry_blocks_sacred_celebration_access
    (s : SacredPlaceDiscipline)
    (missing : Not s.churchEntryFreeDuringSacredCelebrations) :
    Not (FreeChurchAccessByCanon1221 s) := missing

theorem canon1222p1_unusable_repairable_church_without_reduction_fails
    (s : SacredPlaceDiscipline)
    (condition : s.churchTotallyUnusableForWorship /\ s.noPossibilityToRepairChurch)
    (missing : Not s.diocesanBishopReducesChurchToNonSordidProfaneUse) :
    Not (UnusableChurchReductionByCanon1222p1 s) := by
  intro h
  exact missing (h condition)

theorem canon1222p2_grave_cause_without_consent_and_reduction_fails
    (s : SacredPlaceDiscipline)
    (condition : s.graveCauseToCeaseWorshipInChurch /\
      s.presbyteralCouncilHeardBeforeReduction /\ s.rightsHoldersConsentToChurchReduction)
    (missing : Not s.diocesanBishopReducesChurchToNonSordidProfaneUse) :
    Not (GraveCauseChurchReductionByCanon1222p2 s) := by
  intro h
  exact missing (h condition)

theorem canon1223_missing_oratory_license_blocks_oratory
    (s : SacredPlaceDiscipline)
    (missing : Not s.ordinaryLicensesOratory) :
    Not (OratoryByCanon1223 s) := by
  intro h
  exact missing h.2.1

theorem canon1224p1_missing_decent_furnishing_blocks_oratory_license
    (s : SacredPlaceDiscipline)
    (missing : Not s.oratoryDecentlyFurnished) :
    Not (OratoryLicenseByCanon1224p1 s) := by
  intro h
  exact missing h.2

theorem canon1224p2_profane_oratory_use_without_authorization_fails
    (s : SacredPlaceDiscipline)
    (converted : s.oratoryConvertedToProfaneUse)
    (missing : Not s.ordinaryAuthorizesProfaneOratoryUse) :
    Not (OratoryProfaneUseByCanon1224p2 s) := by
  intro h
  exact missing (h converted)

theorem canon1225_excluded_oratory_celebration_fails
    (s : SacredPlaceDiscipline)
    (excluded : s.lawOrOrdinaryOrLiturgicalNormExcludesCelebration) :
    Not (OratoryCelebrationsByCanon1225 s) := by
  intro h
  exact h.2 excluded

theorem canon1226_private_chapel_without_ordinary_license_fails
    (s : SacredPlaceDiscipline)
    (missing : Not s.privateChapelHasLocalOrdinaryLicense) :
    Not (PrivateChapelByCanon1226 s) := by
  intro h
  exact missing h.2

theorem canon1227_missing_bishop_chapel_rights_blocks_oratory_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.bishopPrivateChapelHasOratoryRights) :
    Not (BishopChapelByCanon1227 s) := missing

theorem canon1228_private_chapel_mass_without_permission_fails
    (s : SacredPlaceDiscipline)
    (mass : s.massOrLiturgyInPrivateChapel)
    (missing : Not (s.bishopPrivateChapelHasOratoryRights \/
      s.localOrdinaryLicensesPrivateChapelCelebration)) :
    Not (PrivateChapelCelebrationByCanon1228 s) := by
  intro h
  exact missing (h mass)

theorem canon1229_domestic_chapel_use_blocks_private_chapel_rule
    (s : SacredPlaceDiscipline)
    (domestic : Not s.chapelFreeOfDomesticUses) :
    Not (PrivateChapelUseByCanon1229 s) := by
  intro h
  exact domestic h.2.2

theorem canon1230_missing_sanctuary_approval_blocks_sanctuary
    (s : SacredPlaceDiscipline)
    (missing : Not s.localOrdinaryApprovesSanctuary) :
    Not (SanctuaryByCanon1230 s) := by
  intro h
  exact missing h.2

theorem canon1231_missing_higher_sanctuary_approval_blocks_level
    (s : SacredPlaceDiscipline)
    (missingNational : Not s.conferenceApprovesNationalSanctuary)
    (missingInternational : Not s.holySeeApprovesInternationalSanctuary) :
    Not (SanctuaryLevelByCanon1231 s) := by
  intro h
  rcases h with national | international
  · exact missingNational national
  · exact missingInternational international

theorem canon1232p1_missing_statutory_approval_blocks_sanctuary
    (s : SacredPlaceDiscipline)
    (missing : Not s.diocesanOrdinaryApprovesDiocesanSanctuaryStatutes) :
    Not (SanctuaryStatutesAuthorityByCanon1232p1 s) := by
  intro h
  exact missing h.1

theorem canon1232p2_missing_sanctuary_statute_content_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.sanctuaryStatutesSetPurposeRectorAuthorityAndGoods) :
    Not (SanctuaryStatutesContentByCanon1232p2 s) := missing

theorem canon1233_missing_suitable_sanctuary_privileges_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.sanctuaryPrivilegesSuitCircumstancesPilgrimsAndFaithful) :
    Not (SanctuaryPrivilegesByCanon1233 s) := missing

theorem canon1234p1_missing_sanctuary_ministry_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.sanctuaryProvidesWordSacramentsAndApprovedPopularPiety) :
    Not (SanctuaryMinistryByCanon1234p1 s) := missing

theorem canon1234p2_unsafe_votive_display_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.votiveArtAndPietyDisplaysSafely) :
    Not (SanctuaryVotivesByCanon1234p2 s) := missing

theorem canon1235p1_fixed_or_mobile_altar_without_required_condition_fails
    (s : SacredPlaceDiscipline)
    (fixed : s.altarIsFixed)
    (missing : Not s.fixedAltarAttachedToFloorAndImmovable) :
    Not (AltarTypeByCanon1235p1 s) := by
  intro h
  exact missing (h.1 fixed)

theorem canon1235p2_missing_altar_location_rule_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.otherWorshipPlaceHasFixedOrMobileAltar) :
    Not (AltarLocationsByCanon1235p2 s) := by
  intro h
  exact missing h.2

theorem canon1236p1_missing_dignified_fixed_altar_material_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.fixedAltarTableStoneOrOtherDignifiedSolidMaterial) :
    Not (FixedAltarMaterialsByCanon1236p1 s) := by
  intro h
  exact missing h.1

theorem canon1236p2_missing_solid_mobile_altar_material_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.mobileAltarSolidAndLiturgicallySuitable) :
    Not (MobileAltarMaterialByCanon1236p2 s) := missing

theorem canon1237p1_missing_altar_dedication_or_blessing_blocks_rite
    (s : SacredPlaceDiscipline)
    (missing : Not s.mobileAltarDedicatedOrBlessedByApprovedRite) :
    Not (AltarRiteByCanon1237p1 s) := by
  intro h
  exact missing h.2

theorem canon1237p2_missing_relic_preservation_blocks_fixed_altar_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.relicsOfMartyrsOrSaintsPreservedUnderFixedAltar) :
    Not (RelicsUnderFixedAltarByCanon1237p2 s) := missing

theorem canon1238p1_missing_altar_status_loss_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.altarLosesDedicationUnderCanon1212) :
    Not (AltarDedicationLossByCanon1238p1 s) := missing

theorem canon1238p2_profane_reduction_without_altar_retention_fails
    (s : SacredPlaceDiscipline)
    (reduced : s.churchReducedToProfaneUse)
    (missing : Not s.altarKeepsDedicationWhenChurchProfaned) :
    Not (ProfanedChurchAltarStatusByCanon1238p2 s) := by
  intro h
  exact missing (h reduced)

theorem canon1239p1_profane_altar_use_blocks_divine_worship_reservation
    (s : SacredPlaceDiscipline)
    (profane : s.profaneAltarUseOccurs) :
    Not (AltarUseByCanon1239p1 s) := by
  intro h
  exact h.2 profane

theorem canon1239p2_mass_on_burial_altar_blocks_celebration
    (s : SacredPlaceDiscipline)
    (burial : s.corpseBuriedUnderAltar)
    (mass : s.massCelebratedOnAltar) :
    Not (AltarBurialByCanon1239p2 s) := by
  intro h
  exact (h burial) mass

theorem canon1240p1_missing_cemetery_or_blessed_space_blocks_provision
    (s : SacredPlaceDiscipline)
    (missing : Not (s.properChurchCemeteryAvailable \/ s.churchCemeteryOrBlessedCivilSpaceAvailable)) :
    Not (CemeteryProvisionByCanon1240p1 s) := missing

theorem canon1240p2_missing_individual_grave_blessing_blocks_route
    (s : SacredPlaceDiscipline)
    (missing : Not s.eachGraveIndividuallyBlessedWhenNoCemetery) :
    Not (GraveBlessingByCanon1240p2 s) := missing

theorem canon1241_missing_cemetery_ownership_route_blocks_rule
    (s : SacredPlaceDiscipline)
    (missing : Not (s.parishOrReligiousInstituteOwnsCemetery \/
      (s.juridicPersonOrFamilyHasSpecialCemetery /\ s.ordinaryJudgesSpecialCemeteryShouldBeBlessed))) :
    Not (CemeteryOwnershipByCanon1241 s) := missing

theorem canon1242_church_burial_without_eligible_deceased_fails
    (s : SacredPlaceDiscipline)
    (burial : s.corpseBuriedInsideChurch)
    (missing : Not (s.deceasedIsRomanPontiffOrCardinalOrDiocesanBishop /\
      s.diocesanBishopBuriedInOwnChurch)) :
    Not (ChurchBurialByCanon1242 s) := by
  intro h
  exact missing (h burial)

theorem canon1243_missing_particular_cemetery_discipline_blocks_rule
    (s : SacredPlaceDiscipline)
    (missing : Not s.cemeteryDisciplineSetByParticularLaw) :
    Not (CemeteryDisciplineByCanon1243 s) := missing

theorem canon1244p1_missing_supreme_authority_blocks_universal_day
    (t : SacredTimeDiscipline)
    (missing : Not t.supremeAuthoritySetsOrTransfersUniversalFeastOrPenanceDay) :
    Not (UniversalDaysAuthorityByCanon1244p1 t) := missing

theorem canon1244p2_missing_diocesan_act_blocks_local_day
    (t : SacredTimeDiscipline)
    (missing : Not t.diocesanBishopDesignatesLocalDayByAct) :
    Not (LocalDaysByCanon1244p2 t) := missing

theorem canon1245_missing_dispensation_prescripts_blocks_local_day_route
    (t : SacredTimeDiscipline)
    (missing : Not t.diocesanPrescriptsObservedForDispensation) :
    Not (LocalDayDispensationByCanon1245 t) := by
  intro h
  exact missing h.2.1

theorem canon1246p1_missing_sunday_mass_obligation_blocks_feast_obligation
    (t : SacredTimeDiscipline)
    (missing : Not t.sundayMassObligationObserved) :
    Not (UniversalFeastObligationByCanon1246p1 t) := by
  intro h
  exact missing h.1

theorem canon1246p2_feast_transfer_without_apostolic_approval_fails
    (t : SacredTimeDiscipline)
    (transfer : t.conferenceTransfersOrAbolishesFeast)
    (missing : Not t.apostolicApprovalForConferenceFeastChange) :
    Not (ConferenceFeastTransferByCanon1246p2 t) := by
  intro h
  exact missing (h transfer)

theorem canon1247_interfering_work_blocks_sunday_rest
    (t : SacredTimeDiscipline)
    (interference : t.workOrBusinessInterferesWithWorshipOrRest) :
    Not (SundayRestByCanon1247 t) := by
  intro h
  exact h.2.2 interference

theorem canon1248p1_missing_mass_attendance_blocks_obligation
    (t : SacredTimeDiscipline)
    (missing : Not t.catholicRiteMassAttendedOnFeastOrPriorEvening) :
    Not (MassObligationFulfillmentByCanon1248p1 t) := missing

theorem canon1248p2_missing_alternative_prayer_route_blocks_exception
    (t : SacredTimeDiscipline)
    (cause : t.sacredMinisterUnavailableOrGraveCause)
    (missing : Not (t.wordLiturgyOrPersonalFamilyPrayerObserved /\
      t.bishopNormsForWordLiturgyObserved)) :
    Not (NoMassAlternativeByCanon1248p2 t) := by
  intro h
  exact missing (h cause)

theorem canon1249_missing_penitential_prayer_or_charity_blocks_duty
    (t : SacredTimeDiscipline)
    (missing : Not t.prayerPietyCharitySelfDenialAndDutiesObserved) :
    Not (PenitentialDutyByCanon1249 t) := by
  intro h
  exact missing h.2.2

theorem canon1250_missing_penitential_calendar_blocks_rule
    (t : SacredTimeDiscipline)
    (missing : Not t.fridaysOfYearAndLentArePenitentialTimes) :
    Not (PenitentialCalendarByCanon1250 t) := missing

theorem canon1251_missing_fast_or_abstinence_observance_blocks_rule
    (t : SacredTimeDiscipline)
    (missing : Not (t.fridayAbstinenceOrConferenceSubstituteObserved \/
      t.solemnityCoincidesWithFriday)) :
    Not (AbstinenceAndFastByCanon1251 t) := by
  intro h
  exact missing h.1

theorem canon1252_abstinence_age_without_subject_status_fails
    (t : SacredTimeDiscipline)
    (age : t.personAge >= 14)
    (missing : Not t.personSubjectToAbstinenceLaw) :
    Not (AbstinenceAgeByCanon1252 t) := by
  intro h
  exact missing (h age)

theorem canon1252_fasting_age_without_subject_status_fails
    (t : SacredTimeDiscipline)
    (age : t.personAge >= 18 /\ t.personAge < 60)
    (missing : Not t.personSubjectToFastingLaw) :
    Not (FastingAgeByCanon1252 t) := by
  intro h
  exact missing (h age)

theorem canon1252_missing_youth_penitential_formation_blocks_route
    (t : SacredTimeDiscipline)
    (missing : Not t.pastorsAndParentsFormYoungInPenance) :
    Not (YoungPenanceFormationByCanon1252 t) := missing

theorem canon1253_invalid_penitential_substitution_blocks_conference_norm
    (t : SacredTimeDiscipline)
    (substitution : t.conferenceSubstitutesOtherPenanceForFastOrAbstinence)
    (missing : Not t.substituteIsCharityOrPiety) :
    Not (ConferencePenanceNormsByCanon1253 t) := by
  intro h
  exact missing (h.2 substitution)

theorem canon868p1i2_de_concordia_2016_missing_founded_hope_blocks_route
    (b : BaptismalDiscipline)
    (missing : Not (b.foundedHopeOfCatholicUpbringing \/
      (b.foundedHopeWhollyAbsent /\ b.baptismDeferredUnderParticularLaw))) :
    Not (InfantBaptismHopeByCanon868p1i2 b) := missing

theorem canon868p3_de_concordia_2016_missing_petition_blocks_route
    (b : BaptismalDiscipline)
    (missing : Not b.nonCatholicParentsPetition) :
    Not (NonCatholicInfantBaptismByCanon868p3 b) := by
  intro h
  exact missing h.1

theorem canon1009p3_omnium_in_mentem_2009_missing_mission_blocks_order
    (o : HolyOrdersDiscipline)
    (missing : Not (o.bishopAndPresbyterActInPersonaChristi /\
      o.deaconServesWordLiturgyAndCharity)) :
    Not (MinisterialMissionByCanon1009p3 o) := missing

theorem canon1111p1_de_concordia_2016_missing_territorial_delegation_blocks_route
    (f : MarriageFormDiscipline)
    (missing : Not f.delegationWithinTerritory) :
    Not (DelegatedAssistantByCanon1111p1 f) := by
  intro h
  exact missing h.2.2

theorem canon1112p1_de_concordia_2016_missing_holy_see_license_blocks_lay_route
    (f : MarriageFormDiscipline)
    (missing : Not f.holySeeLicenseForLayDelegation) :
    Not (LayAssistantDelegationByCanon1112p1 f) := by
  intro h
  exact missing h.2.2

theorem canon1117_omnium_in_mentem_2009_missing_registered_form_blocks_route
    (f : MarriageFormDiscipline)
    (party : f.marriageHasCatholicBaptizedOrReceivedParty)
    (missing : Not f.canonicalFormRequirementAppliesInRegisteredAmendedVersion) :
    Not (CanonicalFormByCanon1117RegisteredVersion f) := by
  intro h
  exact missing (h party)

theorem canon1095_any_canonically_assessed_capacity_defect_blocks_contract
    (m : MarriagePreparation)
    (defect : IncapacityByCanon1095 m) :
    Not (MarriageCapacityByCanon1095 m) := by
  intro capable
  exact capable defect

theorem canon1095p1_lack_of_reason_blocks_marriage_capacity
    (m : MarriagePreparation)
    (h : Not m.sufficientUseOfReason) :
    Not (MarriageCapacityByCanon1095 m) := by
  exact canon1095_any_canonically_assessed_capacity_defect_blocks_contract m (Or.inl h)

theorem canon1095p2_grave_discretion_defect_blocks_marriage_capacity
    (m : MarriagePreparation)
    (h : m.graveDefectOfDiscretionOfJudgment) :
    Not (MarriageCapacityByCanon1095 m) := by
  exact canon1095_any_canonically_assessed_capacity_defect_blocks_contract m (Or.inr (Or.inl h))

theorem canon1095p3_psychic_inability_to_assume_obligations_blocks_capacity
    (m : MarriagePreparation)
    (h : m.cannotAssumeEssentialMarriageObligations) :
    Not (MarriageCapacityByCanon1095 m) := by
  exact canon1095_any_canonically_assessed_capacity_defect_blocks_contract m (Or.inr (Or.inr h))

theorem canon1096p1_missing_marriage_nature_knowledge_blocks_consent
    (m : MarriagePreparation)
    (missing : Not m.knowsMarriageIsPermanentPartnership) :
    Not (MinimumMarriageKnowledgeByCanon1096p1 m) := by
  intro h
  exact missing h.1

theorem canon1096p2_postpubertal_ignorance_cannot_be_presumed
    (m : MarriagePreparation)
    (afterPuberty : m.afterPuberty)
    (ignorant : m.ignoranceOfMarriageNature)
    (rule : IgnoranceAfterPubertyByCanon1096p2 m) : False := by
  exact (rule afterPuberty) ignorant

theorem canon1097p1_error_about_person_requires_invalidity_consequence
    (m : MarriagePreparation)
    (error : m.errorAboutPerson)
    (notInvalid : Not m.marriageInvalid) :
    Not (ErrorAboutPersonByCanon1097p1 m) := by
  intro rule
  exact notInvalid (rule error)

theorem canon1097p2_quality_error_without_direct_intention_does_not_invalidate
    (m : MarriagePreparation)
    (error : m.errorAboutQuality)
    (notDirect : Not m.qualityDirectlyAndPrincipallyIntended)
    (invalid : m.marriageInvalid) :
    Not (ErrorAboutQualityByCanon1097p2 m) := by
  intro rule
  exact (rule (And.intro error notDirect)) invalid

theorem canon1098_dolus_quality_deception_requires_invalidity
    (m : MarriagePreparation)
    (deceived : m.deceivedByDolusToObtainConsent)
    (quality : m.otherPartyQualityGravelyPerturbsConjugalLife)
    (notInvalid : Not m.marriageInvalid) :
    Not (DolusByCanon1098 m) := by
  intro rule
  exact notInvalid (rule (And.intro deceived quality))

theorem canon1099_nonwill_determining_error_does_not_vitiate_consent
    (m : MarriagePreparation)
    (error : m.errorAboutUnityIndissolubilityOrSacramentalDignity)
    (notDetermining : Not m.errorDeterminesWill)
    (vitiated : m.consentVitiated) :
    Not (EssentialPropertyErrorByCanon1099 m) := by
  intro rule
  exact (rule (And.intro error notDetermining)) vitiated

theorem canon1100_nullity_knowledge_does_not_automatically_exclude_consent
    (m : MarriagePreparation)
    (knowledge : m.knowledgeOrOpinionOfNullity)
    (excluded : m.consentExcludedByNullityKnowledge) :
    Not (NullityKnowledgeByCanon1100 m) := by
  intro rule
  exact (rule knowledge) excluded

theorem canon1101p1_words_without_conforming_internal_consent_fails_presumption
    (m : MarriagePreparation)
    (words : m.wordsOrSignsUsedAtCelebration)
    (missing : Not m.internalConsentConformsToWordsOrSigns) :
    Not (InternalConsentPresumptionByCanon1101p1 m) := by
  intro rule
  exact missing (rule words)

theorem canon1101p2_positive_exclusion_requires_invalidity_consequence
    (m : MarriagePreparation)
    (excluded : m.positivelyExcludesMarriage \/
      m.positivelyExcludesEssentialElement \/ m.positivelyExcludesEssentialProperty)
    (notInvalid : Not m.marriageInvalid) :
    Not (PositiveExclusionByCanon1101p2 m) := by
  intro rule
  exact notInvalid (rule excluded)

theorem canon1102p1_future_condition_cannot_support_valid_marriage
    (m : MarriagePreparation)
    (future : m.futureConditionAttached)
    (notInvalid : Not m.marriageInvalid) :
    Not (FutureConditionByCanon1102p1 m) := by
  intro rule
  exact notInvalid (rule future)

theorem canon1102p2_existing_condition_requires_validity_route
    (m : MarriagePreparation)
    (condition : m.pastOrPresentConditionAttached)
    (conditionExists : m.conditionSubjectExists)
    (notValid : Not m.marriageValid) :
    Not (PastOrPresentConditionByCanon1102p2 m) := by
  intro rule
  exact notValid ((rule condition).1 conditionExists)

theorem canon1102p3_condition_without_written_permission_is_not_licit
    (m : MarriagePreparation)
    (condition : m.pastOrPresentConditionAttached)
    (missing : Not m.writtenOrdinaryPermissionForCondition) :
    Not (ConditionLiceityByCanon1102p3 m) := by
  intro rule
  exact missing (rule condition)

theorem canon1103_external_force_compelling_marriage_requires_invalidity
    (m : MarriagePreparation)
    (force : m.externalForceOrGraveFear)
    (compelled : m.compelledToChooseMarriageToEscape)
    (notInvalid : Not m.marriageInvalid) :
    Not (ForceOrFearByCanon1103 m) := by
  intro rule
  exact notInvalid (rule (And.intro force compelled))

theorem canon1104p1_missing_joint_presence_blocks_valid_form
    (f : MarriageFormDiscipline)
    (missing : Not f.partiesPresentTogetherInPersonOrByProxy) :
    Not (PresenceByCanon1104p1 f) := missing

theorem canon1104p2_missing_words_or_equivalent_signs_blocks_expression
    (f : MarriageFormDiscipline)
    (case : (Not f.cannotSpeak /\ Not f.consentExpressedInWords) \/
      (f.cannotSpeak /\ Not f.consentExpressedByEquivalentSigns)) :
    Not (ConsentExpressionByCanon1104p2 f) := by
  intro rule
  rcases case with speaking | unable
  · exact speaking.2 (rule.1 speaking.1)
  · exact unable.2 (rule.2 unable.1)

theorem canon1105p1_proxy_without_special_personal_mandate_fails
    (f : MarriageFormDiscipline)
    (missing : Not f.specialMandateForSpecificPerson) :
    Not (ProxyMandateByCanon1105p1 f) := by
  intro rule
  exact missing rule.1

theorem canon1105p2_proxy_mandate_without_required_signature_route_fails
    (f : MarriageFormDiscipline)
    (missing : Not f.mandateSignedByMandator) :
    Not (ProxyMandateFormByCanon1105p2 f) := by
  intro rule
  exact missing rule.1

theorem canon1105p3_unwritten_mandator_without_extra_witness_fails
    (f : MarriageFormDiscipline)
    (cannotWrite : f.mandatorCannotWrite)
    (missing : Not (f.incapacityNotedInMandate /\ f.additionalWitnessSignsMandate)) :
    Not (ProxyMandateWritingIncapacityByCanon1105p3 f) := by
  intro rule
  exact missing (rule cannotWrite)

theorem canon1105p4_revoked_or_ament_mandate_requires_invalidity
    (f : MarriageFormDiscipline)
    (revokedOrAment : f.mandateRevokedBeforeProxyContract \/
      f.mandatorBecameAmentBeforeProxyContract)
    (notInvalid : Not f.marriageInvalid) :
    Not (ProxyMandateRevocationByCanon1105p4 f) := by
  intro rule
  exact notInvalid (rule revokedOrAment)

theorem canon1055p1_missing_spousal_orientation_blocks_marriage_nature
    (m : MarriagePreparation)
    (missing : Not m.lifePartnershipDirectedToSpousesGood) :
    Not (MarriageConsentAndNatureByCanon1055 m) := by
  intro h
  exact missing h.2.1

theorem canon1055p2_baptized_valid_marriage_requires_sacramental_dignity
    (m : MarriagePreparation)
    (baptized : m.bothPartiesBaptized)
    (missing : Not m.validMarriageIsSacrament) :
    Not (SacramentalMarriageByCanon1055p2 m) := by
  intro h
  exact missing h.2

theorem canon1057p1_missing_legal_capacity_blocks_consent
    (m : MarriagePreparation)
    (missing : Not m.partiesLegallyCapable) :
    Not (MarriageConsentByCanon1057 m) := by
  intro h
  exact missing h.1

theorem canon1057p2_missing_mutual_irrevocable_self_gift_blocks_consent
    (m : MarriagePreparation)
    (missing : Not m.consentIsMutualIrrevocableSelfGift) :
    Not (MarriageConsentByCanon1057 m) := by
  intro h
  exact missing h.2.2.2

theorem canon1060_contrary_evidence_blocks_favor_of_marriage
    (m : MarriagePreparation)
    (contrary : m.contraryEvidenceProvesInvalidity) :
    Not (FavorOfMarriageByCanon1060 m) := by
  intro h
  exact (h.2 contrary) h.1

theorem canon1061p1_missing_ratification_route_blocks_status
    (m : MarriagePreparation)
    (notRatifiedOnly : Not m.ratifiedButUnconsummated)
    (notRatifiedConsummated : Not m.ratifiedAndConsummated) :
    Not (RatificationAndConsummationByCanon1061p1 m) := by
  intro h
  rcases h with ratifiedOnly | ratifiedConsummated
  · exact notRatifiedOnly ratifiedOnly
  · exact notRatifiedConsummated ratifiedConsummated

theorem canon1061p2_cohabitation_without_presumption_fails
    (m : MarriagePreparation)
    (cohabited : m.spousesCohabitedAfterMarriage)
    (missing : Not m.consummationPresumedUntilDisproved) :
    Not (CohabitationPresumptionByCanon1061p2 m) := by
  intro h
  exact missing (h cohabited)

theorem canon1061p3_bad_faith_or_mutual_nullity_certainty_blocks_putative_route
    (m : MarriagePreparation)
    (badFaith : Not m.onePartyActedInGoodFaithAtInvalidMarriage)
    (certain : m.bothPartiesCertainOfNullity) :
    Not (PutativeMarriageByCanon1061p3 m) := by
  intro h
  exact badFaith h.1

theorem canon1091p1_direct_kinship_has_positive_symmetric_validated_route
    (k : MarriageKinshipAssessment)
    (h : DirectConsanguinityByCanon1091p1 k) :
    Exists (fun degree =>
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree /\
      0 < degree /\
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.secondParty k.firstParty CanonLaw.BookI.Kinship.LineKind.direct degree) := by
  rcases h with ⟨degree, blood⟩
  exact ⟨degree, blood,
    CanonLaw.Stage4.KinshipEffects.validated_blood_relation_has_positive_degree
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree blood,
    CanonLaw.Stage4.KinshipEffects.validated_blood_relation_is_symmetric
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree blood⟩

theorem canon1091p2_collateral_kinship_has_positive_symmetric_bounded_route
    (k : MarriageKinshipAssessment)
    (h : CollateralConsanguinityByCanon1091p2 k) :
    Exists (fun degree =>
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree /\
      degree <= 4 /\ 0 < degree /\
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.secondParty k.firstParty CanonLaw.BookI.Kinship.LineKind.collateral degree) := by
  rcases h with ⟨degree, blood, bounded⟩
  exact ⟨degree, blood, bounded,
    CanonLaw.Stage4.KinshipEffects.validated_blood_relation_has_positive_degree
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree blood,
    CanonLaw.Stage4.KinshipEffects.validated_blood_relation_is_symmetric
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree blood⟩

/- The degree-indexed consequences retain the exact genealogical witness.
They are useful to consumers that cannot eliminate an existential degree. -/
theorem canon1091p1_identified_direct_degree_is_positive_and_symmetric
    (k : MarriageKinshipAssessment) (degree : Nat)
    (blood : CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
      k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree) :
    0 < degree ∧
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.secondParty k.firstParty CanonLaw.BookI.Kinship.LineKind.direct degree := by
  exact ⟨CanonLaw.Stage4.KinshipEffects.validated_blood_relation_has_positive_degree
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree blood,
    CanonLaw.Stage4.KinshipEffects.validated_blood_relation_is_symmetric
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.direct degree blood⟩

theorem canon1091p2_identified_collateral_degree_is_positive_symmetric_and_bounded
    (k : MarriageKinshipAssessment) (degree : Nat)
    (blood : CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
      k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree)
    (bounded : degree ≤ 4) :
    0 < degree ∧ degree ≤ 4 ∧
      CanonLaw.Stage4.KinshipEffects.BloodRelatedAtDegree k.genealogy
        k.secondParty k.firstParty CanonLaw.BookI.Kinship.LineKind.collateral degree := by
  exact ⟨CanonLaw.Stage4.KinshipEffects.validated_blood_relation_has_positive_degree
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree blood,
    bounded,
    CanonLaw.Stage4.KinshipEffects.validated_blood_relation_is_symmetric
      k.genealogy k.firstParty k.secondParty CanonLaw.BookI.Kinship.LineKind.collateral degree blood⟩

theorem canon1092_missing_valid_marriage_affinity_route_blocks_direct_affinity
    (k : MarriageKinshipAssessment)
    (missing : Not k.validMarriageProducesAffinity) :
    Not (DirectAffinityByCanon1092 k) := by
  intro h
  exact missing h.2

theorem canon1093_missing_public_honesty_source_blocks_impediment_route
    (k : MarriageKinshipAssessment)
    (missing : Not (k.publicHonestyFromInvalidMarriageAndCommonLife \/
      k.publicOrNotoriousConcubinage)) :
    Not (PublicHonestyByCanon1093 k) := by
  intro h
  exact missing h.1

theorem canon1094_missing_legal_adoption_relation_blocks_impediment_route
    (k : MarriageKinshipAssessment)
    (missing : Not k.legalAdoptionDirectOrSecondCollateralRelation) :
    Not (AdoptionKinshipByCanon1094 k) := by
  intro h
  exact missing h

theorem canon1091p3_repeated_consanguinity_cause_is_not_multiplied
    (k : MarriageKinshipAssessment)
    (repeated : k.repeatedSameConsanguinityCause)
    (notMultiplied : Not k.consanguinityImpedimentNotMultiplied) :
    Not (ConsanguinityCountByCanon1091p3 k) := by
  intro rule
  exact notMultiplied (rule repeated)

theorem canon1091p4_consanguinity_doubt_blocks_permission
    (k : MarriageKinshipAssessment)
    (doubt : k.doubtDirectBloodRelation \/ k.doubtSecondDegreeCollateralRelation)
    (permitted : k.marriagePermittedDespiteConsanguinityDoubt) :
    Not (ConsanguinityDoubtByCanon1091p4 k) := by
  intro rule
  exact (rule doubt) permitted

theorem canon1078p2_missing_both_reserved_impediment_routes_fails
    (m : MarriageImpedimentDispensationCase)
    (missingOrderOrVow : Not (ReservedImpedimentByCanon1078p2i1 m))
    (missingCrime : Not (ReservedImpedimentByCanon1078p2i2 m)) :
    Not (ReservedMarriageImpedimentsByCanon1078p2 m) :=
  fun h => h.elim missingOrderOrVow missingCrime

theorem canon1080p1_qualified_prepared_danger_case_has_emergency_faculty
    (m : ImmediateMarriageDispensationCase) (h : ImmediateMarriageDispensationByCanon1080p1 m)
    (qualified : m.impedimentDiscoveredWhenAllPreparedForWedding ∧ m.delayRisksProbableGraveEvil ∧
      m.cannotObtainDispensationFromCompetentAuthorityInTime ∧
      CompetentActorByCanon1080 m ∧ DispensableImpedimentByCanon1080 m) :
    m.immediateMarriageDispensationFacultyUnderCanon1080p1 :=
  h.mpr qualified

theorem canon1080p2_convalidation_danger_without_emergency_power_fails
    (m : ImmediateMarriageDispensationCase)
    (qualified : m.delayRisksProbableGraveEvil ∧ NoTimelyCompetentRecourseByCanon1080p2 m ∧
      CompetentActorByCanon1080 m ∧ DispensableImpedimentByCanon1080 m)
    (missing : Not m.convalidationDispensationFacultyUnderCanon1080p2) :
    Not (MarriageConvalidationDispensationByCanon1080p2 m) :=
  fun h => missing (h.mpr qualified)

theorem canon1084p1_antecedent_perpetual_impotence_requires_invalidity
    (m : MarriageImpotenceCase)
    (impotence : QualifiedDirimentImpotenceByCanon1084p1 m)
    (notInvalid : Not m.marriageInvalidDueToThisImpotence) :
    Not (ImpotenceByCanon1084p1 m) :=
  fun h => notInvalid (h impotence)

theorem canon1084p2_doubtful_impotence_does_not_support_impediment_or_nullity
    (m : MarriageImpotenceCase)
    (doubt : (m.impotenceImpedimentDoubtOfLaw ∨ m.impotenceImpedimentDoubtOfFact) ∧ m.suchDoubtStillPersists)
    (impeded : m.marriageMayBeImpededOnGroundOfThisDoubtAlone) :
    Not (DoubtfulImpotenceByCanon1084p2 m) :=
  fun h => (h doubt).1 impeded

theorem canon1084p3_sterility_does_not_prohibit_or_invalidate
    (m : MarriageSterilityCase) (sterile : m.sterility)
    (prohibited : m.sterilityInItselfProhibitsMarriage) :
    Not (SterilityByCanon1084p3 m) :=
  fun h => (h sterile).1 prohibited

theorem canon1085p1_prior_marriage_bond_requires_invalidity_of_attempt
    (m : MarriagePreparation)
    (bond : m.priorMarriageBond)
    (notInvalid : Not m.marriageInvalid) :
    Not (PriorBondByCanon1085p1 m) := by
  intro h
  exact notInvalid (h bond)

theorem canon1085p2_unestablished_prior_nullity_blocks_new_valid_marriage
    (m : MarriagePreparation)
    (notCertain : Not m.priorMarriageNullityOrDissolutionCertain)
    (valid : m.marriageValid) :
    Not (UnestablishedPriorBondByCanon1085p2 m) := by
  intro h
  exact (h notCertain) valid

theorem canon1086p1_disparity_of_cult_requires_invalidity_consequence
    (m : MarriagePreparation)
    (case : m.onePartyCatholicOrReceived /\ m.otherPartyUnbaptized)
    (notInvalid : Not m.marriageInvalid) :
    Not (DisparityOfCultByCanon1086p1 m) := by
  intro h
  exact notInvalid (h case)

theorem canon1086p2_dispensation_without_conditions_fails
    (m : MarriagePreparation)
    (dispensed : m.disparityDispensationGranted)
    (missing : Not m.disparityDispensationConditionsFulfilled) :
    Not (DisparityOfCultDispensationByCanon1086p2 m) := by
  intro h
  exact missing (h dispensed)

theorem canon1086p3_baptism_doubt_preserves_favor_until_certainty
    (m : MarriagePreparation)
    (doubt : m.baptismCommonlyHeldOrDoubtful)
    (certain : m.certainOneBaptizedOtherNot) :
    Not (DisparityOfCultDoubtByCanon1086p3 m) := by
  intro h
  exact (h doubt) certain

theorem canon1087_sacred_order_impediment_requires_invalidity
    (m : MarriagePreparation)
    (order : m.sacredOrderMarriageImpediment)
    (notInvalid : Not m.marriageInvalid) :
    Not (SacredOrderMarriageAttemptByCanon1087 m) := by
  intro h
  exact notInvalid (h order)

theorem canon1088_public_perpetual_vow_impediment_requires_invalidity
    (m : MarriagePreparation)
    (vow : m.publicPerpetualVowChastityImpediment)
    (notInvalid : Not m.marriageInvalid) :
    Not (PerpetualVowMarriageAttemptByCanon1088 m) := by
  intro h
  exact notInvalid (h vow)

theorem canon1089_abduction_without_free_choice_blocks_marriage
    (m : MarriagePreparation)
    (abducted : m.womanAbductedOrDetainedForMarriage)
    (notFree : Not m.womanChoosesFreelyAfterSafeSeparation) :
    Not (AbductionMarriageByCanon1089 m) := by
  intro h
  exact notFree (h abducted)

theorem canon1090p1_spouse_killing_for_marriage_requires_invalidity
    (m : MarriagePreparation)
    (killing : m.causedSpouseDeathToMarrySpecificPerson)
    (notInvalid : Not m.marriageInvalid) :
    Not (SpouseKillingMarriageByCanon1090p1 m) := by
  intro h
  exact notInvalid (h killing)

theorem canon1090p2_mutual_spouse_killing_requires_invalidity
    (m : MarriagePreparation)
    (cooperation : m.mutuallyCooperatedInSpouseDeath)
    (notInvalid : Not m.marriageInvalid) :
    Not (MutualSpouseKillingMarriageByCanon1090p2 m) := by
  intro h
  exact notInvalid (h cooperation)

theorem canon1107_consent_persists_until_revocation_is_established
    (m : MarriagePreparation)
    (given : m.consentGiven)
    (defect : m.impedimentOrFormDefect)
    (notRevoked : Not m.consentRevoked)
    (missing : Not m.consentPresumedPersistent) :
    Not (ConsentPersistenceByCanon1107 m) := by
  intro h
  exact missing (h (And.intro given defect) notRevoked)

theorem canon1040_any_listed_impediment_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (impediment : AnyReceptionImpedimentByCanon1040 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  intro permitted
  exact permitted impediment

theorem canon1041_irregularity_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (irregularity : ReceptionIrregularityByCanon1041 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  intro permitted
  exact permitted (Or.inr (Or.inl irregularity))

theorem canon1041p1_psychic_unfitness_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : IrregularityByCanon1041p1 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1041_irregularity_blocks_orders_reception i (Or.inl h)

theorem canon1041p2_apostasy_heresy_or_schism_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : IrregularityByCanon1041p2 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1041_irregularity_blocks_orders_reception i (Or.inr (Or.inl h))

theorem canon1041p3_attempted_marriage_impediment_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : IrregularityByCanon1041p3 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1041_irregularity_blocks_orders_reception i (Or.inr (Or.inr (Or.inl h)))

theorem canon1041p4_homicide_or_abortion_irregularity_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : IrregularityByCanon1041p4 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1041_irregularity_blocks_orders_reception i
    (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem canon1041p5_mutilation_or_suicide_attempt_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : IrregularityByCanon1041p5 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1041_irregularity_blocks_orders_reception i
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem canon1041p6_reserved_order_act_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : IrregularityByCanon1041p6 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1041_irregularity_blocks_orders_reception i
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem canon1042_simple_impediment_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (impediment : ReceptionImpedimentByCanon1042 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  intro permitted
  exact permitted (Or.inr (Or.inr impediment))

theorem canon1042p1_married_man_without_permanent_deacon_route_is_impeded
    (i : OrdersImpedimentAssessment)
    (h : SimpleImpedimentByCanon1042p1 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1042_simple_impediment_blocks_orders_reception i (Or.inl h)

theorem canon1042p2_forbidden_accountable_office_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : SimpleImpedimentByCanon1042p2 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1042_simple_impediment_blocks_orders_reception i (Or.inr (Or.inl h))

theorem canon1042p3_unproven_neophyte_blocks_orders_reception
    (i : OrdersImpedimentAssessment)
    (h : SimpleImpedimentByCanon1042p3 i) :
    Not (CanReceiveOrdersByCanon1040 i) := by
  exact canon1042_simple_impediment_blocks_orders_reception i (Or.inr (Or.inr h))

theorem canon1043_known_unrevealed_impediment_violates_disclosure_duty
    (i : OrdersImpedimentAssessment)
    (known : i.knowsImpediment)
    (before : i.revelationBeforeOrdination)
    (missing : Not i.revealedToOrdinaryOrPastor) :
    Not (RevealImpedimentDutyByCanon1043 i) := by
  intro duty
  exact missing (duty (And.intro known before))

theorem canon1044_exercise_irregularity_or_impediment_blocks_orders_exercise
    (i : OrdersImpedimentAssessment)
    (blocked : ExerciseIrregularityByCanon1044p1 i \/
      ExerciseImpedimentByCanon1044p2 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  intro permitted
  exact permitted blocked

theorem canon1044p1_received_orders_while_irregular_blocks_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseIrregularityByCanon1044p1 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044_exercise_irregularity_or_impediment_blocks_orders_exercise i
    (Or.inl h)

theorem canon1044p1i1_illicit_orders_while_irregular_blocks_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseIrregularityByCanon1044p1i1 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044p1_received_orders_while_irregular_blocks_exercise i (Or.inl h)

theorem canon1044p1i2_public_delict_blocks_orders_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseIrregularityByCanon1044p1i2 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044p1_received_orders_while_irregular_blocks_exercise i (Or.inr (Or.inl h))

theorem canon1044p1i3_other_listed_delict_blocks_orders_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseIrregularityByCanon1044p1i3 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044p1_received_orders_while_irregular_blocks_exercise i (Or.inr (Or.inr h))

theorem canon1044p2_received_orders_while_impeded_blocks_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseImpedimentByCanon1044p2 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044_exercise_irregularity_or_impediment_blocks_orders_exercise i
    (Or.inr h)

theorem canon1044p2i1_illicit_orders_while_simple_impediment_blocks_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseImpedimentByCanon1044p2i1 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044p2_received_orders_while_impeded_blocks_exercise i (Or.inl h)

theorem canon1044p2i2_psychic_illness_without_ordinary_permission_blocks_exercise
    (i : OrdersImpedimentAssessment)
    (h : ExerciseImpedimentByCanon1044p2i2 i) :
    Not (CanExerciseReceivedOrdersByCanon1044 i) := by
  exact canon1044p2_received_orders_while_impeded_blocks_exercise i (Or.inr h)

theorem canon1045_ignorance_does_not_exempt_from_orders_impediment
    (i : OrdersImpedimentAssessment)
    (ignorant : i.ignorantOfIrregularityOrImpediment)
    (exempted : i.ignoranceExemptsFromIt) :
    Not (IgnoranceRuleByCanon1045 i) := by
  intro rule
  exact (rule ignorant) exempted

theorem canon1046_different_causes_require_multiplication
    (i : OrdersImpedimentAssessment)
    (different : i.differentCauses)
    (notMultiplied : Not i.irregularitiesMultiplied)
    : Not (MultiplicityRuleByCanon1046 i) := by
  intro rule
  exact notMultiplied (rule.1 different)

theorem canon1046_repeated_nonexception_does_not_multiply
    (i : OrdersImpedimentAssessment)
    (repeated : i.repeatedSameCause)
    (notException : Not i.homicideOrAbortionException)
    (multiplied : i.irregularitiesMultiplied) :
    Not (MultiplicityRuleByCanon1046 i) := by
  intro rule
  exact (rule.2 (And.intro repeated notException)) multiplied

theorem canon1047p1_judicial_fact_reserves_irregularity_dispensation
    (i : OrdersImpedimentAssessment)
    (fact : i.factBroughtToJudicialForum)
    (missing : Not i.allIrregularitiesDispensationReservedToApostolicSee) :
    Not (JudicialReservationByCanon1047p1 i) := by
  intro rule
  exact missing (rule fact)

theorem canon1047p2_reserved_reception_case_requires_apostolic_see
    (i : OrdersImpedimentAssessment)
    (case : i.publicDelict1041n2OrN3 \/ i.anyDelict1041n4 \/ i.impediment1042n1)
    (missing : Not i.allIrregularitiesDispensationReservedToApostolicSee) :
    Not (ReceptionReservationByCanon1047p2 i) := by
  intro rule
  exact missing (rule case)

theorem canon1047p2i1_public_delict_reservation_requires_apostolic_see
    (i : OrdersImpedimentAssessment)
    (h : i.publicDelict1041n2OrN3)
    (missing : Not i.allIrregularitiesDispensationReservedToApostolicSee) :
    Not (ReceptionReservationByCanon1047p2 i) := by
  exact canon1047p2_reserved_reception_case_requires_apostolic_see i
    (Or.inl h) missing

theorem canon1047p2i2_n4_or_n1_reservation_requires_apostolic_see
    (i : OrdersImpedimentAssessment)
    (h : i.anyDelict1041n4 \/ i.impediment1042n1)
    (missing : Not i.allIrregularitiesDispensationReservedToApostolicSee) :
    Not (ReceptionReservationByCanon1047p2 i) := by
  exact canon1047p2_reserved_reception_case_requires_apostolic_see i
    (Or.inr h) missing

theorem canon1047p3_exercise_case_reservation_requires_apostolic_see
    (i : OrdersImpedimentAssessment)
    (case : i.publicDelict1041n3InExercise \/ i.occultDelict1041n4InExercise)
    (missing : Not i.allIrregularitiesDispensationReservedToApostolicSee) :
    Not (ExerciseReservationByCanon1047p3 i) := by
  intro rule
  exact missing (rule case)

theorem canon1047p4_nonreserved_case_preserves_ordinary_dispensation_route
    (i : OrdersImpedimentAssessment)
    (notReserved : Not i.allIrregularitiesDispensationReservedToApostolicSee)
    (missing : Not i.ordinaryCanDispenseWhenNotReserved) :
    Not (OrdinaryDispensationByCanon1047p4 i) := by
  intro rule
  exact missing (rule notReserved)

theorem canon1048_missing_urgent_occult_exception_blocks_orders_exercise
    (i : OrdersImpedimentAssessment)
    (missing : Not (i.occultUrgentCase /\ i.ordinaryOrPenitentiaryUnreachable /\
      i.qualifyingExerciseIrregularity /\ i.graveHarmOrInfamyImminent /\
      i.recourseAsSoonAsPossible /\ i.recourseThroughConfessor /\ i.nameOmitted)) :
    Not (UrgentOccultExerciseByCanon1048 i) := missing

theorem canon1049p1_incomplete_or_bad_faith_petition_blocks_general_dispensation
    (i : OrdersImpedimentAssessment)
    (missing : Not i.allIrregularitiesAndImpedimentsIndicated)
    (noGoodFaithException : Not (i.omittedInGoodFaith /\
      Not i.homicideOrAbortionException /\ Not i.factBroughtToJudicialForum)) :
    Not (GeneralDispensationPetitionByCanon1049p1 i) := by
  intro petition
  cases petition with
  | inl indicated => exact missing indicated.1
  | inr omitted => exact noGoodFaithException (And.intro omitted.1 (And.intro omitted.2.1 omitted.2.2.1))

theorem canon1049p2_homicide_or_abortion_petition_requires_delict_number
    (i : OrdersImpedimentAssessment)
    (exception : i.homicideOrAbortionException)
    (missing : Not i.numberOfHomicideOrAbortionDelictsIndicated) :
    Not (HomicideAbortionNumberByCanon1049p2 i) := by
  intro rule
  exact missing (rule exception)

theorem canon1049p3_general_reception_dispensation_covers_all_orders
    (i : OrdersImpedimentAssessment)
    (general : i.generalDispensationForReception)
    (missing : Not i.generalDispensationCoversAllOrders) :
    Not (GeneralReceptionDispensationByCanon1049p3 i) := by
  intro rule
  exact missing (rule general)

theorem canon1105p1i1_missing_specific_person_mandate_fails_proxy_route
    (f : MarriageFormDiscipline)
    (missing : Not f.specialMandateForSpecificPerson) :
    Not (ProxyMandateByCanon1105p1 f) := by
  intro rule
  exact missing rule.1

theorem canon1105p1i2_proxy_not_designated_or_not_personal_fails_proxy_route
    (f : MarriageFormDiscipline)
    (missing : Not (f.proxyDesignatedByMandator /\ f.proxyActsPersonally)) :
    Not (ProxyMandateByCanon1105p1 f) := by
  intro rule
  exact missing (And.intro rule.2.1 rule.2.2)

theorem canon1108p1_missing_competent_assistant_or_witnesses_blocks_ordinary_form
    (f : MarriageFormDiscipline)
    (missingAssistant : Not (f.assistantIsCompetentUnderCanon1108 /\ f.assistantAssistsMarriage)) :
    Not (OrdinaryMarriageFormByCanon1108p1 f) := by
  intro rule
  exact missingAssistant (And.intro rule.1 rule.2.1)

theorem canon1109_restricted_or_out_of_territory_assistant_fails_office_route
    (f : MarriageFormDiscipline)
    (missing : Not (f.assistantNotRestrictedByCanon1109 /\
      f.assistantActsByOfficeWithinTerritory /\ f.atLeastOnePartyLatinRite)) :
    Not (LocalOrdinaryOrPastorAssistanceByCanon1109 f) := by
  intro rule
  exact missing rule

theorem canon1116p1_missing_grave_inconvenience_blocks_witness_only_route
    (f : MarriageFormDiscipline)
    (missing : Not f.competentAssistantCannotBePresentOrApproached) :
    Not (WitnessOnlyMarriageByCanon1116p1 f) := by
  intro rule
  exact missing rule.1

theorem canon1116p1_missing_true_marriage_intention_blocks_witness_only_route
    (f : MarriageFormDiscipline)
    (missing : Not f.trueMarriageIntended) :
    Not (WitnessOnlyMarriageByCanon1116p1 f) := by
  intro rule
  exact missing rule.2.1

theorem canon1116p1_missing_two_witnesses_blocks_witness_only_route
    (f : MarriageFormDiscipline)
    (missing : Not f.twoWitnessesPresent) :
    Not (WitnessOnlyMarriageByCanon1116p1 f) := by
  intro rule
  exact missing rule.2.2.1

theorem canon1116p1_outside_danger_without_month_continuation_fails
    (f : MarriageFormDiscipline)
    (notDanger : Not f.dangerOfDeath)
    (notMonth : Not f.foreseeableContinuationForOneMonth) :
    Not (WitnessOnlyMarriageByCanon1116p1 f) := by
  intro rule
  rcases rule.2.2.2 with danger | month
  · exact notDanger danger
  · exact notMonth month

theorem canon1117_archive_catholic_party_without_form_route_fails
    (f : MarriageFormDiscipline)
    (catholicParty : f.marriageHasCatholicBaptizedOrReceivedParty)
    (missing : Not f.canonicalFormRequirementAppliesInArchiveVersion) :
    Not (CanonicalFormByCanon1117Archive f) := by
  intro rule
  exact missing (rule catholicParty)

theorem canon1124_baptized_mixed_communion_marriage_without_permission_fails
    (f : MarriageFollowupDiscipline)
    (pair : f.twoBaptizedPersons /\ f.onePartyCatholicOrReceived /\
      f.otherPartyNonFullCommunion)
    (missing : Not f.expressPermissionFromCompetentAuthority) :
    Not (MixedMarriagePermissionByCanon1124 f) := by
  intro rule
  exact missing (rule pair)

theorem canon1127p1_mixed_marriage_without_canon1108_form_fails
    (f : MarriageFollowupDiscipline)
    (missing : Not f.mixedMarriageUsesCanon1108Form) :
    Not (MixedMarriageFormByCanon1127p1 f) := by
  intro rule
  exact missing rule.1

theorem canon1127p1_eastern_mixed_marriage_without_sacred_minister_fails_validity_route
    (f : MarriageFollowupDiscipline)
    (eastern : f.easternRiteNonCatholicParty)
    (missing : Not f.sacredMinisterPresentForValidity) :
    Not (MixedMarriageFormByCanon1127p1 f) := by
  intro rule
  exact missing (rule.2 eastern).2.1

theorem canon1131maini1_missing_secret_investigation_fails
    (f : MarriageFollowupDiscipline)
    (missing : Not f.investigationDoneSecretly) :
    Not (SecretMarriageInvestigationByCanon1131maini1 f) := missing

theorem canon1131maini2_missing_secrecy_fails
    (f : MarriageFollowupDiscipline)
    (missing : Not f.secretMaintainedByOrdinaryAssistantWitnessesAndSpouses) :
    Not (SecretMarriageSecrecyByCanon1131maini2 f) := missing

theorem canon1086p1_omnium_in_mentem_2009_disparity_requires_invalidity
    (m : MarriagePreparation)
    (case : m.onePartyCatholicOrReceived /\ m.otherPartyUnbaptized)
    (notInvalid : Not m.marriageInvalid) :
    Not (DisparityOfCultByCanon1086p1 m) := by
  intro rule
  exact notInvalid (rule case)

theorem canon1124_omnium_in_mentem_2009_mixed_baptized_marriage_requires_permission
    (f : MarriageFollowupDiscipline)
    (pair : f.twoBaptizedPersons /\ f.onePartyCatholicOrReceived /\
      f.otherPartyNonFullCommunion)
    (missing : Not f.expressPermissionFromCompetentAuthority) :
    Not (MixedMarriagePermissionByCanon1124 f) := by
  intro rule
  exact missing (rule pair)

theorem canon1141_ratum_consummatum_without_death_cannot_be_dissolved
    (d : MarriageDissolutionDiscipline)
    (ratum : d.ratifiedAndConsummated)
    (notDeath : Not d.deathOccurred)
    (human : d.humanPowerDissolution) :
    Not (RatumConsummatumByCanon1141 d) := by
  intro rule
  rcases rule ratum with death | safe
  · exact notDeath death
  · exact safe.1 human

theorem canon1142_nonconsummated_dissolution_without_pontifical_grant_fails
    (d : MarriageDissolutionDiscipline)
    (case : d.nonConsummatedBaptizedOrMixed /\ d.justCauseForPontiffDissolution /\
      d.petitionByOneOrBothParties)
    (missing : Not d.pontiffDissolutionGranted) :
    Not (PontificalDissolutionByCanon1142 d) := by
  intro rule
  exact missing (rule case)

theorem canon1143p1_pauline_privilege_requires_departure_and_new_marriage
    (d : MarriageDissolutionDiscipline)
    (case : d.bothPartiesNonBaptized /\ d.convertedPartyReceivedBaptism /\
      d.newMarriageContracted /\ d.nonBaptizedPartyDeparts)
    (missing : Not d.paulinePrivilegeDissolvesMarriage) :
    Not (PaulinePrivilegeByCanon1143p1 d) := by
  intro rule
  exact missing (rule case)

theorem canon1143p2_just_cause_for_departure_defeats_departure_presumption
    (d : MarriageDissolutionDiscipline)
    (justCause : d.convertedPartyCausedJustDeparture) :
    Not (PaulineDepartureByCanon1143p2 d) := by
  intro rule
  exact rule.2 justCause

theorem canon1144p1_missing_one_required_interrogation_question_fails
    (d : MarriageDissolutionDiscipline)
    (interrogated : d.interrogationDone)
    (missingBaptism : Not d.questionedAboutBaptism) :
    Not (PaulineInterrogationByCanon1144p1 d) := by
  intro rule
  exact missingBaptism (rule interrogated).1

theorem canon1144p2_exception_without_permission_or_process_fails
    (d : MarriageDissolutionDiscipline)
    (done : d.interrogationDone)
    (notAfter : Not d.interrogationAfterBaptism)
    (missing : Not (d.interrogationBeforeBaptism /\ d.graveCauseForPreBaptismException /\
      d.ordinaryPermitsPreBaptismInterrogation)) :
    Not (PaulineInterrogationExceptionByCanon1144p2 d) := by
  intro rule
  rcases rule.1 done with after | before
  · exact notAfter after
  · exact missing before

theorem canon1144p2_dispensation_requires_grave_cause_process_and_a_timing_route
    (d : MarriageDissolutionDiscipline)
    (dispensed : d.ordinaryDispensesInterrogation)
    (missing : Not (d.graveCauseForPreBaptismException /\
      d.processShowsInterrogationImpossibleOrUseless /\
      (d.dispensationBeforeBaptism \/ d.dispensationAfterBaptism))) :
    Not (PaulineInterrogationExceptionByCanon1144p2 d) := by
  intro rule
  exact missing (rule.2 dispensed)

theorem canon1145p1_authority_without_response_period_or_warning_fails
    (d : MarriageDissolutionDiscipline)
    (authority : d.ordinaryOfConvertedPartyActs)
    (missing : Not (d.responsePeriodGrantedIfRequested /\ d.silenceWarnedAsNegative)) :
    Not (PaulineInterrogationAuthorityByCanon1145p1 d) := by
  intro rule
  exact missing (rule authority)

theorem canon1145p2_unobservable_form_without_private_interrogation_fails
    (d : MarriageDissolutionDiscipline)
    (unobservable : d.prescribedFormCannotBeObserved)
    (missing : Not d.privateInterrogationDone) :
    Not (PrivatePaulineInterrogationByCanon1145p2 d) := by
  intro rule
  exact missing (rule unobservable)

theorem canon1145p3_interrogation_without_external_forum_record_fails
    (d : MarriageDissolutionDiscipline)
    (interrogated : d.interrogationDone)
    (missing : Not d.externalForumRecordsInterrogationAndOutcome) :
    Not (ExternalPaulineRecordByCanon1145p3 d) := by
  intro rule
  exact missing (rule interrogated)

theorem canon1146_new_marriage_right_requires_catholic_party
    (d : MarriageDissolutionDiscipline)
    (missing : Not d.newPartnerIsCatholic) :
    Not (PaulineNewMarriageRightByCanon1146 d) := by
  intro rule
  exact missing rule.2

theorem canon1146maini1_negative_interrogation_or_legitimate_omission_requires_right
    (d : MarriageDissolutionDiscipline)
    (basis : d.interrogationNegativeOrLegitimateOmission)
    (missing : Not d.rightToNewMarriage) :
    Not (PaulineNewMarriageByCanon1146maini1 d) := by
  intro rule
  exact missing (rule basis)

theorem canon1146maini2_departure_without_just_cause_requires_right
    (d : MarriageDissolutionDiscipline)
    (case : d.initialPeacefulCohabitation /\ d.laterDepartureWithoutJustCause)
    (missing : Not d.rightToNewMarriage) :
    Not (PaulineNewMarriageByCanon1146maini2 d) := by
  intro rule
  exact missing (rule case)

theorem canon1147_non_catholic_pauline_marriage_requires_ordinary_and_mixed_norms
    (d : MarriageDissolutionDiscipline)
    (grave : d.graveCauseForNonCatholicPartner)
    (missing : Not (d.ordinaryAllowsNonCatholicPartner /\ d.mixedMarriageNormsObserved)) :
    Not (PaulineNonCatholicMarriageByCanon1147 d) := by
  intro rule
  exact missing (rule grave)

theorem canon1148p1_multiple_nonbaptized_spouses_without_dismissal_fails
    (d : MarriageDissolutionDiscipline)
    (case : d.multipleNonBaptizedSpouses /\ d.baptizedInCatholicChurch /\
      d.hardToRemainWithFirstSpouse)
    (missing : Not d.oneSpouseRetainedOthersDismissed) :
    Not (MultipleSpouseBaptismByCanon1148p1 d) := by
  intro rule
  exact missing (rule case)

theorem canon1148p2_postbaptism_multiple_spouse_marriage_requires_form
    (d : MarriageDissolutionDiscipline)
    (case : d.oneSpouseRetainedOthersDismissed)
    (missing : Not (d.postBaptismMarriageUsesLegitimateForm /\
      d.otherLawAndMixedMarriageNormsObserved)) :
    Not (MultipleSpouseFormByCanon1148p2 d) := by
  intro rule
  exact missing (rule case)

theorem canon1148p3_retained_spouse_without_support_for_dismissed_spouses_fails
    (d : MarriageDissolutionDiscipline)
    (case : d.oneSpouseRetainedOthersDismissed)
    (missing : Not d.dismissedSpousesSupported) :
    Not (DismissedSpouseSupportByCanon1148p3 d) := by
  intro rule
  exact missing (rule case)

theorem canon1149_captivity_case_requires_new_marriage_and_canon1141_reservation
    (d : MarriageDissolutionDiscipline)
    (case : d.captivityOrPersecution /\ d.cannotRestoreCohabitation /\
      d.otherPartyMayHaveReceivedBaptism)
    (missing : Not (d.newMarriageAfterCaptivity /\ d.prescriptOfCanon1141Preserved)) :
    Not (CaptivityMarriageByCanon1149 d) := by
  intro rule
  exact missing (rule case)

theorem canon1150_doubtful_faith_case_without_favor_of_law_fails
    (d : MarriageDissolutionDiscipline)
    (doubt : d.doubtfulFaithCase)
    (missing : Not d.favorOfFaithLawApplied) :
    Not (FavorOfFaithByCanon1150 d) := by
  intro rule
  exact missing (rule doubt)

theorem canon1151_common_life_requires_preservation_or_legitimate_excuse
    (d : MarriageDissolutionDiscipline)
    (notPreserved : Not d.commonLifePreserved)
    (notExcused : Not d.legitimateCauseExcusesSeparation) :
    Not (CommonLifeDutyByCanon1151 d) := by
  intro rule
  cases rule with
  | inl preserved => exact notPreserved preserved
  | inr excused => exact notExcused excused

theorem canon1152p1_adultery_separation_requires_noncondonation_and_no_exception
    (d : MarriageDissolutionDiscipline)
    (case : d.adulteryOccurred /\ d.innocentSpouseDidNotCondone /\
      Not d.innocentSpouseConsentedCausedOrAlsoCommittedAdultery)
    (missing : Not d.rightToSeverConjugalLife) :
    Not (AdulterySeparationByCanon1152p1 d) := by
  intro rule
  exact missing (rule case)

theorem canon1152p2_certain_relations_or_six_months_without_recourse_presume_condonation
    (d : MarriageDissolutionDiscipline)
    (case : d.maritalRelationsAfterCertainty \/ d.sixMonthsCohabitationWithoutRecourse)
    (missing : Not d.tacitCondonationEstablished) :
    Not (TacitCondonationByCanon1152p2 d) := by
  intro rule
  exact missing (rule case)

theorem canon1152p3_voluntary_separation_requires_timely_cause_and_investigation
    (d : MarriageDissolutionDiscipline)
    (separated : d.voluntarySeparation)
    (missing : Not (d.separationCauseIntroducedWithinSixMonths /\
      d.competentAuthorityInvestigatedAndCounseled)) :
    Not (SeparationCauseByCanon1152p3 d) := by
  intro rule
  exact missing (rule separated)

theorem canon1153p1_grave_danger_requires_decree_or_delay_exception
    (d : MarriageDissolutionDiscipline)
    (cause : d.graveMentalOrPhysicalDanger \/ d.commonLifeTooDifficult)
    (missing : Not (d.separationByOrdinaryDecree \/
      (d.dangerInDelay /\ d.separationBySpouseAuthority))) :
    Not (GraveDangerSeparationByCanon1153p1 d) := by
  intro rule
  exact missing (rule cause)

theorem canon1153p2_ended_cause_requires_restoration_unless_authority_allows_separation
    (d : MarriageDissolutionDiscipline)
    (ceased : d.causeOfSeparationCeased)
    (missing : Not (d.commonLifeRestored \/ d.authorityEstablishedContinuedSeparation)) :
    Not (RestoredCommonLifeByCanon1153p2 d) := by
  intro rule
  exact missing (rule ceased)

theorem canon1156p1_diriment_convalidation_requires_ceasing_or_dispensation_and_renewal
    (c : MarriageConvalidationDiscipline)
    (impediment : c.dirimentImpedimentExists)
    (missing : Not (c.impedimentCeasedOrDispensed /\ c.consciousPartyRenewsConsent)) :
    Not (DirimentConvalidationByCanon1156p1 c) := by
  intro rule
  exact missing (rule impediment)

theorem canon1156p2_initial_consent_without_renewal_does_not_convalidate
    (c : MarriageConvalidationDiscipline)
    (initial : c.initialConsentGiven /\ c.initialConsentNotRevoked)
    (missing : Not c.renewalRequiredForValidity) :
    Not (ConvalidationRenewalDutyByCanon1156p2 c) := by
  intro rule
  exact missing (rule initial)

theorem canon1157_convalidation_requires_new_will_act_and_nullity_awareness
    (c : MarriageConvalidationDiscipline)
    (missing : Not (c.renewalIsNewActOfWill /\
      c.renewingPartyKnowsOrThinksMarriageNull)) :
    Not (NewConsentActByCanon1157 c) := by
  intro rule
  exact missing rule

theorem canon1158p1_public_impediment_requires_both_canonical_renewals
    (c : MarriageConvalidationDiscipline)
    (isPublic : c.publicImpediment)
    (missing : Not c.bothPartiesRenewInCanonicalForm) :
    Not (PublicImpedimentConvalidationByCanon1158p1 c) := by
  intro rule
  exact missing (rule isPublic)

theorem canon1158p2_unprovable_impediment_requires_private_renewal_route
    (c : MarriageConvalidationDiscipline)
    (unprovable : c.impedimentCannotBeProven)
    (missing : Not (c.consciousPartyRenewsPrivatelyAndSecretly /\ c.otherPartyPerseveresInConsent)) :
    Not (UnprovableImpedimentConvalidationByCanon1158p2 c) := by
  intro rule
  exact missing ((rule.1) unprovable)

theorem canon1159p1_consent_defect_requires_new_consent_and_perseverance
    (c : MarriageConvalidationDiscipline)
    (defect : c.defectOfConsentExists)
    (missing : Not (c.nonConsentingPartyNowConsents /\ c.otherConsentPerseveres)) :
    Not (ConsentDefectConvalidationByCanon1159p1 c) := by
  intro rule
  exact missing (rule defect)

theorem canon1159p2_unprovable_consent_defect_requires_private_consent
    (c : MarriageConvalidationDiscipline)
    (unprovable : c.consentDefectCannotBeProven)
    (missing : Not c.consciousPartyRenewsPrivatelyAndSecretly) :
    Not (UnprovableConsentDefectByCanon1159p2 c) := by
  intro rule
  exact missing (rule unprovable)

theorem canon1159p3_provable_consent_defect_requires_canonical_form
    (c : MarriageConvalidationDiscipline)
    (provable : c.consentDefectCanBeProven)
    (missing : Not c.canonicalFormUsedForRenewal) :
    Not (ProvableConsentDefectByCanon1159p3 c) := by
  intro rule
  exact missing (rule provable)

theorem canon1160_form_defect_requires_new_canonical_marriage
    (c : MarriageConvalidationDiscipline)
    (defect : c.formDefectExists)
    (missing : Not c.marriageContractedAnewInCanonicalForm) :
    Not (FormDefectConvalidationByCanon1160 c) := by
  intro rule
  exact missing (rule defect)

theorem canon1161p1_radical_sanation_requires_authority_no_renewal_and_effects
    (c : MarriageConvalidationDiscipline)
    (missing : Not c.canonicalEffectsRetroactive) :
    Not (RadicalSanationByCanon1161p1 c) := by
  intro rule
  rcases rule with ⟨authority, noRenewal, impediment, form, effects⟩
  exact missing effects

theorem canon1161p2_sanation_timing_requires_favor_moment_and_retroactivity
    (c : MarriageConvalidationDiscipline)
    (missingMoment : Not c.sanationGrantedAtMomentOfFavor)
    (noException : Not c.otherProvisionExcludesRetroactivity)
    (missingRetroactivity : Not c.canonicalEffectsRetroactive) :
    Not (RadicalSanationTimingByCanon1161p2 c) := by
  intro rule
  exact missingMoment rule.1

theorem canon1161p3_sanation_without_probable_perseverance_fails
    (c : MarriageConvalidationDiscipline)
    (grant : c.competentAuthorityGrantsSanation)
    (missing : Not c.partiesProbablyWishToPersevere) :
    Not (RadicalSanationPerseveranceByCanon1161p3 c) := by
  intro rule
  exact missing (rule grant)

theorem canon1162p1_lacking_or_revoked_consent_blocks_radical_sanation
    (c : MarriageConvalidationDiscipline)
    (case : c.consentLackingFromBeginning \/ c.consentRevokedAfterBeginning)
    (grant : c.competentAuthorityGrantsSanation) :
    Not (SanationConsentBarByCanon1162p1 c) := by
  intro rule
  exact (rule case) grant

theorem canon1162p2_later_consent_limits_sanation_retroactivity
    (c : MarriageConvalidationDiscipline)
    (case : c.consentLackingFromBeginning /\ c.consentGivenAfterBeginning)
    (missing : Not c.sanationFromLaterConsentMoment) :
    Not (LaterConsentSanationByCanon1162p2 c) := by
  intro rule
  exact missing (rule case)

theorem canon1163p1_sanation_requires_persevering_consent
    (c : MarriageConvalidationDiscipline)
    (case : c.dirimentImpedimentExists \/ c.formDefectExists)
    (missing : Not c.bothConsentsPersevere) :
    Not (SanationPerseveringConsentByCanon1163p1 c) := by
  intro rule
  exact missing (rule case)

theorem canon1163p2_natural_or_divine_impediment_requires_cessation
    (c : MarriageConvalidationDiscipline)
    (impediment : c.naturalOrDivineImpediment)
    (missing : Not c.naturalOrDivineImpedimentCeased) :
    Not (NaturalDivineSanationByCanon1163p2 c) := by
  intro rule
  exact missing (rule impediment)

theorem canon1164_radical_sanation_without_grave_cause_fails
    (c : MarriageConvalidationDiscipline)
    (grant : c.competentAuthorityGrantsSanation)
    (missing : Not c.graveCauseForSanation) :
    Not (GraveCauseSanationByCanon1164 c) := by
  intro rule
  exact missing (rule grant)

theorem canon1165p1_sanation_requires_apostolic_see_authority_route
    (c : MarriageConvalidationDiscipline)
    (missing : Not c.apostolicSeeCanGrantSanation) :
    Not (ApostolicSanationByCanon1165p1 c) := missing

theorem canon1165p2_diocesan_sanation_requires_individual_case_and_limits
    (c : MarriageConvalidationDiscipline)
    (bishop : c.diocesanBishopCanGrantSanation)
    (missing : Not (c.individualCase /\ c.mixedMarriageConditionsFulfilled /\
      Not c.dispensationReservedToApostolicSee /\
      (Not c.naturalOrDivineImpediment \/ c.naturalOrDivineImpedimentCeased))) :
    Not (DiocesanSanationByCanon1165p2 c) := by
  intro rule
  exact missing (rule bishop)

theorem canon1108p3_de_concordia_2016_eastern_marriage_requires_priest
    (f : MarriageFormDiscipline)
    (missing : Not f.onlyPriestAssistsEasternOrMixedEasternMarriage) :
    Not (EasternMarriagePriestOnlyByCanon1108p3 f) := missing

theorem canon1109_de_concordia_2016_local_assistant_requires_office_territory_and_latin_party
    (f : MarriageFormDiscipline)
    (missing : Not (f.assistantNotRestrictedByCanon1109 /\
      f.assistantActsByOfficeWithinTerritory /\ f.atLeastOnePartyLatinRite)) :
    Not (LocalOrdinaryOrPastorAssistanceByCanon1109 f) := missing

theorem canon1116p3_de_concordia_2016_eastern_faculty_requires_ordinary_permission_and_notice
    (f : MarriageFormDiscipline)
    (missing : Not (f.ordinaryGrantsPriestFacultyForEasternMarriage /\
      f.easternChurchWithoutFullCommunionRequestsMarriage /\ f.noValidityOrLiceityObstacle)) :
    Not (EasternMarriageFacultyByCanon1116p3 f) := by
  intro rule
  exact missing rule.1

theorem canon1127p1_de_concordia_2016_eastern_mixed_marriage_requires_sacred_minister
    (f : MarriageFollowupDiscipline)
    (eastern : f.easternRiteNonCatholicParty)
    (missing : Not f.sacredMinisterPresentForValidity) :
    Not (MixedMarriageFormByCanon1127p1 f) := by
  intro rule
  exact missing (rule.2 eastern).2.1

theorem canon1047p2i3_marriage_impediment_reservation_requires_apostolic_see
    (i : OrdersImpedimentAssessment)
    (h : i.impediment1042n1)
    (missing : Not i.allIrregularitiesDispensationReservedToApostolicSee) :
    Not (ReceptionReservationByCanon1047p2 i) := by
  intro rule
  exact missing (rule (Or.inr (Or.inr h)))

theorem canon1071p1i7_proxy_marriage_assistance_without_route_fails
    (m : RestrictedMarriageAssistanceCase) (restricted : m.marriageByProxyDescribedByCanon1105)
    (licit : m.assistanceLicitUnderCanon1071)
    (notLicense : Not m.localOrdinaryGrantedLicenseForThisAssistance)
    (notNecessity : Not m.necessityForThisAssistance) :
    Not (ProxyMarriageByCanon1071p1i7 m) :=
  fun h => (h ⟨restricted, licit⟩).elim notLicense notNecessity

theorem canon1108p3_archive_eastern_marriage_requires_priest
    (f : MarriageFormDiscipline)
    (missing : Not f.onlyPriestAssistsEasternOrMixedEasternMarriage) :
    Not (EasternMarriagePriestOnlyByCanon1108p3 f) := missing

theorem canon1116p3_archive_eastern_faculty_requires_ordinary_permission_and_notice
    (f : MarriageFormDiscipline)
    (missing : Not ((f.ordinaryGrantsPriestFacultyForEasternMarriage /\
      f.easternChurchWithoutFullCommunionRequestsMarriage /\ f.noValidityOrLiceityObstacle) /\
      f.priestNotifiesNonCatholicAuthorityIfPrudent)) :
    Not (EasternMarriageFacultyByCanon1116p3 f) := by
  intro rule
  exact missing rule

theorem canon1176p2_missing_liturgical_norms_blocks_funeral_rites
    (w : WorshipDiscipline)
    (missing : Not w.funeralUsesApprovedLiturgicalNorms) :
    Not (FuneralEligibilityAndRiteByCanon1176 w) := by
  intro rule
  exact missing rule.2.1

theorem canon1176p3_anti_christian_cremation_excludes_funeral_route
    (w : WorshipDiscipline)
    (cremation : w.cremationChosenForAntiChristianReason) :
    Not (FuneralEligibilityAndRiteByCanon1176 w) := by
  intro rule
  exact rule.2.2.2 cremation

theorem canon1177p2_other_funeral_church_requires_consent_and_notice
    (w : WorshipDiscipline)
    (_otherChurch : w.otherFuneralChurchChosen)
    (notGeneralParish : Not w.generalFaithfulFuneralInOwnParish)
    (missing : Not (w.governingPersonConsentsToOtherChurch /\
      w.properPastorNotifiedOfOtherChurch)) :
    Not (FuneralPlaceByCanon1177p1 w) := by
  intro rule
  rcases rule.1 with general | selected
  · exact notGeneralParish general
  · exact missing (And.intro selected.2.1 selected.2.2)

theorem canon1177p3_missing_death_parish_or_particular_law_blocks_funeral
    (w : WorshipDiscipline)
    (context : w.deathOutsideOwnParish /\ w.bodyNotTransferredToOwnParish /\
      w.noOtherChurchLegitimatelyChosen)
    (missing : Not (w.funeralInDeathParish \/ w.particularLawDesignatesOtherFuneralParish)) :
    Not (FuneralPlaceByCanon1177p1 w) := by
  intro rule
  exact missing (rule.2 context)

theorem canon1183p2_unpermitted_baptism_intended_child_lacks_funeral_route
    (w : WorshipDiscipline)
    (_child : w.deceasedChildParentsIntendedBaptism)
    (notPermit : Not w.ordinaryPermitsFuneralForUnbaptizedChild)
    (notCatechumen : Not w.deceasedIsCatechumen)
    (notNonCatholic : Not w.deceasedBaptizedNonCatholic) :
    Not (FuneralForCatechumenByCanon1183p1 w) := by
  intro rule
  rcases rule with catechumen | childCase | nonCatholicCase
  · exact notCatechumen catechumen
  · exact notPermit childCase.2
  · exact notNonCatholic nonCatholicCase.1

theorem canon1183p3_non_catholic_funeral_requires_ordinary_permission_and_no_barrier
    (w : WorshipDiscipline)
    (_nonCatholic : w.deceasedBaptizedNonCatholic)
    (notCatechumen : Not w.deceasedIsCatechumen)
    (notChildCase : Not (w.deceasedChildParentsIntendedBaptism /\
      w.ordinaryPermitsFuneralForUnbaptizedChild))
    (missing : Not (w.ordinaryPrudentlyPermitsNonCatholicFuneral /\
      Not w.contraryFuneralWishKnown /\ w.ownMinisterUnavailable)) :
    Not (FuneralForCatechumenByCanon1183p1 w) := by
  intro rule
  rcases rule with catechumen | childCase | nonCatholicCase
  · exact notCatechumen catechumen
  · exact notChildCase childCase
  · exact missing (And.intro nonCatholicCase.2.1 (And.intro nonCatholicCase.2.2.1 nonCatholicCase.2.2.2))

end CanonLaw.Stage4.BookIVSubstantive
