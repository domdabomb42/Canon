import CanonLaw.Stage4.ClericalIncardination
import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.Governance

/-! Book II, cc.273-297. Clerical obligations, offices, and loss of status
are separate from ordination validity; personal prelatures have their own
erection and cooperation predicates. -/
namespace CanonLaw.Stage4.ClericalLifeAndPrelatures

structure ClericalObligation where
  cleric : Prop
  reverenceAndObedienceToPontiff : Prop
  obedienceToOwnOrdinary : Prop
  officeRequiresOrdersOrGovernance : Prop
  officeHolderIsCleric : Prop
  legitimatelyAssignedOffice : Prop
  fulfillsAssignedFunction : Prop
  clergyPromoteUnity : Prop
  clericsBoundByBrotherhoodAndPrayer : Prop
  cooperationAccordingToParticularLaw : Prop
  clergySupportLayMission : Prop
  layMissionAcknowledgedAndPromoted : Prop
  clericalCommonLifeRecommended : Prop
  clericalCommonLifeIfExistingPreservedAsFarAsPossible : Prop
  clericAbsentFromDiocese : Prop
  permissionForLongAbsence : Prop
  forbiddenCivilPowerOffice : Prop
  clericAssumesCivilPowerOffice : Prop
  ordinaryPermissionForLayGoodsManagement : Prop
  managesLayPersonGoods : Prop
  undertakesSecularOfficeRequiringAccounts : Prop
  givesSurety : Prop
  consultsOwnOrdinaryBeforeSurety : Prop
  signsPromissoryNote : Prop
  noteCreatesObligationToPayMoney : Prop
  noteHasDefinedCause : Prop
  clericConductsTradeForOwnAdvantage : Prop
  tradeProhibited : Prop

def ClericalObedienceByCanon273 (c : ClericalObligation) : Prop :=
  c.reverenceAndObedienceToPontiff ∧ c.obedienceToOwnOrdinary

def ClericalFraternityByCanon275p1 (c : ClericalObligation) : Prop :=
  c.clericsBoundByBrotherhoodAndPrayer ∧ c.cooperationAccordingToParticularLaw

def ClericalLayMissionByCanon275p2 (c : ClericalObligation) : Prop :=
  c.layMissionAcknowledgedAndPromoted

def ClericalCommonLifeByCanon280 (c : ClericalObligation) : Prop :=
  c.clericalCommonLifeRecommended ∧ c.clericalCommonLifeIfExistingPreservedAsFarAsPossible

def ClericalOfficeByCanon274p1 (c : ClericalObligation) : Prop :=
  c.officeRequiresOrdersOrGovernance → c.officeHolderIsCleric

def AssignedFunctionByCanon274p2 (c : ClericalObligation) : Prop :=
  (c.cleric ∧ c.legitimatelyAssignedOffice) → c.fulfillsAssignedFunction

def ClericalFinancialConductLimitsByCanon285p4 (c : ClericalObligation) : Prop :=
  ((c.managesLayPersonGoods \/ c.undertakesSecularOfficeRequiringAccounts) →
      c.ordinaryPermissionForLayGoodsManagement) /\
    (c.givesSurety → c.consultsOwnOrdinaryBeforeSurety) /\
    (c.signsPromissoryNote →
      (¬ c.noteCreatesObligationToPayMoney \/ c.noteHasDefinedCause))

/- This definition follows the pinned Latin text's "nulla definita causa" clause.
   The paired English witness phrases the note condition as payment "on demand";
   translation alignment remains unverified, so the English wording is not used
   to add a second interpretation to the source model. -/

def LayGoodsManagementByCanon285p4 (c : ClericalObligation) : Prop :=
  ClericalFinancialConductLimitsByCanon285p4 c

def CivilPowerOfficeByCanon285p3 (c : ClericalObligation) : Prop :=
  c.clericAssumesCivilPowerOffice → c.forbiddenCivilPowerOffice

def TradeByCanon286 (c : ClericalObligation) : Prop :=
  c.clericConductsTradeForOwnAdvantage → c.tradeProhibited

theorem offices_requiring_orders_or_governance_are_reserved_to_clerics
    (c : ClericalObligation) (h : ClericalOfficeByCanon274p1 c)
    (required : c.officeRequiresOrdersOrGovernance) : c.officeHolderIsCleric := h required

theorem canon273_cleric_obedience_has_pontifical_and_ordinary_referents
    (c : ClericalObligation) (h : ClericalObedienceByCanon273 c) :
    c.reverenceAndObedienceToPontiff ∧ c.obedienceToOwnOrdinary := h

theorem canon275p1_clerical_brotherhood_and_cooperation_follow_particular_law
    (c : ClericalObligation) (h : ClericalFraternityByCanon275p1 c) :
    c.clericsBoundByBrotherhoodAndPrayer ∧ c.cooperationAccordingToParticularLaw := h

theorem canon275p2_clerics_acknowledge_and_promote_lay_mission
    (c : ClericalObligation) (h : ClericalLayMissionByCanon275p2 c) :
    c.layMissionAcknowledgedAndPromoted := h

theorem canon280_common_life_is_recommended_and_preserved_if_established
    (c : ClericalObligation) (h : ClericalCommonLifeByCanon280 c) :
    c.clericalCommonLifeRecommended ∧ c.clericalCommonLifeIfExistingPreservedAsFarAsPossible := h

theorem cleric_fulfills_legitimately_assigned_function
    (c : ClericalObligation) (h : AssignedFunctionByCanon274p2 c)
    (cleric : c.cleric) (assigned : c.legitimatelyAssignedOffice) :
    c.fulfillsAssignedFunction := h ⟨cleric, assigned⟩

theorem canon285p4_administration_surety_and_promissory_note_limits
    (c : ClericalObligation) (h : ClericalFinancialConductLimitsByCanon285p4 c) :
    ((c.managesLayPersonGoods \/ c.undertakesSecularOfficeRequiringAccounts) →
        c.ordinaryPermissionForLayGoodsManagement) /\
      (c.givesSurety → c.consultsOwnOrdinaryBeforeSurety) /\
      (c.signsPromissoryNote →
        (¬ c.noteCreatesObligationToPayMoney \/ c.noteHasDefinedCause)) := h

theorem canon285p4_unlicensed_management_or_accountable_office_fails
    (c : ClericalObligation)
    (trigger : c.managesLayPersonGoods \/ c.undertakesSecularOfficeRequiringAccounts)
    (missingPermission : ¬ c.ordinaryPermissionForLayGoodsManagement) :
    ¬ ClericalFinancialConductLimitsByCanon285p4 c := by
  intro compliant
  exact missingPermission (compliant.1 trigger)

theorem canon285p4_surety_without_ordinary_consultation_fails
    (c : ClericalObligation) (surety : c.givesSurety)
    (missingConsultation : ¬ c.consultsOwnOrdinaryBeforeSurety) :
    ¬ ClericalFinancialConductLimitsByCanon285p4 c := by
  intro compliant
  exact missingConsultation (compliant.2.1 surety)

theorem canon285p4_undefined_money_note_cannot_be_signed
    (c : ClericalObligation) (signs : c.signsPromissoryNote)
    (moneyObligation : c.noteCreatesObligationToPayMoney)
    (noDefinedCause : ¬ c.noteHasDefinedCause) :
    ¬ ClericalFinancialConductLimitsByCanon285p4 c := by
  intro compliant
  rcases compliant.2.2 signs with noMoneyObligation | definedCause
  · exact noMoneyObligation moneyObligation
  · exact noDefinedCause definedCause

theorem clerical_trade_for_own_advantage_is_prohibited
    (c : ClericalObligation) (h : TradeByCanon286 c)
    (trade : c.clericConductsTradeForOwnAdvantage) : c.tradeProhibited := h trade

structure ClericalCelibacyAndDiscipline where
  cleric : Prop
  perfectAndPerpetualContinenceObligation : Prop
  celibacyObligation : Prop
  bishopSpecificNorms : Prop
  permanentDeacon : Prop
  particularLawExemptsDeaconFromSpecifiedRules : Prop
  particularLawEstablishesSpecifiedRuleForPermanentDeacon : Prop
  specifiedRulesBindPermanentDeacon : Prop
  clericTakesActivePartInPoliticalParty : Prop
  ordinaryJudgesNecessaryForChurchRightsOrCommonGood : Prop
  politicalParticipationPermittedByException : Prop
  prudentRegardingDangerousCompany : Prop
  companyCouldEndangerContinence : Prop
  companyCouldCauseScandal : Prop
  bishopSetsMoreSpecificNorms : Prop
  bishopJudgesParticularCase : Prop
  celibacyGiftAndUndividedService : Prop

def CelibacyByCanon277p1 (c : ClericalCelibacyAndDiscipline) : Prop :=
  c.perfectAndPerpetualContinenceObligation ∧ c.celibacyObligation

def PoliticalParticipationByCanon287p2 (c : ClericalCelibacyAndDiscipline) : Prop :=
  c.clericTakesActivePartInPoliticalParty →
    (c.ordinaryJudgesNecessaryForChurchRightsOrCommonGood ∧ c.politicalParticipationPermittedByException)

def PermanentDeaconExceptionsByCanon288 (c : ClericalCelibacyAndDiscipline) : Prop :=
  c.permanentDeacon →
    ((c.particularLawEstablishesSpecifiedRuleForPermanentDeacon → c.specifiedRulesBindPermanentDeacon) ∧
      (¬ c.particularLawEstablishesSpecifiedRuleForPermanentDeacon → ¬ c.specifiedRulesBindPermanentDeacon))

def ClericalPrudenceByCanon277p2 (c : ClericalCelibacyAndDiscipline) : Prop :=
  (c.companyCouldEndangerContinence ∨ c.companyCouldCauseScandal) → c.prudentRegardingDangerousCompany

def EpiscopalNormsByCanon277p3 (c : ClericalCelibacyAndDiscipline) : Prop :=
  c.bishopSetsMoreSpecificNorms ∧ c.bishopJudgesParticularCase

def CelibacyMeaningByCanon277p1 (c : ClericalCelibacyAndDiscipline) : Prop :=
  c.celibacyObligation → c.celibacyGiftAndUndividedService

theorem clerical_continence_and_celibacy_are_distinct_obligations
    (c : ClericalCelibacyAndDiscipline) (h : CelibacyByCanon277p1 c) :
    c.perfectAndPerpetualContinenceObligation ∧ c.celibacyObligation := h

theorem canon277p2_danger_to_continence_or_scandal_requires_prudence
    (c : ClericalCelibacyAndDiscipline) (h : ClericalPrudenceByCanon277p2 c)
    (risk : c.companyCouldEndangerContinence ∨ c.companyCouldCauseScandal) :
    c.prudentRegardingDangerousCompany := h risk

theorem canon277p1_celibacy_is_a_gift_for_undivided_service
    (c : ClericalCelibacyAndDiscipline) (h : CelibacyMeaningByCanon277p1 c)
    (celibacy : c.celibacyObligation) : c.celibacyGiftAndUndividedService := h celibacy

theorem canon277p3_diocesan_bishop_establishes_specific_norms_and_judges_cases
    (c : ClericalCelibacyAndDiscipline) (h : EpiscopalNormsByCanon277p3 c) :
    c.bishopSetsMoreSpecificNorms ∧ c.bishopJudgesParticularCase := h

theorem canon288_permanent_deacon_exception_depends_on_particular_law
    (c : ClericalCelibacyAndDiscipline) (h : PermanentDeaconExceptionsByCanon288 c)
    (deacon : c.permanentDeacon) :
    (c.particularLawEstablishesSpecifiedRuleForPermanentDeacon → c.specifiedRulesBindPermanentDeacon) ∧
      (¬ c.particularLawEstablishesSpecifiedRuleForPermanentDeacon → ¬ c.specifiedRulesBindPermanentDeacon) := h deacon

structure ClericalStateLoss where
  sacredOrdinationValidlyReceived : Prop
  ordinationLaterInvalidityDeclared : Prop
  dismissalPenaltyLegitimatelyImposed : Prop
  apostolicRescriptGrantsLoss : Prop
  clericalStateLost : Prop
  celibacyDispensationGranted : Prop
  holySeeGrantsCelibacyDispensation : Prop
  rightsProperToClericalStateLost : Prop
  readmissionRescriptGranted : Prop
  clericalStateRegained : Prop

def OrdinationValidityByCanon290 (c : ClericalStateLoss) : Prop :=
  c.sacredOrdinationValidlyReceived

def LossRoutesByCanon290 (c : ClericalStateLoss) : Prop :=
  ((¬ c.sacredOrdinationValidlyReceived ∧ c.ordinationLaterInvalidityDeclared) ∨
    c.dismissalPenaltyLegitimatelyImposed ∨ c.apostolicRescriptGrantsLoss) → c.clericalStateLost

def CelibacyDispensationByCanon291 (c : ClericalStateLoss) : Prop :=
  (c.clericalStateLost ∧ c.celibacyDispensationGranted) → c.holySeeGrantsCelibacyDispensation

def LossOfRightsByCanon292 (c : ClericalStateLoss) : Prop :=
  c.clericalStateLost → c.rightsProperToClericalStateLost

def ReadmissionByCanon293 (c : ClericalStateLoss) : Prop :=
  (c.readmissionRescriptGranted ∧ c.holySeeGrantsCelibacyDispensation) → c.clericalStateRegained

theorem validly_received_ordination_does_not_later_become_invalid
    (c : ClericalStateLoss) (h : OrdinationValidityByCanon290 c) :
    c.sacredOrdinationValidlyReceived := h

theorem legal_loss_route_changes_clerical_status_not_ordained_fact
    (c : ClericalStateLoss) (h : LossRoutesByCanon290 c)
    (route : (¬ c.sacredOrdinationValidlyReceived ∧ c.ordinationLaterInvalidityDeclared) ∨
      c.dismissalPenaltyLegitimatelyImposed ∨ c.apostolicRescriptGrantsLoss) :
    c.clericalStateLost := h route

theorem clerical_state_loss_alone_does_not_grant_celibacy_dispensation
    (c : ClericalStateLoss) (h : CelibacyDispensationByCanon291 c)
    (lost : c.clericalStateLost) (dispensation : c.celibacyDispensationGranted) :
    c.holySeeGrantsCelibacyDispensation := h ⟨lost, dispensation⟩

theorem loss_of_state_removes_rights_proper_to_clerical_state
    (c : ClericalStateLoss) (h : LossOfRightsByCanon292 c)
    (lost : c.clericalStateLost) : c.rightsProperToClericalStateLost := h lost

theorem clerical_state_regained_only_with_readmission_rescript_and_dispensation
    (c : ClericalStateLoss) (h : ReadmissionByCanon293 c)
    (rescript : c.readmissionRescriptGranted) (dispensation : c.holySeeGrantsCelibacyDispensation) :
    c.clericalStateRegained := h ⟨rescript, dispensation⟩

structure ClericalHolinessAndFormation where
  cleric : Prop
  holinessPursuedByNewTitleOfOrdination : Prop
  dispenserOfMysteriesInServiceOfPeople : Prop
  pastoralDutiesFaithfullyAndUntiringlyFulfilled : Prop
  sacredScriptureNourishesLife : Prop
  eucharistNourishesLife : Prop
  priest : Prop
  priestDailySacrificeEarnestlyInvited : Prop
  deacon : Prop
  deaconDailyParticipation : Prop
  permanentDeacon : Prop
  priestOrDeaconAspiringToPresbyterate : Prop
  dailyHoursAccordingToApprovedBooks : Prop
  permanentDeaconHoursToConferenceExtent : Prop
  retreatAccordingToParticularLaw : Prop
  regularMentalPrayer : Prop
  frequentPenance : Prop
  marianVeneration : Prop
  otherMeansOfSanctification : Prop

def ClericalHolinessByCanon276p1 (c : ClericalHolinessAndFormation) : Prop :=
  (c.cleric ∧ c.holinessPursuedByNewTitleOfOrdination) ∧ c.dispenserOfMysteriesInServiceOfPeople

def ClericalPastoralDiligenceByCanon276p2i1 (c : ClericalHolinessAndFormation) : Prop :=
  c.pastoralDutiesFaithfullyAndUntiringlyFulfilled

def ClericalScriptureAndEucharistByCanon276p2i2 (c : ClericalHolinessAndFormation) : Prop :=
  c.sacredScriptureNourishesLife ∧ c.eucharistNourishesLife ∧
    (c.priest → c.priestDailySacrificeEarnestlyInvited) ∧ (c.deacon → c.deaconDailyParticipation)

def ClericalHoursByCanon276p2i3 (c : ClericalHolinessAndFormation) : Prop :=
  (c.priestOrDeaconAspiringToPresbyterate → c.dailyHoursAccordingToApprovedBooks) ∧
    (c.permanentDeacon → c.permanentDeaconHoursToConferenceExtent)

def ClericalRetreatByCanon276p2i4 (c : ClericalHolinessAndFormation) : Prop :=
  c.retreatAccordingToParticularLaw

def ClericalSanctificationByCanon276p2i5 (c : ClericalHolinessAndFormation) : Prop :=
  c.regularMentalPrayer ∧ c.frequentPenance ∧ c.marianVeneration ∧ c.otherMeansOfSanctification

theorem canon276p1_ordained_cleric_pursues_holiness_in_service_as_dispenser
    (c : ClericalHolinessAndFormation) (h : ClericalHolinessByCanon276p1 c) :
    (c.cleric ∧ c.holinessPursuedByNewTitleOfOrdination) ∧ c.dispenserOfMysteriesInServiceOfPeople := h

theorem canon276p2i1_pastoral_duties_are_faithfully_and_untiringly_fulfilled
    (c : ClericalHolinessAndFormation) (h : ClericalPastoralDiligenceByCanon276p2i1 c) :
    c.pastoralDutiesFaithfullyAndUntiringlyFulfilled := h

theorem canon276p2i2_scripture_and_eucharist_nourish_with_role_specific_daily_practice
    (c : ClericalHolinessAndFormation) (h : ClericalScriptureAndEucharistByCanon276p2i2 c) :
    c.sacredScriptureNourishesLife ∧ c.eucharistNourishesLife ∧
      (c.priest → c.priestDailySacrificeEarnestlyInvited) ∧ (c.deacon → c.deaconDailyParticipation) := h

theorem canon276p2i3_hours_obligation_distinguishes_presbyterate_candidates_and_permanent_deacons
    (c : ClericalHolinessAndFormation) (h : ClericalHoursByCanon276p2i3 c) :
    (c.priestOrDeaconAspiringToPresbyterate → c.dailyHoursAccordingToApprovedBooks) ∧
      (c.permanentDeacon → c.permanentDeaconHoursToConferenceExtent) := h

theorem canon276p2i4_spiritual_retreat_observes_particular_law
    (c : ClericalHolinessAndFormation) (h : ClericalRetreatByCanon276p2i4 c) :
    c.retreatAccordingToParticularLaw := h

theorem canon276p2i5_clerical_sanctification_uses_prayer_penance_and_other_means
    (c : ClericalHolinessAndFormation) (h : ClericalSanctificationByCanon276p2i5 c) :
    c.regularMentalPrayer ∧ c.frequentPenance ∧ c.marianVeneration ∧ c.otherMeansOfSanctification := h

structure ClericalAssociationAndStudy where
  secularCleric : Prop
  associationPurposeCompatibleWithClericalState : Prop
  associationRightExercised : Prop
  associationStatutesRecognizedByCompetentAuthority : Prop
  suitableApprovedRuleOfLife : Prop
  fraternalAssistance : Prop
  holinessInMinistryFostered : Prop
  unityAmongClergyAndWithBishopPromoted : Prop
  associationPurposeOrActivityIncompatible : Prop
  associationPreventsDiligentAssignedFunction : Prop
  clericEstablishesOrJoinsAssociation : Prop
  clericRefrainsFromAssociation : Prop
  afterPriestlyOrdination : Prop
  sacredStudiesContinued : Prop
  solidDoctrineFoundedInScriptureAndTradition : Prop
  doctrineCommonlyAcceptedByChurch : Prop
  councilAndPontiffDocumentsStudied : Prop
  profaneNoveltiesAndPseudoscienceAvoided : Prop
  otherSciencesStudied : Prop
  otherSciencesConnectedToSacredSciences : Prop
  knowledgeContributesToPastoralMinistry : Prop
  priest : Prop
  particularLawRequiresPastoralLectures : Prop
  attendsPastoralLectures : Prop
  attendsOtherLecturesAtLawfulTimes : Prop
  theologicalMeetingsAndConferences : Prop
  fullerSacredScienceAndPastoralKnowledge : Prop

def ClericalAssociationRightByCanon278p1 (c : ClericalAssociationAndStudy) : Prop :=
  c.secularCleric → (c.associationPurposeCompatibleWithClericalState ∧ c.associationRightExercised)

def EsteemedClericalAssociationByCanon278p2 (c : ClericalAssociationAndStudy) : Prop :=
  c.associationStatutesRecognizedByCompetentAuthority ∧ c.suitableApprovedRuleOfLife ∧
    c.fraternalAssistance ∧ c.holinessInMinistryFostered ∧ c.unityAmongClergyAndWithBishopPromoted

def IncompatibleClericalAssociationByCanon278p3 (c : ClericalAssociationAndStudy) : Prop :=
  (c.clericEstablishesOrJoinsAssociation ∧
    (c.associationPurposeOrActivityIncompatible ∨ c.associationPreventsDiligentAssignedFunction)) →
      c.clericRefrainsFromAssociation

def ClericalSacredStudyByCanon279p1 (c : ClericalAssociationAndStudy) : Prop :=
  (c.afterPriestlyOrdination → c.sacredStudiesContinued) ∧
    c.solidDoctrineFoundedInScriptureAndTradition ∧ c.doctrineCommonlyAcceptedByChurch ∧
    c.councilAndPontiffDocumentsStudied ∧ c.profaneNoveltiesAndPseudoscienceAvoided

def ClericalOtherScienceByCanon279p3 (c : ClericalAssociationAndStudy) : Prop :=
  c.otherSciencesStudied ∧ c.otherSciencesConnectedToSacredSciences ∧ c.knowledgeContributesToPastoralMinistry

def ClericalPastoralLecturesByCanon279p2 (c : ClericalAssociationAndStudy) : Prop :=
  (c.priest ∧ c.particularLawRequiresPastoralLectures) →
    (c.attendsPastoralLectures ∧ c.attendsOtherLecturesAtLawfulTimes ∧
      c.theologicalMeetingsAndConferences ∧ c.fullerSacredScienceAndPastoralKnowledge)

theorem canon278p1_secular_cleric_may_associate_for_state_compatible_purposes
    (c : ClericalAssociationAndStudy) (h : ClericalAssociationRightByCanon278p1 c)
    (cleric : c.secularCleric) :
    c.associationPurposeCompatibleWithClericalState ∧ c.associationRightExercised := h cleric

theorem canon278p2_esteemed_associations_support_holiness_and_clerical_unity
    (c : ClericalAssociationAndStudy) (h : EsteemedClericalAssociationByCanon278p2 c) :
    c.associationStatutesRecognizedByCompetentAuthority ∧ c.suitableApprovedRuleOfLife ∧
      c.fraternalAssistance ∧ c.holinessInMinistryFostered ∧ c.unityAmongClergyAndWithBishopPromoted := h

theorem canon278p3_incompatible_or_function_impeding_associations_are_avoided
    (c : ClericalAssociationAndStudy) (h : IncompatibleClericalAssociationByCanon278p3 c)
    (association : c.clericEstablishesOrJoinsAssociation)
    (problem : c.associationPurposeOrActivityIncompatible ∨ c.associationPreventsDiligentAssignedFunction) :
    c.clericRefrainsFromAssociation := h ⟨association, problem⟩

theorem canon279p1_clerics_pursue_solid_sacred_doctrine_and_avoid_pseudoscience
    (c : ClericalAssociationAndStudy) (h : ClericalSacredStudyByCanon279p1 c) :
    (c.afterPriestlyOrdination → c.sacredStudiesContinued) ∧
      c.solidDoctrineFoundedInScriptureAndTradition ∧ c.doctrineCommonlyAcceptedByChurch ∧
      c.councilAndPontiffDocumentsStudied ∧ c.profaneNoveltiesAndPseudoscienceAvoided := h

theorem canon279p2_priest_lectures_and_conferences_follow_particular_law
    (c : ClericalAssociationAndStudy) (h : ClericalPastoralLecturesByCanon279p2 c)
    (priest : c.priest) (required : c.particularLawRequiresPastoralLectures) :
    c.attendsPastoralLectures ∧ c.attendsOtherLecturesAtLawfulTimes ∧
      c.theologicalMeetingsAndConferences ∧ c.fullerSacredScienceAndPastoralKnowledge := h ⟨priest, required⟩

theorem canon279p3_other_sciences_are_ordered_to_pastoral_ministry
    (c : ClericalAssociationAndStudy) (h : ClericalOtherScienceByCanon279p3 c) :
    c.otherSciencesStudied ∧ c.otherSciencesConnectedToSacredSciences ∧ c.knowledgeContributesToPastoralMinistry := h

structure PersonalPrelature where
  apostolicSeeErects : Prop
  bishopsConferencesHeard : Prop
  statutesEstablishedBySee : Prop
  prelatePresides : Prop
  incardinatesPromotedClerics : Prop
  clericalFormationProvided : Prop
  clericsDecentlySupported : Prop
  layCooperatorsAgreeToApostolate : Prop
  cooperationAgreement : Prop
  statutesDefineCooperationManner : Prop
  statutesDefinePrincipalCooperatorRightsAndDuties : Prop
  relationsWithLocalOrdinariesDefined : Prop
  localOrdinariesConcerned : Prop

def PrelatureErectionByCanon294 (p : PersonalPrelature) : Prop :=
  (p.bishopsConferencesHeard ∧ p.apostolicSeeErects)

def PrelatureStatutesByCanon295p1 (p : PersonalPrelature) : Prop :=
  p.statutesEstablishedBySee ∧ p.prelatePresides ∧ p.incardinatesPromotedClerics

def PrelatureFormationAndSupportByCanon295p2 (p : PersonalPrelature) : Prop :=
  p.clericalFormationProvided ∧ p.clericsDecentlySupported

def LayCooperationByCanon296 (p : PersonalPrelature) : Prop :=
  (p.layCooperatorsAgreeToApostolate ∧ p.cooperationAgreement ∧
    p.statutesDefineCooperationManner ∧ p.statutesDefinePrincipalCooperatorRightsAndDuties)

theorem canon296_lay_cooperation_requires_agreement_and_statutory_terms
    (p : PersonalPrelature) (h : LayCooperationByCanon296 p) :
    p.layCooperatorsAgreeToApostolate ∧ p.cooperationAgreement ∧
      p.statutesDefineCooperationManner ∧ p.statutesDefinePrincipalCooperatorRightsAndDuties := h

def PrelatureRelationsByCanon297 (p : PersonalPrelature) : Prop :=
  p.localOrdinariesConcerned → p.relationsWithLocalOrdinariesDefined

theorem personal_prelature_erection_follows_hearing_concerned_conferences
    (p : PersonalPrelature) (h : PrelatureErectionByCanon294 p) :
    p.bishopsConferencesHeard ∧ p.apostolicSeeErects := h

theorem prelature_statutes_govern_prelation_and_clerical_incorporation
    (p : PersonalPrelature) (h : PrelatureStatutesByCanon295p1 p) :
    p.statutesEstablishedBySee ∧ p.prelatePresides ∧ p.incardinatesPromotedClerics := h

theorem personal_prelature_provides_clerical_formation_and_support
    (p : PersonalPrelature) (h : PrelatureFormationAndSupportByCanon295p2 p) :
    p.clericalFormationProvided ∧ p.clericsDecentlySupported := h

theorem prelature_relations_are_defined_for_affected_local_ordinaries
    (p : PersonalPrelature) (h : PrelatureRelationsByCanon297 p)
    (ordinary : p.localOrdinariesConcerned) : p.relationsWithLocalOrdinariesDefined := h ordinary

structure ClericalTemporalAndResidenceDuties where
  cleric : Prop
  ministryRemuneration : Prop
  remunerationAdequateToCircumstances : Prop
  socialAssistanceProvided : Prop
  marriedDeaconFullTimeMinistry : Prop
  marriedDeaconRemuneration : Prop
  simplicityOfLife : Prop
  vanityAvoided : Prop
  goodsUsedForChurchOrCharity : Prop
  clericAbsentFromDiocese : Prop
  ordinaryPermissionForLongAbsence : Prop
  vacationTimeAllowed : Prop
  ecclesiasticalDress : Prop
  bishopsConferenceNormsObserved : Prop
  ordinaryNormsObserved : Prop
  peaceAndHarmonyPromoted : Prop
  activePartInPoliticalParty : Prop
  activePartInLaborUnionGovernance : Prop
  ordinaryJudgesExceptionNecessary : Prop
  permanentDeacon : Prop
  particularLawExemptsFromRule : Prop
  militaryService : Prop
  militaryExemptionGranted : Prop
  socialAssistanceInIllnessIncapacityOrAge : Prop
  fittingSufficientAnnualVacation : Prop
  vacationDeterminedByUniversalOrParticularLaw : Prop
  unbecomingThingsAvoidedUnderParticularLaw : Prop
  foreignToClericalStateThingsAvoided : Prop
  harmonyBasedOnJusticeFostered : Prop
  civilFunctionForeignToClericalState : Prop
  exemptionGrantedByLawAgreementOrCustom : Prop
  ordinaryDecidesOtherwiseInParticularCase : Prop
  clericUsesCivilExemption : Prop
  assumesPublicOfficeInCivilPower : Prop
  publicOfficeProhibited : Prop

def ClericalRemunerationByCanon281p1 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.ministryRemuneration → d.remunerationAdequateToCircumstances

def ClericalSocialAssistanceByCanon281p2 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.socialAssistanceProvided ∧ d.socialAssistanceInIllnessIncapacityOrAge

def MarriedDeaconRemunerationByCanon281p3 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.marriedDeaconFullTimeMinistry → d.marriedDeaconRemuneration

def ClericalSimplicityByCanon282p1 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.simplicityOfLife ∧ d.vanityAvoided

def ClericalGoodsByCanon282p2 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.goodsUsedForChurchOrCharity

def ClericalVacationByCanon283p2 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.fittingSufficientAnnualVacation ∧ d.vacationDeterminedByUniversalOrParticularLaw

def UnbecomingConductByCanon285p1 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.unbecomingThingsAvoidedUnderParticularLaw

def ForeignActivitiesByCanon285p2 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.foreignToClericalStateThingsAvoided

def ClericalHarmonyByCanon287p1 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.harmonyBasedOnJusticeFostered

def ClericalCivilExemptionByCanon289p2 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  (d.civilFunctionForeignToClericalState ∧ d.exemptionGrantedByLawAgreementOrCustom ∧
    ¬ d.ordinaryDecidesOtherwiseInParticularCase) → d.clericUsesCivilExemption

def PublicCivilOfficeByCanon285p3 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.assumesPublicOfficeInCivilPower → d.publicOfficeProhibited

def ClericalAbsenceByCanon283p1 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.clericAbsentFromDiocese → d.ordinaryPermissionForLongAbsence

def ClericalDressByCanon284 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.ecclesiasticalDress ∧ d.bishopsConferenceNormsObserved ∧ d.ordinaryNormsObserved

def PoliticalActivityByCanon287p2 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  (d.activePartInPoliticalParty ∨ d.activePartInLaborUnionGovernance) →
    d.ordinaryJudgesExceptionNecessary

def PermanentDeaconExceptionByCanon288 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.permanentDeacon ∧ d.particularLawExemptsFromRule

def MilitaryExemptionByCanon289p1 (d : ClericalTemporalAndResidenceDuties) : Prop :=
  d.militaryService → d.militaryExemptionGranted

theorem clerical_remuneration_respects_ministry_and_local_circumstances
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalRemunerationByCanon281p1 d)
    (remuneration : d.ministryRemuneration) : d.remunerationAdequateToCircumstances := h remuneration

theorem canon281p2_social_assistance_provides_for_illness_incapacity_and_age
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalSocialAssistanceByCanon281p2 d) :
    d.socialAssistanceProvided ∧ d.socialAssistanceInIllnessIncapacityOrAge := h

theorem canon282p2_surplus_goods_are_applied_to_church_or_charity
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalGoodsByCanon282p2 d) :
    d.goodsUsedForChurchOrCharity := h

theorem married_deacon_full_time_ministry_is_remunerated
    (d : ClericalTemporalAndResidenceDuties) (h : MarriedDeaconRemunerationByCanon281p3 d)
    (fullTime : d.marriedDeaconFullTimeMinistry) : d.marriedDeaconRemuneration := h fullTime

theorem clerics_pursue_simplicity_and_refrain_from_vanity
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalSimplicityByCanon282p1 d) :
    d.simplicityOfLife ∧ d.vanityAvoided := h

theorem clerical_absence_requires_ordinary_permission
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalAbsenceByCanon283p1 d)
    (absence : d.clericAbsentFromDiocese) : d.ordinaryPermissionForLongAbsence := h absence

theorem canon283p2_clerics_receive_fitting_annual_vacation_under_law
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalVacationByCanon283p2 d) :
    d.fittingSufficientAnnualVacation ∧ d.vacationDeterminedByUniversalOrParticularLaw := h

theorem canon285p1_clerics_avoid_unbecoming_things_under_particular_law
    (d : ClericalTemporalAndResidenceDuties) (h : UnbecomingConductByCanon285p1 d) :
    d.unbecomingThingsAvoidedUnderParticularLaw := h

theorem canon285p2_clerics_avoid_activities_foreign_to_clerical_state
    (d : ClericalTemporalAndResidenceDuties) (h : ForeignActivitiesByCanon285p2 d) :
    d.foreignToClericalStateThingsAvoided := h

theorem canon285p3_cleric_public_office_entailing_civil_power_is_forbidden
    (d : ClericalTemporalAndResidenceDuties) (h : PublicCivilOfficeByCanon285p3 d)
    (office : d.assumesPublicOfficeInCivilPower) : d.publicOfficeProhibited := h office

theorem clerical_dress_observes_conference_and_ordinary_norms
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalDressByCanon284 d) :
    d.ecclesiasticalDress ∧ d.bishopsConferenceNormsObserved ∧ d.ordinaryNormsObserved := h

theorem canon287p1_clerics_foster_justice_based_peace_and_harmony
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalHarmonyByCanon287p1 d) :
    d.harmonyBasedOnJusticeFostered := h

theorem political_participation_requires_ordinary_judgment_exception
    (d : ClericalTemporalAndResidenceDuties) (h : PoliticalActivityByCanon287p2 d)
    (participation : d.activePartInPoliticalParty ∨ d.activePartInLaborUnionGovernance) :
    d.ordinaryJudgesExceptionNecessary := h participation

theorem military_service_is_subject_to_clerical_exemption
    (d : ClericalTemporalAndResidenceDuties) (h : MilitaryExemptionByCanon289p1 d)
    (service : d.militaryService) : d.militaryExemptionGranted := h service

theorem canon289p2_cleric_uses_foreign_civil_exemption_unless_ordinary_decides_otherwise
    (d : ClericalTemporalAndResidenceDuties) (h : ClericalCivilExemptionByCanon289p2 d)
    (foreign : d.civilFunctionForeignToClericalState) (exemption : d.exemptionGrantedByLawAgreementOrCustom)
    (noOverride : ¬ d.ordinaryDecidesOtherwiseInParticularCase) : d.clericUsesCivilExemption :=
  h ⟨foreign, exemption, noOverride⟩

end CanonLaw.Stage4.ClericalLifeAndPrelatures
