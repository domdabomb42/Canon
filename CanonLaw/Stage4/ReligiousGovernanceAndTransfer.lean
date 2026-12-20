import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.TemporalGoods
import CanonLaw.Stage4.Governance

/-! Book II, cc.662-685 and 708-709. This module models religious common
life, authority across internal/external apostolate, entrustment agreements,
and transfer between institutes. Dismissal procedures are left to the
separate qualified legal review track. -/
namespace CanonLaw.Stage4.ReligiousGovernanceAndTransfer

structure ReligiousCommonLife where
  member : Prop
  assignedToReligiousHouse : Prop
  livesInOwnHouse : Prop
  permissionForAbsence : Prop
  illegitimateAbsenceTwelveMonths : Prop
  intentionToWithdrawFromAuthority : Prop
  majorSuperiorInformsHolySee : Prop
  instituteHasMediaNorms : Prop
  mediaDiscretionObserved : Prop
  communicationsAvoidHarmToVocation : Prop
  externalOfficeAccepted : Prop
  majorSuperiorPermission : Prop

def CommonResidenceByCanon665p1 (r : ReligiousCommonLife) : Prop :=
  (r.member ∧ r.assignedToReligiousHouse) → (r.livesInOwnHouse ∨ r.permissionForAbsence)

def AbandonmentByCanon665p2 (r : ReligiousCommonLife) : Prop :=
  (r.illegitimateAbsenceTwelveMonths ∧ r.intentionToWithdrawFromAuthority) →
    r.majorSuperiorInformsHolySee

def CommunicationByCanon666 (r : ReligiousCommonLife) : Prop :=
  r.mediaDiscretionObserved ∧ r.communicationsAvoidHarmToVocation

def ExternalOfficeByCanon671 (r : ReligiousCommonLife) : Prop :=
  r.externalOfficeAccepted → r.majorSuperiorPermission

theorem religious_common_residence_requires_house_or_permission
    (r : ReligiousCommonLife) (h : CommonResidenceByCanon665p1 r)
    (member : r.member) (assigned : r.assignedToReligiousHouse) :
    r.livesInOwnHouse ∨ r.permissionForAbsence := h ⟨member, assigned⟩

theorem prolonged_intended_abandonment_is_reported_to_holy_see
    (r : ReligiousCommonLife) (h : AbandonmentByCanon665p2 r)
    (absence : r.illegitimateAbsenceTwelveMonths) (intent : r.intentionToWithdrawFromAuthority) :
    r.majorSuperiorInformsHolySee := h ⟨absence, intent⟩

theorem external_office_requires_major_superior_permission
    (r : ReligiousCommonLife) (h : ExternalOfficeByCanon671 r)
    (office : r.externalOfficeAccepted) : r.majorSuperiorPermission := h office

theorem canon666_communications_use_proper_discretion_and_protect_vocation
    (r : ReligiousCommonLife) (h : CommunicationByCanon666 r) :
    r.mediaDiscretionObserved ∧ r.communicationsAvoidHarmToVocation := h

structure ReligiousTemporalGoods where
  member : Prop
  firstProfession : Prop
  freelyChosenAdministrator : Prop
  administrationCededBeforeProfession : Prop
  changesDispositionForJustCause : Prop
  superiorPermissionForChange : Prop
  acquisitionFromPersonalEffort : Prop
  acquisitionByInstitute : Prop
  acquisitionBelongsToInstitute : Prop
  renunciationRequiredByInstituteNature : Prop
  fullRenunciationMade : Prop
  ownershipLost : Prop
  donorIntentionObserved : Prop

def PreProfessionAdministrationByCanon668p1 (g : ReligiousTemporalGoods) : Prop :=
  (g.member ∧ g.firstProfession) →
    (g.freelyChosenAdministrator ∧ g.administrationCededBeforeProfession)

def ChangeGoodsDispositionByCanon668p2 (g : ReligiousTemporalGoods) : Prop :=
  g.changesDispositionForJustCause → g.superiorPermissionForChange

def InstituteAcquisitionByCanon668p3 (g : ReligiousTemporalGoods) : Prop :=
  (g.acquisitionFromPersonalEffort ∨ g.acquisitionByInstitute) → g.acquisitionBelongsToInstitute

def RenunciationEffectByCanon668p5 (g : ReligiousTemporalGoods) : Prop :=
  (g.renunciationRequiredByInstituteNature ∧ g.fullRenunciationMade) → g.ownershipLost

theorem first_profession_follows_prior_goods_administration_disposition
    (g : ReligiousTemporalGoods) (h : PreProfessionAdministrationByCanon668p1 g)
    (member : g.member) (profession : g.firstProfession) :
    g.freelyChosenAdministrator ∧ g.administrationCededBeforeProfession := h ⟨member, profession⟩

theorem canon668p2_change_to_goods_disposition_requires_superior_permission
    (g : ReligiousTemporalGoods) (h : ChangeGoodsDispositionByCanon668p2 g)
    (change : g.changesDispositionForJustCause) : g.superiorPermissionForChange := h change

theorem institute_acquires_goods_from_member_effort_or_institute_activity
    (g : ReligiousTemporalGoods) (h : InstituteAcquisitionByCanon668p3 g)
    (source : g.acquisitionFromPersonalEffort ∨ g.acquisitionByInstitute) :
    g.acquisitionBelongsToInstitute := h source

theorem full_renunciation_required_by_institute_nature_ends_ownership
    (g : ReligiousTemporalGoods) (h : RenunciationEffectByCanon668p5 g)
    (required : g.renunciationRequiredByInstituteNature) (renounced : g.fullRenunciationMade) :
    g.ownershipLost := h ⟨required, renounced⟩

structure ApostolicMission where
  actInNameAndMandateOfChurch : Prop
  competentEcclesiasticalAuthorityMission : Prop
  religiousSubjectToBishop : Prop
  religiousSubjectToSuperior : Prop
  workEntrustedByBishop : Prop
  writtenAgreementBetweenBishopAndSuperior : Prop
  agreementDefinesWorkAndMembers : Prop
  agreementDefinesFinancialMatters : Prop
  ecclesiasticalOfficeConferred : Prop
  bishopConfersOfficeAfterHearingSuperior : Prop
  removalJustCause : Prop
  bishopOrSuperiorCanRemove : Prop
  apostolateCoordinatedByBishopAndSuperior : Prop

def ChurchMandateByCanon675p3 (a : ApostolicMission) : Prop :=
  a.actInNameAndMandateOfChurch → a.competentEcclesiasticalAuthorityMission

def DualObedienceByCanon678p2 (a : ApostolicMission) : Prop :=
  a.religiousSubjectToBishop ∧ a.religiousSubjectToSuperior

def WrittenWorkAgreementByCanon681p2 (a : ApostolicMission) : Prop :=
  a.workEntrustedByBishop →
    (a.writtenAgreementBetweenBishopAndSuperior ∧ a.agreementDefinesWorkAndMembers ∧
      a.agreementDefinesFinancialMatters)

def OfficeConferralByCanon682p1 (a : ApostolicMission) : Prop :=
  a.ecclesiasticalOfficeConferred → a.bishopConfersOfficeAfterHearingSuperior

theorem church_mandated_apostolate_requires_competent_mission
    (a : ApostolicMission) (h : ChurchMandateByCanon675p3 a)
    (churchMandate : a.actInNameAndMandateOfChurch) :
    a.competentEcclesiasticalAuthorityMission := h churchMandate

theorem canon678p2_religious_subject_is_bound_by_bishop_and_superior
    (a : ApostolicMission) (h : DualObedienceByCanon678p2 a) :
    a.religiousSubjectToBishop ∧ a.religiousSubjectToSuperior := h

theorem entrusted_religious_work_requires_written_bishop_superior_agreement
    (a : ApostolicMission) (h : WrittenWorkAgreementByCanon681p2 a)
    (entrusted : a.workEntrustedByBishop) :
    a.writtenAgreementBetweenBishopAndSuperior ∧ a.agreementDefinesWorkAndMembers ∧
      a.agreementDefinesFinancialMatters := h entrusted

theorem ecclesiastical_office_conferral_hears_proper_superior
    (a : ApostolicMission) (h : OfficeConferralByCanon682p1 a)
    (office : a.ecclesiasticalOfficeConferred) : a.bishopConfersOfficeAfterHearingSuperior := h office

structure InstituteTransfer where
  perpetualProfessionInOrigin : Prop
  receivingInstituteConsent : Prop
  supremeModeratorsConsent : Prop
  apostolicSeeConsentIfRequired : Prop
  probationAtLeastThreeYears : Prop
  admittedToPerpetualProfessionInReceiving : Prop
  transferredMember : Prop
  originRightsContinueDuringProbation : Prop
  originObligationsContinueDuringProbation : Prop
  incorporationAtNewProfession : Prop
  oldVowsCeaseOnNewProfession : Prop

def TransferByCanon684p1 (t : InstituteTransfer) : Prop :=
  (t.perpetualProfessionInOrigin ∧ t.receivingInstituteConsent ∧ t.supremeModeratorsConsent ∧
    t.apostolicSeeConsentIfRequired) → t.transferredMember

def ProbationByCanon684p2 (t : InstituteTransfer) : Prop :=
  (t.transferredMember ∧ t.probationAtLeastThreeYears) → t.admittedToPerpetualProfessionInReceiving

def InterimStatusByCanon685p1 (t : InstituteTransfer) : Prop :=
  t.transferredMember → (t.originRightsContinueDuringProbation ∧ t.originObligationsContinueDuringProbation)

def IncorporationByCanon685p2 (t : InstituteTransfer) : Prop :=
  (t.incorporationAtNewProfession ∧ t.oldVowsCeaseOnNewProfession)

theorem perpetual_member_transfer_requires_receiving_and_senior_consents
    (t : InstituteTransfer) (h : TransferByCanon684p1 t)
    (perpetual : t.perpetualProfessionInOrigin) (receiving : t.receivingInstituteConsent)
    (moderator : t.supremeModeratorsConsent) (see : t.apostolicSeeConsentIfRequired) :
    t.transferredMember := h ⟨perpetual, receiving, moderator, see⟩

theorem canon684p2_transfer_probation_precedes_perpetual_profession
    (t : InstituteTransfer) (h : ProbationByCanon684p2 t)
    (transferred : t.transferredMember) (probation : t.probationAtLeastThreeYears) :
    t.admittedToPerpetualProfessionInReceiving := h ⟨transferred, probation⟩

theorem origin_rights_and_obligations_continue_until_new_profession
    (t : InstituteTransfer) (h : InterimStatusByCanon685p1 t)
    (transferred : t.transferredMember) :
    t.originRightsContinueDuringProbation ∧ t.originObligationsContinueDuringProbation := h transferred

theorem canon685p2_new_profession_incorporates_and_ends_old_vows
    (t : InstituteTransfer) (h : IncorporationByCanon685p2 t) :
    t.incorporationAtNewProfession ∧ t.oldVowsCeaseOnNewProfession := h

structure MajorSuperiorConference where
  commonActionUseful : Prop
  conferencePromotesInstituteLife : Prop
  statutesApprovedByHolySee : Prop
  HolySeeApprovalRequired : Prop

def ConferenceOfSuperiorsByCanon708 (c : MajorSuperiorConference) : Prop :=
  c.commonActionUseful → c.conferencePromotesInstituteLife

def ConferenceStatutesByCanon709 (c : MajorSuperiorConference) : Prop :=
  c.HolySeeApprovalRequired → c.statutesApprovedByHolySee

theorem superior_conferences_promote_common_institute_life
    (c : MajorSuperiorConference) (h : ConferenceOfSuperiorsByCanon708 c)
    (useful : c.commonActionUseful) : c.conferencePromotesInstituteLife := h useful

theorem major_superior_conference_statutes_are_approved_by_holy_see
    (c : MajorSuperiorConference) (h : ConferenceStatutesByCanon709 c)
    (required : c.HolySeeApprovalRequired) : c.statutesApprovedByHolySee := h required

/-! Religious life clauses 662-680 distinguish spiritual obligations,
institute-specific enclosure, temporal goods, apostolic character, and
diocesan authority. Conditions that require a competent judgment remain
parameters rather than being settled by the formalization. -/
structure ReligiousRuleAndPrayer where
  followsChristAsSupremeRule : Prop
  gospelFollowingExpressedInConstitutions : Prop
  contemplationAndPrayerUnion : Prop
  diligentEucharisticParticipation : Prop
  receivesEucharist : Prop
  adoresEucharisticPresence : Prop
  scriptureReading : Prop
  mentalPrayer : Prop
  liturgyOfHoursAccordingToProperLaw : Prop
  clericalHoursObligationPreserved : Prop
  otherPiousExercises : Prop
  veneratesMotherOfGod : Prop
  rosaryObserved : Prop
  annualSacredRetreat : Prop
  conversionTowardGod : Prop
  conscienceExaminedEvenDaily : Prop
  frequentPenance : Prop
  instituteSuppliesVocationNeeds : Prop
  supplyAccordingToConstitutions : Prop
  memberWearsInstituteHabit : Prop
  habitAccordingToProperLaw : Prop
  habitSignOfConsecrationAndPoverty : Prop
  clericalMember : Prop
  instituteLacksProperHabit : Prop
  clericalDressAccordingToCanon284 : Prop

def ReligiousSupremeRuleByCanon662 (r : ReligiousRuleAndPrayer) : Prop :=
  r.followsChristAsSupremeRule ∧ r.gospelFollowingExpressedInConstitutions

def ReligiousPrayerByCanon663p1 (r : ReligiousRuleAndPrayer) : Prop :=
  r.contemplationAndPrayerUnion

def ReligiousEucharisticLifeByCanon663p2 (r : ReligiousRuleAndPrayer) : Prop :=
  r.diligentEucharisticParticipation ∧ r.receivesEucharist ∧ r.adoresEucharisticPresence

def ReligiousPrayerPracticeByCanon663p3 (r : ReligiousRuleAndPrayer) : Prop :=
  r.scriptureReading ∧ r.mentalPrayer ∧ r.liturgyOfHoursAccordingToProperLaw ∧
    r.clericalHoursObligationPreserved ∧ r.otherPiousExercises

def MarianDevotionByCanon663p4 (r : ReligiousRuleAndPrayer) : Prop :=
  r.veneratesMotherOfGod ∧ r.rosaryObserved

def AnnualRetreatByCanon663p5 (r : ReligiousRuleAndPrayer) : Prop := r.annualSacredRetreat

def ReligiousConversionAndPenanceByCanon664 (r : ReligiousRuleAndPrayer) : Prop :=
  r.conversionTowardGod ∧ r.conscienceExaminedEvenDaily ∧ r.frequentPenance

def InstituteProvidesVocationNeedsByCanon670 (r : ReligiousRuleAndPrayer) : Prop :=
  r.instituteSuppliesVocationNeeds ∧ r.supplyAccordingToConstitutions

def ReligiousHabitByCanon669p1 (r : ReligiousRuleAndPrayer) : Prop :=
  r.memberWearsInstituteHabit ∧ r.habitAccordingToProperLaw ∧ r.habitSignOfConsecrationAndPoverty

def ClericalReligiousDressByCanon669p2 (r : ReligiousRuleAndPrayer) : Prop :=
  (r.clericalMember ∧ r.instituteLacksProperHabit) → r.clericalDressAccordingToCanon284

structure ReligiousCloisterAndGoods where
  houseCloisterAdaptedToMission : Prop
  cloisterDefinedByProperLaw : Prop
  memberOnlyHousePartReserved : Prop
  monasteryContemplative : Prop
  stricterCloisterObserved : Prop
  monasteryOfNuns : Prop
  entirelyContemplative : Prop
  papalCloisterObserved : Prop
  nonEntirelyContemplativeNunsMonastery : Prop
  constitutionsDefineAdaptedCloister : Prop
  cloisterAdaptedToMonasteryCharacter : Prop
  diocesanBishopHasJustCauseToEnter : Prop
  bishopPermitsOtherPersonsToEnter : Prop
  bishopPermitsNunsToLeave : Prop
  graveCauseForOtherAdmissionOrExit : Prop
  superiorConsentsToAdmissionOrExit : Prop
  necessaryLimitedPeriod : Prop
  renunciationRequiredByInstituteNature : Prop
  renunciationBeforePerpetualProfession : Prop
  renunciationCivillyValidAsFarAsPossible : Prop
  renunciationEffectiveOnProfessionDay : Prop
  perpetuallyProfessedWishesPartialOrFullRenunciation : Prop
  properLawAllowsLaterRenunciation : Prop
  supremeModeratorPermitsLaterRenunciation : Prop

def HouseCloisterByCanon667p1 (c : ReligiousCloisterAndGoods) : Prop :=
  c.houseCloisterAdaptedToMission ∧ c.cloisterDefinedByProperLaw ∧ c.memberOnlyHousePartReserved

def ContemplativeCloisterByCanon667p2 (c : ReligiousCloisterAndGoods) : Prop :=
  c.monasteryContemplative → c.stricterCloisterObserved

def NunsCloisterByCanon667p3 (c : ReligiousCloisterAndGoods) : Prop :=
  (c.monasteryOfNuns ∧ c.entirelyContemplative) → c.papalCloisterObserved

def AdaptedNunsCloisterByCanon667p3 (c : ReligiousCloisterAndGoods) : Prop :=
  c.nonEntirelyContemplativeNunsMonastery →
    (c.constitutionsDefineAdaptedCloister ∧ c.cloisterAdaptedToMonasteryCharacter)

def EpiscopalCloisterPermissionByCanon667p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.diocesanBishopHasJustCauseToEnter ∧
    (c.bishopPermitsOtherPersonsToEnter →
      (c.graveCauseForOtherAdmissionOrExit ∧ c.superiorConsentsToAdmissionOrExit ∧ c.necessaryLimitedPeriod)) ∧
    (c.bishopPermitsNunsToLeave →
      (c.graveCauseForOtherAdmissionOrExit ∧ c.superiorConsentsToAdmissionOrExit ∧ c.necessaryLimitedPeriod))

def RenunciationBeforeProfessionByCanon668p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.renunciationRequiredByInstituteNature →
    (c.renunciationBeforePerpetualProfession ∧ c.renunciationCivillyValidAsFarAsPossible ∧
      c.renunciationEffectiveOnProfessionDay)

def LaterRenunciationByCanon668p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.perpetuallyProfessedWishesPartialOrFullRenunciation →
    (c.properLawAllowsLaterRenunciation ∧ c.supremeModeratorPermitsLaterRenunciation)

structure ReligiousApostolateRelations where
  religiousMember : Prop
  clericalReligiousMember : Prop
  layInstituteOfPontificalRight : Prop
  canons277285286287289Observed : Prop
  clericalCanon279p2Observed : Prop
  permissionUnderCanon285p4Granted : Prop
  witnessOfConsecratedLife : Prop
  witnessFosteredByPrayerAndPenance : Prop
  instituteEntirelyContemplative : Prop
  summonedToActivePastoralMinistry : Prop
  worksOfContemplativeInstitute : Prop
  apostolicSpiritInWholeLife : Prop
  wholeApostolicActionInformedByReligiousSpirit : Prop
  apostolicActionProceedsFromUnionWithGod : Prop
  apostolicActionConfirmsAndFostersUnionWithGod : Prop
  layInstitute : Prop
  spiritualAndCorporalWorksOfMercy : Prop
  perseveresInVocationGrace : Prop
  instituteMissionAndWorksRetained : Prop
  prudentAdaptationToTimeAndPlace : Prop
  attachedFaithfulAssociation : Prop
  instituteAssistsAssociationInFamilySpirit : Prop
  careOfSoulsOrPublicWorshipOrApostolate : Prop
  bishopAuthorityObserved : Prop
  diocesanBishop : Prop
  religiousSuperior : Prop
  apostolateOrganized : Prop
  mutualConsultation : Prop
  mostGraveCause : Prop
  majorSuperiorNeglectedProvisionAfterNotice : Prop
  bishopProhibitsResidenceInDiocese : Prop
  caseReferredImmediatelyToHolySee : Prop
  orderedCooperationAmongInstitutesAndClergy : Prop
  diocesanBishopCoordinatesApostolate : Prop
  instituteNatureAndPurposePreserved : Prop
  diocesanBishopEntrustsWork : Prop
  entrustedWorkUnderBishopDirection : Prop
  superiorRightsUnderCanon678p2p3Preserved : Prop
  entrustedOffice : Prop
  entrustingAuthorityRemovesAfterInformingSuperior : Prop
  superiorRemovesAfterInformingEntrustingAuthority : Prop
  pastoralVisitationOrNecessity : Prop
  churchOrOratoryHabituallyFrequentedByFaithful : Prop
  schoolEntrustedToReligious : Prop
  otherWorkEntrustedToReligious : Prop
  otherWorkIsReligiousOrCharitableAndSpiritualOrTemporal : Prop
  schoolOpenOnlyToInstituteStudents : Prop
  bishopHasCanon683p1VisitationFaculty : Prop
  visitationMayBePersonallyOrByDelegate : Prop
  bishopVisitsWork : Prop
  abuseDiscovered : Prop
  superiorWarnedInVain : Prop
  bishopProvidesRemedyOnOwnAuthority : Prop

def ReligiousObligationsByCanon672 (r : ReligiousApostolateRelations) : Prop :=
  r.religiousMember → (r.canons277285286287289Observed ∧
    (r.clericalReligiousMember → r.clericalCanon279p2Observed) ∧
    (r.layInstituteOfPontificalRight → r.permissionUnderCanon285p4Granted))

def ReligiousWitnessByCanon673 (r : ReligiousApostolateRelations) : Prop :=
  r.witnessOfConsecratedLife ∧ r.witnessFosteredByPrayerAndPenance

def ContemplativeMinistryProtectionByCanon674 (r : ReligiousApostolateRelations) : Prop :=
  r.instituteEntirelyContemplative → ¬ r.summonedToActivePastoralMinistry

def ApostolicInstituteLifeByCanon675p1 (r : ReligiousApostolateRelations) : Prop :=
  r.apostolicSpiritInWholeLife ∧ r.wholeApostolicActionInformedByReligiousSpirit

def ApostolicUnionByCanon675p2 (r : ReligiousApostolateRelations) : Prop :=
  r.apostolicActionProceedsFromUnionWithGod ∧ r.apostolicActionConfirmsAndFostersUnionWithGod

def LayInstituteMercyByCanon676 (r : ReligiousApostolateRelations) : Prop :=
  r.layInstitute → (r.spiritualAndCorporalWorksOfMercy ∧ r.perseveresInVocationGrace)

def MissionRetentionByCanon677p1 (r : ReligiousApostolateRelations) : Prop :=
  r.instituteMissionAndWorksRetained ∧ r.prudentAdaptationToTimeAndPlace

def AssociationAssistanceByCanon677p2 (r : ReligiousApostolateRelations) : Prop :=
  r.attachedFaithfulAssociation → r.instituteAssistsAssociationInFamilySpirit

def BishopAuthorityOverApostolateByCanon678p1 (r : ReligiousApostolateRelations) : Prop :=
  r.careOfSoulsOrPublicWorshipOrApostolate → r.bishopAuthorityObserved

def MutualConsultationByCanon678p3 (r : ReligiousApostolateRelations) : Prop :=
  (r.diocesanBishop ∧ r.religiousSuperior ∧ r.apostolateOrganized) → r.mutualConsultation

def EpiscopalResidenceProhibitionByCanon679 (r : ReligiousApostolateRelations) : Prop :=
  (r.mostGraveCause ∧ r.majorSuperiorNeglectedProvisionAfterNotice) →
    (r.bishopProhibitsResidenceInDiocese ∧ r.caseReferredImmediatelyToHolySee)

def ApostolicCoordinationByCanon680 (r : ReligiousApostolateRelations) : Prop :=
  r.orderedCooperationAmongInstitutesAndClergy ∧ r.diocesanBishopCoordinatesApostolate ∧
    r.instituteNatureAndPurposePreserved

def EntrustedWorkAuthorityByCanon681p1 (r : ReligiousApostolateRelations) : Prop :=
  r.diocesanBishopEntrustsWork →
    (r.entrustedWorkUnderBishopDirection ∧ r.superiorRightsUnderCanon678p2p3Preserved)

def RemovalOfEntrustedOfficeByCanon682p2 (r : ReligiousApostolateRelations) : Prop :=
  r.entrustedOffice →
    (r.entrustingAuthorityRemovesAfterInformingSuperior ∨
      r.superiorRemovesAfterInformingEntrustingAuthority)

def EpiscopalVisitationByCanon683p1 (r : ReligiousApostolateRelations) : Prop :=
  (r.pastoralVisitationOrNecessity ∧
    (r.churchOrOratoryHabituallyFrequentedByFaithful ∨
      (r.schoolEntrustedToReligious ∧ ¬ r.schoolOpenOnlyToInstituteStudents) ∨
      (r.otherWorkEntrustedToReligious ∧
        r.otherWorkIsReligiousOrCharitableAndSpiritualOrTemporal))) →
      (r.bishopHasCanon683p1VisitationFaculty ∧ r.visitationMayBePersonallyOrByDelegate)

def EpiscopalRemedyByCanon683p2 (r : ReligiousApostolateRelations) : Prop :=
  (r.abuseDiscovered ∧ r.superiorWarnedInVain) → r.bishopProvidesRemedyOnOwnAuthority

theorem canon662_religious_following_of_christ_is_expressed_in_constitutions
    (r : ReligiousRuleAndPrayer) (h : ReligiousSupremeRuleByCanon662 r) :
    r.followsChristAsSupremeRule ∧ r.gospelFollowingExpressedInConstitutions := h

theorem canon663p1_contemplation_and_prayer_union_is_first_duty
    (r : ReligiousRuleAndPrayer) (h : ReligiousPrayerByCanon663p1 r) : r.contemplationAndPrayerUnion := h

theorem canon663p2_eucharistic_participation_includes_communion_and_adoration
    (r : ReligiousRuleAndPrayer) (h : ReligiousEucharisticLifeByCanon663p2 r) :
    r.diligentEucharisticParticipation ∧ r.receivesEucharist ∧ r.adoresEucharisticPresence := h

theorem canon663p3_scripture_hours_and_piety_observe_proper_law_and_clerical_duty
    (r : ReligiousRuleAndPrayer) (h : ReligiousPrayerPracticeByCanon663p3 r) :
    r.scriptureReading ∧ r.mentalPrayer ∧ r.liturgyOfHoursAccordingToProperLaw ∧
      r.clericalHoursObligationPreserved ∧ r.otherPiousExercises := h

theorem canon663p4_marian_veneration_includes_rosary
    (r : ReligiousRuleAndPrayer) (h : MarianDevotionByCanon663p4 r) :
    r.veneratesMotherOfGod ∧ r.rosaryObserved := h

theorem canon663p5_religious_observe_annual_retreat
    (r : ReligiousRuleAndPrayer) (h : AnnualRetreatByCanon663p5 r) : r.annualSacredRetreat := h

theorem canon664_conversion_examination_and_frequent_penance_are_joint_practices
    (r : ReligiousRuleAndPrayer) (h : ReligiousConversionAndPenanceByCanon664 r) :
    r.conversionTowardGod ∧ r.conscienceExaminedEvenDaily ∧ r.frequentPenance := h

theorem canon667p1_cloister_is_adapted_by_proper_law_with_member_only_space
    (c : ReligiousCloisterAndGoods) (h : HouseCloisterByCanon667p1 c) :
    c.houseCloisterAdaptedToMission ∧ c.cloisterDefinedByProperLaw ∧ c.memberOnlyHousePartReserved := h

theorem canon667p2_contemplative_monasteries_observe_stricter_cloister
    (c : ReligiousCloisterAndGoods) (h : ContemplativeCloisterByCanon667p2 c)
    (contemplative : c.monasteryContemplative) : c.stricterCloisterObserved := h contemplative

theorem canon667p3_fully_contemplative_nuns_observe_papal_cloister
    (c : ReligiousCloisterAndGoods) (h : NunsCloisterByCanon667p3 c)
    (nuns : c.monasteryOfNuns) (contemplative : c.entirelyContemplative) : c.papalCloisterObserved :=
  h ⟨nuns, contemplative⟩

theorem canon667p3_other_nuns_monasteries_define_character_appropriate_cloister
    (c : ReligiousCloisterAndGoods) (h : AdaptedNunsCloisterByCanon667p3 c)
    (otherMonastery : c.nonEntirelyContemplativeNunsMonastery) :
    c.constitutionsDefineAdaptedCloister ∧ c.cloisterAdaptedToMonasteryCharacter := h otherMonastery

theorem canon667p4_nonmember_cloister_access_is_cause_and_duration_limited
    (c : ReligiousCloisterAndGoods) (h : EpiscopalCloisterPermissionByCanon667p4 c) :
    c.diocesanBishopHasJustCauseToEnter ∧
      (c.bishopPermitsOtherPersonsToEnter ->
        (c.graveCauseForOtherAdmissionOrExit ∧ c.superiorConsentsToAdmissionOrExit ∧ c.necessaryLimitedPeriod)) ∧
      (c.bishopPermitsNunsToLeave ->
        (c.graveCauseForOtherAdmissionOrExit ∧ c.superiorConsentsToAdmissionOrExit ∧ c.necessaryLimitedPeriod)) := h

theorem canon668p4_required_renunciation_precedes_profession_and_takes_effect_on_it
    (c : ReligiousCloisterAndGoods) (h : RenunciationBeforeProfessionByCanon668p4 c)
    (required : c.renunciationRequiredByInstituteNature) :
    c.renunciationBeforePerpetualProfession ∧ c.renunciationCivillyValidAsFarAsPossible ∧
      c.renunciationEffectiveOnProfessionDay := h required

theorem canon668p4_later_renunciation_requires_proper_law_and_moderator_permission
    (c : ReligiousCloisterAndGoods) (h : LaterRenunciationByCanon668p4 c)
    (wishes : c.perpetuallyProfessedWishesPartialOrFullRenunciation) :
    c.properLawAllowsLaterRenunciation ∧ c.supremeModeratorPermitsLaterRenunciation := h wishes

theorem canon669p1_habit_is_proper_law_governed_sign_of_consecration_and_poverty
    (r : ReligiousRuleAndPrayer) (h : ReligiousHabitByCanon669p1 r) :
    r.memberWearsInstituteHabit ∧ r.habitAccordingToProperLaw ∧ r.habitSignOfConsecrationAndPoverty := h

theorem canon669p2_cleric_without_institute_habit_observes_clerical_dress_norm
    (r : ReligiousRuleAndPrayer) (h : ClericalReligiousDressByCanon669p2 r)
    (cleric : r.clericalMember) (none : r.instituteLacksProperHabit) :
    r.clericalDressAccordingToCanon284 := h ⟨cleric, none⟩

theorem canon670_institute_supplies_vocation_needs_under_constitutions
    (r : ReligiousRuleAndPrayer) (h : InstituteProvidesVocationNeedsByCanon670 r) :
    r.instituteSuppliesVocationNeeds ∧ r.supplyAccordingToConstitutions := h

theorem canon672_religious_obligations_retain_clerical_and_permission_conditions
    (r : ReligiousApostolateRelations) (h : ReligiousObligationsByCanon672 r)
    (member : r.religiousMember) :
    r.canons277285286287289Observed ∧
      (r.clericalReligiousMember → r.clericalCanon279p2Observed) ∧
      (r.layInstituteOfPontificalRight → r.permissionUnderCanon285p4Granted) := h member

theorem canon673_consecrated_witness_is_fostered_by_prayer_and_penance
    (r : ReligiousApostolateRelations) (h : ReligiousWitnessByCanon673 r) :
    r.witnessOfConsecratedLife ∧ r.witnessFosteredByPrayerAndPenance := h

theorem canon674_entirely_contemplative_member_is_not_summoned_to_active_pastoral_ministry
    (r : ReligiousApostolateRelations) (h : ContemplativeMinistryProtectionByCanon674 r)
    (contemplative : r.instituteEntirelyContemplative) :
    ¬ r.summonedToActivePastoralMinistry := h contemplative

theorem canon675p1_apostolic_institute_unifies_whole_life_and_action
    (r : ReligiousApostolateRelations) (h : ApostolicInstituteLifeByCanon675p1 r) :
    r.apostolicSpiritInWholeLife ∧ r.wholeApostolicActionInformedByReligiousSpirit := h

theorem canon675p2_apostolic_action_proceeds_from_and_fosters_union_with_god
    (r : ReligiousApostolateRelations) (h : ApostolicUnionByCanon675p2 r) :
    r.apostolicActionProceedsFromUnionWithGod ∧ r.apostolicActionConfirmsAndFostersUnionWithGod := h

theorem canon676_lay_institutes_persevere_through_works_of_mercy
    (r : ReligiousApostolateRelations) (h : LayInstituteMercyByCanon676 r)
    (lay : r.layInstitute) : r.spiritualAndCorporalWorksOfMercy ∧ r.perseveresInVocationGrace := h lay

theorem canon677p1_mission_is_retained_and_prudently_adapted
    (r : ReligiousApostolateRelations) (h : MissionRetentionByCanon677p1 r) :
    r.instituteMissionAndWorksRetained ∧ r.prudentAdaptationToTimeAndPlace := h

theorem canon677p2_institute_assists_associated_faithful_in_family_spirit
    (r : ReligiousApostolateRelations) (h : AssociationAssistanceByCanon677p2 r)
    (association : r.attachedFaithfulAssociation) : r.instituteAssistsAssociationInFamilySpirit := h association

theorem canon678p1_bishop_authority_applies_to_pastoral_worship_and_apostolate
    (r : ReligiousApostolateRelations) (h : BishopAuthorityOverApostolateByCanon678p1 r)
    (matter : r.careOfSoulsOrPublicWorshipOrApostolate) : r.bishopAuthorityObserved := h matter

theorem canon678p3_bishop_and_superior_mutually_consult_on_apostolate
    (r : ReligiousApostolateRelations) (h : MutualConsultationByCanon678p3 r)
    (bishop : r.diocesanBishop) (superior : r.religiousSuperior) (organized : r.apostolateOrganized) :
    r.mutualConsultation := h ⟨bishop, superior, organized⟩

theorem canon679_residence_prohibition_requires_extreme_cause_and_immediate_reference
    (r : ReligiousApostolateRelations) (h : EpiscopalResidenceProhibitionByCanon679 r)
    (cause : r.mostGraveCause) (neglect : r.majorSuperiorNeglectedProvisionAfterNotice) :
    r.bishopProhibitsResidenceInDiocese ∧ r.caseReferredImmediatelyToHolySee := h ⟨cause, neglect⟩

theorem canon680_diocesan_coordination_preserves_institute_character
    (r : ReligiousApostolateRelations) (h : ApostolicCoordinationByCanon680 r) :
    r.orderedCooperationAmongInstitutesAndClergy ∧ r.diocesanBishopCoordinatesApostolate ∧
      r.instituteNatureAndPurposePreserved := h

theorem canon681p1_entrusted_work_is_under_bishop_direction_without_erasing_superior_rights
    (r : ReligiousApostolateRelations) (h : EntrustedWorkAuthorityByCanon681p1 r)
    (entrusted : r.diocesanBishopEntrustsWork) :
    r.entrustedWorkUnderBishopDirection ∧ r.superiorRightsUnderCanon678p2p3Preserved := h entrusted

theorem canon682p2_either_authority_can_remove_after_notifying_the_other
    (r : ReligiousApostolateRelations) (h : RemovalOfEntrustedOfficeByCanon682p2 r)
    (office : r.entrustedOffice) :
    r.entrustingAuthorityRemovesAfterInformingSuperior ∨
      r.superiorRemovesAfterInformingEntrustingAuthority := h office

theorem canon683p1_eligible_work_is_within_bishops_visitation_faculty
    (r : ReligiousApostolateRelations) (h : EpiscopalVisitationByCanon683p1 r)
    (visit : r.pastoralVisitationOrNecessity)
    (work : r.churchOrOratoryHabituallyFrequentedByFaithful \/
      (r.schoolEntrustedToReligious /\ ¬ r.schoolOpenOnlyToInstituteStudents) \/
      (r.otherWorkEntrustedToReligious /\
        r.otherWorkIsReligiousOrCharitableAndSpiritualOrTemporal)) :
    r.bishopHasCanon683p1VisitationFaculty /\ r.visitationMayBePersonallyOrByDelegate :=
  h ⟨visit, work⟩

theorem canon683p2_bishop_may_remedy_abuse_after_warning_is_futile
    (r : ReligiousApostolateRelations) (h : EpiscopalRemedyByCanon683p2 r)
    (abuse : r.abuseDiscovered) (warned : r.superiorWarnedInVain) : r.bishopProvidesRemedyOnOwnAuthority :=
  h ⟨abuse, warned⟩

structure AutonomousMonasteryTransfer where
  transferWithinSameInstituteOrFederation : Prop
  originMajorSuperiorConsents : Prop
  receivingMajorSuperiorConsents : Prop
  receivingChapterConsents : Prop
  otherProperLawRequirementsObserved : Prop
  requiredConsentsSuffice : Prop
  newProfessionRequired : Prop
  properLawDefinesProbationTimeAndMode : Prop
  probationPrecedesProfessionInNewInstitute : Prop
  transferBetweenReligiousAndSecularForm : Prop
  holySeePermissionGranted : Prop
  holySeeMandatesObserved : Prop

def AutonomousMonasteryTransferByCanon684p3 (t : AutonomousMonasteryTransfer) : Prop :=
  t.transferWithinSameInstituteOrFederation →
    (t.originMajorSuperiorConsents ∧ t.receivingMajorSuperiorConsents ∧ t.receivingChapterConsents ∧
      t.otherProperLawRequirementsObserved ∧ t.requiredConsentsSuffice ∧ ¬ t.newProfessionRequired)

def TransferProbationByCanon684p4 (t : AutonomousMonasteryTransfer) : Prop :=
  t.properLawDefinesProbationTimeAndMode ∧ t.probationPrecedesProfessionInNewInstitute

def CrossFormTransferByCanon684p5 (t : AutonomousMonasteryTransfer) : Prop :=
  t.transferBetweenReligiousAndSecularForm →
    (t.holySeePermissionGranted ∧ t.holySeeMandatesObserved)

theorem canon684p3_autonomous_monastery_transfer_uses_both_superiors_and_receiving_chapter
    (t : AutonomousMonasteryTransfer) (h : AutonomousMonasteryTransferByCanon684p3 t)
    (transfer : t.transferWithinSameInstituteOrFederation) :
    t.originMajorSuperiorConsents ∧ t.receivingMajorSuperiorConsents ∧ t.receivingChapterConsents ∧
      t.otherProperLawRequirementsObserved ∧ t.requiredConsentsSuffice ∧ ¬ t.newProfessionRequired := h transfer

theorem canon684p4_proper_law_sets_preprofession_probation_time_and_manner
    (t : AutonomousMonasteryTransfer) (h : TransferProbationByCanon684p4 t) :
    t.properLawDefinesProbationTimeAndMode ∧ t.probationPrecedesProfessionInNewInstitute := h

theorem canon684p5_cross_form_transfer_requires_see_permission_and_mandates
    (t : AutonomousMonasteryTransfer) (h : CrossFormTransferByCanon684p5 t)
    (transfer : t.transferBetweenReligiousAndSecularForm) :
    t.holySeePermissionGranted ∧ t.holySeeMandatesObserved := h transfer

end CanonLaw.Stage4.ReligiousGovernanceAndTransfer
