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
  livesInOwnHouse : Prop
  observesCommonLifeInOwnHouse : Prop
  absentFromOwnHouse : Prop
  permissionOfOwnSuperiorForAbsence : Prop
  lengthyAbsenceFromAssignedOwnHouse : Prop
  lengthyAbsenceProposedFromAssignedOwnHouse : Prop
  lengthyAbsenceGrantorIsMajorSuperior : Prop
  consentOfMajorSuperiorsOwnCouncil : Prop
  justCauseForLengthyAbsence : Prop
  lengthyAbsencePermissionActuallyGranted : Prop
  proposedLengthyAbsenceCompletedYears : Nat
  proposedLengthyAbsenceHasResidualTime : Prop
  lengthyAbsenceForCaringForIllHealth : Prop
  lengthyAbsenceForStudies : Prop
  lengthyAbsenceForInstituteNamedApostolate : Prop
  illegitimatelyAbsentFromReligiousHouse : Prop
  intentionToWithdrawFromAuthority : Prop
  sameSuperiorsSolicitouslySeekMember : Prop
  sameSuperiorsHelpMemberReturn : Prop
  sameSuperiorsHelpMemberPersevereInVocation : Prop
  instituteHasMediaNorms : Prop
  usesMeansOfSocialCommunication : Prop
  mediaDiscretionObserved : Prop
  communicationHarmfulToOwnVocation : Prop
  communicationDangerousToConsecratedChastity : Prop
  externalOfficeAccepted : Prop
  externalFunctionAccepted : Prop
  legitimateSuperiorPermissionForAcceptance : Prop

def LongAbsenceDurationConditionByCanon665p1 (r : ReligiousCommonLife) : Prop :=
  r.proposedLengthyAbsenceCompletedYears < 1 ∨
  (r.proposedLengthyAbsenceCompletedYears = 1 ∧ ¬ r.proposedLengthyAbsenceHasResidualTime) ∨
  r.lengthyAbsenceForCaringForIllHealth ∨ r.lengthyAbsenceForStudies ∨
  r.lengthyAbsenceForInstituteNamedApostolate

/-- Permission for lengthy absence from the member's legitimately assigned
religious house. Another institute house only becomes the member's own house
through legitimate assignment. The three reasons affect the duration cap. -/
def LongAbsenceAuthorizationByCanon665p1 (r : ReligiousCommonLife) : Prop :=
  r.member ∧ r.lengthyAbsenceProposedFromAssignedOwnHouse ∧
  r.lengthyAbsenceGrantorIsMajorSuperior ∧ r.consentOfMajorSuperiorsOwnCouncil ∧
  r.justCauseForLengthyAbsence ∧ LongAbsenceDurationConditionByCanon665p1 r

def OwnHouseAbsenceAuthorizedByCanon665p1 (r : ReligiousCommonLife) : Prop :=
  r.permissionOfOwnSuperiorForAbsence ∨
  (r.lengthyAbsencePermissionActuallyGranted ∧ LongAbsenceAuthorizationByCanon665p1 r)

def CommonResidenceByCanon665p1 (r : ReligiousCommonLife) : Prop :=
  r.member →
    (r.livesInOwnHouse ∨ OwnHouseAbsenceAuthorizedByCanon665p1 r) ∧
    (r.livesInOwnHouse → r.observesCommonLifeInOwnHouse) ∧
    (r.absentFromOwnHouse → OwnHouseAbsenceAuthorizedByCanon665p1 r) ∧
    (r.lengthyAbsenceFromAssignedOwnHouse →
      r.lengthyAbsencePermissionActuallyGranted ∧ LongAbsenceAuthorizationByCanon665p1 r)

def AbandonmentByCanon665p2 (r : ReligiousCommonLife) : Prop :=
  (r.member ∧ r.illegitimatelyAbsentFromReligiousHouse ∧ r.intentionToWithdrawFromAuthority) →
    r.sameSuperiorsSolicitouslySeekMember ∧ r.sameSuperiorsHelpMemberReturn ∧
    r.sameSuperiorsHelpMemberPersevereInVocation

/-- Whether the two descriptors in canon 666 are read cumulatively
or as separate prohibited categories is explicit pending review. -/
inductive CommunicationRiskScope
  | jointDescriptors
  | independentCategories

def CommunicationRiskByCanon666 (r : ReligiousCommonLife) (scope : CommunicationRiskScope) : Prop :=
  match scope with
  | .jointDescriptors =>
    r.communicationHarmfulToOwnVocation ∧ r.communicationDangerousToConsecratedChastity
  | .independentCategories =>
    r.communicationHarmfulToOwnVocation ∨ r.communicationDangerousToConsecratedChastity

def CommunicationByCanon666 (r : ReligiousCommonLife) (scope : CommunicationRiskScope) : Prop :=
  (r.member ∧ r.usesMeansOfSocialCommunication) →
    r.mediaDiscretionObserved ∧ ¬ CommunicationRiskByCanon666 r scope

def ExternalOfficeByCanon671 (r : ReligiousCommonLife) : Prop :=
  r.member ∧ (r.externalOfficeAccepted ∨ r.externalFunctionAccepted) →
    r.legitimateSuperiorPermissionForAcceptance

theorem religious_common_residence_requires_house_or_permission
    (r : ReligiousCommonLife) (h : CommonResidenceByCanon665p1 r)
    (member : r.member) :
    r.livesInOwnHouse ∨ OwnHouseAbsenceAuthorizedByCanon665p1 r :=
  (h member).1

theorem canon665p1_lengthy_absence_requires_grant_and_authorization
    (r : ReligiousCommonLife) (h : CommonResidenceByCanon665p1 r)
    (member : r.member) (lengthy : r.lengthyAbsenceFromAssignedOwnHouse) :
    r.lengthyAbsencePermissionActuallyGranted ∧ LongAbsenceAuthorizationByCanon665p1 r :=
  (h member).2.2.2 lengthy

theorem canon665p2_superiors_seek_and_help_member_return_and_persevere
    (r : ReligiousCommonLife) (h : AbandonmentByCanon665p2 r)
    (member : r.member) (absence : r.illegitimatelyAbsentFromReligiousHouse)
    (intent : r.intentionToWithdrawFromAuthority) :
    r.sameSuperiorsSolicitouslySeekMember ∧ r.sameSuperiorsHelpMemberReturn ∧
    r.sameSuperiorsHelpMemberPersevereInVocation :=
  h ⟨member, absence, intent⟩

theorem canon671_external_function_or_office_requires_legitimate_superior_permission
    (r : ReligiousCommonLife) (h : ExternalOfficeByCanon671 r)
    (member : r.member) (accepted : r.externalOfficeAccepted ∨ r.externalFunctionAccepted) :
    r.legitimateSuperiorPermissionForAcceptance :=
  h ⟨member, accepted⟩

theorem canon666_communications_use_proper_discretion_and_protect_vocation
    (r : ReligiousCommonLife) (scope : CommunicationRiskScope)
    (h : CommunicationByCanon666 r scope)
    (member : r.member) (uses : r.usesMeansOfSocialCommunication) :
    r.mediaDiscretionObserved ∧ ¬ CommunicationRiskByCanon666 r scope :=
  h ⟨member, uses⟩

structure ReligiousTemporalGoods where
  member : Prop
  firstProfession : Prop
  perpetualProfession : Prop
  freelyChosenAdministrator : Prop
  administrationCededBeforeProfession : Prop
  constitutionsProvideOtherwiseForUseAndUsufruct : Prop
  freelyDisposedUseBeforeFirstProfession : Prop
  freelyDisposedUsufructBeforeFirstProfession : Prop
  testamentMadeBeforePerpetualProfession : Prop
  testamentValidAlsoInCivilLaw : Prop
  changesDisposition : Prop
  justCauseForDispositionChange : Prop
  superiorPermissionForChange : Prop
  performsActRegardingTemporalGoods : Prop
  superiorPermissionForTemporalGoodsAct : Prop
  permittingSuperiorCompetentUnderProperLaw : Prop
  acquisitionFromPersonalEffort : Prop
  acquisitionByReasonOfInstitute : Prop
  acquisitionFromPension : Prop
  acquisitionFromSubsidy : Prop
  acquisitionFromInsurance : Prop
  properLawProvidesOtherwiseForPensionSubsidyInsurance : Prop
  acquisitionBelongsToInstitute : Prop
  renunciationRequiredByInstituteNature : Prop
  fullRenunciationMade : Prop
  professedReligious : Prop
  capacityToAcquire : Prop
  capacityToPossess : Prop
  actContraryToVowOfPoverty : Prop
  actValid : Prop
  accruesAfterRenunciation : Prop
  accrualCededToInstituteAccordingToProperLaw : Prop
  donorIntentionObserved : Prop

def PreProfessionAdministrationByCanon668p1 (g : ReligiousTemporalGoods) : Prop :=
  (g.firstProfession →
    g.freelyChosenAdministrator ∧ g.administrationCededBeforeProfession ∧
      (¬ g.constitutionsProvideOtherwiseForUseAndUsufruct →
        g.freelyDisposedUseBeforeFirstProfession ∧ g.freelyDisposedUsufructBeforeFirstProfession)) ∧
  (g.perpetualProfession → g.testamentMadeBeforePerpetualProfession ∧ g.testamentValidAlsoInCivilLaw)

def ChangeGoodsDispositionByCanon668p2 (g : ReligiousTemporalGoods) : Prop :=
  (g.changesDisposition →
    g.justCauseForDispositionChange ∧ g.superiorPermissionForChange ∧
      g.permittingSuperiorCompetentUnderProperLaw) ∧
  (g.performsActRegardingTemporalGoods →
    g.superiorPermissionForTemporalGoodsAct ∧ g.permittingSuperiorCompetentUnderProperLaw)

def InstituteAcquisitionByCanon668p3 (g : ReligiousTemporalGoods) : Prop :=
  (g.member ∧ (g.acquisitionFromPersonalEffort ∨ g.acquisitionByReasonOfInstitute) →
    g.acquisitionBelongsToInstitute) ∧
  (g.member ∧ (g.acquisitionFromPension ∨ g.acquisitionFromSubsidy ∨ g.acquisitionFromInsurance) ∧
    ¬ g.properLawProvidesOtherwiseForPensionSubsidyInsurance → g.acquisitionBelongsToInstitute)

def RenunciationEffectByCanon668p5 (g : ReligiousTemporalGoods) : Prop :=
  (g.professedReligious ∧ g.renunciationRequiredByInstituteNature ∧ g.fullRenunciationMade) →
    ¬ g.capacityToAcquire ∧ ¬ g.capacityToPossess ∧
      (g.actContraryToVowOfPoverty → ¬ g.actValid) ∧
      (g.accruesAfterRenunciation → g.accrualCededToInstituteAccordingToProperLaw)

theorem first_profession_follows_prior_goods_administration_disposition
    (g : ReligiousTemporalGoods) (h : PreProfessionAdministrationByCanon668p1 g)
    (profession : g.firstProfession) :
    g.freelyChosenAdministrator ∧ g.administrationCededBeforeProfession ∧
      (¬ g.constitutionsProvideOtherwiseForUseAndUsufruct →
        g.freelyDisposedUseBeforeFirstProfession ∧ g.freelyDisposedUsufructBeforeFirstProfession) :=
  h.1 profession

theorem canon668p1_civilly_valid_testament_must_precede_perpetual_profession
    (g : ReligiousTemporalGoods) (h : PreProfessionAdministrationByCanon668p1 g)
    (profession : g.perpetualProfession) :
    g.testamentMadeBeforePerpetualProfession ∧ g.testamentValidAlsoInCivilLaw :=
  h.2 profession

theorem canon668p2_change_to_goods_disposition_requires_superior_permission
    (g : ReligiousTemporalGoods) (h : ChangeGoodsDispositionByCanon668p2 g)
    (change : g.changesDisposition) :
    g.justCauseForDispositionChange ∧ g.superiorPermissionForChange ∧
      g.permittingSuperiorCompetentUnderProperLaw := h.1 change

theorem canon668p2_any_temporal_goods_act_requires_competent_superior_permission
    (g : ReligiousTemporalGoods) (h : ChangeGoodsDispositionByCanon668p2 g)
    (act : g.performsActRegardingTemporalGoods) :
    g.superiorPermissionForTemporalGoodsAct ∧ g.permittingSuperiorCompetentUnderProperLaw :=
  h.2 act

theorem institute_acquires_goods_from_member_effort_or_institute_activity
    (g : ReligiousTemporalGoods) (h : InstituteAcquisitionByCanon668p3 g)
    (member : g.member) (source : g.acquisitionFromPersonalEffort ∨ g.acquisitionByReasonOfInstitute) :
    g.acquisitionBelongsToInstitute := h.1 ⟨member, source⟩

theorem canon668p3_pension_subsidy_insurance_accrue_to_institute_unless_proper_law_otherwise
    (g : ReligiousTemporalGoods) (h : InstituteAcquisitionByCanon668p3 g)
    (member : g.member)
    (source : g.acquisitionFromPension ∨ g.acquisitionFromSubsidy ∨ g.acquisitionFromInsurance)
    (defaultRule : ¬ g.properLawProvidesOtherwiseForPensionSubsidyInsurance) :
    g.acquisitionBelongsToInstitute := h.2 ⟨member, source, defaultRule⟩

theorem canon668p5_full_renunciation_ends_capacity_and_invalidates_acts_contrary_to_poverty
    (g : ReligiousTemporalGoods) (h : RenunciationEffectByCanon668p5 g)
    (professed : g.professedReligious) (required : g.renunciationRequiredByInstituteNature)
    (renounced : g.fullRenunciationMade) :
    ¬ g.capacityToAcquire ∧ ¬ g.capacityToPossess ∧
      (g.actContraryToVowOfPoverty → ¬ g.actValid) :=
  ⟨(h ⟨professed, required, renounced⟩).1, (h ⟨professed, required, renounced⟩).2.1,
    (h ⟨professed, required, renounced⟩).2.2.1⟩

theorem canon668p5_post_renunciation_accruals_ceded_to_institute_under_proper_law
    (g : ReligiousTemporalGoods) (h : RenunciationEffectByCanon668p5 g)
    (professed : g.professedReligious) (required : g.renunciationRequiredByInstituteNature)
    (renounced : g.fullRenunciationMade) (accrues : g.accruesAfterRenunciation) :
    g.accrualCededToInstituteAccordingToProperLaw :=
  (h ⟨professed, required, renounced⟩).2.2.2 accrues

structure ApostolicMission where
  isApostolicAction : Prop
  actionExercisedInNameOfChurch : Prop
  actionExercisedByMandateOfChurch : Prop
  actionCarriedOutInCommunionOfChurch : Prop
  religiousMemberExercisesExternalApostolate : Prop
  religiousSubjectToOwnSuperiors : Prop
  religiousRemainsFaithfulToInstituteDiscipline : Prop
  caseWarrantsBishopUrgingThisObligation : Prop
  bishopUrgesThisObligation : Prop
  workEntrustedToReligiousByDiocesanBishop : Prop
  writtenAgreementBetweenDiocesanBishopAndCompetentInstituteSuperior : Prop
  agreementExpresslyAndAccuratelyDefinesWorkToBeAccomplished : Prop
  agreementExpresslyAndAccuratelyDefinesMembersAssignedToWork : Prop
  agreementExpresslyAndAccuratelyDefinesEconomicMatters : Prop
  ecclesiasticalOfficeInDioceseConferredOnReligiousMember : Prop
  diocesanBishopAppointsReligiousMember : Prop
  competentSuperiorPresentsReligiousMember : Prop
  competentSuperiorAssentsToAppointment : Prop
  removalJustCause : Prop
  bishopOrSuperiorCanRemove : Prop
  apostolateCoordinatedByBishopAndSuperior : Prop

def ChurchMandateByCanon675p3 (a : ApostolicMission) : Prop :=
  a.isApostolicAction → a.actionExercisedInNameOfChurch ∧
    a.actionExercisedByMandateOfChurch ∧ a.actionCarriedOutInCommunionOfChurch

def DualObedienceByCanon678p2 (a : ApostolicMission) : Prop :=
  a.religiousMemberExercisesExternalApostolate →
    a.religiousSubjectToOwnSuperiors ∧ a.religiousRemainsFaithfulToInstituteDiscipline ∧
      (a.caseWarrantsBishopUrgingThisObligation → a.bishopUrgesThisObligation)

def WrittenWorkAgreementByCanon681p2 (a : ApostolicMission) : Prop :=
  a.workEntrustedToReligiousByDiocesanBishop →
    a.writtenAgreementBetweenDiocesanBishopAndCompetentInstituteSuperior ∧
      a.agreementExpresslyAndAccuratelyDefinesWorkToBeAccomplished ∧
      a.agreementExpresslyAndAccuratelyDefinesMembersAssignedToWork ∧
      a.agreementExpresslyAndAccuratelyDefinesEconomicMatters

def OfficeConferralByCanon682p1 (a : ApostolicMission) : Prop :=
  a.ecclesiasticalOfficeInDioceseConferredOnReligiousMember →
    a.diocesanBishopAppointsReligiousMember ∧
      (a.competentSuperiorPresentsReligiousMember ∨ a.competentSuperiorAssentsToAppointment)

theorem canon675p3_apostolic_action_in_name_mandate_and_communion_of_church
    (a : ApostolicMission) (h : ChurchMandateByCanon675p3 a)
    (apostolic : a.isApostolicAction) :
    a.actionExercisedInNameOfChurch ∧ a.actionExercisedByMandateOfChurch ∧
      a.actionCarriedOutInCommunionOfChurch :=
  h apostolic

theorem canon678p2_external_apostolate_retains_own_superiors_and_discipline
    (a : ApostolicMission) (h : DualObedienceByCanon678p2 a)
    (external : a.religiousMemberExercisesExternalApostolate) :
    a.religiousSubjectToOwnSuperiors ∧ a.religiousRemainsFaithfulToInstituteDiscipline :=
  ⟨(h external).1, (h external).2.1⟩

theorem canon678p2_bishop_urges_obligation_if_case_warrants
    (a : ApostolicMission) (h : DualObedienceByCanon678p2 a)
    (external : a.religiousMemberExercisesExternalApostolate)
    (warranted : a.caseWarrantsBishopUrgingThisObligation) :
    a.bishopUrgesThisObligation :=
  (h external).2.2 warranted

theorem entrusted_religious_work_requires_written_bishop_superior_agreement
    (a : ApostolicMission) (h : WrittenWorkAgreementByCanon681p2 a)
    (entrusted : a.workEntrustedToReligiousByDiocesanBishop) :
    a.writtenAgreementBetweenDiocesanBishopAndCompetentInstituteSuperior ∧
      a.agreementExpresslyAndAccuratelyDefinesWorkToBeAccomplished ∧
      a.agreementExpresslyAndAccuratelyDefinesMembersAssignedToWork ∧
      a.agreementExpresslyAndAccuratelyDefinesEconomicMatters :=
  h entrusted

theorem canon682p1_diocesan_bishop_appointment_requires_superior_presentation_or_assent
    (a : ApostolicMission) (h : OfficeConferralByCanon682p1 a)
    (office : a.ecclesiasticalOfficeInDioceseConferredOnReligiousMember) :
    a.diocesanBishopAppointsReligiousMember ∧
      (a.competentSuperiorPresentsReligiousMember ∨ a.competentSuperiorAssentsToAppointment) :=
  h office

structure InstituteTransfer where
  perpetualProfessionInOrigin : Prop
  transferFromOwnInstituteToAnotherReligiousInstitute : Prop
  originSupremeModeratorGrantsTransfer : Prop
  receivingSupremeModeratorGrantsTransfer : Prop
  originSupremeModeratorsOwnCouncilConsents : Prop
  receivingSupremeModeratorsOwnCouncilConsents : Prop
  probationCompleted : Prop
  probationCompletedYears : Nat
  admittedToPerpetualProfessionInReceiving : Prop
  memberRefusesNewPerpetualProfession : Prop
  competentSuperiorsDoNotAdmitToNewPerpetualProfession : Prop
  memberObtainedIndultOfSecularization : Prop
  memberReturnsToOriginInstitute : Prop
  transferredMember : Prop
  newProfessionInReceivingEmitted : Prop
  originVowsRemain : Prop
  originRightsSuspended : Prop
  originObligationsSuspended : Prop
  probationStarted : Prop
  memberObservesProperLawOfReceivingInstitute : Prop
  incorporationAtNewProfession : Prop
  oldVowsCeaseOnNewProfession : Prop
  oldRightsCeaseOnNewProfession : Prop
  oldObligationsCeaseOnNewProfession : Prop

def TransferGrantAndConsentRequirementsByCanon684p1 (t : InstituteTransfer) : Prop :=
  t.originSupremeModeratorGrantsTransfer ∧ t.receivingSupremeModeratorGrantsTransfer ∧
    t.originSupremeModeratorsOwnCouncilConsents ∧ t.receivingSupremeModeratorsOwnCouncilConsents

def TransferByCanon684p1 (t : InstituteTransfer) : Prop :=
  t.perpetualProfessionInOrigin ∧ t.transferFromOwnInstituteToAnotherReligiousInstitute ∧
    t.transferredMember → TransferGrantAndConsentRequirementsByCanon684p1 t

def ProbationRequirementForAdmissionByCanon684p2 (t : InstituteTransfer) : Prop :=
  t.probationCompleted ∧ 3 ≤ t.probationCompletedYears

def ProbationByCanon684p2 (t : InstituteTransfer) : Prop :=
  ((t.transferredMember ∧ t.admittedToPerpetualProfessionInReceiving) →
    ProbationRequirementForAdmissionByCanon684p2 t) ∧
  ((t.transferredMember ∧
      (t.memberRefusesNewPerpetualProfession ∨ t.competentSuperiorsDoNotAdmitToNewPerpetualProfession) ∧
      ¬ t.memberObtainedIndultOfSecularization) → t.memberReturnsToOriginInstitute)

def InterimStatusByCanon685p1 (t : InstituteTransfer) : Prop :=
  (t.transferredMember ∧ ¬ t.newProfessionInReceivingEmitted →
    t.originVowsRemain ∧ t.originRightsSuspended ∧ t.originObligationsSuspended) ∧
  (t.transferredMember ∧ t.probationStarted → t.memberObservesProperLawOfReceivingInstitute)

def IncorporationByCanon685p2 (t : InstituteTransfer) : Prop :=
  t.transferredMember ∧ t.newProfessionInReceivingEmitted →
    t.incorporationAtNewProfession ∧ t.oldVowsCeaseOnNewProfession ∧
      t.oldRightsCeaseOnNewProfession ∧ t.oldObligationsCeaseOnNewProfession

theorem canon684p1_perpetual_vows_transfer_requires_both_moderator_grants_and_own_council_consents
    (t : InstituteTransfer) (h : TransferByCanon684p1 t)
    (perpetual : t.perpetualProfessionInOrigin)
    (toOtherInstitute : t.transferFromOwnInstituteToAnotherReligiousInstitute)
    (transferred : t.transferredMember) :
    TransferGrantAndConsentRequirementsByCanon684p1 t :=
  h ⟨perpetual, toOtherInstitute, transferred⟩

theorem canon684p2_transfer_probation_precedes_perpetual_profession
    (t : InstituteTransfer) (h : ProbationByCanon684p2 t)
    (transferred : t.transferredMember) (admitted : t.admittedToPerpetualProfessionInReceiving) :
    ProbationRequirementForAdmissionByCanon684p2 t :=
  h.1 ⟨transferred, admitted⟩

theorem canon684p2_return_after_refusal_or_nonadmission_unless_secularization_indult
    (t : InstituteTransfer) (h : ProbationByCanon684p2 t) (transferred : t.transferredMember)
    (refusedOrDenied : t.memberRefusesNewPerpetualProfession ∨
      t.competentSuperiorsDoNotAdmitToNewPerpetualProfession)
    (noIndult : ¬ t.memberObtainedIndultOfSecularization) :
    t.memberReturnsToOriginInstitute :=
  h.2 ⟨transferred, refusedOrDenied, noIndult⟩

theorem canon685p1_vows_remain_origin_rights_and_obligations_suspended_until_new_profession
    (t : InstituteTransfer) (h : InterimStatusByCanon685p1 t)
    (transferred : t.transferredMember) (beforeProfession : ¬ t.newProfessionInReceivingEmitted) :
    t.originVowsRemain ∧ t.originRightsSuspended ∧ t.originObligationsSuspended :=
  h.1 ⟨transferred, beforeProfession⟩

theorem canon685p1_new_institute_proper_law_observed_from_start_of_probation
    (t : InstituteTransfer) (h : InterimStatusByCanon685p1 t)
    (transferred : t.transferredMember) (started : t.probationStarted) :
    t.memberObservesProperLawOfReceivingInstitute :=
  h.2 ⟨transferred, started⟩

theorem canon685p2_new_profession_incorporates_and_ends_old_vows_rights_obligations
    (t : InstituteTransfer) (h : IncorporationByCanon685p2 t)
    (transferred : t.transferredMember) (profession : t.newProfessionInReceivingEmitted) :
    t.incorporationAtNewProfession ∧ t.oldVowsCeaseOnNewProfession ∧
      t.oldRightsCeaseOnNewProfession ∧ t.oldObligationsCeaseOnNewProfession :=
  h ⟨transferred, profession⟩

inductive MajorSuperiorConferenceErectionForm
  | conferenceWithoutJuridicPersonStatus
  | conferenceAsJuridicPerson

structure MajorSuperiorConference where
  proposedAssociationOfMajorSuperiors : Prop
  proposedAssociationInConference : Prop
  proposedAssociationInCouncil : Prop
  cooperativeEffortsForFullerAttainmentOfIndividualInstitutesPurposes : Prop
  cooperativeEffortsForCommonAffairs : Prop
  coordinationAndCooperationWithEpiscopalConferences : Prop
  coordinationAndCooperationWithIndividualBishops : Prop
  eachInstituteRetainsAutonomy : Prop
  eachInstituteRetainsCharacter : Prop
  eachInstituteRetainsProperSpirit : Prop
  associationUnderCanon708Occurs : Prop
  existingMajorSuperiorConference : Prop
  hasOwnStatutes : Prop
  statutesApprovedByHolySee : Prop
  remainsUnderSupremeDirectionOfHolySee : Prop
  erectionOfMajorSuperiorConferenceOccurs : Prop
  erectionForm : MajorSuperiorConferenceErectionForm
  erectionActorIsHolySee : Prop

/-- Faculty of useful association for the three expressed purposes.
Approval and erection requirements of canon 709 remain distinct. -/
def ConferenceAssociationAuthorizedByCanon708 (c : MajorSuperiorConference) : Prop :=
  c.proposedAssociationOfMajorSuperiors ∧
    (c.proposedAssociationInConference ∨ c.proposedAssociationInCouncil) ∧
    (c.cooperativeEffortsForFullerAttainmentOfIndividualInstitutesPurposes ∨
      c.cooperativeEffortsForCommonAffairs ∨
      (c.coordinationAndCooperationWithEpiscopalConferences ∧
        c.coordinationAndCooperationWithIndividualBishops)) ∧
    c.eachInstituteRetainsAutonomy ∧ c.eachInstituteRetainsCharacter ∧
    c.eachInstituteRetainsProperSpirit

def ConferenceOfSuperiorsByCanon708 (c : MajorSuperiorConference) : Prop :=
  c.associationUnderCanon708Occurs → ConferenceAssociationAuthorizedByCanon708 c

/-- Exclusive competence to erect the conference, including as juridic person;
other requirements for particular acts of erection are assessed separately. -/
def ConferenceErectionCompetenceByCanon709 (c : MajorSuperiorConference) : Prop :=
  c.erectionActorIsHolySee

def ConferenceStatutesByCanon709 (c : MajorSuperiorConference) : Prop :=
  (c.existingMajorSuperiorConference →
    c.hasOwnStatutes ∧ c.statutesApprovedByHolySee ∧ c.remainsUnderSupremeDirectionOfHolySee) ∧
  (c.erectionOfMajorSuperiorConferenceOccurs → ConferenceErectionCompetenceByCanon709 c)

theorem canon708_major_superiors_may_associate_for_common_purposes_preserving_autonomy
    (c : MajorSuperiorConference)
    (major : c.proposedAssociationOfMajorSuperiors)
    (form : c.proposedAssociationInConference ∨ c.proposedAssociationInCouncil)
    (purpose : c.cooperativeEffortsForFullerAttainmentOfIndividualInstitutesPurposes ∨
      c.cooperativeEffortsForCommonAffairs ∨
      (c.coordinationAndCooperationWithEpiscopalConferences ∧
        c.coordinationAndCooperationWithIndividualBishops))
    (autonomy : c.eachInstituteRetainsAutonomy) (character : c.eachInstituteRetainsCharacter)
    (spirit : c.eachInstituteRetainsProperSpirit) : ConferenceAssociationAuthorizedByCanon708 c :=
  ⟨major, form, purpose, autonomy, character, spirit⟩

theorem canon708_actual_association_requires_expressed_scope
    (c : MajorSuperiorConference) (h : ConferenceOfSuperiorsByCanon708 c)
    (actual : c.associationUnderCanon708Occurs) : ConferenceAssociationAuthorizedByCanon708 c :=
  h actual

theorem major_superior_conference_statutes_are_approved_by_holy_see
    (c : MajorSuperiorConference) (h : ConferenceStatutesByCanon709 c)
    (existing : c.existingMajorSuperiorConference) :
    c.hasOwnStatutes ∧ c.statutesApprovedByHolySee ∧ c.remainsUnderSupremeDirectionOfHolySee :=
  h.1 existing

theorem canon709_erection_of_conference_is_exclusive_to_holy_see
    (c : MajorSuperiorConference) (h : ConferenceStatutesByCanon709 c)
    (actual : c.erectionOfMajorSuperiorConferenceOccurs) :
    ConferenceErectionCompetenceByCanon709 c := h.2 actual

/-! Religious life clauses 662-680 distinguish spiritual obligations,
institute-specific enclosure, temporal goods, apostolic character, and
diocesan authority. Conditions that require a competent judgment remain
parameters rather than being settled by the formalization. -/
structure ReligiousRuleAndPrayer where
  subjectIsReligious : Prop
  followsChristProposedInGospelAsSupremeRule : Prop
  gospelFollowingExpressedInOwnInstituteConstitutions : Prop
  contemplationOfDivineThings : Prop
  assiduousUnionWithGodInPrayer : Prop
  effortsTowardDailyEucharisticSacrificeWithinAbility : Prop
  effortsTowardReceivingBodyOfChristWithinAbility : Prop
  effortsTowardAdoringLordPresentInSacramentWithinAbility : Prop
  scriptureReading : Prop
  mentalPrayer : Prop
  liturgyOfHoursAccordingToProperLaw : Prop
  liturgyOfHoursCelebratedWorthily : Prop
  clericalHoursObligationPreserved : Prop
  otherPiousExercises : Prop
  specialVenerationOfVirginMotherOfGod : Prop
  marianRosaryUsedAsMeansOfVeneration : Prop
  annualSacredRetreatFaithfullyObserved : Prop
  persistentlyStrivesForInteriorConversionTowardGod : Prop
  conscienceExaminedEvenDaily : Prop
  approachesSacramentOfPenanceFrequently : Prop
  memberWearsInstituteHabit : Prop
  habitAccordingToProperLaw : Prop
  habitSignOfConsecration : Prop
  habitWitnessOfPoverty : Prop
  clericalMember : Prop
  instituteLacksProperHabit : Prop
  clericalDressAccordingToCanon284 : Prop

def ReligiousSupremeRuleByCanon662 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious → r.followsChristProposedInGospelAsSupremeRule ∧
    r.gospelFollowingExpressedInOwnInstituteConstitutions

inductive ReligiousPrayerDutyKind
  | contemplationOfDivineThings
  | assiduousUnionWithGodInPrayer
  | otherDuty

/-- Which duties this individual canon identifies as first and principal;
it does not construct a global priority ordering of canon law. -/
def ForemostDutyIdentifiedByCanon663p1 (duty : ReligiousPrayerDutyKind) : Prop :=
  duty = .contemplationOfDivineThings ∨ duty = .assiduousUnionWithGodInPrayer

theorem canon663p1_identifies_both_foremost_duties :
    ForemostDutyIdentifiedByCanon663p1 .contemplationOfDivineThings ∧
    ForemostDutyIdentifiedByCanon663p1 .assiduousUnionWithGodInPrayer :=
  ⟨Or.inl rfl, Or.inr rfl⟩

def ReligiousPrayerByCanon663p1 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious → r.contemplationOfDivineThings ∧ r.assiduousUnionWithGodInPrayer

def ReligiousEucharisticLifeByCanon663p2 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious → r.effortsTowardDailyEucharisticSacrificeWithinAbility ∧
    r.effortsTowardReceivingBodyOfChristWithinAbility ∧
    r.effortsTowardAdoringLordPresentInSacramentWithinAbility

def ReligiousPrayerPracticeByCanon663p3 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious → r.scriptureReading ∧ r.mentalPrayer ∧
    r.liturgyOfHoursAccordingToProperLaw ∧ r.liturgyOfHoursCelebratedWorthily ∧
    (r.clericalMember → r.clericalHoursObligationPreserved) ∧ r.otherPiousExercises

/-- The Virgin Mother of God, described in the source as example and
protector of all consecrated life, is the object of special veneration. -/
def MarianDevotionByCanon663p4 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious →
    r.specialVenerationOfVirginMotherOfGod ∧ r.marianRosaryUsedAsMeansOfVeneration

def AnnualRetreatByCanon663p5 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious → r.annualSacredRetreatFaithfullyObserved

def ReligiousConversionAndPenanceByCanon664 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious → r.persistentlyStrivesForInteriorConversionTowardGod ∧
    r.conscienceExaminedEvenDaily ∧ r.approachesSacramentOfPenanceFrequently

structure ReligiousVocationNeeds (Member Need : Type) where
  memberOfInstitute : Member → Prop
  necessaryForVocationUnderConstitutions : Member → Need → Prop
  instituteSupplies : Member → Need → Prop

def InstituteProvidesVocationNeedsByCanon670 {Member Need : Type}
    (r : ReligiousVocationNeeds Member Need) : Prop :=
  ∀ member need, r.memberOfInstitute member →
    r.necessaryForVocationUnderConstitutions member need → r.instituteSupplies member need

def ReligiousHabitByCanon669p1 (r : ReligiousRuleAndPrayer) : Prop :=
  r.subjectIsReligious ∧ ¬ r.instituteLacksProperHabit →
    r.memberWearsInstituteHabit ∧ r.habitAccordingToProperLaw ∧
      r.habitSignOfConsecration ∧ r.habitWitnessOfPoverty

def ClericalReligiousDressByCanon669p2 (r : ReligiousRuleAndPrayer) : Prop :=
  (r.clericalMember ∧ r.instituteLacksProperHabit) → r.clericalDressAccordingToCanon284

structure ReligiousCloisterAndGoods where
  houseIsReligiousHouse : Prop
  houseCloisterAdaptedToInstituteCharacter : Prop
  houseCloisterAdaptedToMission : Prop
  cloisterObservedAccordingToProperLaw : Prop
  someHousePartAlwaysReservedToMembersAlone : Prop
  monasteryContemplative : Prop
  stricterCloisterObserved : Prop
  monasteryOfNuns : Prop
  entirelyContemplative : Prop
  papalCloisterObserved : Prop
  papalCloisterAccordingToApostolicSeeNorms : Prop
  constitutionsDefineAdaptedCloister : Prop
  cloisterAdaptedToMonasteryCharacter : Prop
  constitutionallyDefinedAdaptedCloisterObserved : Prop
  cloisterActorIsDiocesanBishopOfMonasteryDiocese : Prop
  bishopPersonallyEntersCloister : Prop
  diocesanBishopHasJustCauseToEnter : Prop
  bishopPermitsOtherPersonsToEnter : Prop
  bishopPermitsNunsToLeave : Prop
  graveCauseForOtherAdmission : Prop
  superiorAssentsToOtherAdmission : Prop
  otherAdmissionPeriodTrulyNecessary : Prop
  graveCauseForNunsExit : Prop
  superiorAssentsToNunsExit : Prop
  nunsExitPeriodTrulyNecessary : Prop
  renunciationRequiredByInstituteNature : Prop
  requiredFullRenunciationMade : Prop
  renunciationBeforePerpetualProfession : Prop
  renunciationCivillyValidAsFarAsPossible : Prop
  renunciationEffectiveOnProfessionDay : Prop
  perpetuallyProfessedWishesPartialOrFullRenunciation : Prop
  properLawAllowsLaterRenunciation : Prop
  supremeModeratorPermitsLaterRenunciation : Prop
  laterPartialOrFullRenunciationMadeByPerpetuallyProfessed : Prop
  laterRenunciationCivillyValidAsFarAsPossible : Prop

def HouseCloisterByCanon667p1 (c : ReligiousCloisterAndGoods) : Prop :=
  c.houseIsReligiousHouse → c.houseCloisterAdaptedToInstituteCharacter ∧ c.houseCloisterAdaptedToMission ∧
    c.cloisterObservedAccordingToProperLaw ∧ c.someHousePartAlwaysReservedToMembersAlone

def ContemplativeCloisterByCanon667p2 (c : ReligiousCloisterAndGoods) : Prop :=
  c.monasteryContemplative → c.stricterCloisterObserved

def NunsCloisterByCanon667p3 (c : ReligiousCloisterAndGoods) : Prop :=
  (c.monasteryOfNuns ∧ c.entirelyContemplative) →
    c.papalCloisterObserved ∧ c.papalCloisterAccordingToApostolicSeeNorms

def AdaptedNunsCloisterByCanon667p3 (c : ReligiousCloisterAndGoods) : Prop :=
  (c.monasteryOfNuns ∧ ¬ c.entirelyContemplative) →
    c.constitutionsDefineAdaptedCloister ∧ c.cloisterAdaptedToMonasteryCharacter ∧
      c.constitutionallyDefinedAdaptedCloisterObserved

def EpiscopalPersonalCloisterEntryAuthorizedByCanon667p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.monasteryOfNuns ∧ c.cloisterActorIsDiocesanBishopOfMonasteryDiocese ∧
  c.diocesanBishopHasJustCauseToEnter

/-- The AAS controlling text assentiente Antistita requires assent, not
mere presence of the superior. Entry and exit have separately assessed
grave causes, assents and truly necessary periods. -/
def EpiscopalOtherCloisterEntryAuthorizedByCanon667p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.monasteryOfNuns ∧ c.cloisterActorIsDiocesanBishopOfMonasteryDiocese ∧
  c.graveCauseForOtherAdmission ∧ c.superiorAssentsToOtherAdmission ∧
  c.otherAdmissionPeriodTrulyNecessary

def EpiscopalNunCloisterExitAuthorizedByCanon667p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.monasteryOfNuns ∧ c.cloisterActorIsDiocesanBishopOfMonasteryDiocese ∧
  c.graveCauseForNunsExit ∧ c.superiorAssentsToNunsExit ∧ c.nunsExitPeriodTrulyNecessary

def EpiscopalCloisterPermissionByCanon667p4 (c : ReligiousCloisterAndGoods) : Prop :=
  (c.bishopPersonallyEntersCloister → EpiscopalPersonalCloisterEntryAuthorizedByCanon667p4 c) ∧
  (c.bishopPermitsOtherPersonsToEnter → EpiscopalOtherCloisterEntryAuthorizedByCanon667p4 c) ∧
  (c.bishopPermitsNunsToLeave → EpiscopalNunCloisterExitAuthorizedByCanon667p4 c)

def RenunciationBeforeProfessionByCanon668p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.renunciationRequiredByInstituteNature →
    (c.requiredFullRenunciationMade ∧ c.renunciationBeforePerpetualProfession ∧
      c.renunciationCivillyValidAsFarAsPossible ∧ c.renunciationEffectiveOnProfessionDay)

def LaterRenunciationByCanon668p4 (c : ReligiousCloisterAndGoods) : Prop :=
  c.laterPartialOrFullRenunciationMadeByPerpetuallyProfessed →
    (c.properLawAllowsLaterRenunciation ∧ c.supremeModeratorPermitsLaterRenunciation ∧
      c.laterRenunciationCivillyValidAsFarAsPossible)

inductive EntrustedOfficeRemovalActor
  | entrustingAuthority
  | religiousSuperior
  | other
  deriving DecidableEq

inductive Canon683VisitationSite
  | churchOrOratory
  | school
  | otherWork
  | other

inductive Canon683VisitationMethod
  | personallyByDiocesanBishop
  | anotherPersonActingForDiocesanBishop
  | other
  deriving DecidableEq

structure ReligiousApostolateRelations where
  religiousMember : Prop
  clericalReligiousMember : Prop
  layInstituteOfPontificalRight : Prop
  canon277Observed : Prop
  canon285Observed : Prop
  canon286Observed : Prop
  canon287Observed : Prop
  canon289Observed : Prop
  clericalCanon279p2Observed : Prop
  permissionGrantorIsOwnMajorSuperior : Prop
  apostolateConsistsPrimarilyInWitnessOfConsecratedLife : Prop
  witnessFosteredByPrayer : Prop
  witnessFosteredByPenance : Prop
  instituteEntirelyContemplative : Prop
  holdsDistinguishedPlaceAlwaysInMysticalBodyOfChrist : Prop
  offersExtraordinarySacrificeOfPraiseToGod : Prop
  illuminesPeopleOfGodWithRichFruitsOfHoliness : Prop
  movesPeopleOfGodByExample : Prop
  extendsPeopleOfGodWithHiddenApostolicFruitfulness : Prop
  summonedToAssistInPastoralMinistries : Prop
  worksOfContemplativeInstitute : Prop
  instituteDedicatedToApostolicWorks : Prop
  apostolicActionBelongsToInstituteNature : Prop
  apostolicSpiritInWholeLife : Prop
  wholeApostolicActionInformedByReligiousSpirit : Prop
  layInstitute : Prop
  participatesChurchPastoralFunctionThroughSpiritualWorksOfMercy : Prop
  participatesChurchPastoralFunctionThroughCorporalWorksOfMercy : Prop
  rendersDiverseServicesToPeople : Prop
  faithfullyPerseveresInVocationGrace : Prop
  faithfullyRetainsInstituteProperMission : Prop
  faithfullyRetainsInstituteProperWorks : Prop
  attentiveToNecessitiesOfTimes : Prop
  attentiveToNecessitiesOfPlaces : Prop
  prudentlyAdaptsMissionAndWorks : Prop
  prudentAdaptationCallsForNewAndOpportuneMeans : Prop
  newAndOpportuneMeansEmployed : Prop
  matterRegardsCareOfSouls : Prop
  matterRegardsPublicExerciseOfDivineWorship : Prop
  matterRegardsOtherApostolicWorks : Prop
  religiousSubjectToBishopsPowerInMatter : Prop
  religiousShowsDevotedSubmissionToBishop : Prop
  religiousShowsReverenceToBishop : Prop
  diocesanBishop : Prop
  religiousSuperior : Prop
  organizingWorksOfReligiousApostolate : Prop
  diocesanBishopProceedsThroughConsultationWithReligiousSuperiors : Prop
  religiousSuperiorProceedsThroughConsultationWithDiocesanBishops : Prop
  urgentMostGraveCause : Prop
  membersOwnMajorSuperiorWarned : Prop
  membersOwnMajorSuperiorNeglectedProvision : Prop
  prohibitionConcernsResidenceInBishopsOwnDiocese : Prop
  bishopProhibitsResidenceInDiocese : Prop
  caseReferredImmediatelyToHolySee : Prop
  diocesanBishopEntrustsWorkToReligious : Prop
  entrustedWorkUnderSameBishopAuthority : Prop
  entrustedWorkUnderSameBishopDirection : Prop
  superiorRightsUnderCanon678p2p3Preserved : Prop
  officeEntrustedToReligious : Prop
  entrustingAuthorityInformedReligiousSuperior : Prop
  religiousSuperiorInformedEntrustingAuthority : Prop
  religiousRemovedFromEntrustedOffice : Prop
  removalActor : EntrustedOfficeRemovalActor
  timeOfPastoralVisitation : Prop
  caseOfNecessityForVisitation : Prop
  visitationSite : Canon683VisitationSite
  siteEntrustedToReligious : Prop
  churchOrOratoryHabituallyFrequentedByFaithful : Prop
  otherWorkIsReligiousOrCharitable : Prop
  otherWorkIsSpiritualOrTemporal : Prop
  schoolOpenOnlyToInstituteStudents : Prop
  bishopVisitsWorkUnderCanon683p1 : Prop
  visitationMethod : Canon683VisitationMethod
  abuseDiscoveredInVisitation : Prop
  religiousSuperiorWarnedInVain : Prop
  bishopPersonallyProvidesRemedyOnOwnAuthorityUnderCanon683p2 : Prop

def ReligiousObligationsByCanon672 (r : ReligiousApostolateRelations) : Prop :=
  r.religiousMember →
    r.canon277Observed ∧ r.canon285Observed ∧ r.canon286Observed ∧
      r.canon287Observed ∧ r.canon289Observed ∧
      (r.clericalReligiousMember → r.clericalCanon279p2Observed)

/-- This canon's express authority route to grant c. 285, paragraph 4 permission. -/
def Canon285p4PermissionFacultyByCanon672 (r : ReligiousApostolateRelations) : Prop :=
  r.layInstituteOfPontificalRight ∧ r.permissionGrantorIsOwnMajorSuperior

def ReligiousWitnessByCanon673 (r : ReligiousApostolateRelations) : Prop :=
  r.religiousMember → r.apostolateConsistsPrimarilyInWitnessOfConsecratedLife ∧
    r.witnessFosteredByPrayer ∧ r.witnessFosteredByPenance

/-- The descriptive ecclesiological language in the first sentence is represented as premises,
not as claims independently proved about actual institutes. -/
def ContemplativeInstituteCharacterizationByCanon674 (r : ReligiousApostolateRelations) : Prop :=
  r.instituteEntirelyContemplative →
    r.holdsDistinguishedPlaceAlwaysInMysticalBodyOfChrist ∧
      r.offersExtraordinarySacrificeOfPraiseToGod ∧
      r.illuminesPeopleOfGodWithRichFruitsOfHoliness ∧
      r.movesPeopleOfGodByExample ∧
      r.extendsPeopleOfGodWithHiddenApostolicFruitfulness

def ContemplativeMinistryProtectionByCanon674 (r : ReligiousApostolateRelations) : Prop :=
  r.religiousMember ∧ r.instituteEntirelyContemplative →
    ¬ r.summonedToAssistInPastoralMinistries

def ApostolicInstituteLifeByCanon675p1 (r : ReligiousApostolateRelations) : Prop :=
  r.instituteDedicatedToApostolicWorks →
    r.apostolicActionBelongsToInstituteNature ∧
      (r.religiousMember → r.apostolicSpiritInWholeLife) ∧
      r.wholeApostolicActionInformedByReligiousSpirit

structure ApostolicUnionPractice (Action Union : Type) where
  isApostolicAction : Action → Prop
  intimateUnionWithGod : Union → Prop
  proceedsFromUnion : Action → Union → Prop
  confirmsUnion : Action → Union → Prop
  fostersUnion : Action → Union → Prop

def ApostolicUnionByCanon675p2 {Action Union : Type} (r : ApostolicUnionPractice Action Union) : Prop :=
  ∀ action, r.isApostolicAction action →
    ∃ union, r.intimateUnionWithGod union ∧ r.proceedsFromUnion action union ∧
      r.confirmsUnion action union ∧ r.fostersUnion action union

def LayInstituteMercyByCanon676 (r : ReligiousApostolateRelations) : Prop :=
  r.layInstitute →
    r.participatesChurchPastoralFunctionThroughSpiritualWorksOfMercy ∧
      r.participatesChurchPastoralFunctionThroughCorporalWorksOfMercy ∧
      r.rendersDiverseServicesToPeople ∧ r.faithfullyPerseveresInVocationGrace

def MissionRetentionByCanon677p1 (r : ReligiousApostolateRelations) : Prop :=
  (r.religiousSuperior ∨ r.religiousMember) →
    r.faithfullyRetainsInstituteProperMission ∧ r.faithfullyRetainsInstituteProperWorks ∧
      r.attentiveToNecessitiesOfTimes ∧ r.attentiveToNecessitiesOfPlaces ∧
      r.prudentlyAdaptsMissionAndWorks ∧
      (r.prudentAdaptationCallsForNewAndOpportuneMeans → r.newAndOpportuneMeansEmployed)

structure AssociatedFaithfulAssistance (Association : Type) where
  associationOfChristianFaithfulAttachedToInstitute : Association → Prop
  instituteAssistsWithSpecialCare : Association → Prop
  assistanceAimedAtImbuingGenuineSpiritOfOwnFamily : Association → Prop

def AssociationAssistanceByCanon677p2 {Association : Type}
    (r : AssociatedFaithfulAssistance Association) : Prop :=
  ∀ association, r.associationOfChristianFaithfulAttachedToInstitute association →
    r.instituteAssistsWithSpecialCare association ∧
      r.assistanceAimedAtImbuingGenuineSpiritOfOwnFamily association

def BishopAuthorityOverApostolateByCanon678p1 (r : ReligiousApostolateRelations) : Prop :=
  r.religiousMember ∧
    (r.matterRegardsCareOfSouls ∨ r.matterRegardsPublicExerciseOfDivineWorship ∨
      r.matterRegardsOtherApostolicWorks) →
    r.religiousSubjectToBishopsPowerInMatter ∧ r.religiousShowsDevotedSubmissionToBishop ∧
      r.religiousShowsReverenceToBishop

def MutualConsultationByCanon678p3 (r : ReligiousApostolateRelations) : Prop :=
  r.organizingWorksOfReligiousApostolate →
    (r.diocesanBishop → r.diocesanBishopProceedsThroughConsultationWithReligiousSuperiors) ∧
    (r.religiousSuperior → r.religiousSuperiorProceedsThroughConsultationWithDiocesanBishops)

def EpiscopalResidenceProhibitionAuthorizedByCanon679 (r : ReligiousApostolateRelations) : Prop :=
  r.diocesanBishop ∧ r.religiousMember ∧ r.prohibitionConcernsResidenceInBishopsOwnDiocese ∧
    r.urgentMostGraveCause ∧ r.membersOwnMajorSuperiorWarned ∧
    r.membersOwnMajorSuperiorNeglectedProvision

def EpiscopalResidenceProhibitionByCanon679 (r : ReligiousApostolateRelations) : Prop :=
  r.bishopProhibitsResidenceInDiocese →
    EpiscopalResidenceProhibitionAuthorizedByCanon679 r ∧ r.caseReferredImmediatelyToHolySee

structure ApostolicCoordinationRequirements (Institute Work : Type) where
  instituteInCoordinationContext : Institute → Prop
  apostolicWorkOrActivityInCoordinationContext : Work → Prop
  orderedCooperationAmongInstitutesFostered : Prop
  orderedCooperationBetweenInstitutesAndSecularClergyFostered : Prop
  coordinationFosteredUnderDiocesanBishop : Work → Prop
  characterPreserved : Institute → Prop
  purposePreserved : Institute → Prop
  lawsOfFoundationPreserved : Institute → Prop

def ApostolicCoordinationByCanon680 {Institute Work : Type}
    (r : ApostolicCoordinationRequirements Institute Work) : Prop :=
  r.orderedCooperationAmongInstitutesFostered ∧
    r.orderedCooperationBetweenInstitutesAndSecularClergyFostered ∧
    (∀ work, r.apostolicWorkOrActivityInCoordinationContext work →
      r.coordinationFosteredUnderDiocesanBishop work) ∧
    (∀ institute, r.instituteInCoordinationContext institute →
      r.characterPreserved institute ∧ r.purposePreserved institute ∧
        r.lawsOfFoundationPreserved institute)

def EntrustedWorkAuthorityByCanon681p1 (r : ReligiousApostolateRelations) : Prop :=
  r.diocesanBishopEntrustsWorkToReligious →
    r.entrustedWorkUnderSameBishopAuthority ∧ r.entrustedWorkUnderSameBishopDirection ∧
      r.superiorRightsUnderCanon678p2p3Preserved

/-- The two discretionary removal routes require notice to the other authority.
Neither route requires that authority's consent. -/
def EntrustedOfficeRemovalAuthorizedByCanon682p2
    (r : ReligiousApostolateRelations) (actor : EntrustedOfficeRemovalActor) : Prop :=
  r.officeEntrustedToReligious ∧
    ((actor = .entrustingAuthority ∧ r.entrustingAuthorityInformedReligiousSuperior) ∨
      (actor = .religiousSuperior ∧ r.religiousSuperiorInformedEntrustingAuthority))

def RemovalOfEntrustedOfficeByCanon682p2 (r : ReligiousApostolateRelations) : Prop :=
  r.religiousRemovedFromEntrustedOffice →
    EntrustedOfficeRemovalAuthorizedByCanon682p2 r r.removalActor

def EligibleVisitationSiteByCanon683p1 (r : ReligiousApostolateRelations) : Prop :=
  r.siteEntrustedToReligious ∧
    match r.visitationSite with
    | .churchOrOratory => r.churchOrOratoryHabituallyFrequentedByFaithful
    | .school => ¬ r.schoolOpenOnlyToInstituteStudents
    | .otherWork => r.otherWorkIsReligiousOrCharitable ∧ r.otherWorkIsSpiritualOrTemporal
    | .other => False

def EpiscopalVisitationAuthorizedByCanon683p1 (r : ReligiousApostolateRelations)
    (method : Canon683VisitationMethod) : Prop :=
  r.diocesanBishop ∧ (r.timeOfPastoralVisitation ∨ r.caseOfNecessityForVisitation) ∧
    EligibleVisitationSiteByCanon683p1 r ∧
    (method = .personallyByDiocesanBishop ∨ method = .anotherPersonActingForDiocesanBishop)

def EpiscopalVisitationByCanon683p1 (r : ReligiousApostolateRelations) : Prop :=
  r.bishopVisitsWorkUnderCanon683p1 → EpiscopalVisitationAuthorizedByCanon683p1 r r.visitationMethod

def EpiscopalRemedyAuthorizedByCanon683p2 (r : ReligiousApostolateRelations) : Prop :=
  r.bishopVisitsWorkUnderCanon683p1 ∧
    EpiscopalVisitationAuthorizedByCanon683p1 r r.visitationMethod ∧
    r.abuseDiscoveredInVisitation ∧ r.religiousSuperiorWarnedInVain

def EpiscopalRemedyByCanon683p2 (r : ReligiousApostolateRelations) : Prop :=
  r.bishopPersonallyProvidesRemedyOnOwnAuthorityUnderCanon683p2 →
    EpiscopalRemedyAuthorizedByCanon683p2 r

theorem canon662_religious_following_of_christ_is_expressed_in_constitutions
    (r : ReligiousRuleAndPrayer) (h : ReligiousSupremeRuleByCanon662 r)
    (religious : r.subjectIsReligious) :
    r.followsChristProposedInGospelAsSupremeRule ∧
      r.gospelFollowingExpressedInOwnInstituteConstitutions :=
  h religious

theorem canon663p1_contemplation_and_prayer_union_is_first_duty
    (r : ReligiousRuleAndPrayer) (h : ReligiousPrayerByCanon663p1 r)
    (religious : r.subjectIsReligious) :
    r.contemplationOfDivineThings ∧ r.assiduousUnionWithGodInPrayer :=
  h religious

theorem canon663p2_eucharistic_participation_includes_communion_and_adoration
    (r : ReligiousRuleAndPrayer) (h : ReligiousEucharisticLifeByCanon663p2 r)
    (religious : r.subjectIsReligious) :
    r.effortsTowardDailyEucharisticSacrificeWithinAbility ∧
    r.effortsTowardReceivingBodyOfChristWithinAbility ∧
    r.effortsTowardAdoringLordPresentInSacramentWithinAbility := h religious

theorem canon663p3_scripture_hours_and_piety_observe_proper_law_and_clerical_duty
    (r : ReligiousRuleAndPrayer) (h : ReligiousPrayerPracticeByCanon663p3 r)
    (religious : r.subjectIsReligious) :
    r.scriptureReading ∧ r.mentalPrayer ∧
    r.liturgyOfHoursAccordingToProperLaw ∧ r.liturgyOfHoursCelebratedWorthily ∧
    (r.clericalMember → r.clericalHoursObligationPreserved) ∧ r.otherPiousExercises :=
  h religious

theorem canon663p4_marian_veneration_includes_rosary
    (r : ReligiousRuleAndPrayer) (h : MarianDevotionByCanon663p4 r)
    (religious : r.subjectIsReligious) :
    r.specialVenerationOfVirginMotherOfGod ∧ r.marianRosaryUsedAsMeansOfVeneration :=
  h religious

theorem canon663p5_religious_observe_annual_retreat
    (r : ReligiousRuleAndPrayer) (h : AnnualRetreatByCanon663p5 r)
    (religious : r.subjectIsReligious) :
    r.annualSacredRetreatFaithfullyObserved :=
  h religious

theorem canon664_conversion_examination_and_frequent_penance_are_joint_practices
    (r : ReligiousRuleAndPrayer) (h : ReligiousConversionAndPenanceByCanon664 r)
    (religious : r.subjectIsReligious) :
    r.persistentlyStrivesForInteriorConversionTowardGod ∧ r.conscienceExaminedEvenDaily ∧
      r.approachesSacramentOfPenanceFrequently :=
  h religious

theorem canon667p1_cloister_is_adapted_by_proper_law_with_member_only_space
    (c : ReligiousCloisterAndGoods) (h : HouseCloisterByCanon667p1 c)
    (house : c.houseIsReligiousHouse) :
    c.houseCloisterAdaptedToInstituteCharacter ∧ c.houseCloisterAdaptedToMission ∧
    c.cloisterObservedAccordingToProperLaw ∧ c.someHousePartAlwaysReservedToMembersAlone := h house

theorem canon667p2_contemplative_monasteries_observe_stricter_cloister
    (c : ReligiousCloisterAndGoods) (h : ContemplativeCloisterByCanon667p2 c)
    (contemplative : c.monasteryContemplative) : c.stricterCloisterObserved := h contemplative

theorem canon667p3_fully_contemplative_nuns_observe_papal_cloister
    (c : ReligiousCloisterAndGoods) (h : NunsCloisterByCanon667p3 c)
    (nuns : c.monasteryOfNuns) (contemplative : c.entirelyContemplative) :
    c.papalCloisterObserved ∧ c.papalCloisterAccordingToApostolicSeeNorms :=
  h ⟨nuns, contemplative⟩

theorem canon667p3_other_nuns_monasteries_define_character_appropriate_cloister
    (c : ReligiousCloisterAndGoods) (h : AdaptedNunsCloisterByCanon667p3 c)
    (nuns : c.monasteryOfNuns) (notEntirely : ¬ c.entirelyContemplative) :
    c.constitutionsDefineAdaptedCloister ∧ c.cloisterAdaptedToMonasteryCharacter ∧
      c.constitutionallyDefinedAdaptedCloisterObserved :=
  h ⟨nuns, notEntirely⟩

theorem canon667p4_nonmember_cloister_access_is_cause_and_duration_limited
    (c : ReligiousCloisterAndGoods) (h : EpiscopalCloisterPermissionByCanon667p4 c) :
    (c.bishopPersonallyEntersCloister → EpiscopalPersonalCloisterEntryAuthorizedByCanon667p4 c) ∧
    (c.bishopPermitsOtherPersonsToEnter → EpiscopalOtherCloisterEntryAuthorizedByCanon667p4 c) ∧
    (c.bishopPermitsNunsToLeave → EpiscopalNunCloisterExitAuthorizedByCanon667p4 c) := h

theorem canon668p4_required_renunciation_precedes_profession_and_takes_effect_on_it
    (c : ReligiousCloisterAndGoods) (h : RenunciationBeforeProfessionByCanon668p4 c)
    (required : c.renunciationRequiredByInstituteNature) :
    c.requiredFullRenunciationMade ∧ c.renunciationBeforePerpetualProfession ∧
      c.renunciationCivillyValidAsFarAsPossible ∧ c.renunciationEffectiveOnProfessionDay := h required

theorem canon668p4_later_renunciation_requires_proper_law_and_moderator_permission
    (c : ReligiousCloisterAndGoods) (h : LaterRenunciationByCanon668p4 c)
    (renounced : c.laterPartialOrFullRenunciationMadeByPerpetuallyProfessed) :
    c.properLawAllowsLaterRenunciation ∧ c.supremeModeratorPermitsLaterRenunciation ∧
      c.laterRenunciationCivillyValidAsFarAsPossible := h renounced

theorem canon669p1_habit_is_proper_law_governed_sign_of_consecration_and_poverty
    (r : ReligiousRuleAndPrayer) (h : ReligiousHabitByCanon669p1 r)
    (religious : r.subjectIsReligious) (hasHabit : ¬ r.instituteLacksProperHabit) :
    r.memberWearsInstituteHabit ∧ r.habitAccordingToProperLaw ∧
      r.habitSignOfConsecration ∧ r.habitWitnessOfPoverty :=
  h ⟨religious, hasHabit⟩

theorem canon669p2_cleric_without_institute_habit_observes_clerical_dress_norm
    (r : ReligiousRuleAndPrayer) (h : ClericalReligiousDressByCanon669p2 r)
    (cleric : r.clericalMember) (none : r.instituteLacksProperHabit) :
    r.clericalDressAccordingToCanon284 := h ⟨cleric, none⟩

theorem canon670_institute_supplies_vocation_needs_under_constitutions
    {Member Need : Type} (r : ReligiousVocationNeeds Member Need)
    (h : InstituteProvidesVocationNeedsByCanon670 r)
    (member : Member) (need : Need) (belongs : r.memberOfInstitute member)
    (necessary : r.necessaryForVocationUnderConstitutions member need) :
    r.instituteSupplies member need :=
  h member need belongs necessary

theorem canon672_religious_obligations_retain_clerical_conditions
    (r : ReligiousApostolateRelations) (h : ReligiousObligationsByCanon672 r)
    (member : r.religiousMember) :
    r.canon277Observed ∧ r.canon285Observed ∧ r.canon286Observed ∧
      r.canon287Observed ∧ r.canon289Observed ∧
      (r.clericalReligiousMember → r.clericalCanon279p2Observed) :=
  h member

theorem canon672_own_major_superior_of_pontifical_lay_institute_has_285p4_permission_faculty
    (r : ReligiousApostolateRelations) (lay : r.layInstituteOfPontificalRight)
    (ownMajorSuperior : r.permissionGrantorIsOwnMajorSuperior) :
    Canon285p4PermissionFacultyByCanon672 r :=
  ⟨lay, ownMajorSuperior⟩

theorem canon673_consecrated_witness_is_fostered_by_prayer_and_penance
    (r : ReligiousApostolateRelations) (h : ReligiousWitnessByCanon673 r)
    (member : r.religiousMember) :
    r.apostolateConsistsPrimarilyInWitnessOfConsecratedLife ∧
      r.witnessFosteredByPrayer ∧ r.witnessFosteredByPenance :=
  h member

theorem canon674_entirely_contemplative_institutes_hold_distinguished_place
    (r : ReligiousApostolateRelations) (h : ContemplativeInstituteCharacterizationByCanon674 r)
    (contemplative : r.instituteEntirelyContemplative) :
    r.holdsDistinguishedPlaceAlwaysInMysticalBodyOfChrist ∧
      r.offersExtraordinarySacrificeOfPraiseToGod ∧
      r.illuminesPeopleOfGodWithRichFruitsOfHoliness ∧
      r.movesPeopleOfGodByExample ∧
      r.extendsPeopleOfGodWithHiddenApostolicFruitfulness :=
  h contemplative

theorem canon674_entirely_contemplative_member_is_not_summoned_to_pastoral_assistance
    (r : ReligiousApostolateRelations) (h : ContemplativeMinistryProtectionByCanon674 r)
    (member : r.religiousMember) (contemplative : r.instituteEntirelyContemplative) :
    ¬ r.summonedToAssistInPastoralMinistries :=
  h ⟨member, contemplative⟩

theorem canon675p1_apostolic_institute_unifies_whole_life_and_action
    (r : ReligiousApostolateRelations) (h : ApostolicInstituteLifeByCanon675p1 r)
    (dedicated : r.instituteDedicatedToApostolicWorks) :
    r.apostolicActionBelongsToInstituteNature ∧
      (r.religiousMember → r.apostolicSpiritInWholeLife) ∧
      r.wholeApostolicActionInformedByReligiousSpirit :=
  h dedicated

theorem canon675p2_apostolic_action_proceeds_from_and_fosters_union_with_god
    {Action Union : Type} (r : ApostolicUnionPractice Action Union)
    (h : ApostolicUnionByCanon675p2 r)
    (action : Action) (apostolic : r.isApostolicAction action) :
    ∃ union, r.intimateUnionWithGod union ∧ r.proceedsFromUnion action union ∧
      r.confirmsUnion action union ∧ r.fostersUnion action union :=
  h action apostolic

theorem canon676_lay_institutes_persevere_through_works_of_mercy
    (r : ReligiousApostolateRelations) (h : LayInstituteMercyByCanon676 r)
    (lay : r.layInstitute) :
    r.participatesChurchPastoralFunctionThroughSpiritualWorksOfMercy ∧
      r.participatesChurchPastoralFunctionThroughCorporalWorksOfMercy ∧
      r.rendersDiverseServicesToPeople ∧ r.faithfullyPerseveresInVocationGrace :=
  h lay

theorem canon677p1_mission_is_retained_and_prudently_adapted
    (r : ReligiousApostolateRelations) (h : MissionRetentionByCanon677p1 r)
    (actor : r.religiousSuperior ∨ r.religiousMember) :
    r.faithfullyRetainsInstituteProperMission ∧ r.faithfullyRetainsInstituteProperWorks ∧
      r.attentiveToNecessitiesOfTimes ∧ r.attentiveToNecessitiesOfPlaces ∧
      r.prudentlyAdaptsMissionAndWorks ∧
      (r.prudentAdaptationCallsForNewAndOpportuneMeans → r.newAndOpportuneMeansEmployed) :=
  h actor

theorem canon677p2_institute_assists_associated_faithful_in_family_spirit
    {Association : Type} (r : AssociatedFaithfulAssistance Association)
    (h : AssociationAssistanceByCanon677p2 r) (association : Association)
    (attached : r.associationOfChristianFaithfulAttachedToInstitute association) :
    r.instituteAssistsWithSpecialCare association ∧
      r.assistanceAimedAtImbuingGenuineSpiritOfOwnFamily association :=
  h association attached

theorem canon678p1_bishop_authority_applies_to_pastoral_worship_and_apostolate
    (r : ReligiousApostolateRelations) (h : BishopAuthorityOverApostolateByCanon678p1 r)
    (member : r.religiousMember)
    (matter : r.matterRegardsCareOfSouls ∨ r.matterRegardsPublicExerciseOfDivineWorship ∨
      r.matterRegardsOtherApostolicWorks) :
    r.religiousSubjectToBishopsPowerInMatter ∧ r.religiousShowsDevotedSubmissionToBishop ∧
      r.religiousShowsReverenceToBishop :=
  h ⟨member, matter⟩

theorem canon678p3_bishop_and_superior_mutually_consult_on_apostolate
    (r : ReligiousApostolateRelations) (h : MutualConsultationByCanon678p3 r)
    (organizing : r.organizingWorksOfReligiousApostolate) :
    (r.diocesanBishop → r.diocesanBishopProceedsThroughConsultationWithReligiousSuperiors) ∧
    (r.religiousSuperior → r.religiousSuperiorProceedsThroughConsultationWithDiocesanBishops) :=
  h organizing

theorem canon679_conditions_authorize_residence_prohibition
    (r : ReligiousApostolateRelations) (bishop : r.diocesanBishop) (member : r.religiousMember)
    (ownDiocese : r.prohibitionConcernsResidenceInBishopsOwnDiocese)
    (cause : r.urgentMostGraveCause) (warned : r.membersOwnMajorSuperiorWarned)
    (neglect : r.membersOwnMajorSuperiorNeglectedProvision) :
    EpiscopalResidenceProhibitionAuthorizedByCanon679 r :=
  ⟨bishop, member, ownDiocese, cause, warned, neglect⟩

theorem canon679_residence_prohibition_requires_extreme_cause_and_immediate_reference
    (r : ReligiousApostolateRelations) (h : EpiscopalResidenceProhibitionByCanon679 r)
    (prohibited : r.bishopProhibitsResidenceInDiocese) :
    EpiscopalResidenceProhibitionAuthorizedByCanon679 r ∧ r.caseReferredImmediatelyToHolySee :=
  h prohibited

theorem canon680_diocesan_coordination_preserves_institute_character
    {Institute Work : Type} (r : ApostolicCoordinationRequirements Institute Work)
    (h : ApostolicCoordinationByCanon680 r) (institute : Institute)
    (included : r.instituteInCoordinationContext institute) :
    r.characterPreserved institute ∧ r.purposePreserved institute ∧
      r.lawsOfFoundationPreserved institute :=
  h.2.2.2 institute included

theorem canon680_ordered_cooperation_and_all_apostolic_coordination_fostered
    {Institute Work : Type} (r : ApostolicCoordinationRequirements Institute Work)
    (h : ApostolicCoordinationByCanon680 r) :
    r.orderedCooperationAmongInstitutesFostered ∧
      r.orderedCooperationBetweenInstitutesAndSecularClergyFostered ∧
      (∀ work, r.apostolicWorkOrActivityInCoordinationContext work →
        r.coordinationFosteredUnderDiocesanBishop work) :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem canon681p1_entrusted_work_is_under_bishop_direction_without_erasing_superior_rights
    (r : ReligiousApostolateRelations) (h : EntrustedWorkAuthorityByCanon681p1 r)
    (entrusted : r.diocesanBishopEntrustsWorkToReligious) :
    r.entrustedWorkUnderSameBishopAuthority ∧ r.entrustedWorkUnderSameBishopDirection ∧
      r.superiorRightsUnderCanon678p2p3Preserved :=
  h entrusted

theorem canon682p2_entrusting_authority_can_remove_after_informing_superior
    (r : ReligiousApostolateRelations) (office : r.officeEntrustedToReligious)
    (informed : r.entrustingAuthorityInformedReligiousSuperior) :
    EntrustedOfficeRemovalAuthorizedByCanon682p2 r .entrustingAuthority :=
  ⟨office, Or.inl ⟨rfl, informed⟩⟩

theorem canon682p2_superior_can_remove_after_informing_entrusting_authority
    (r : ReligiousApostolateRelations) (office : r.officeEntrustedToReligious)
    (informed : r.religiousSuperiorInformedEntrustingAuthority) :
    EntrustedOfficeRemovalAuthorizedByCanon682p2 r .religiousSuperior :=
  ⟨office, Or.inr ⟨rfl, informed⟩⟩

theorem canon682p2_actual_removal_requires_authorized_actor_and_notice
    (r : ReligiousApostolateRelations) (h : RemovalOfEntrustedOfficeByCanon682p2 r)
    (removed : r.religiousRemovedFromEntrustedOffice) :
    EntrustedOfficeRemovalAuthorizedByCanon682p2 r r.removalActor :=
  h removed

theorem canon683p1_eligible_work_is_within_bishops_visitation_faculty
    (r : ReligiousApostolateRelations) (bishop : r.diocesanBishop)
    (occasion : r.timeOfPastoralVisitation ∨ r.caseOfNecessityForVisitation)
    (eligible : EligibleVisitationSiteByCanon683p1 r) :
    EpiscopalVisitationAuthorizedByCanon683p1 r .personallyByDiocesanBishop ∧
      EpiscopalVisitationAuthorizedByCanon683p1 r .anotherPersonActingForDiocesanBishop :=
  ⟨⟨bishop, occasion, eligible, Or.inl rfl⟩, ⟨bishop, occasion, eligible, Or.inr rfl⟩⟩

theorem canon683p1_actual_visitation_requires_source_specific_authorization
    (r : ReligiousApostolateRelations) (h : EpiscopalVisitationByCanon683p1 r)
    (visits : r.bishopVisitsWorkUnderCanon683p1) :
    EpiscopalVisitationAuthorizedByCanon683p1 r r.visitationMethod :=
  h visits

theorem canon683p2_bishop_may_remedy_abuse_after_warning_is_futile
    (r : ReligiousApostolateRelations) (visited : r.bishopVisitsWorkUnderCanon683p1)
    (authorized : EpiscopalVisitationAuthorizedByCanon683p1 r r.visitationMethod)
    (abuse : r.abuseDiscoveredInVisitation) (warned : r.religiousSuperiorWarnedInVain) :
    EpiscopalRemedyAuthorizedByCanon683p2 r :=
  ⟨visited, authorized, abuse, warned⟩

theorem canon683p2_actual_remedy_under_this_canon_requires_visitation_abuse_and_warning
    (r : ReligiousApostolateRelations) (h : EpiscopalRemedyByCanon683p2 r)
    (remedy : r.bishopPersonallyProvidesRemedyOnOwnAuthorityUnderCanon683p2) :
    EpiscopalRemedyAuthorizedByCanon683p2 r :=
  h remedy

inductive CanonicalInstituteForm
  | religiousInstitute
  | secularInstitute
  | societyOfApostolicLife
  | other
  deriving DecidableEq

structure AutonomousMonasteryTransfer where
  transferSubjectProfessedTemporaryVows : Prop
  transferSubjectProfessedPerpetualVows : Prop
  originMonasteryIsSuiIuris : Prop
  receivingMonasteryIsAnotherMonastery : Prop
  sameInstitute : Prop
  sameFederation : Prop
  sameConfederation : Prop
  autonomousMonasteryTransferOccurs : Prop
  originMajorSuperiorConsents : Prop
  receivingMajorSuperiorConsents : Prop
  receivingChapterConsents : Prop
  otherProperLawRequirementsObserved : Prop
  newProfessionRequiredForThisTransfer : Prop
  transferRouteRequiresProfessionInNewInstitute : Prop
  properLawDefinesProbationTime : Prop
  properLawDefinesProbationManner : Prop
  memberMakesProfessionInNewInstitute : Prop
  probationPrecedesProfessionInNewInstitute : Prop
  transferBetweenInstitutesOrSocietyOccurs : Prop
  transferOriginForm : CanonicalInstituteForm
  transferDestinationForm : CanonicalInstituteForm
  holySeePermissionGranted : Prop
  holySeeMandatesObserved : Prop

/-- The 1987 authentic interpretation of canon 684 paragraph 3 expressly
includes both temporarily and perpetually professed religious. -/
def AutonomousMonasteryTransfer.transferSubjectIsReligious (t : AutonomousMonasteryTransfer) : Prop :=
  t.transferSubjectProfessedTemporaryVows ∨ t.transferSubjectProfessedPerpetualVows

def AutonomousMonasteryTransferScopeByCanon684p3 (t : AutonomousMonasteryTransfer) : Prop :=
  t.transferSubjectIsReligious ∧ t.originMonasteryIsSuiIuris ∧ t.receivingMonasteryIsAnotherMonastery ∧
    (t.sameInstitute ∨ t.sameFederation ∨ t.sameConfederation)

/-- The required and sufficient consents, preserving additional requirements of proper law. -/
def AutonomousMonasteryTransferAuthorizedByCanon684p3 (t : AutonomousMonasteryTransfer) : Prop :=
  AutonomousMonasteryTransferScopeByCanon684p3 t ∧
    t.originMajorSuperiorConsents ∧ t.receivingMajorSuperiorConsents ∧ t.receivingChapterConsents ∧
    t.otherProperLawRequirementsObserved

def AutonomousMonasteryTransferByCanon684p3 (t : AutonomousMonasteryTransfer) : Prop :=
  (t.autonomousMonasteryTransferOccurs → AutonomousMonasteryTransferAuthorizedByCanon684p3 t) ∧
  (AutonomousMonasteryTransferScopeByCanon684p3 t → ¬ t.newProfessionRequiredForThisTransfer)

def TransferProbationByCanon684p4 (t : AutonomousMonasteryTransfer) : Prop :=
  t.transferRouteRequiresProfessionInNewInstitute →
    t.properLawDefinesProbationTime ∧ t.properLawDefinesProbationManner ∧
      (t.memberMakesProfessionInNewInstitute → t.probationPrecedesProfessionInNewInstitute)

def CrossFormTransferScopeByCanon684p5 (t : AutonomousMonasteryTransfer) : Prop :=
  (t.transferOriginForm = .religiousInstitute ∧
    (t.transferDestinationForm = .secularInstitute ∨
      t.transferDestinationForm = .societyOfApostolicLife)) ∨
  ((t.transferOriginForm = .secularInstitute ∨
      t.transferOriginForm = .societyOfApostolicLife) ∧
    t.transferDestinationForm = .religiousInstitute)

def CrossFormTransferByCanon684p5 (t : AutonomousMonasteryTransfer) : Prop :=
  t.transferBetweenInstitutesOrSocietyOccurs ∧ CrossFormTransferScopeByCanon684p5 t →
    t.holySeePermissionGranted ∧ t.holySeeMandatesObserved

theorem autonomous_monastery_transfer_scope_includes_temporary_and_perpetual_profession
    (t : AutonomousMonasteryTransfer)
    (religious : t.transferSubjectProfessedTemporaryVows ∨ t.transferSubjectProfessedPerpetualVows)
    (origin : t.originMonasteryIsSuiIuris) (another : t.receivingMonasteryIsAnotherMonastery)
    (related : t.sameInstitute ∨ t.sameFederation ∨ t.sameConfederation) :
    AutonomousMonasteryTransferScopeByCanon684p3 t :=
  ⟨religious, origin, another, related⟩

theorem canon684p3_autonomous_monastery_transfer_uses_both_superiors_and_receiving_chapter
    (t : AutonomousMonasteryTransfer) (h : AutonomousMonasteryTransferByCanon684p3 t)
    (transfer : t.autonomousMonasteryTransferOccurs) :
    AutonomousMonasteryTransferAuthorizedByCanon684p3 t :=
  h.1 transfer

theorem canon684p3_consents_suffice_preserving_proper_law
    (t : AutonomousMonasteryTransfer) (scope : AutonomousMonasteryTransferScopeByCanon684p3 t)
    (origin : t.originMajorSuperiorConsents) (receiving : t.receivingMajorSuperiorConsents)
    (chapter : t.receivingChapterConsents) (proper : t.otherProperLawRequirementsObserved) :
    AutonomousMonasteryTransferAuthorizedByCanon684p3 t :=
  ⟨scope, origin, receiving, chapter, proper⟩

theorem canon684p3_new_profession_not_required_for_this_transfer
    (t : AutonomousMonasteryTransfer) (h : AutonomousMonasteryTransferByCanon684p3 t)
    (scope : AutonomousMonasteryTransferScopeByCanon684p3 t) :
    ¬ t.newProfessionRequiredForThisTransfer :=
  h.2 scope

theorem canon684p4_proper_law_sets_preprofession_probation_time_and_manner
    (t : AutonomousMonasteryTransfer) (h : TransferProbationByCanon684p4 t)
    (route : t.transferRouteRequiresProfessionInNewInstitute) :
    t.properLawDefinesProbationTime ∧ t.properLawDefinesProbationManner ∧
      (t.memberMakesProfessionInNewInstitute → t.probationPrecedesProfessionInNewInstitute) :=
  h route

theorem canon684p5_cross_form_transfer_requires_see_permission_and_mandates
    (t : AutonomousMonasteryTransfer) (h : CrossFormTransferByCanon684p5 t)
    (transfer : t.transferBetweenInstitutesOrSocietyOccurs)
    (scope : CrossFormTransferScopeByCanon684p5 t) :
    t.holySeePermissionGranted ∧ t.holySeeMandatesObserved :=
  h ⟨transfer, scope⟩

end CanonLaw.Stage4.ReligiousGovernanceAndTransfer
