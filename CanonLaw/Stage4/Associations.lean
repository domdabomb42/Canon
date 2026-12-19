import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.JuridicContinuance
import CanonLaw.Stage4.PeopleOfGod

/-! Book II, cc.298-329. Association purposes, public/private status,
competence, membership, juridic personality, oversight, administration and
suppression are distinct routes. Existing juridic-person and continuity
foundations are reused. -/
namespace CanonLaw.Stage4.Associations

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

inductive AssociationPurpose where
  | perfectLife | publicWorship | doctrine | evangelization | piety | charity
  | christianTemporalOrder | otherApostolate
  deriving DecidableEq, Repr

inductive AssociationNature where
  | privateAssociation | publicAssociation
  deriving DecidableEq, Repr

structure AssociationFoundation where
  christianFaithful : Prop
  purpose : AssociationPurpose
  commonEndeavor : Prop
  membersMayBeClericOrLay : Prop
  distinctFromInstitutesAndSocieties : Prop
  worksTowardPurpose : Prop
  faithfulJoinRecommendedAssociation : Prop
  associationErectedByCompetentEcclesiasticalAuthority : Prop
  associationPraisedByCompetentEcclesiasticalAuthority : Prop
  associationCommendedByCompetentEcclesiasticalAuthority : Prop
  privateAgreement : Prop
  foundedByMembers : Prop
  competentAuthorityErection : Prop
  purposeReservedToAuthority : Prop
  publicWorshipOrDoctrineInChurchName : Prop
  spiritualPurpose : Prop
  authorityJudgesExpedient : Prop
  privateInitiativeInsufficient : Prop
  privateAssociationStatus : Prop
  praisedOrCommended : Prop
  statutesReviewedByCompetentAuthority : Prop
  assumesCatholicName : Prop
  competentConsentForCatholicName : Prop

def AssociationNatureByCanon298p1 (c : AssociationFoundation) : Prop :=
  c.christianFaithful ∧ c.distinctFromInstitutesAndSocieties ∧
    c.membersMayBeClericOrLay ∧ c.commonEndeavor ∧ c.worksTowardPurpose

def CompetentlyFavoredAssociationByCanon298p2 (c : AssociationFoundation) : Prop :=
  c.associationErectedByCompetentEcclesiasticalAuthority ∨
    (c.associationPraisedByCompetentEcclesiasticalAuthority ∨
      c.associationCommendedByCompetentEcclesiasticalAuthority)

def RecommendedAssociationByCanon298p2 (c : AssociationFoundation) : Prop :=
  c.faithfulJoinRecommendedAssociation ∧ CompetentlyFavoredAssociationByCanon298p2 c

theorem canonical_association_is_distinct_from_consecrated_institute
    (c : AssociationFoundation) (h : AssociationNatureByCanon298p1 c) :
    c.distinctFromInstitutesAndSocieties ∧ c.membersMayBeClericOrLay := ⟨h.2.1, h.2.2.1⟩

theorem faithful_are_directed_to_join_competently_commended_associations
    (c : AssociationFoundation) (h : RecommendedAssociationByCanon298p2 c) :
    c.faithfulJoinRecommendedAssociation ∧ CompetentlyFavoredAssociationByCanon298p2 c := h

def PrivateFoundationByCanon299p1 (c : AssociationFoundation) : Prop :=
  (c.christianFaithful ∧ c.privateAgreement ∧ c.foundedByMembers ∧ c.commonEndeavor) →
    c.privateAssociationStatus

def PrivateStatusByCanon299p2 (c : AssociationFoundation) : Prop :=
  (c.privateAssociationStatus ∧ c.praisedOrCommended) → c.privateAssociationStatus

def PrivateRecognitionByCanon299p3 (c : AssociationFoundation) : Prop :=
  c.privateAssociationStatus → c.statutesReviewedByCompetentAuthority

def CatholicNameByCanon300 (c : AssociationFoundation) : Prop :=
  c.assumesCatholicName → c.competentConsentForCatholicName

def ReservedAssociationErectionByCanon301p1 (c : AssociationFoundation) : Prop :=
  (c.purposeReservedToAuthority ∨ c.publicWorshipOrDoctrineInChurchName) →
    c.competentAuthorityErection

def OtherSpiritualPurposesByCanon301p2 (c : AssociationFoundation) : Prop :=
  (c.spiritualPurpose ∧ c.authorityJudgesExpedient ∧ c.privateInitiativeInsufficient) →
    c.competentAuthorityErection

def PublicAssociationByCanon301p3 (c : AssociationFoundation) : Prop :=
  c.competentAuthorityErection → ¬ c.privateAssociationStatus

theorem private_founding_does_not_itself_make_public_association
    (c : AssociationFoundation) (h : PrivateFoundationByCanon299p1 c)
    (faithful : c.christianFaithful) (pact : c.privateAgreement)
    (founded : c.foundedByMembers) (purpose : c.commonEndeavor) :
    c.privateAssociationStatus := h ⟨faithful, pact, founded, purpose⟩

theorem praising_private_association_does_not_reclassify_its_status
    (c : AssociationFoundation) (h : PrivateStatusByCanon299p2 c)
    (isPrivate : c.privateAssociationStatus) (praise : c.praisedOrCommended) :
    c.privateAssociationStatus := h ⟨isPrivate, praise⟩

theorem private_association_recognition_requires_statute_review
    (c : AssociationFoundation) (h : PrivateRecognitionByCanon299p3 c)
    (isPrivate : c.privateAssociationStatus) : c.statutesReviewedByCompetentAuthority := h isPrivate

theorem association_cannot_claim_catholic_name_without_consent
    (c : AssociationFoundation) (h : CatholicNameByCanon300 c)
    (claimsName : c.assumesCatholicName) : c.competentConsentForCatholicName := h claimsName

theorem reserved_public_acts_require_competent_erection
    (c : AssociationFoundation) (h : ReservedAssociationErectionByCanon301p1 c)
    (reserved : c.purposeReservedToAuthority ∨ c.publicWorshipOrDoctrineInChurchName) :
    c.competentAuthorityErection := h reserved

theorem authority_may_erect_for_unprovided_spiritual_purposes
    (c : AssociationFoundation) (h : OtherSpiritualPurposesByCanon301p2 c)
    (purpose : c.spiritualPurpose) (expedient : c.authorityJudgesExpedient)
    (unprovided : c.privateInitiativeInsufficient) :
    c.competentAuthorityErection := h ⟨purpose, expedient, unprovided⟩

structure ClericalAssociationClassification where
  directedByClerics : Prop
  assumesSacredOrdersExercise : Prop
  recognizedByCompetentAuthority : Prop
  clericalAssociation : Prop

def ClericalAssociationByCanon302 (c : ClericalAssociationClassification) : Prop :=
  (c.directedByClerics ∧ c.assumesSacredOrdersExercise ∧
    c.recognizedByCompetentAuthority) → c.clericalAssociation

theorem clerical_association_requires_all_three_classifiers
    (c : ClericalAssociationClassification) (h : ClericalAssociationByCanon302 c)
    (directed : c.directedByClerics) (orders : c.assumesSacredOrdersExercise)
    (recognized : c.recognizedByCompetentAuthority) : c.clericalAssociation :=
  h ⟨directed, orders, recognized⟩

structure ThirdOrderClassification where
  sharesInstituteSpirit : Prop
  remainsInSecularLife : Prop
  apostolicLife : Prop
  christianPerfection : Prop
  instituteHigherDirection : Prop

def ThirdOrderByCanon303 (c : ThirdOrderClassification) : Prop :=
  c.sharesInstituteSpirit ∧ c.remainsInSecularLife ∧ c.apostolicLife ∧
    c.christianPerfection ∧ c.instituteHigherDirection

theorem third_order_retains_secular_life_and_institute_direction
    (c : ThirdOrderClassification) (h : ThirdOrderByCanon303 c) :
    c.remainsInSecularLife ∧ c.instituteHigherDirection := ⟨h.2.1, h.2.2.2.2⟩

structure AssociationStatutes where
  association : AssociationNature
  purposeDefined : Prop
  seatDefined : Prop
  governanceDefined : Prop
  membershipConditionsDefined : Prop
  mannerOfActingDefined : Prop
  titleFitsPlaceAndTime : Prop
  titleFitsPurpose : Prop
  statutesApprovedByCompetentErector : Prop
  statutesRevisionApproved : Prop

def StatutesByCanon304p1 (c : AssociationStatutes) : Prop :=
  c.purposeDefined ∧ c.seatDefined ∧ c.governanceDefined ∧
    c.membershipConditionsDefined ∧ c.mannerOfActingDefined

def TitleByCanon304p2 (c : AssociationStatutes) : Prop :=
  c.titleFitsPlaceAndTime ∧ c.titleFitsPurpose

def PublicStatuteApprovalByCanon314 (c : AssociationStatutes) : Prop :=
  c.association = .publicAssociation →
    (c.statutesApprovedByCompetentErector ∧ c.statutesRevisionApproved)

theorem association_statutes_identify_governance_and_membership
    (c : AssociationStatutes) (h : StatutesByCanon304p1 c) :
    c.governanceDefined ∧ c.membershipConditionsDefined := ⟨h.2.2.1, h.2.2.2.1⟩

theorem public_statute_revisions_need_competent_approval
    (c : AssociationStatutes) (h : PublicStatuteApprovalByCanon314 c)
    (isPublic : c.association = .publicAssociation) :
    c.statutesApprovedByCompetentErector ∧ c.statutesRevisionApproved := h isPublic

structure AssociationOversight where
  associationExists : Prop
  competentAuthority : Prop
  integrityOfFaithAndMoralsProtected : Prop
  disciplineAbusePrevented : Prop
  lawAndStatutesObserved : Prop
  authorityInspects : Prop
  authorityGovernsAccordingToLaw : Prop
  associationWorksInDiocese : Prop
  localOrdinaryVigilance : Prop
  holySeeVigilance : Prop

def CompetentVigilanceByCanon305p1 (c : AssociationOversight) : Prop :=
  c.associationExists →
    (c.integrityOfFaithAndMoralsProtected ∧ c.disciplineAbusePrevented ∧
      (c.lawAndStatutesObserved → c.authorityInspects) ∧ c.authorityGovernsAccordingToLaw)

def TerritorialVigilanceByCanon305p2 (c : AssociationOversight) : Prop :=
  c.holySeeVigilance ∧ (c.associationWorksInDiocese → c.localOrdinaryVigilance)

theorem association_inside_diocese_is_subject_to_local_vigilance
    (c : AssociationOversight) (h : TerritorialVigilanceByCanon305p2 c)
    (worksThere : c.associationWorksInDiocese) : c.localOrdinaryVigilance := h.2 worksThere

structure AssociationMembership where
  person : PhysicalPersonId
  validlyReceived : Prop
  notLegitimatelyDismissed : Prop
  rightsAndPrivilegesGranted : Prop
  indulgencesAndFavorsGranted : Prop
  receptionAccordingToLawAndStatutes : Prop
  enrolledInSeveralAssociations : Prop
  religiousInstituteMember : Prop
  properLawAllowsMembership : Prop
  superiorConsent : Prop
  legitimatelyEnrolled : Prop
  justCauseForDismissal : Prop
  dismissalAccordingToLawAndStatutes : Prop

def MembershipRightsByCanon306 (c : AssociationMembership) : Prop :=
  (c.validlyReceived ∧ c.notLegitimatelyDismissed) →
    (c.rightsAndPrivilegesGranted ∧ c.indulgencesAndFavorsGranted)

def MembershipReceptionByCanon307p1 (c : AssociationMembership) : Prop :=
  c.receptionAccordingToLawAndStatutes

def MultipleMembershipByCanon307p2 (c : AssociationMembership) : Prop :=
  c.enrolledInSeveralAssociations

def ReligiousMembershipByCanon307p3 (c : AssociationMembership) : Prop :=
  (c.religiousInstituteMember ∧ c.properLawAllowsMembership) → c.superiorConsent

def JustDismissalByCanon308 (c : AssociationMembership) : Prop :=
  c.legitimatelyEnrolled →
    (c.justCauseForDismissal ∧ c.dismissalAccordingToLawAndStatutes)

theorem valid_reception_and_continuing_membership_ground_association_rights
    (c : AssociationMembership) (h : MembershipRightsByCanon306 c)
    (received : c.validlyReceived) (notDismissed : c.notLegitimatelyDismissed) :
    c.rightsAndPrivilegesGranted ∧ c.indulgencesAndFavorsGranted :=
  h ⟨received, notDismissed⟩

theorem religious_institute_member_needs_proper_law_and_superior_consent
    (c : AssociationMembership) (h : ReligiousMembershipByCanon307p3 c)
    (member : c.religiousInstituteMember) (law : c.properLawAllowsMembership) :
    c.superiorConsent := h ⟨member, law⟩

theorem enrolled_member_cannot_be_dismissed_without_just_cause
    (c : AssociationMembership) (h : JustDismissalByCanon308 c)
    (enrolled : c.legitimatelyEnrolled) : c.justCauseForDismissal := (h enrolled).1

structure AssociationSelfGovernance where
  legitimatelyEstablished : Prop
  particularNormsIssued : Prop
  holdsMeetings : Prop
  appointsModeratorsAndOfficials : Prop
  appointsGoodsAdministrators : Prop
  normsFollowLawAndStatutes : Prop

def SelfGovernanceByCanon309 (c : AssociationSelfGovernance) : Prop :=
  c.legitimatelyEstablished →
    (c.particularNormsIssued ∧ c.holdsMeetings ∧ c.appointsModeratorsAndOfficials ∧
      c.appointsGoodsAdministrators ∧ c.normsFollowLawAndStatutes)

theorem legitimate_association_may_issue_norms_and_choose_officers
    (c : AssociationSelfGovernance) (h : SelfGovernanceByCanon309 c)
    (established : c.legitimatelyEstablished) :
    c.particularNormsIssued ∧ c.holdsMeetings ∧ c.appointsModeratorsAndOfficials :=
  ⟨(h established).1, (h established).2.1, (h established).2.2.1⟩

structure UnincorporatedPrivateAssociation where
  privateAssociation : Prop
  noJuridicPersonality : Prop
  associationSubjectOfRightsAndDuties : Prop
  membersJointlyContract : Prop
  membersCoownGoods : Prop
  membersCoPossessGoods : Prop
  exerciseThroughAgentOrProxy : Prop

def NoSeparatePersonalityByCanon310 (c : UnincorporatedPrivateAssociation) : Prop :=
  (c.privateAssociation ∧ c.noJuridicPersonality) →
    ¬ c.associationSubjectOfRightsAndDuties

def JointMemberPropertyByCanon310 (c : UnincorporatedPrivateAssociation) : Prop :=
  c.privateAssociation →
    (c.membersJointlyContract ∧ c.membersCoownGoods ∧ c.membersCoPossessGoods ∧
      c.exerciseThroughAgentOrProxy)

theorem nonjuridic_private_association_not_subject_of_rights_and_duties
    (c : UnincorporatedPrivateAssociation) (h : NoSeparatePersonalityByCanon310 c)
    (isPrivate : c.privateAssociation) (noPersonality : c.noJuridicPersonality) :
    ¬ c.associationSubjectOfRightsAndDuties := h ⟨isPrivate, noPersonality⟩

structure InstituteAssociationCooperation where
  instituteMemberLeadsOrAssists : Prop
  associationConnectedToInstitute : Prop
  assistsExistingDiocesanApostolate : Prop
  underLocalOrdinaryDirection : Prop
  cooperatesWithDiocesanApostolateAssociations : Prop

def InstituteAssociationDutyByCanon311 (c : InstituteAssociationCooperation) : Prop :=
  (c.instituteMemberLeadsOrAssists ∧ c.associationConnectedToInstitute) →
    (c.assistsExistingDiocesanApostolate ∧ c.underLocalOrdinaryDirection ∧
      c.cooperatesWithDiocesanApostolateAssociations)

theorem institute_association_service_cooperates_under_local_ordinary
    (c : InstituteAssociationCooperation) (h : InstituteAssociationDutyByCanon311 c)
    (member : c.instituteMemberLeadsOrAssists) (connected : c.associationConnectedToInstitute) :
    c.assistsExistingDiocesanApostolate ∧ c.underLocalOrdinaryDirection :=
  ⟨(h ⟨member, connected⟩).1, (h ⟨member, connected⟩).2.1⟩

inductive AssociationTerritorialScope where
  | universalOrInternational | national | diocesan
  deriving DecidableEq, Repr

structure ErectionCompetenceCase where
  scope : AssociationTerritorialScope
  holySeeCompetent : Prop
  conferenceCompetentInOwnTerritory : Prop
  bishopCompetentInOwnTerritory : Prop
  diocesanAdministratorActs : Prop
  apostolicPrivilegeReservesErection : Prop
  associationLocatedInDiocese : Prop
  diocesanBishopWrittenConsent : Prop
  associationProperToReligiousInstitute : Prop
  sameHouseOrAttachedChurch : Prop
  bishopConsentForInstituteHouseErection : Prop
  publicErectionValid : Prop

def ErectorByCanon312p1 (c : ErectionCompetenceCase) : Prop :=
  match c.scope with
  | .universalOrInternational => c.holySeeCompetent
  | .national => c.conferenceCompetentInOwnTerritory
  | .diocesan => c.bishopCompetentInOwnTerritory ∧ ¬ c.diocesanAdministratorActs ∧
      ¬ c.apostolicPrivilegeReservesErection

def DiocesanConsentByCanon312p2 (c : ErectionCompetenceCase) : Prop :=
  (c.publicErectionValid ∧ c.associationLocatedInDiocese) →
    (c.diocesanBishopWrittenConsent ∨
      (c.associationProperToReligiousInstitute ∧ c.sameHouseOrAttachedChurch ∧
        c.bishopConsentForInstituteHouseErection))

theorem diocesan_association_erection_is_not_by_administrator
    (c : ErectionCompetenceCase) (h : ErectorByCanon312p1 c)
    (diocesan : c.scope = .diocesan) : ¬ c.diocesanAdministratorActs := by
  cases c.scope <;> simp_all [ErectorByCanon312p1]

theorem valid_public_association_erection_requires_written_consent_or_house_exception
    (c : ErectionCompetenceCase) (h : DiocesanConsentByCanon312p2 c)
    (valid : c.publicErectionValid) (inside : c.associationLocatedInDiocese) :
    c.diocesanBishopWrittenConsent ∨
      (c.associationProperToReligiousInstitute ∧ c.sameHouseOrAttachedChurch ∧
        c.bishopConsentForInstituteHouseErection) := h ⟨valid, inside⟩

theorem universal_association_erection_belongs_to_holy_see
    (c : ErectionCompetenceCase) (h : ErectorByCanon312p1 c)
    (scope : c.scope = .universalOrInternational) : c.holySeeCompetent := by
  cases c.scope <;> simp_all [ErectorByCanon312p1]

theorem national_association_erection_belongs_to_conference
    (c : ErectionCompetenceCase) (h : ErectorByCanon312p1 c)
    (scope : c.scope = .national) : c.conferenceCompetentInOwnTerritory := by
  cases c.scope <;> simp_all [ErectorByCanon312p1]

theorem diocesan_association_erection_belongs_to_diocesan_bishop
    (c : ErectionCompetenceCase) (h : ErectorByCanon312p1 c)
    (scope : c.scope = .diocesan) : c.bishopCompetentInOwnTerritory := by
  cases c.scope <;> simp_all [ErectorByCanon312p1]

structure PublicAssociationJuridicAct where
  competentErectionDecree : Prop
  publicAssociation : Prop
  juridicPersonBySameDecree : Prop
  receivesEcclesialMissionWhenRequired : Prop
  missionPurposes : Prop
  ecclesiasticalDirectionReserved : Prop
  undertakesOwnInitiative : Prop

def PublicAssociationPersonalityByCanon313 (c : PublicAssociationJuridicAct) : Prop :=
  (c.competentErectionDecree ∧ c.publicAssociation) →
    (c.juridicPersonBySameDecree ∧ c.receivesEcclesialMissionWhenRequired)

def PublicAssociationApostolateByCanon315 (c : PublicAssociationJuridicAct) : Prop :=
  c.undertakesOwnInitiative →
    (c.missionPurposes ∧ c.ecclesiasticalDirectionReserved)

theorem public_association_initiative_remains_under_higher_direction
    (c : PublicAssociationJuridicAct) (h : PublicAssociationApostolateByCanon315 c)
    (initiative : c.undertakesOwnInitiative) :
    c.missionPurposes ∧ c.ecclesiasticalDirectionReserved := h initiative

theorem public_association_personality_arises_by_erection_decree
    (c : PublicAssociationJuridicAct) (h : PublicAssociationPersonalityByCanon313 c)
    (decree : c.competentErectionDecree) (isPublic : c.publicAssociation) :
    c.juridicPersonBySameDecree ∧ c.receivesEcclesialMissionWhenRequired := h ⟨decree, isPublic⟩

structure PublicMemberEligibility where
  publiclyRejectsCatholicFaith : Prop
  defectedFromCommunion : Prop
  imposedOrDeclaredExcommunication : Prop
  validlyReceived : Prop
  legitimatelyEnrolled : Prop
  warnedBeforeDismissal : Prop
  statutesObserved : Prop
  recourseRightPreserved : Prop
  memberDismissed : Prop

def IneligibleForPublicReceptionByCanon316p1 (c : PublicMemberEligibility) : Prop :=
  c.publiclyRejectsCatholicFaith ∨ c.defectedFromCommunion ∨
    c.imposedOrDeclaredExcommunication → ¬ c.validlyReceived

def PublicDismissalByCanon316p2 (c : PublicMemberEligibility) : Prop :=
  ((c.publiclyRejectsCatholicFaith ∨ c.defectedFromCommunion ∨
    c.imposedOrDeclaredExcommunication) ∧ c.legitimatelyEnrolled ∧ c.warnedBeforeDismissal) →
      (c.memberDismissed ∧ c.statutesObserved ∧ c.recourseRightPreserved)

theorem public_member_dismissal_requires_warning_and_preserves_recourse
    (c : PublicMemberEligibility) (h : PublicDismissalByCanon316p2 c)
    (status : c.publiclyRejectsCatholicFaith ∨ c.defectedFromCommunion ∨
      c.imposedOrDeclaredExcommunication) (enrolled : c.legitimatelyEnrolled)
    (warned : c.warnedBeforeDismissal) :
    c.memberDismissed ∧ c.statutesObserved ∧ c.recourseRightPreserved :=
  h ⟨status, enrolled, warned⟩

theorem public_association_admission_excludes_named_statuses
    (c : PublicMemberEligibility) (h : IneligibleForPublicReceptionByCanon316p1 c)
    (status : c.publiclyRejectsCatholicFaith ∨ c.defectedFromCommunion ∨
      c.imposedOrDeclaredExcommunication) : ¬ c.validlyReceived := h status

structure PublicAssociationGovernance where
  competentAuthority : Prop
  statuteException : Prop
  moderatorElectedByAssociation : Prop
  moderatorConfirmedOrInstalledOrAppointed : Prop
  inInstituteHouseOrChurch : Prop
  instituteSuperiorNamesModeratorOrChaplain : Prop
  statutesPermitClericModerator : Prop
  majorOfficialsHeard : Prop
  chaplainAppointed : Prop
  layAssociation : Prop
  layModerator : Prop
  chaplainAssumesModeratorRole : Prop
  statutesAllowChaplainModerator : Prop
  politicalPartyLeader : Prop
  apostolateAssociation : Prop
  politicalLeaderIsModerator : Prop

def ModeratorRouteByCanon317p1 (c : PublicAssociationGovernance) : Prop :=
  (c.competentAuthority ∧ c.moderatorElectedByAssociation ∧ ¬ c.statuteException) →
    c.moderatorConfirmedOrInstalledOrAppointed

def ChaplainAppointmentByCanon317p1 (c : PublicAssociationGovernance) : Prop :=
  (c.competentAuthority ∧ c.majorOfficialsHeard) → c.chaplainAppointed

def InstituteHouseModeratorByCanon317p2 (c : PublicAssociationGovernance) : Prop :=
  (c.inInstituteHouseOrChurch ∧ c.instituteSuperiorNamesModeratorOrChaplain) →
    c.moderatorConfirmedOrInstalledOrAppointed

def LayModeratorByCanon317p3 (c : PublicAssociationGovernance) : Prop :=
  (c.layAssociation ∧ ¬ c.chaplainAssumesModeratorRole) → c.layModerator

def ClericalModeratorExceptionByCanon317p3 (c : PublicAssociationGovernance) : Prop :=
  c.chaplainAssumesModeratorRole → c.statutesAllowChaplainModerator

def PoliticalLeaderExclusionByCanon317p4 (c : PublicAssociationGovernance) : Prop :=
  (c.politicalPartyLeader ∧ c.apostolateAssociation) → ¬ c.politicalLeaderIsModerator

theorem political_party_leader_cannot_moderate_direct_apostolate_association
    (c : PublicAssociationGovernance) (h : PoliticalLeaderExclusionByCanon317p4 c)
    (leader : c.politicalPartyLeader) (association : c.apostolateAssociation) :
    ¬ c.politicalLeaderIsModerator := h ⟨leader, association⟩

theorem elected_public_moderator_requires_competent_confirmation_or_installation
    (c : PublicAssociationGovernance) (h : ModeratorRouteByCanon317p1 c)
    (competent : c.competentAuthority) (elected : c.moderatorElectedByAssociation)
    (noException : ¬ c.statuteException) :
    c.moderatorConfirmedOrInstalledOrAppointed := h ⟨competent, elected, noException⟩

theorem chaplain_appointment_follows_hearing_major_officials
    (c : PublicAssociationGovernance) (h : ChaplainAppointmentByCanon317p1 c)
    (competent : c.competentAuthority) (heard : c.majorOfficialsHeard) :
    c.chaplainAppointed := h ⟨competent, heard⟩

theorem chaplain_moderator_role_needs_statutory_exception
    (c : PublicAssociationGovernance) (h : ClericalModeratorExceptionByCanon317p3 c)
    (chaplain : c.chaplainAssumesModeratorRole) : c.statutesAllowChaplainModerator := h chaplain

structure AssociationTemporalGoods where
  publicAssociation : Prop
  goodsAdministeredAccordingToStatutes : Prop
  higherEcclesiasticalDirection : Prop
  annualAccountRendered : Prop
  collectedOfferingsAlms : Prop
  faithfulAccountOfExpenditure : Prop
  privateAssociation : Prop
  freeAdministrationByStatutes : Prop
  ecclesiasticalVigilanceForPurpose : Prop
  piousDonationOrLegacy : Prop
  localOrdinarySupervisesPiousGoods : Prop

def PublicGoodsAdministrationByCanon319 (c : AssociationTemporalGoods) : Prop :=
  c.publicAssociation →
    (c.goodsAdministeredAccordingToStatutes ∧ c.higherEcclesiasticalDirection ∧
      c.annualAccountRendered ∧ (c.collectedOfferingsAlms → c.faithfulAccountOfExpenditure))

theorem public_association_renders_annual_accounts_under_higher_direction
    (c : AssociationTemporalGoods) (h : PublicGoodsAdministrationByCanon319 c)
    (isPublic : c.publicAssociation) :
    c.goodsAdministeredAccordingToStatutes ∧ c.higherEcclesiasticalDirection ∧
      c.annualAccountRendered := by
  have result := h isPublic
  exact ⟨result.1, result.2.1, result.2.2.1⟩

def PrivateGoodsAdministrationByCanon325p1 (c : AssociationTemporalGoods) : Prop :=
  c.privateAssociation →
    (c.freeAdministrationByStatutes ∧ c.ecclesiasticalVigilanceForPurpose)

def PiousGoodsByCanon325p2 (c : AssociationTemporalGoods) : Prop :=
  (c.privateAssociation ∧ c.piousDonationOrLegacy) → c.localOrdinarySupervisesPiousGoods

theorem pious_donations_to_private_association_remain_under_local_ordinary
    (c : AssociationTemporalGoods) (h : PiousGoodsByCanon325p2 c)
    (isPrivate : c.privateAssociation) (pious : c.piousDonationOrLegacy) :
    c.localOrdinarySupervisesPiousGoods := h ⟨isPrivate, pious⟩

structure AssociationSuppression where
  erectedByHolySee : Prop
  erectedByConference : Prop
  erectedByDiocesanBishop : Prop
  competentSuppressor : Prop
  graveCause : Prop
  graveCauseForConferenceSuppression : Prop
  associationErectedByConference : Prop
  associationErectedByDiocesanBishop : Prop
  moderatorAndOfficialsHeard : Prop
  associationSuppressed : Prop

def SuppressionCompetenceByCanon320p1 (c : AssociationSuppression) : Prop :=
  (c.associationSuppressed ∧ c.erectedByHolySee) → c.competentSuppressor

def SuppressionByCanon320p2 (c : AssociationSuppression) : Prop :=
  (c.associationSuppressed ∧ c.graveCauseForConferenceSuppression ∧
    (c.erectedByConference ∨ c.erectedByDiocesanBishop)) → c.competentSuppressor

def SuppressionConsultationByCanon320p3 (c : AssociationSuppression) : Prop :=
  c.associationSuppressed → c.moderatorAndOfficialsHeard

theorem public_association_suppression_requires_hearing_leaders
    (c : AssociationSuppression) (h : SuppressionConsultationByCanon320p3 c)
    (suppressed : c.associationSuppressed) : c.moderatorAndOfficialsHeard := h suppressed

theorem holy_see_suppresses_association_it_erected
    (c : AssociationSuppression) (h : SuppressionCompetenceByCanon320p1 c)
    (suppressed : c.associationSuppressed) (erected : c.erectedByHolySee) :
    c.competentSuppressor := h ⟨suppressed, erected⟩

theorem conference_or_bishop_suppression_requires_grave_cause
    (c : AssociationSuppression) (h : SuppressionByCanon320p2 c)
    (suppressed : c.associationSuppressed) (grave : c.graveCauseForConferenceSuppression)
    (erector : c.erectedByConference ∨ c.erectedByDiocesanBishop) :
    c.competentSuppressor := h ⟨suppressed, grave, erector⟩

structure PrivateAssociationAutonomy where
  membersDirectAccordingToStatutes : Prop
  freelyChoosesModeratorAndOfficials : Prop
  freelyChoosesLegitimatePriestAdvisor : Prop
  localOrdinaryConfirmsAdvisor : Prop
  authorityVigilancePreserved : Prop
  authorityMayOrderApostolateForCommonGood : Prop
  commonGoodOrdering : Prop
  juridicPersonByFormalDecree : Prop
  competentStatuteApproval : Prop
  juridicPersonStatusAcquired : Prop
  remainsPrivate : Prop

def PrivateDirectionByCanon321 (c : PrivateAssociationAutonomy) : Prop :=
  c.membersDirectAccordingToStatutes

def PrivateModeratorChoiceByCanon324p1 (c : PrivateAssociationAutonomy) : Prop :=
  c.freelyChoosesModeratorAndOfficials

def PrivateAdvisorByCanon324p2 (c : PrivateAssociationAutonomy) : Prop :=
  c.freelyChoosesLegitimatePriestAdvisor → c.localOrdinaryConfirmsAdvisor

def PrivateAutonomyAndOversightByCanon323 (c : PrivateAssociationAutonomy) : Prop :=
  c.authorityVigilancePreserved ∧ c.authorityMayOrderApostolateForCommonGood ∧
    c.commonGoodOrdering

def PrivatePersonalityByCanon322 (c : PrivateAssociationAutonomy) : Prop :=
  (c.juridicPersonByFormalDecree ∧ c.competentStatuteApproval) →
    (c.juridicPersonStatusAcquired ∧ c.remainsPrivate)

theorem approved_private_juridic_person_remains_private
    (c : PrivateAssociationAutonomy) (h : PrivatePersonalityByCanon322 c)
    (decree : c.juridicPersonByFormalDecree) (statutes : c.competentStatuteApproval) :
    c.juridicPersonStatusAcquired ∧ c.remainsPrivate := h ⟨decree, statutes⟩

structure PrivateAssociationCessation where
  ceasesAccordingToStatutes : Prop
  graveDoctrinalOrDisciplinaryHarm : Prop
  scandalToFaithful : Prop
  competentAuthoritySuppresses : Prop
  cessationSettledByStatutes : Prop
  acquiredRightsPreserved : Prop
  donorIntentionPreserved : Prop

def PrivateSuppressionByCanon326p1 (c : PrivateAssociationCessation) : Prop :=
  (c.graveDoctrinalOrDisciplinaryHarm ∨ c.scandalToFaithful) →
    c.competentAuthoritySuppresses

def PrivateGoodsAfterCessationByCanon326p2 (c : PrivateAssociationCessation) : Prop :=
  c.ceasesAccordingToStatutes →
    (c.cessationSettledByStatutes ∧ c.acquiredRightsPreserved ∧ c.donorIntentionPreserved)

theorem association_cessation_preserves_acquired_rights_and_donor_intent
    (c : PrivateAssociationCessation) (h : PrivateGoodsAfterCessationByCanon326p2 c)
    (ceased : c.ceasesAccordingToStatutes) :
    c.acquiredRightsPreserved ∧ c.donorIntentionPreserved :=
  ⟨(h ceased).2.1, (h ceased).2.2⟩

structure LayAssociationApostolate where
  layFaithful : Prop
  spiritualPurpose : Prop
  animatesTemporalOrderWithGospel : Prop
  faithLifeUnion : Prop
  cooperationWithOtherAssociationsWhenExpedient : Prop
  assistsChristianWorks : Prop
  membersFormedForLayApostolate : Prop

def EsteemLayAssociationsByCanon327 (c : LayAssociationApostolate) : Prop :=
  (c.layFaithful ∧ c.spiritualPurpose) →
    (c.animatesTemporalOrderWithGospel ∧ c.faithLifeUnion)

def AssociationCooperationByCanon328 (c : LayAssociationApostolate) : Prop :=
  c.cooperationWithOtherAssociationsWhenExpedient ∧ c.assistsChristianWorks

def LayApostolateFormationByCanon329 (c : LayAssociationApostolate) : Prop :=
  c.membersFormedForLayApostolate

theorem lay_association_formations_prepare_members_for_their_apostolate
    (c : LayAssociationApostolate) (h : LayApostolateFormationByCanon329 c) :
    c.membersFormedForLayApostolate := h

theorem public_association_erection_excludes_private_status
    (c : AssociationFoundation) (h : PublicAssociationByCanon301p3 c)
    (erected : c.competentAuthorityErection) : ¬ c.privateAssociationStatus := h erected

theorem association_oversight_protects_faith_and_morals
    (c : AssociationOversight) (h : CompetentVigilanceByCanon305p1 c)
    (existsAssociation : c.associationExists) :
    c.integrityOfFaithAndMoralsProtected ∧ c.disciplineAbusePrevented := by
  have result := h existsAssociation
  exact ⟨result.1, result.2.1⟩

theorem association_title_tracks_place_time_and_purpose
    (c : AssociationStatutes) (h : TitleByCanon304p2 c) :
    c.titleFitsPlaceAndTime ∧ c.titleFitsPurpose := h

theorem diocesan_administrator_cannot_erect_association
    (c : ErectionCompetenceCase) (h : ErectorByCanon312p1 c)
    (scope : c.scope = .diocesan) : ¬ c.diocesanAdministratorActs := by
  cases c.scope <;> simp_all [ErectorByCanon312p1]

theorem institute_house_moderator_follows_superior_naming
    (c : PublicAssociationGovernance) (h : InstituteHouseModeratorByCanon317p2 c)
    (house : c.inInstituteHouseOrChurch) (named : c.instituteSuperiorNamesModeratorOrChaplain) :
    c.moderatorConfirmedOrInstalledOrAppointed := h ⟨house, named⟩

theorem lay_moderator_applies_when_chaplain_does_not_assume_role
    (c : PublicAssociationGovernance) (h : LayModeratorByCanon317p3 c)
    (lay : c.layAssociation) (noChaplainRole : ¬ c.chaplainAssumesModeratorRole) :
    c.layModerator := h ⟨lay, noChaplainRole⟩

theorem public_association_accounts_for_collected_offerings
    (c : AssociationTemporalGoods) (h : PublicGoodsAdministrationByCanon319 c)
    (isPublic : c.publicAssociation) (collected : c.collectedOfferingsAlms) :
    c.faithfulAccountOfExpenditure := (h isPublic).2.2.2 collected

theorem private_association_goods_are_administered_under_ecclesiastical_vigilance
    (c : AssociationTemporalGoods) (h : PrivateGoodsAdministrationByCanon325p1 c)
    (isPrivate : c.privateAssociation) :
    c.freeAdministrationByStatutes ∧ c.ecclesiasticalVigilanceForPurpose := h isPrivate

theorem holy_see_suppression_route_requires_holy_see_erection
    (c : AssociationSuppression) (h : SuppressionCompetenceByCanon320p1 c)
    (suppressed : c.associationSuppressed) (erected : c.erectedByHolySee) :
    c.competentSuppressor := h ⟨suppressed, erected⟩

theorem private_association_continuance_respects_acquired_rights
    (c : PrivateAssociationCessation) (h : PrivateGoodsAfterCessationByCanon326p2 c)
    (ceased : c.ceasesAccordingToStatutes) :
    c.cessationSettledByStatutes ∧ c.acquiredRightsPreserved ∧ c.donorIntentionPreserved :=
  h ceased

theorem private_association_retains_authority_vigilance_and_common_good_order
    (c : PrivateAssociationAutonomy) (h : PrivateAutonomyAndOversightByCanon323 c) :
    c.authorityVigilancePreserved ∧ c.authorityMayOrderApostolateForCommonGood :=
  ⟨h.1, h.2.1⟩

theorem private_association_selects_moderator_under_its_own_statutes
    (c : PrivateAssociationAutonomy) (h : PrivateModeratorChoiceByCanon324p1 c) :
    c.freelyChoosesModeratorAndOfficials := h

theorem lay_associations_serve_gospel_in_temporal_order
    (c : LayAssociationApostolate) (h : EsteemLayAssociationsByCanon327 c)
    (lay : c.layFaithful) (purpose : c.spiritualPurpose) :
    c.animatesTemporalOrderWithGospel ∧ c.faithLifeUnion := h ⟨lay, purpose⟩

theorem associations_cooperate_in_lay_apostolate
    (c : LayAssociationApostolate) (h : AssociationCooperationByCanon328 c) :
    c.cooperationWithOtherAssociationsWhenExpedient ∧ c.assistsChristianWorks := h

theorem canon307p1_member_reception_follows_law_and_association_statutes
    (c : AssociationMembership) (h : MembershipReceptionByCanon307p1 c) :
    c.receptionAccordingToLawAndStatutes := h

theorem canon307p2_same_person_may_belong_to_several_associations
    (c : AssociationMembership) (h : MultipleMembershipByCanon307p2 c) :
    c.enrolledInSeveralAssociations := h

theorem canon321_private_association_members_direct_under_statutes
    (c : PrivateAssociationAutonomy) (h : PrivateDirectionByCanon321 c) :
    c.membersDirectAccordingToStatutes := h

theorem canon326p1_grave_harm_or_scandal_can_ground_competent_suppression
    (c : PrivateAssociationCessation) (h : PrivateSuppressionByCanon326p1 c)
    (cause : c.graveDoctrinalOrDisciplinaryHarm ∨ c.scandalToFaithful) :
    c.competentAuthoritySuppresses := h cause

structure AssociationCommissionerAndRemoval where
  specialCircumstances : Prop
  graveReasonsRequireIntervention : Prop
  authorityCompetentUnderCanon312p1 : Prop
  commissionerDesignated : Prop
  commissionerTemporarilyGovernsAssociation : Prop
  commissionerActsInAuthorityName : Prop
  publicAssociationModerator : Prop
  justCauseForModeratorRemoval : Prop
  authorityNamedOrConfirmedModerator : Prop
  moderatorHeard : Prop
  majorAssociationOfficialsHeard : Prop
  removalFollowsStatutes : Prop
  moderatorRemoved : Prop
  chaplain : Prop
  authorityAppointedChaplain : Prop
  chaplainRemovedAccordingToCanons192to195 : Prop

def CommissionerByCanon318p1 (c : AssociationCommissionerAndRemoval) : Prop :=
  (c.specialCircumstances ∧ c.graveReasonsRequireIntervention ∧ c.authorityCompetentUnderCanon312p1) →
    (c.commissionerDesignated ∧ c.commissionerTemporarilyGovernsAssociation ∧ c.commissionerActsInAuthorityName)

def ModeratorRemovalByCanon318p2 (c : AssociationCommissionerAndRemoval) : Prop :=
  (c.publicAssociationModerator ∧ c.justCauseForModeratorRemoval ∧ c.authorityNamedOrConfirmedModerator) →
    (c.moderatorHeard ∧ c.majorAssociationOfficialsHeard ∧ c.removalFollowsStatutes ∧ c.moderatorRemoved)

def ChaplainRemovalByCanon318p2 (c : AssociationCommissionerAndRemoval) : Prop :=
  (c.chaplain ∧ c.authorityAppointedChaplain) → c.chaplainRemovedAccordingToCanons192to195

theorem canon318p1_grave_circumstances_allow_temporary_commissioner_in_authoritys_name
    (c : AssociationCommissionerAndRemoval) (h : CommissionerByCanon318p1 c)
    (special : c.specialCircumstances) (grave : c.graveReasonsRequireIntervention)
    (authority : c.authorityCompetentUnderCanon312p1) :
    c.commissionerDesignated ∧ c.commissionerTemporarilyGovernsAssociation ∧ c.commissionerActsInAuthorityName :=
  h ⟨special, grave, authority⟩

theorem canon318p2_moderator_removal_requires_cause_and_prior_hearing
    (c : AssociationCommissionerAndRemoval) (h : ModeratorRemovalByCanon318p2 c)
    (publicModerator : c.publicAssociationModerator) (cause : c.justCauseForModeratorRemoval)
    (authority : c.authorityNamedOrConfirmedModerator) :
    c.moderatorHeard ∧ c.majorAssociationOfficialsHeard ∧ c.removalFollowsStatutes ∧ c.moderatorRemoved :=
  h ⟨publicModerator, cause, authority⟩

theorem canon318p2_chaplain_removal_follows_canons_192_to_195
    (c : AssociationCommissionerAndRemoval) (h : ChaplainRemovalByCanon318p2 c)
    (chaplain : c.chaplain) (appointor : c.authorityAppointedChaplain) :
    c.chaplainRemovedAccordingToCanons192to195 := h ⟨chaplain, appointor⟩

end CanonLaw.Stage4.Associations
