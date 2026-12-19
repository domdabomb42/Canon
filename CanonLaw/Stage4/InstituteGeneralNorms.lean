import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.JuridicPersons

/-! Book II, cc.580-606. General institute norms keep autonomy, competent
authority, profession of each evangelical counsel, and special forms of
consecrated life distinct. -/
namespace CanonLaw.Stage4.InstituteGeneralNorms

structure InstituteNorms where
  instituteOfPontificalRight : Prop
  instituteOfDiocesanRight : Prop
  holySeeDirectlySubject : Prop
  diocesanBishopDirectlySubject : Prop
  properAutonomyRecognized : Prop
  internalGovernanceAndDiscipline : Prop
  constitutionsWritten : Prop
  purposeAndNatureDefined : Prop
  governanceAndMemberIncorporationDefined : Prop
  sacredBondsAndObligationsDefined : Prop
  formationAndGoodsNormsDefined : Prop
  constitutionsApprovedByCompetentAuthority : Prop
  constitutionsChangedByCompetentAuthority : Prop
  majorSuperiorAdmits : Prop
  candidateSuitableAndFree : Prop
  evangelicalCounselsObserved : Prop
  chastityForKingdom : Prop
  povertyLimitsUseAndDisposition : Prop
  obedienceToLawfulSuperiors : Prop
  commonFraternalLife : Prop
  hermitWithdrawnFromWorld : Prop
  hermitContemplatesInSolitude : Prop
  hermitObservesThreeCounselsByVowOrBond : Prop
  hermitUnderDiocesanBishopOrSuperior : Prop
  orderOfConsecratedVirgins : Prop
  virginConsecratedToGodByBishop : Prop
  virginInChurchService : Prop
  newFormOfConsecratedLife : Prop
  newFormReservedToApostolicSee : Prop
  newGiftOfConsecratedLifeEntrustedToChurch : Prop
  diocesanBishopDiscernsNewConsecratedLifeGift : Prop
  promotersOfNewConsecratedLifeGiftExist : Prop
  diocesanBishopAssistsNewGiftPromoters : Prop
  proposalExpressedAsWellAsPossible : Prop
  proposalProtectedBySuitableStatutes : Prop
  generalNormsAppliedToProposalAndStatutes : Prop
  aggregationByCompetentAggregatingAuthority : Prop
  aggregatedInstituteCanonicalAutonomyPreserved : Prop
  partDivisionByCompetentAuthority : Prop
  instituteFusionOrUnion : Prop
  fusionOrUnionReservedToApostolicSee : Prop
  apostolicSeeApprovedElementChanged : Prop
  priorApostolicSeePermissionForChange : Prop
  instituteSuppressedByApostolicSee : Prop
  suppressionDispositionOfGoodsByApostolicSee : Prop
  institutePartSuppressedByCompetentInstituteAuthority : Prop
  localOrdinaryRespectsInstituteAutonomy : Prop
  normsAreSimpleAndSpiritualJuridicalElementsComposed : Prop
  supplementaryNormsCollectedInProperLaw : Prop
  supplementaryNormsConformToConstitutions : Prop
  instituteClericalByPurposeOrTradition : Prop
  instituteLaicalByEcclesialRecognitionAndNature : Prop
  instituteErectedByApostolicSeeOrFormallyApproved : Prop
  instituteErectedByDiocesanBishopUnderLaw : Prop
  membersSubjectToSupremePontiff : Prop
  individualMemberObedienceToPontiff : Prop
  pontiffExemptsForChurchGood : Prop
  instituteMemberDirectlySubjectToApostolicSee : Prop
  superiorReportsInstituteStateToApostolicSee : Prop
  membersReceiveHolySeeDocuments : Prop
  pontificalInternalGovernanceSubjectToApostolicSee : Prop
  diocesanInstituteUnderBishopsSpecialCare : Prop
  principalSeeBishopApprovesConstitutions : Prop
  principalSeeBishopConfirmsChanges : Prop
  diocesanBishopDispensesConstitutionsInParticularCase : Prop
  superiorPowerConferredByUniversalAndProperLaw : Prop
  pontificalClericalInstituteEcclesiasticalGovernancePower : Prop
  powerGovernedByGeneralPowerCanons : Prop
  candidateIsCatholic : Prop
  candidateHasRightIntentionAndQualities : Prop
  candidateReceivesAdequatePreparation : Prop
  instituteConstitutionsDefineCounselPractice : Prop
  membersObserveCounselsAndProperLaw : Prop
  consecratedVirginsMayAssociate : Prop
  associationsServeChurchServiceAndMutualAid : Prop
  normsApplyEquallyToBothSexes : Prop
  contextIndicatesSexSpecificProvision : Prop

def InstituteSuppressionByCanon584 (i : InstituteNorms) : Prop :=
  i.instituteOfPontificalRight

def InstituteAutonomyByCanon586 (i : InstituteNorms) : Prop :=
  i.properAutonomyRecognized ∧ i.internalGovernanceAndDiscipline

def ConstitutionsContentByCanon587p1 (i : InstituteNorms) : Prop :=
  i.constitutionsWritten ∧ i.purposeAndNatureDefined ∧ i.governanceAndMemberIncorporationDefined ∧
    i.sacredBondsAndObligationsDefined ∧ i.formationAndGoodsNormsDefined

def ConstitutionsApprovalByCanon587p2 (i : InstituteNorms) : Prop :=
  i.constitutionsApprovedByCompetentAuthority

def RightOfInstituteByCanon589 (i : InstituteNorms) : Prop :=
  i.instituteOfPontificalRight ∨ i.instituteOfDiocesanRight

def AdmissionByCanon597 (i : InstituteNorms) : Prop :=
  (i.majorSuperiorAdmits ∧ i.candidateSuitableAndFree) 

def CounselObligationByCanon598 (i : InstituteNorms) : Prop :=
  i.evangelicalCounselsObserved

def ChastityCounselByCanon599 (i : InstituteNorms) : Prop :=
  i.chastityForKingdom

def PovertyCounselByCanon600 (i : InstituteNorms) : Prop :=
  i.povertyLimitsUseAndDisposition

def ObedienceCounselByCanon601 (i : InstituteNorms) : Prop :=
  i.obedienceToLawfulSuperiors

def CommunityByCanon602 (i : InstituteNorms) : Prop :=
  i.commonFraternalLife

def HermitByCanon603 (i : InstituteNorms) : Prop :=
  i.hermitWithdrawnFromWorld ∧ i.hermitContemplatesInSolitude ∧
    i.hermitObservesThreeCounselsByVowOrBond ∧ i.hermitUnderDiocesanBishopOrSuperior

def ConsecratedVirginByCanon604p1 (i : InstituteNorms) : Prop :=
  i.orderOfConsecratedVirgins ∧ i.virginConsecratedToGodByBishop ∧ i.virginInChurchService

def NewFormByCanon605 (i : InstituteNorms) : Prop :=
  i.newFormOfConsecratedLife → i.newFormReservedToApostolicSee

def NewGiftDiscernmentByCanon605 (i : InstituteNorms) : Prop :=
  i.newGiftOfConsecratedLifeEntrustedToChurch ->
    i.diocesanBishopDiscernsNewConsecratedLifeGift

def NewGiftPromoterAssistanceByCanon605 (i : InstituteNorms) : Prop :=
  i.promotersOfNewConsecratedLifeGiftExist ->
    (i.diocesanBishopAssistsNewGiftPromoters /\ i.proposalExpressedAsWellAsPossible /\
      i.proposalProtectedBySuitableStatutes /\ i.generalNormsAppliedToProposalAndStatutes)

def AggregationByCanon580 (i : InstituteNorms) : Prop :=
  i.aggregationByCompetentAggregatingAuthority /\ i.aggregatedInstituteCanonicalAutonomyPreserved

def InstituteDivisionByCanon581 (i : InstituteNorms) : Prop :=
  i.partDivisionByCompetentAuthority

def InstituteUnionByCanon582p1 (i : InstituteNorms) : Prop :=
  i.instituteFusionOrUnion → i.fusionOrUnionReservedToApostolicSee

def HolySeeApprovedChangesByCanon583 (i : InstituteNorms) : Prop :=
  i.apostolicSeeApprovedElementChanged → i.priorApostolicSeePermissionForChange

def InstituteSuppressionByCanon584p1 (i : InstituteNorms) : Prop :=
  i.instituteSuppressedByApostolicSee ∧ i.suppressionDispositionOfGoodsByApostolicSee

def InstitutePartSuppressionByCanon585 (i : InstituteNorms) : Prop :=
  i.institutePartSuppressedByCompetentInstituteAuthority

def OrdinaryAutonomyProtectionByCanon586p2 (i : InstituteNorms) : Prop :=
  i.localOrdinaryRespectsInstituteAutonomy

def InstituteNormArchitectureByCanon587p3p4 (i : InstituteNorms) : Prop :=
  i.normsAreSimpleAndSpiritualJuridicalElementsComposed ∧
    i.supplementaryNormsCollectedInProperLaw ∧ i.supplementaryNormsConformToConstitutions

def InstituteTypeByCanon588p2p3 (i : InstituteNorms) : Prop :=
  i.instituteClericalByPurposeOrTradition ∨ i.instituteLaicalByEcclesialRecognitionAndNature

def InstituteRightByCanon589 (i : InstituteNorms) : Prop :=
  i.instituteErectedByApostolicSeeOrFormallyApproved ∨ i.instituteErectedByDiocesanBishopUnderLaw

def InstituteSupremeAuthorityByCanon590 (i : InstituteNorms) : Prop :=
  i.membersSubjectToSupremePontiff

def IndividualPapalObedienceByCanon590p2 (i : InstituteNorms) : Prop :=
  i.individualMemberObedienceToPontiff

def PontificalExemptionByCanon591 (i : InstituteNorms) : Prop :=
  i.pontiffExemptsForChurchGood → i.instituteMemberDirectlySubjectToApostolicSee

def InstituteReportingByCanon592p1 (i : InstituteNorms) : Prop :=
  i.superiorReportsInstituteStateToApostolicSee

def HolySeeDocumentsByCanon592p2 (i : InstituteNorms) : Prop :=
  i.membersReceiveHolySeeDocuments

def PontificalInstituteGovernanceByCanon593 (i : InstituteNorms) : Prop :=
  i.instituteOfPontificalRight → i.pontificalInternalGovernanceSubjectToApostolicSee

def DiocesanInstituteCareByCanon594 (i : InstituteNorms) : Prop :=
  i.instituteOfDiocesanRight → i.diocesanInstituteUnderBishopsSpecialCare

def PrincipalSeeConstitutionsByCanon595p1 (i : InstituteNorms) : Prop :=
  i.principalSeeBishopApprovesConstitutions ∧ i.principalSeeBishopConfirmsChanges

def ParticularDispensationByCanon595p2 (i : InstituteNorms) : Prop :=
  i.diocesanBishopDispensesConstitutionsInParticularCase

def InstituteAuthorityByCanon596 (i : InstituteNorms) : Prop :=
  i.superiorPowerConferredByUniversalAndProperLaw ∧ i.powerGovernedByGeneralPowerCanons

def ClericalInstituteGovernanceByCanon596p2 (i : InstituteNorms) : Prop :=
  i.pontificalClericalInstituteEcclesiasticalGovernancePower

def CompleteAdmissionByCanon597p1p2 (i : InstituteNorms) : Prop :=
  i.candidateIsCatholic ∧ i.candidateHasRightIntentionAndQualities ∧ i.candidateReceivesAdequatePreparation

def CounselConfigurationByCanon598 (i : InstituteNorms) : Prop :=
  i.instituteConstitutionsDefineCounselPractice ∧ i.membersObserveCounselsAndProperLaw

def AssociationOfConsecratedVirginsByCanon604p2 (i : InstituteNorms) : Prop :=
  i.consecratedVirginsMayAssociate → i.associationsServeChurchServiceAndMutualAid

def EqualApplicationByCanon606 (i : InstituteNorms) : Prop :=
  ¬ i.contextIndicatesSexSpecificProvision → i.normsApplyEquallyToBothSexes

theorem institute_constitutions_identify_identity_governance_and_obligations
    (i : InstituteNorms) (h : ConstitutionsContentByCanon587p1 i) :
    i.constitutionsWritten ∧ i.purposeAndNatureDefined ∧ i.governanceAndMemberIncorporationDefined ∧
      i.sacredBondsAndObligationsDefined ∧ i.formationAndGoodsNormsDefined := h

theorem constitutions_require_approval_of_competent_authority
    (i : InstituteNorms) (h : ConstitutionsApprovalByCanon587p2 i) :
    i.constitutionsApprovedByCompetentAuthority := h

theorem institute_admission_requires_major_superior_and_suitability
    (i : InstituteNorms) (h : AdmissionByCanon597 i) :
    i.majorSuperiorAdmits ∧ i.candidateSuitableAndFree := h

theorem evangelical_counsels_remain_separately_specified
    (i : InstituteNorms) (chastity : ChastityCounselByCanon599 i)
    (poverty : PovertyCounselByCanon600 i) (obedience : ObedienceCounselByCanon601 i) :
    i.chastityForKingdom ∧ i.povertyLimitsUseAndDisposition ∧ i.obedienceToLawfulSuperiors :=
  ⟨chastity, poverty, obedience⟩

theorem hermit_form_requires_solitude_counsels_and_ecclesiastical_direction
    (i : InstituteNorms) (h : HermitByCanon603 i) :
    i.hermitWithdrawnFromWorld ∧ i.hermitContemplatesInSolitude ∧
      i.hermitObservesThreeCounselsByVowOrBond ∧ i.hermitUnderDiocesanBishopOrSuperior := h

theorem order_of_virgins_is_consecrated_by_bishop_for_church_service
    (i : InstituteNorms) (h : ConsecratedVirginByCanon604p1 i) :
    i.orderOfConsecratedVirgins ∧ i.virginConsecratedToGodByBishop ∧ i.virginInChurchService := h

theorem new_forms_of_consecrated_life_are_reserved_to_apostolic_see
    (i : InstituteNorms) (h : NewFormByCanon605 i)
    (newForm : i.newFormOfConsecratedLife) : i.newFormReservedToApostolicSee := h newForm

theorem canon605_diocesan_bishop_discerns_new_entrusted_gift
    (i : InstituteNorms) (h : NewGiftDiscernmentByCanon605 i)
    (newGift : i.newGiftOfConsecratedLifeEntrustedToChurch) :
    i.diocesanBishopDiscernsNewConsecratedLifeGift := h newGift

theorem canon605_bishop_assists_promoters_and_protects_proposals
    (i : InstituteNorms) (h : NewGiftPromoterAssistanceByCanon605 i)
    (promoters : i.promotersOfNewConsecratedLifeGiftExist) :
    i.diocesanBishopAssistsNewGiftPromoters /\ i.proposalExpressedAsWellAsPossible /\
      i.proposalProtectedBySuitableStatutes /\ i.generalNormsAppliedToProposalAndStatutes :=
  h promoters

theorem canon580_aggregation_is_governed_by_aggregating_institute_competence
    (i : InstituteNorms) (h : AggregationByCanon580 i) :
    i.aggregationByCompetentAggregatingAuthority /\ i.aggregatedInstituteCanonicalAutonomyPreserved := h

theorem canon580_aggregation_without_preserved_autonomy_fails
    (i : InstituteNorms) (missing : Not i.aggregatedInstituteCanonicalAutonomyPreserved) :
    Not (AggregationByCanon580 i) := by
  intro h
  exact missing h.2

theorem canon581_institute_parts_are_reconfigured_by_competent_authority
    (i : InstituteNorms) (h : InstituteDivisionByCanon581 i) : i.partDivisionByCompetentAuthority := h

theorem canon582p1_fusion_and_union_are_reserved_to_apostolic_see
    (i : InstituteNorms) (h : InstituteUnionByCanon582p1 i)
    (union : i.instituteFusionOrUnion) : i.fusionOrUnionReservedToApostolicSee := h union

theorem canon583_change_to_see_approved_element_requires_prior_permission
    (i : InstituteNorms) (h : HolySeeApprovedChangesByCanon583 i)
    (changed : i.apostolicSeeApprovedElementChanged) : i.priorApostolicSeePermissionForChange := h changed

theorem canon584_suppression_and_temporal_goods_disposition_are_reserved
    (i : InstituteNorms) (h : InstituteSuppressionByCanon584p1 i) :
    i.instituteSuppressedByApostolicSee ∧ i.suppressionDispositionOfGoodsByApostolicSee := h

theorem canon586p1_each_institute_has_just_autonomy_to_preserve_discipline_and_patrimony
    (i : InstituteNorms) (h : InstituteAutonomyByCanon586 i) :
    And i.properAutonomyRecognized i.internalGovernanceAndDiscipline := h



structure FraternalLifeAndIdentityByCanon602 where
  lifeProperToInstitute : Prop
  membersUnitedAsFamilyInChrist : Prop
  mutualSupportForEachVocation : Prop
  communionRootedAndFoundedInCharity : Prop
  witnessToUniversalReconciliation : Prop

def FraternalLifeRuleByCanon602 (f : FraternalLifeAndIdentityByCanon602) : Prop :=
  And f.lifeProperToInstitute
    (And f.membersUnitedAsFamilyInChrist
      (And f.mutualSupportForEachVocation
        (And f.communionRootedAndFoundedInCharity f.witnessToUniversalReconciliation)))

theorem canon602_fraternal_life_supports_each_vocation_and_signifies_reconciliation
    (f : FraternalLifeAndIdentityByCanon602) (h : FraternalLifeRuleByCanon602 f) :
    And f.lifeProperToInstitute
      (And f.membersUnitedAsFamilyInChrist
        (And f.mutualSupportForEachVocation
          (And f.communionRootedAndFoundedInCharity f.witnessToUniversalReconciliation))) := h


theorem canon585_suppression_of_institute_part_belongs_to_competent_institute_authority
    (i : InstituteNorms) (h : InstitutePartSuppressionByCanon585 i) :
    i.institutePartSuppressedByCompetentInstituteAuthority := h

theorem canon586p2_local_ordinary_must_respect_institute_autonomy
    (i : InstituteNorms) (h : OrdinaryAutonomyProtectionByCanon586p2 i) :
    i.localOrdinaryRespectsInstituteAutonomy := h

theorem canon587p3p4_proper_norms_remain_simple_and_conform_to_constitutions
    (i : InstituteNorms) (h : InstituteNormArchitectureByCanon587p3p4 i) :
    i.normsAreSimpleAndSpiritualJuridicalElementsComposed ∧
      i.supplementaryNormsCollectedInProperLaw ∧ i.supplementaryNormsConformToConstitutions := h

theorem canon588p2p3_institute_type_distinguishes_clerical_and_lay_forms
    (i : InstituteNorms) (h : InstituteTypeByCanon588p2p3 i) :
    i.instituteClericalByPurposeOrTradition ∨ i.instituteLaicalByEcclesialRecognitionAndNature := h

theorem canon589_institute_right_depends_on_erection_or_formal_approval
    (i : InstituteNorms) (h : InstituteRightByCanon589 i) :
    i.instituteErectedByApostolicSeeOrFormallyApproved ∨ i.instituteErectedByDiocesanBishopUnderLaw := h

theorem canon590_members_of_institutes_are_subject_to_supreme_pontiff
    (i : InstituteNorms) (h : InstituteSupremeAuthorityByCanon590 i) : i.membersSubjectToSupremePontiff := h

theorem canon590p2_member_obedience_bond_is_directed_to_pontiff
    (i : InstituteNorms) (h : IndividualPapalObedienceByCanon590p2 i) :
    i.individualMemberObedienceToPontiff := h

theorem canon591_pontifical_exemption_places_institute_directly_under_apostolic_see
    (i : InstituteNorms) (h : PontificalExemptionByCanon591 i)
    (exempted : i.pontiffExemptsForChurchGood) : i.instituteMemberDirectlySubjectToApostolicSee := h exempted

theorem canon592p1_superior_reports_institute_state_to_apostolic_see
    (i : InstituteNorms) (h : InstituteReportingByCanon592p1 i) :
    i.superiorReportsInstituteStateToApostolicSee := h

theorem canon592p2_superiors_make_holy_see_documents_known_to_members
    (i : InstituteNorms) (h : HolySeeDocumentsByCanon592p2 i) : i.membersReceiveHolySeeDocuments := h

theorem canon593_pontifical_institute_internal_governance_is_subject_to_see
    (i : InstituteNorms) (h : PontificalInstituteGovernanceByCanon593 i)
    (pontifical : i.instituteOfPontificalRight) : i.pontificalInternalGovernanceSubjectToApostolicSee := h pontifical

theorem canon594_diocesan_institute_remains_under_bishops_special_care
    (i : InstituteNorms) (h : DiocesanInstituteCareByCanon594 i)
    (diocesan : i.instituteOfDiocesanRight) : i.diocesanInstituteUnderBishopsSpecialCare := h diocesan

theorem canon595p1_principal_see_bishop_approves_and_confirms_constitutions
    (i : InstituteNorms) (h : PrincipalSeeConstitutionsByCanon595p1 i) :
    i.principalSeeBishopApprovesConstitutions ∧ i.principalSeeBishopConfirmsChanges := h

theorem canon595p2_diocesan_bishop_may_dispense_in_particular_cases
    (i : InstituteNorms) (h : ParticularDispensationByCanon595p2 i) :
    i.diocesanBishopDispensesConstitutionsInParticularCase := h

theorem canon596_superior_authority_is_bounded_by_universal_and_proper_law
    (i : InstituteNorms) (h : InstituteAuthorityByCanon596 i) :
    i.superiorPowerConferredByUniversalAndProperLaw ∧ i.powerGovernedByGeneralPowerCanons := h

theorem canon596p2_pontifical_clerical_institutes_have_governance_power
    (i : InstituteNorms) (h : ClericalInstituteGovernanceByCanon596p2 i) :
    i.pontificalClericalInstituteEcclesiasticalGovernancePower := h

theorem canon597_admission_requires_catholic_candidate_and_adequate_preparation
    (i : InstituteNorms) (h : CompleteAdmissionByCanon597p1p2 i) :
    i.candidateIsCatholic ∧ i.candidateHasRightIntentionAndQualities ∧ i.candidateReceivesAdequatePreparation := h

theorem canon598_constitutions_define_counsels_and_members_follow_proper_law
    (i : InstituteNorms) (h : CounselConfigurationByCanon598 i) :
    i.instituteConstitutionsDefineCounselPractice ∧ i.membersObserveCounselsAndProperLaw := h

theorem canon604p2_consecrated_virgins_may_associate_for_service_and_mutual_aid
    (i : InstituteNorms) (h : AssociationOfConsecratedVirginsByCanon604p2 i)
    (associate : i.consecratedVirginsMayAssociate) : i.associationsServeChurchServiceAndMutualAid := h associate

theorem canon606_norms_apply_equally_unless_context_indicates_otherwise
    (i : InstituteNorms) (h : EqualApplicationByCanon606 i)
    (noSexSpecificContext : ¬ i.contextIndicatesSexSpecificProvision) : i.normsApplyEquallyToBothSexes :=
  h noSexSpecificContext



/-- Canon 588 ?1 classifies the state itself, not each member's personal clerical status. -/
structure ConsecratedStateClassification where
  consecratedStateConsideredAsSuch : Prop
  clericalStateAsSuch : Prop
  layStateAsSuch : Prop

def ConsecratedStateNotClericalOrLayByCanon588p1 (s : ConsecratedStateClassification) : Prop :=
  s.consecratedStateConsideredAsSuch -> Not (Or s.clericalStateAsSuch s.layStateAsSuch)

theorem canon588p1_consecrated_state_as_such_is_neither_clerical_nor_lay
    (s : ConsecratedStateClassification) (h : ConsecratedStateNotClericalOrLayByCanon588p1 s)
    (state : s.consecratedStateConsideredAsSuch) : Not (Or s.clericalStateAsSuch s.layStateAsSuch) := h state

end CanonLaw.Stage4.InstituteGeneralNorms
