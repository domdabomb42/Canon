import CanonLaw.Stage4.PeopleOfGod

/-! Book II, cc.212-231. Rights, duties, permissions, safeguards, and
competence are represented separately. Each proposition is a conditional
legal route; factual and interpretive predicates remain inputs. -/
namespace CanonLaw.Stage4.FaithfulRights

open CanonLaw.Stage4.PeopleOfGod

structure PastoralResponseCase where
  faithful : Prop
  pastorRepresentsChrist : Prop
  pastorActsAsFaithTeacherOrChurchRuler : Prop
  christianObedience : Prop
  communicatesNeedsOrDesires : Prop
  communicatesToChurchPastors : Prop
  appropriateKnowledgeCompetencePrestige : Prop
  opinionConcernsChurchGood : Prop
  opinionManifestedToPastors : Prop
  opinionMadeKnownToFaithful : Prop
  opinionManifestationPermitted : Prop
  opinionDisclosurePermitted : Prop
  faithAndMoralsIntegrityPreserved : Prop
  reverenceForPastors : Prop
  commonGoodRespected : Prop
  personsDignityRespected : Prop
  circumstancesMakeExpressionADuty : Prop

def PastoralObedienceByCanon212p1 (c : PastoralResponseCase) : Prop :=
  (c.faithful ∧ c.pastorRepresentsChrist ∧
    c.pastorActsAsFaithTeacherOrChurchRuler) → c.christianObedience

def NeedsCommunicationByCanon212p2 (c : PastoralResponseCase) : Prop :=
  c.faithful → (c.communicatesNeedsOrDesires ∧ c.communicatesToChurchPastors)

theorem faithful_may_communicate_needs_to_pastors
    (c : PastoralResponseCase) (h : NeedsCommunicationByCanon212p2 c)
    (faithful : c.faithful) : c.communicatesToChurchPastors := (h faithful).2

def OpinionRightByCanon212p3 (c : PastoralResponseCase) : Prop :=
  (c.faithful ∧ c.appropriateKnowledgeCompetencePrestige ∧
    c.opinionConcernsChurchGood ∧ c.faithAndMoralsIntegrityPreserved ∧
    c.reverenceForPastors ∧ c.commonGoodRespected ∧ c.personsDignityRespected) →
    (c.opinionManifestationPermitted ∧ c.opinionDisclosurePermitted)

def OpinionDutyByCanon212p3 (c : PastoralResponseCase) : Prop :=
  (c.faithful ∧ c.appropriateKnowledgeCompetencePrestige ∧
    c.opinionConcernsChurchGood ∧ c.faithAndMoralsIntegrityPreserved ∧
    c.reverenceForPastors ∧ c.commonGoodRespected ∧ c.personsDignityRespected ∧
    c.circumstancesMakeExpressionADuty) → c.opinionManifestedToPastors

theorem opinion_right_preserves_faith_morals_reverence_and_dignity
    (c : PastoralResponseCase) (h : OpinionRightByCanon212p3 c)
    (eligible : c.faithful ∧ c.appropriateKnowledgeCompetencePrestige ∧
      c.opinionConcernsChurchGood ∧ c.faithAndMoralsIntegrityPreserved ∧
      c.reverenceForPastors ∧ c.commonGoodRespected ∧ c.personsDignityRespected) :
    c.opinionManifestationPermitted ∧ c.opinionDisclosurePermitted := h eligible

theorem opinion_expression_is_a_duty_only_when_circumstances_require_it
    (c : PastoralResponseCase) (h : OpinionDutyByCanon212p3 c)
    (eligibleAndRequired : c.faithful ∧ c.appropriateKnowledgeCompetencePrestige ∧
      c.opinionConcernsChurchGood ∧ c.faithAndMoralsIntegrityPreserved ∧
      c.reverenceForPastors ∧ c.commonGoodRespected ∧ c.personsDignityRespected ∧
      c.circumstancesMakeExpressionADuty) : c.opinionManifestedToPastors :=
  h eligibleAndRequired

theorem pastoral_obedience_is_limited_to_qualified_pastoral_acts
    (c : PastoralResponseCase) (h : PastoralObedienceByCanon212p1 c)
    (faithful : c.faithful) (represents : c.pastorRepresentsChrist)
    (act : c.pastorActsAsFaithTeacherOrChurchRuler) : c.christianObedience :=
  h ⟨faithful, represents, act⟩

theorem opinion_right_is_not_an_unqualified_permission
    (c : PastoralResponseCase) (noCompetence : ¬ c.appropriateKnowledgeCompetencePrestige) :
    ¬ (c.faithful ∧ c.appropriateKnowledgeCompetencePrestige ∧
      c.opinionConcernsChurchGood ∧ c.faithAndMoralsIntegrityPreserved ∧
      c.reverenceForPastors ∧ c.commonGoodRespected ∧ c.personsDignityRespected) := by
  intro h
  exact noCompetence h.2.1

structure SpiritualGoodsRight where
  faithful : Prop
  spiritualGoodsAvailable : Prop
  sacredPastorProvidesAssistance : Prop
  assistanceFromWordOfGodOrSacraments : Prop

def SpiritualGoodsByCanon213 (c : SpiritualGoodsRight) : Prop :=
  c.faithful → (c.spiritualGoodsAvailable ∧ c.sacredPastorProvidesAssistance ∧
    c.assistanceFromWordOfGodOrSacraments)

theorem canon213_right_specifies_pastoral_assistance
    (c : SpiritualGoodsRight) (h : SpiritualGoodsByCanon213 c)
    (faithful : c.faithful) : c.sacredPastorProvidesAssistance := (h faithful).2.1

structure WorshipAndSpiritualLife where
  faithful : Prop
  ownRite : Prop
  riteApprovedByLegitimatePastors : Prop
  worshipFollowsApprovedRite : Prop
  followsOwnSpiritualForm : Prop
  spiritualFormConsonantWithChurchDoctrine : Prop

def WorshipRightByCanon214 (c : WorshipAndSpiritualLife) : Prop :=
  c.faithful → (c.ownRite ∧ c.riteApprovedByLegitimatePastors ∧
    c.worshipFollowsApprovedRite ∧ c.followsOwnSpiritualForm ∧
    c.spiritualFormConsonantWithChurchDoctrine)

theorem spiritual_form_must_remain_consonant_with_doctrine
    (c : WorshipAndSpiritualLife) (h : WorshipRightByCanon214 c)
    (faithful : c.faithful) : c.spiritualFormConsonantWithChurchDoctrine :=
  (h faithful).2.2.2.2

inductive AssociationPurpose where
  | charity | piety | promoteChristianVocation
  deriving DecidableEq, Repr

structure AssociationFreedomCase where
  faithful : Prop
  purpose : AssociationPurpose
  purposeIsAmongCanon215Goals : Prop
  freelyFounds : Prop
  freelyDirects : Prop
  holdsCommonMeeting : Prop

def AssociationFreedomByCanon215 (c : AssociationFreedomCase) : Prop :=
  (c.faithful ∧ c.purposeIsAmongCanon215Goals) →
    (c.freelyFounds ∧ c.freelyDirects ∧ c.holdsCommonMeeting)

theorem faithful_association_right_is_purpose_limited
    (c : AssociationFreedomCase) (h : AssociationFreedomByCanon215 c)
    (faithful : c.faithful) (purpose : c.purposeIsAmongCanon215Goals) :
    c.freelyFounds ∧ c.freelyDirects ∧ c.holdsCommonMeeting := h ⟨faithful, purpose⟩

structure CatholicDesignationCase where
  faithfulUndertaking : Prop
  apostolicAction : Prop
  competentAuthorityConsent : Prop
  claimsCatholicName : Prop

def CatholicNameGateByCanon216 (c : CatholicDesignationCase) : Prop :=
  c.claimsCatholicName → c.competentAuthorityConsent

structure ApostolicActionScopeByCanon216 where
  faithfulParticipatesInEcclesialMission : Prop
  initiativeAccordingToStateAndCondition : Prop
  rightToPromoteOrSustainApostolicAction : Prop

def ScopedApostolicActionRightByCanon216 (a : ApostolicActionScopeByCanon216) : Prop :=
  (a.faithfulParticipatesInEcclesialMission ∧ a.initiativeAccordingToStateAndCondition) →
    a.rightToPromoteOrSustainApostolicAction

theorem canon216_faithful_may_promote_or_sustain_scoped_apostolic_action
    (a : ApostolicActionScopeByCanon216)
    (h : ScopedApostolicActionRightByCanon216 a)
    (faithful : a.faithfulParticipatesInEcclesialMission)
    (withinStateAndCondition : a.initiativeAccordingToStateAndCondition) :
    a.rightToPromoteOrSustainApostolicAction := h ⟨faithful, withinStateAndCondition⟩

theorem apostolic_initiative_does_not_authorize_catholic_name
    (c : CatholicDesignationCase) (h : CatholicNameGateByCanon216 c)
    (claimsName : c.claimsCatholicName) : c.competentAuthorityConsent := h claimsName

theorem canon216_missing_consent_blocks_catholic_name_claim
    (c : CatholicDesignationCase) (h : CatholicNameGateByCanon216 c)
    (missing : Not c.competentAuthorityConsent) : Not c.claimsCatholicName := by
  intro claimsName
  exact missing (h claimsName)

structure ChristianEducationRight where
  faithful : Prop
  formationAppropriateToCondition : Prop
  instructionPromotesHumanMaturity : Prop
  instructionKnowsAndLivesSalvationMystery : Prop

def ChristianEducationByCanon217 (c : ChristianEducationRight) : Prop :=
  c.faithful → (c.formationAppropriateToCondition ∧
    c.instructionPromotesHumanMaturity ∧ c.instructionKnowsAndLivesSalvationMystery)

theorem canon217_education_has_human_and_salvific_ends
    (c : ChristianEducationRight) (h : ChristianEducationByCanon217 c)
    (faithful : c.faithful) :
    c.instructionPromotesHumanMaturity ∧ c.instructionKnowsAndLivesSalvationMystery :=
  (h faithful).2

structure SacredInquiryCase where
  person : Prop
  engagedInSacredDisciplines : Prop
  expertiseInMatter : Prop
  inquiry : Prop
  prudentExpression : Prop
  dueSubmissionToMagisterium : Prop

def SacredInquiryFreedomByCanon218 (c : SacredInquiryCase) : Prop :=
  (c.person ∧ c.engagedInSacredDisciplines ∧ c.expertiseInMatter) →
    (c.inquiry ∧ c.prudentExpression ∧ c.dueSubmissionToMagisterium)

theorem inquiry_right_requires_expertise_and_retains_submission
    (c : SacredInquiryCase) (h : SacredInquiryFreedomByCanon218 c)
    (person : c.person) (sacred : c.engagedInSacredDisciplines)
    (expertise : c.expertiseInMatter) : c.dueSubmissionToMagisterium :=
  (h ⟨person, sacred, expertise⟩).2.2

structure StateOfLifeFreedom where
  faithful : Prop
  choosesStateOfLife : Prop
  freeOfCoercion : Prop

def FreedomByCanon219 (c : StateOfLifeFreedom) : Prop :=
  c.faithful → (c.choosesStateOfLife → c.freeOfCoercion)

theorem coercion_not_permitted_in_state_selection
    (c : StateOfLifeFreedom) (h : FreedomByCanon219 c)
    (faithful : c.faithful) (choice : c.choosesStateOfLife) : c.freeOfCoercion :=
  h faithful choice

structure ReputationAndPrivacy where
  person : Prop
  goodReputation : Prop
  privacyRight : Prop
  actionHarmsReputation : Prop
  actionViolatesPrivacy : Prop
  harmIsLegitimate : Prop

def ReputationAndPrivacyProtectionByCanon220 (c : ReputationAndPrivacy) : Prop :=
  (c.actionHarmsReputation → c.harmIsLegitimate) ∧
    ¬ c.actionViolatesPrivacy

theorem illegitimate_reputational_harm_is_excluded
    (c : ReputationAndPrivacy) (h : ReputationAndPrivacyProtectionByCanon220 c)
    (harm : c.actionHarmsReputation) (notLegitimate : ¬ c.harmIsLegitimate) : False :=
  notLegitimate (h.1 harm)

structure EcclesiasticalJudicialProtection where
  faithful : Prop
  hasCanonicalRight : Prop
  competentlySummoned : Prop
  competentEcclesiasticalForum : Prop
  lawfullyDefended : Prop
  judgedAccordingToLawAndEquity : Prop
  canonicalPenaltyImposed : Prop
  penaltyAccordingToLaw : Prop

def VindicationByCanon221p1 (c : EcclesiasticalJudicialProtection) : Prop :=
  (c.faithful ∧ c.hasCanonicalRight) →
    (c.competentEcclesiasticalForum ∧ c.lawfullyDefended)

def JudgmentByCanon221p2 (c : EcclesiasticalJudicialProtection) : Prop :=
  (c.faithful ∧ c.competentlySummoned) → c.judgedAccordingToLawAndEquity

theorem faithful_rights_are_vindicated_in_competent_forum
    (c : EcclesiasticalJudicialProtection) (h : VindicationByCanon221p1 c)
    (faithful : c.faithful) (right : c.hasCanonicalRight) :
    c.competentEcclesiasticalForum ∧ c.lawfullyDefended := h ⟨faithful, right⟩

theorem summoned_faithful_is_judged_by_law_applied_with_equity
    (c : EcclesiasticalJudicialProtection) (h : JudgmentByCanon221p2 c)
    (faithful : c.faithful) (summoned : c.competentlySummoned) :
    c.judgedAccordingToLawAndEquity := h ⟨faithful, summoned⟩

def PenaltyByCanon221p3 (c : EcclesiasticalJudicialProtection) : Prop :=
  c.canonicalPenaltyImposed → c.penaltyAccordingToLaw

theorem canonical_penalty_requires_legal_norm
    (c : EcclesiasticalJudicialProtection) (h : PenaltyByCanon221p3 c)
    (imposed : c.canonicalPenaltyImposed) : c.penaltyAccordingToLaw := h imposed

structure ChurchSupportDuties where
  faithful : Prop
  resourcesAvailableForWorship : Prop
  resourcesAvailableForApostolateAndCharity : Prop
  resourcesAvailableForDecentMinisterSupport : Prop
  promotesSocialJustice : Prop
  ownIncome : Prop
  assistsPoorFromOwnResources : Prop

def ChurchSupportByCanon222p1 (c : ChurchSupportDuties) : Prop :=
  c.faithful → (c.resourcesAvailableForWorship ∧
    c.resourcesAvailableForApostolateAndCharity ∧
    c.resourcesAvailableForDecentMinisterSupport)

theorem church_support_duty_names_worship_apostolate_and_ministers
    (c : ChurchSupportDuties) (h : ChurchSupportByCanon222p1 c)
    (faithful : c.faithful) :
    c.resourcesAvailableForWorship ∧ c.resourcesAvailableForApostolateAndCharity ∧
      c.resourcesAvailableForDecentMinisterSupport := h faithful

def SocialJusticeByCanon222p2 (c : ChurchSupportDuties) : Prop :=
  c.faithful → (c.promotesSocialJustice ∧
    (c.ownIncome → c.assistsPoorFromOwnResources))

theorem poor_assistance_is_conditioned_on_own_income
    (c : ChurchSupportDuties) (h : SocialJusticeByCanon222p2 c)
    (faithful : c.faithful) (income : c.ownIncome) :
    c.assistsPoorFromOwnResources := (h faithful).2 income

structure RightsExerciseCase where
  faithful : Prop
  commonGoodChurch : Prop
  respectsRightsOfOthers : Prop
  performsDutiesToOthers : Prop
  authorityActsForCommonGood : Prop
  ecclesiasticalAuthorityCompetent : Prop
  mayRegulateRightsExercise : Prop
  authorityRegulatesExercise : Prop

def ResponsibleRightsExerciseByCanon223p1 (c : RightsExerciseCase) : Prop :=
  c.faithful → (c.commonGoodChurch ∧ c.respectsRightsOfOthers ∧
    c.performsDutiesToOthers)

def EcclesiasticalRegulationByCanon223p2 (c : RightsExerciseCase) : Prop :=
  (c.ecclesiasticalAuthorityCompetent ∧ c.authorityActsForCommonGood) →
    c.mayRegulateRightsExercise

theorem authority_regulation_is_conditioned_by_competence_and_common_good
    (c : RightsExerciseCase) (h : EcclesiasticalRegulationByCanon223p2 c)
    (competent : c.ecclesiasticalAuthorityCompetent)
    (commonGood : c.authorityActsForCommonGood) : c.mayRegulateRightsExercise :=
  h ⟨competent, commonGood⟩

structure LayTitleScope where
  layFaithful : Prop
  commonFaithfulRights : Prop
  additionalTitleIIRightsAndDuties : Prop

def LayTitleScopeByCanon224 (c : LayTitleScope) : Prop :=
  c.layFaithful → (c.commonFaithfulRights ∧ c.additionalTitleIIRightsAndDuties)

theorem lay_title_adds_to_common_faithful_rights
    (c : LayTitleScope) (h : LayTitleScopeByCanon224 c)
    (lay : c.layFaithful) :
    c.commonFaithfulRights ∧ c.additionalTitleIIRightsAndDuties := h lay

theorem private_rights_exercise_retains_common_good_constraints
    (c : RightsExerciseCase) (h : ResponsibleRightsExerciseByCanon223p1 c)
    (faithful : c.faithful) : c.commonGoodChurch ∧ c.respectsRightsOfOthers :=
  ⟨(h faithful).1, (h faithful).2.1⟩

structure LayStatusCase where
  baptized : Prop
  confirmed : Prop
  layState : Prop
  apostolicWork : Prop
  salvationMessageReachesAll : Prop
  onlyLayCanReachAudience : Prop
  temporalOrder : Prop
  imbuedWithGospel : Prop
  secularFunction : Prop
  witnessesChristInTemporalAndSecularWork : Prop

def LayApostolateByCanon225p1 (c : LayStatusCase) : Prop :=
  (c.baptized ∧ c.confirmed ∧ c.layState) →
    (c.apostolicWork ∧ c.salvationMessageReachesAll)

def LayTemporalApostolateByCanon225p2 (c : LayStatusCase) : Prop :=
  (c.layState ∧ c.temporalOrder ∧ c.secularFunction) →
    (c.imbuedWithGospel ∧ c.witnessesChristInTemporalAndSecularWork)

theorem lay_apostolate_is_rooted_in_baptism_and_confirmation
    (c : LayStatusCase) (h : LayApostolateByCanon225p1 c)
    (baptism : c.baptized) (confirmation : c.confirmed) (lay : c.layState) :
    c.apostolicWork := (h ⟨baptism, confirmation, lay⟩).1

theorem canon225p2_lay_temporal_apostolate_imbues_and_witnesses_in_secular_work
    (c : LayStatusCase) (h : LayTemporalApostolateByCanon225p2 c)
    (lay : c.layState) (order : c.temporalOrder) (secularWork : c.secularFunction) :
    c.imbuedWithGospel ∧ c.witnessesChristInTemporalAndSecularWork := h ⟨lay, order, secularWork⟩

structure FamilyVocationCase where
  spouseOrParent : Prop
  maritalVocation : Prop
  buildsPeopleOfGodThroughFamily : Prop
  parentOfChild : Prop
  rightToEducate : Prop
  graveDutyToEducate : Prop
  christianEducationAccordingToChurchDoctrine : Prop

def FamilyVocationByCanon226p1 (c : FamilyVocationCase) : Prop :=
  (c.spouseOrParent ∧ c.maritalVocation) → c.buildsPeopleOfGodThroughFamily

theorem marital_vocation_builds_up_people_of_god
    (c : FamilyVocationCase) (h : FamilyVocationByCanon226p1 c)
    (spouse : c.spouseOrParent) (vocation : c.maritalVocation) :
    c.buildsPeopleOfGodThroughFamily := h ⟨spouse, vocation⟩

def ParentalEducationByCanon226p2 (c : FamilyVocationCase) : Prop :=
  c.parentOfChild →
    (c.rightToEducate ∧ c.graveDutyToEducate ∧
      c.christianEducationAccordingToChurchDoctrine)

theorem parents_hold_both_education_right_and_duty
    (c : FamilyVocationCase) (h : ParentalEducationByCanon226p2 c)
    (parent : c.parentOfChild) : c.rightToEducate ∧ c.graveDutyToEducate :=
  ⟨(h parent).1, (h parent).2.1⟩

structure CivilFreedomCase where
  layFaithful : Prop
  civilAffair : Prop
  freedomRecognizedByCivilSociety : Prop
  actionImbuedWithGospel : Prop
  heedsMagisterialDoctrine : Prop
  expressesOpinion : Prop
  presentsOwnOpinionAsChurchDoctrine : Prop

def CivilFreedomByCanon227 (c : CivilFreedomCase) : Prop :=
  (c.layFaithful ∧ c.civilAffair) →
    (c.freedomRecognizedByCivilSociety ∧
      (c.actionImbuedWithGospel ∧ c.heedsMagisterialDoctrine) ∧
      (c.expressesOpinion → ¬ c.presentsOwnOpinionAsChurchDoctrine))

theorem lay_opinion_must_not_be_falsely_attributed_to_church
    (c : CivilFreedomCase) (h : CivilFreedomByCanon227 c)
    (lay : c.layFaithful) (civilAffair : c.civilAffair)
    (opinion : c.expressesOpinion) :
    ¬ c.presentsOwnOpinionAsChurchDoctrine := (h ⟨lay, civilAffair⟩).2.2 opinion

structure LayOfficeAndConsultation where
  layPerson : Prop
  suitableForOffice : Prop
  officeAllowedByLaw : Prop
  admittedBySacredPastor : Prop
  necessaryKnowledge : Prop
  prudence : Prop
  integrity : Prop
  servesAsExpertOrAdvisor : Prop

def LayOfficeAdmissionByCanon228p1 (c : LayOfficeAndConsultation) : Prop :=
  (c.layPerson ∧ c.suitableForOffice ∧ c.officeAllowedByLaw) →
    c.admittedBySacredPastor

def LayAdvisorQualificationByCanon228p2 (c : LayOfficeAndConsultation) : Prop :=
  (c.layPerson ∧ c.necessaryKnowledge ∧ c.prudence ∧ c.integrity) →
    c.servesAsExpertOrAdvisor

theorem qualified_laypersons_can_assist_as_experts_or_advisors
    (c : LayOfficeAndConsultation) (h : LayAdvisorQualificationByCanon228p2 c)
    (lay : c.layPerson) (knowledge : c.necessaryKnowledge)
    (prudence : c.prudence) (integrity : c.integrity) : c.servesAsExpertOrAdvisor :=
  h ⟨lay, knowledge, prudence, integrity⟩

theorem lay_office_requires_suitability_and_legal_openness
    (c : LayOfficeAndConsultation) (h : LayOfficeAdmissionByCanon228p1 c)
    (lay : c.layPerson) (suitable : c.suitableForOffice)
    (allowed : c.officeAllowedByLaw) : c.admittedBySacredPastor :=
  h ⟨lay, suitable, allowed⟩

structure LayDoctrineFormation where
  layPerson : Prop
  capacityAndCondition : Prop
  acquiresChristianDoctrine : Prop
  livesDoctrine : Prop
  announcesDoctrine : Prop
  defendsDoctrineWhenNeeded : Prop
  sacredStudiesAccess : Prop
  followsRequiredSuitability : Prop
  receivesLegitimateTeachingMandate : Prop

def DoctrineFormationByCanon229p1 (c : LayDoctrineFormation) : Prop :=
  c.layPerson → (c.capacityAndCondition ∧ c.acquiresChristianDoctrine ∧
    c.livesDoctrine ∧ c.announcesDoctrine ∧ c.defendsDoctrineWhenNeeded)

theorem lay_doctrine_formation_serves_life_and_apostolate
    (c : LayDoctrineFormation) (h : DoctrineFormationByCanon229p1 c)
    (lay : c.layPerson) :
    c.acquiresChristianDoctrine ∧ c.livesDoctrine ∧ c.announcesDoctrine ∧
      c.defendsDoctrineWhenNeeded := (h lay).2

def SacredStudiesByCanon229p2 (c : LayDoctrineFormation) : Prop :=
  c.layPerson → c.sacredStudiesAccess

theorem layperson_may_acquire_fuller_sacred_studies
    (c : LayDoctrineFormation) (h : SacredStudiesByCanon229p2 c)
    (lay : c.layPerson) : c.sacredStudiesAccess := h lay

def TeachingMandateByCanon229p3 (c : LayDoctrineFormation) : Prop :=
  (c.layPerson ∧ c.followsRequiredSuitability) → c.receivesLegitimateTeachingMandate

theorem sacred_teaching_mandate_requires_suitability
    (c : LayDoctrineFormation) (h : TeachingMandateByCanon229p3 c)
    (lay : c.layPerson) (suitable : c.followsRequiredSuitability) :
    c.receivesLegitimateTeachingMandate := h ⟨lay, suitable⟩

structure LayLiturgicalMinistry where
  layPerson : Prop
  ageFixedByConference : Prop
  qualificationsFixedByConference : Prop
  stableMinistry : Prop
  prescribedLiturgicalRite : Prop
  institutedByCompetentAuthority : Prop
  rightToSupportOrRemuneration : Prop
  temporaryLectorDesignation : Prop
  mayFulfillTemporaryLectorFunction : Prop
  otherLiturgicalFunction : Prop
  mayPerformOtherLiturgicalFunction : Prop
  functionPermittedByLaw : Prop
  needOfChurch : Prop
  ministersLacking : Prop
  performsSpecifiedMinisterialSupply : Prop

def StableLectorAcolyteByCanon230p1 (c : LayLiturgicalMinistry) : Prop :=
  (c.layPerson ∧ c.ageFixedByConference ∧ c.qualificationsFixedByConference ∧
    c.stableMinistry ∧ c.prescribedLiturgicalRite) →
    (c.institutedByCompetentAuthority ∧ ¬ c.rightToSupportOrRemuneration)

theorem stable_ministry_requires_conference_age_qualifications_and_liturgy
    (c : LayLiturgicalMinistry) (h : StableLectorAcolyteByCanon230p1 c)
    (lay : c.layPerson) (age : c.ageFixedByConference)
    (qualifications : c.qualificationsFixedByConference)
    (stable : c.stableMinistry) (rite : c.prescribedLiturgicalRite) :
    c.institutedByCompetentAuthority ∧ ¬ c.rightToSupportOrRemuneration :=
  h ⟨lay, age, qualifications, stable, rite⟩

def TemporaryLiturgicalFunctionByCanon230p2 (c : LayLiturgicalMinistry) : Prop :=
  ((c.layPerson ∧ c.temporaryLectorDesignation) → c.mayFulfillTemporaryLectorFunction) ∧
    ((c.layPerson ∧ c.otherLiturgicalFunction ∧ c.functionPermittedByLaw) →
      c.mayPerformOtherLiturgicalFunction)

theorem canon230p2_temporary_lector_designation_and_other_lawful_functions
    (c : LayLiturgicalMinistry) (h : TemporaryLiturgicalFunctionByCanon230p2 c)
    (lay : c.layPerson) (designated : c.temporaryLectorDesignation)
    (other : c.otherLiturgicalFunction) (lawful : c.functionPermittedByLaw) :
    c.mayFulfillTemporaryLectorFunction ∧ c.mayPerformOtherLiturgicalFunction :=
  ⟨h.1 ⟨lay, designated⟩, h.2 ⟨lay, other, lawful⟩⟩

def LaySupplyByCanon230p3 (c : LayLiturgicalMinistry) : Prop :=
  (c.needOfChurch ∧ c.ministersLacking ∧ c.functionPermittedByLaw) →
    c.performsSpecifiedMinisterialSupply

theorem lay_supply_requires_need_lack_and_legal_prescript
    (c : LayLiturgicalMinistry) (h : LaySupplyByCanon230p3 c)
    (need : c.needOfChurch) (lacking : c.ministersLacking)
    (law : c.functionPermittedByLaw) : c.performsSpecifiedMinisterialSupply :=
  h ⟨need, lacking, law⟩

structure LayChurchService where
  layPerson : Prop
  specialChurchService : Prop
  formationRequiredForFunction : Prop
  acquiresAppropriateFormation : Prop
  servesConscientiously : Prop
  servesDiligently : Prop
  civilLawObserved : Prop
  decentRemuneration : Prop
  socialAndHealthBenefits : Prop

def FormationDutyByCanon231p1 (c : LayChurchService) : Prop :=
  (c.layPerson ∧ c.specialChurchService ∧ c.formationRequiredForFunction) →
    (c.acquiresAppropriateFormation ∧ c.servesConscientiously ∧ c.servesDiligently)

theorem special_church_service_requires_formation_and_diligence
    (c : LayChurchService) (h : FormationDutyByCanon231p1 c)
    (lay : c.layPerson) (service : c.specialChurchService)
    (formationRequired : c.formationRequiredForFunction) :
    c.acquiresAppropriateFormation ∧ c.servesConscientiously ∧ c.servesDiligently :=
  h ⟨lay, service, formationRequired⟩

def RemunerationByCanon231p2 (c : LayChurchService) : Prop :=
  (c.layPerson ∧ c.specialChurchService ∧ c.civilLawObserved) →
    (c.decentRemuneration ∧ c.socialAndHealthBenefits)

theorem lay_service_remuneration_respects_civil_law_condition
    (c : LayChurchService) (h : RemunerationByCanon231p2 c)
    (lay : c.layPerson) (service : c.specialChurchService)
    (civilLaw : c.civilLawObserved) :
    c.decentRemuneration ∧ c.socialAndHealthBenefits := h ⟨lay, service, civilLaw⟩

end CanonLaw.Stage4.FaithfulRights
