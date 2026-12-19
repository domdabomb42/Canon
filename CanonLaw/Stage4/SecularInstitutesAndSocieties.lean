import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.ReligiousFormationAndProfession
import CanonLaw.Stage4.ReligiousSeparation
import CanonLaw.Stage4.JuridicPersons

/-! Book II, cc.710-730 and 731-746. Secular institutes preserve members'
canonical condition while consecrating them in the world; societies of
apostolic life have their own incorporation and governance without importing
religious vows as a defining condition. -/
namespace CanonLaw.Stage4.SecularInstitutesAndSocieties

structure SecularInstituteMember where
  consecratedBySacredBond : Prop
  livesInWorld : Prop
  canonicalConditionUnchanged : Prop
  layMember : Prop
  clericalMember : Prop
  evangelizesFromWorld : Prop
  strivesForPerfectionOfCharity : Prop
  sanctifiesWorldFromWithin : Prop
  expressesConsecrationInApostolicActivity : Prop
  imbuesTemporalRealityWithGospel : Prop
  strengthensAndBuildsBodyOfChrist : Prop
  properConstitutionsObserved : Prop
  clericIncardinatedInDiocese : Prop
  clericIncardinatedInInstitute : Prop
  incardinationExceptionByConstitutions : Prop
  definitivelyIncorporated : Prop
  supremeModerator : Prop
  activeParticipationInInstitute : Prop
  unityAndFraternalCommunion : Prop
  secularDepartureIndultGranted : Prop
  incorporatedInSecularInstitute : Prop
  secularBondsAndRightsCease : Prop

def SecularInstituteByCanon710 (m : SecularInstituteMember) : Prop :=
  m.consecratedBySacredBond ∧ m.livesInWorld ∧ m.strivesForPerfectionOfCharity ∧
    m.sanctifiesWorldFromWithin

def CanonicalConditionByCanon711 (m : SecularInstituteMember) : Prop :=
  m.canonicalConditionUnchanged

def SecularApostolateByCanon713 (m : SecularInstituteMember) : Prop :=
  m.expressesConsecrationInApostolicActivity ∧ m.imbuesTemporalRealityWithGospel ∧
    m.strengthensAndBuildsBodyOfChrist

def SecularLifeByCanon714 (m : SecularInstituteMember) : Prop :=
  m.livesInWorld ∧ m.properConstitutionsObserved

def ClericalMemberAttachmentByCanon715p1 (m : SecularInstituteMember) : Prop :=
  m.clericalMember → m.clericIncardinatedInDiocese

def InstituteIncardinationRouteByCanon715p2 (m : SecularInstituteMember) : Prop :=
  (m.clericalMember ∧ m.incardinationExceptionByConstitutions) → m.clericIncardinatedInInstitute

def SecularModeratorEligibilityByCanon717p2 (m : SecularInstituteMember) : Prop :=
  m.supremeModerator → m.definitivelyIncorporated

def SecularMemberParticipationByCanon716 (m : SecularInstituteMember) : Prop :=
  m.activeParticipationInInstitute ∧ m.unityAndFraternalCommunion

def SecularDepartureEffectsByCanon728 (m : SecularInstituteMember) : Prop :=
  (m.secularDepartureIndultGranted ∧ m.incorporatedInSecularInstitute) → m.secularBondsAndRightsCease

theorem secular_member_remains_in_world_without_canonical_state_change
    (m : SecularInstituteMember) (h : CanonicalConditionByCanon711 m) :
    m.canonicalConditionUnchanged := h

theorem clerical_member_is_incardinated_in_diocese_under_general_route
    (m : SecularInstituteMember) (h : ClericalMemberAttachmentByCanon715p1 m)
    (cleric : m.clericalMember) : m.clericIncardinatedInDiocese := h cleric

theorem supreme_moderator_is_definitively_incorporated
    (m : SecularInstituteMember) (h : SecularModeratorEligibilityByCanon717p2 m)
    (moderator : m.supremeModerator) : m.definitivelyIncorporated := h moderator

structure SecularInstituteFormation where
  candidateOfAgeOfMajority : Prop
  alreadyBoundBySacredBond : Prop
  continuingMarriage : Prop
  sufficientMaturity : Prop
  validlyAdmittedToProbation : Prop
  suitableAfterProbation : Prop
  firstSacredBondAssumed : Prop
  temporaryIncorporation : Prop
  temporaryIncorporationAtLeastFiveYears : Prop
  perpetualIncorporation : Prop
  freeAndCompetentAdmission : Prop

def InvalidInitialProbationByCanon721p1 (f : SecularInstituteFormation) : Prop :=
  (¬ f.candidateOfAgeOfMajority ∨ f.alreadyBoundBySacredBond ∨ f.continuingMarriage) →
    ¬ f.validlyAdmittedToProbation

def ProbationMaturityByCanon721p3 (f : SecularInstituteFormation) : Prop :=
  f.validlyAdmittedToProbation → f.sufficientMaturity

theorem canon721p3_initial_probation_requires_necessary_maturity
    (f : SecularInstituteFormation) (h : ProbationMaturityByCanon721p3 f)
    (admitted : f.validlyAdmittedToProbation) : f.sufficientMaturity := h admitted

def FirstIncorporationByCanon723p1 (f : SecularInstituteFormation) : Prop :=
  (f.validlyAdmittedToProbation ∧ f.suitableAfterProbation ∧ f.freeAndCompetentAdmission) →
    f.firstSacredBondAssumed

def MinimumTemporaryIncorporationByCanon723p2 (f : SecularInstituteFormation) : Prop :=
  f.temporaryIncorporation → f.temporaryIncorporationAtLeastFiveYears

def PerpetualIncorporationByCanon723p3 (f : SecularInstituteFormation) : Prop :=
  f.temporaryIncorporationAtLeastFiveYears → f.perpetualIncorporation

theorem initial_probation_impediments_preclude_valid_admission
    (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (impediment : ¬ f.candidateOfAgeOfMajority ∨ f.alreadyBoundBySacredBond ∨ f.continuingMarriage) :
    ¬ f.validlyAdmittedToProbation := h impediment

theorem suitable_candidate_assumes_first_sacred_bond_after_valid_probation
    (f : SecularInstituteFormation) (h : FirstIncorporationByCanon723p1 f)
    (probation : f.validlyAdmittedToProbation) (suitable : f.suitableAfterProbation)
    (admission : f.freeAndCompetentAdmission) : f.firstSacredBondAssumed :=
  h ⟨probation, suitable, admission⟩

theorem temporary_incorporation_in_secular_institute_has_five_year_minimum
    (f : SecularInstituteFormation) (h : MinimumTemporaryIncorporationByCanon723p2 f)
    (temporary : f.temporaryIncorporation) : f.temporaryIncorporationAtLeastFiveYears := h temporary

structure SocietyOfApostolicLife where
  pursuesApostolicPurpose : Prop
  commonLife : Prop
  withoutReligiousVows : Prop
  constitutionsMaySpecifyOtherBond : Prop
  competentSocietyAuthority : Prop
  diocesanBishopWrittenConsent : Prop
  houseErected : Prop
  localCommunityEstablished : Prop
  properLawGovernsAdmissionAndFormation : Prop
  clericalSociety : Prop
  clericIncardinatedInSociety : Prop
  constitutionsProvideOtherwise : Prop
  memberSubjectToModeratorInInternalMatters : Prop
  memberSubjectToBishopInPublicWorshipAndPastoralCare : Prop
  constitutionsOrAgreementDefineDiocesanRelation : Prop
  memberLivesInHouseOrLegitimateCommunity : Prop
  commonLifeObserved : Prop
  societyAndPartsJuridicPersons : Prop
  memberMayAdministerGoodsByProperLaw : Prop
  definiteIncorporation : Prop
  departureIndultGranted : Prop
  bondsAndProfessionRightsObligationsCease : Prop
  exclaustrationPermittedByCouncil : Prop

def SocietyCharacterByCanon731 (s : SocietyOfApostolicLife) : Prop :=
  s.pursuesApostolicPurpose ∧ s.commonLife ∧ s.withoutReligiousVows

def SocietyHouseByCanon733p1 (s : SocietyOfApostolicLife) : Prop :=
  (s.competentSocietyAuthority ∧ s.diocesanBishopWrittenConsent) →
    (s.houseErected ∧ s.localCommunityEstablished)

def SocietyFormationByCanon735p1 (s : SocietyOfApostolicLife) : Prop :=
  s.properLawGovernsAdmissionAndFormation

def ClericalSocietyIncardinationByCanon736p1 (s : SocietyOfApostolicLife) : Prop :=
  (s.clericalSociety ∧ ¬ s.constitutionsProvideOtherwise) → s.clericIncardinatedInSociety

def SocietyAuthorityByCanon738 (s : SocietyOfApostolicLife) : Prop :=
  s.memberSubjectToModeratorInInternalMatters ∧ s.memberSubjectToBishopInPublicWorshipAndPastoralCare

def SocietyCommonLifeByCanon740 (s : SocietyOfApostolicLife) : Prop :=
  s.memberLivesInHouseOrLegitimateCommunity ∧ s.commonLifeObserved

def SocietyPersonalityByCanon741p1 (s : SocietyOfApostolicLife) : Prop :=
  s.societyAndPartsJuridicPersons

def SocietyGoodsByCanon741p2 (s : SocietyOfApostolicLife) : Prop :=
  s.memberMayAdministerGoodsByProperLaw

def SocietyExclaustrationByCanon745Legacy (s : SocietyOfApostolicLife) : Prop :=
  s.exclaustrationPermittedByCouncil

theorem society_of_apostolic_life_is_not_defined_by_religious_vows
    (s : SocietyOfApostolicLife) (h : SocietyCharacterByCanon731 s) :
    s.pursuesApostolicPurpose ∧ s.commonLife ∧ s.withoutReligiousVows := h

theorem society_house_requires_written_diocesan_consent
    (s : SocietyOfApostolicLife) (h : SocietyHouseByCanon733p1 s)
    (competent : s.competentSocietyAuthority) (consent : s.diocesanBishopWrittenConsent) :
    s.houseErected ∧ s.localCommunityEstablished := h ⟨competent, consent⟩

theorem clerical_society_members_are_incardinated_unless_constitutions_provide_otherwise
    (s : SocietyOfApostolicLife) (h : ClericalSocietyIncardinationByCanon736p1 s)
    (clerical : s.clericalSociety) (noException : ¬ s.constitutionsProvideOtherwise) :
    s.clericIncardinatedInSociety := h ⟨clerical, noException⟩

theorem society_member_has_separate_internal_and_external_authority_lines
    (s : SocietyOfApostolicLife) (h : SocietyAuthorityByCanon738 s) :
    s.memberSubjectToModeratorInInternalMatters ∧ s.memberSubjectToBishopInPublicWorshipAndPastoralCare := h

theorem secular_institute_departure_indult_ends_sacred_bond_effects
    (m : SecularInstituteMember) (h : SecularDepartureEffectsByCanon728 m)
    (indult : m.secularDepartureIndultGranted) (incorporated : m.incorporatedInSecularInstitute) :
    m.secularBondsAndRightsCease := h ⟨indult, incorporated⟩

theorem secular_institute_member_is_consecrated_for_apostolate_in_world
    (m : SecularInstituteMember) (h : SecularInstituteByCanon710 m) :
    m.consecratedBySacredBond ∧ m.livesInWorld ∧ m.strivesForPerfectionOfCharity ∧
      m.sanctifiesWorldFromWithin := h

theorem canon713p1_secular_consecration_is_expressed_through_gospel_imbued_apostolate
    (m : SecularInstituteMember) (h : SecularApostolateByCanon713 m) :
    m.expressesConsecrationInApostolicActivity ∧ m.imbuesTemporalRealityWithGospel ∧
      m.strengthensAndBuildsBodyOfChrist := h

theorem active_participation_and_fraternal_unity_both_bind_members
    (m : SecularInstituteMember) (h : SecularMemberParticipationByCanon716 m) :
    m.activeParticipationInInstitute ∧ m.unityAndFraternalCommunion := h

theorem elapsed_temporary_incorporation_can_lead_to_perpetual_incorporation
    (f : SecularInstituteFormation) (h : PerpetualIncorporationByCanon723p3 f)
    (elapsed : f.temporaryIncorporationAtLeastFiveYears) : f.perpetualIncorporation := h elapsed

/-! Clauses 712-720 keep the institute's constitutive sacred bond, member
apostolate, clerical subjection, governance, goods, spiritual life, and
admission competence as separate typed conditions. -/
structure SecularConstitutionAndLife where
  constitutionsEstablishSacredBond : Prop
  bondAssumesEvangelicalCounsels : Prop
  constitutionsDefineBondObligations : Prop
  properSecularityPreserved : Prop
  layMember : Prop
  layWitnessesChristianLifeAndFidelity : Prop
  layOrdersTemporalThingsByGospel : Prop
  layCooperatesWithEcclesialCommunity : Prop
  clericalMember : Prop
  clericWitnessesConsecratedLifeInPresbyterium : Prop
  clericApostolicCharityTowardBrothers : Prop
  clericSanctifiesWorldByMinistry : Prop
  clericIncardinatedInInstitute : Prop
  assignedToInstituteWorkOrGovernance : Prop
  bishopTreatsInstituteClericLikeReligious : Prop
  constitutionsDefineGovernanceMode : Prop
  constitutionsDefineModeratorTerm : Prop
  constitutionsDefineModeratorDesignation : Prop
  moderatorPreservesUnityOfSpirit : Prop
  moderatorPromotesActiveParticipation : Prop
  goodsExpressAndFosterEvangelicalPoverty : Prop
  temporalGoodsGovernedByBookVAndProperLaw : Prop
  properLawDefinesInstituteDutiesToWorkers : Prop
  diligentPrayer : Prop
  fittingScriptureReading : Prop
  annualRetreat : Prop
  otherSpiritualExercisesUnderProperLaw : Prop
  eucharistDailyIfPossible : Prop
  eucharistSourceAndStrengthOfConsecratedLife : Prop
  freeAccessToPenance : Prop
  frequentPenance : Prop
  freeConscienceDirection : Prop
  freelyRequestedModeratorCounsel : Prop
  admissionForProbationOrSacredBonds : Prop
  majorModeratorAndCouncilCompetent : Prop
  admissionAccordingToConstitutions : Prop

def SacredBondConstitutionByCanon712 (s : SecularConstitutionAndLife) : Prop :=
  s.constitutionsEstablishSacredBond ∧ s.bondAssumesEvangelicalCounsels ∧
    s.constitutionsDefineBondObligations ∧ s.properSecularityPreserved

def LaySecularApostolateByCanon713p2 (s : SecularConstitutionAndLife) : Prop :=
  s.layMember → (s.layWitnessesChristianLifeAndFidelity ∧
    s.layOrdersTemporalThingsByGospel ∧ s.layCooperatesWithEcclesialCommunity)

def ClericalSecularApostolateByCanon713p3 (s : SecularConstitutionAndLife) : Prop :=
  s.clericalMember → (s.clericWitnessesConsecratedLifeInPresbyterium ∧
    s.clericApostolicCharityTowardBrothers ∧ s.clericSanctifiesWorldByMinistry)

def InstituteClericBishopDependenceByCanon715p2 (s : SecularConstitutionAndLife) : Prop :=
  (s.clericIncardinatedInInstitute ∧ s.assignedToInstituteWorkOrGovernance) →
    s.bishopTreatsInstituteClericLikeReligious

def SecularGovernanceConstitutionByCanon717p1 (s : SecularConstitutionAndLife) : Prop :=
  s.constitutionsDefineGovernanceMode ∧ s.constitutionsDefineModeratorTerm ∧
    s.constitutionsDefineModeratorDesignation

def ModeratorParticipationDutyByCanon717p3 (s : SecularConstitutionAndLife) : Prop :=
  s.moderatorPreservesUnityOfSpirit ∧ s.moderatorPromotesActiveParticipation

def SecularGoodsAdministrationByCanon718 (s : SecularConstitutionAndLife) : Prop :=
  s.goodsExpressAndFosterEvangelicalPoverty ∧ s.temporalGoodsGovernedByBookVAndProperLaw ∧
    s.properLawDefinesInstituteDutiesToWorkers

def SecularSpiritualLifeByCanon719p1 (s : SecularConstitutionAndLife) : Prop :=
  s.diligentPrayer ∧ s.fittingScriptureReading ∧ s.annualRetreat ∧
    s.otherSpiritualExercisesUnderProperLaw

def SecularEucharisticLifeByCanon719p2 (s : SecularConstitutionAndLife) : Prop :=
  s.eucharistDailyIfPossible → s.eucharistSourceAndStrengthOfConsecratedLife

def SecularPenanceByCanon719p3 (s : SecularConstitutionAndLife) : Prop :=
  s.freeAccessToPenance ∧ s.frequentPenance

def SecularConscienceDirectionByCanon719p4 (s : SecularConstitutionAndLife) : Prop :=
  s.freeConscienceDirection ∧ s.freelyRequestedModeratorCounsel

def SecularAdmissionCompetenceByCanon720 (s : SecularConstitutionAndLife) : Prop :=
  s.admissionForProbationOrSacredBonds →
    (s.majorModeratorAndCouncilCompetent ∧ s.admissionAccordingToConstitutions)

theorem canon712_constitutions_define_sacred_bond_effects_and_preserve_secularity
    (s : SecularConstitutionAndLife) (h : SacredBondConstitutionByCanon712 s) :
    s.constitutionsEstablishSacredBond ∧ s.bondAssumesEvangelicalCounsels ∧
      s.constitutionsDefineBondObligations ∧ s.properSecularityPreserved := h

theorem canon713p2_lay_apostolate_joins_witness_temporal_order_and_ecclesial_service
    (s : SecularConstitutionAndLife) (h : LaySecularApostolateByCanon713p2 s)
    (lay : s.layMember) :
    s.layWitnessesChristianLifeAndFidelity ∧ s.layOrdersTemporalThingsByGospel ∧
      s.layCooperatesWithEcclesialCommunity := h lay

theorem canon713p3_clerical_member_sanctifies_world_in_sacred_ministry
    (s : SecularConstitutionAndLife) (h : ClericalSecularApostolateByCanon713p3 s)
    (cleric : s.clericalMember) :
    s.clericWitnessesConsecratedLifeInPresbyterium ∧ s.clericApostolicCharityTowardBrothers ∧
      s.clericSanctifiesWorldByMinistry := h cleric

theorem canon715p2_institute_incardination_and_assignment_condition_bishop_dependence
    (s : SecularConstitutionAndLife) (h : InstituteClericBishopDependenceByCanon715p2 s)
    (incardinated : s.clericIncardinatedInInstitute) (assigned : s.assignedToInstituteWorkOrGovernance) :
    s.bishopTreatsInstituteClericLikeReligious := h ⟨incardinated, assigned⟩

theorem canon717p1_constitutions_define_governance_term_and_designation
    (s : SecularConstitutionAndLife) (h : SecularGovernanceConstitutionByCanon717p1 s) :
    s.constitutionsDefineGovernanceMode ∧ s.constitutionsDefineModeratorTerm ∧
      s.constitutionsDefineModeratorDesignation := h

theorem canon717p3_moderators_preserve_unity_and_promote_participation
    (s : SecularConstitutionAndLife) (h : ModeratorParticipationDutyByCanon717p3 s) :
    s.moderatorPreservesUnityOfSpirit ∧ s.moderatorPromotesActiveParticipation := h

theorem canon718_proper_law_governs_goods_and_worker_obligations
    (s : SecularConstitutionAndLife) (h : SecularGoodsAdministrationByCanon718 s) :
    s.goodsExpressAndFosterEvangelicalPoverty ∧ s.temporalGoodsGovernedByBookVAndProperLaw ∧
      s.properLawDefinesInstituteDutiesToWorkers := h

theorem canon719p1_spiritual_practices_are_jointly_prescribed
    (s : SecularConstitutionAndLife) (h : SecularSpiritualLifeByCanon719p1 s) :
    s.diligentPrayer ∧ s.fittingScriptureReading ∧ s.annualRetreat ∧
      s.otherSpiritualExercisesUnderProperLaw := h

theorem canon719p2_eucharist_source_obligation_is_conditioned_by_possibility
    (s : SecularConstitutionAndLife) (h : SecularEucharisticLifeByCanon719p2 s)
    (dailyPossible : s.eucharistDailyIfPossible) : s.eucharistSourceAndStrengthOfConsecratedLife :=
  h dailyPossible

theorem canon719p3_penitential_access_is_free_and_frequent
    (s : SecularConstitutionAndLife) (h : SecularPenanceByCanon719p3 s) :
    s.freeAccessToPenance ∧ s.frequentPenance := h

theorem canon719p4_conscience_direction_and_moderator_counsel_are_free
    (s : SecularConstitutionAndLife) (h : SecularConscienceDirectionByCanon719p4 s) :
    s.freeConscienceDirection ∧ s.freelyRequestedModeratorCounsel := h

theorem canon720_admission_authority_is_major_moderator_with_council_under_constitutions
    (s : SecularConstitutionAndLife) (h : SecularAdmissionCompetenceByCanon720 s)
    (admission : s.admissionForProbationOrSacredBonds) :
    s.majorModeratorAndCouncilCompetent ∧ s.admissionAccordingToConstitutions := h admission

structure SecularOrdinaryLife where
  ordinaryConditionsOfWorld : Prop
  livesAlone : Prop
  livesInOwnFamily : Prop
  livesInFraternalGroup : Prop
  followsConstitutions : Prop

def OrdinarySecularLifeByCanon714 (s : SecularOrdinaryLife) : Prop :=
  s.ordinaryConditionsOfWorld ∧ (s.livesAlone ∨ s.livesInOwnFamily ∨ s.livesInFraternalGroup) ∧
    s.followsConstitutions

theorem canon714_members_live_in_ordinary_world_contexts_under_constitutions
    (s : SecularOrdinaryLife) (h : OrdinarySecularLifeByCanon714 s) :
    s.ordinaryConditionsOfWorld ∧
      (s.livesAlone ∨ s.livesInOwnFamily ∨ s.livesInFraternalGroup) ∧ s.followsConstitutions := h

structure SecularProbationAndDeparture where
  constitutionsSetAdditionalValidityImpediment : Prop
  additionalValidityImpedimentPresent : Prop
  candidateHasNecessaryMaturity : Prop
  initialProbationValid : Prop
  candidateLearnsDivineAndInstituteVocation : Prop
  candidatePracticesInstituteSpiritAndLife : Prop
  candidateFormsForEvangelicalCounsels : Prop
  candidatePreparedForWholeLifeAsApostolate : Prop
  evangelizationFormFitsPurposeSpiritCharacter : Prop
  constitutionsDefineInitialProbationMode : Prop
  constitutionsDefineInitialProbationDuration : Prop
  initialProbationAtLeastTwoYears : Prop
  firstSacredBondsAssumed : Prop
  formationContinuesAfterFirstBonds : Prop
  formationIncludesDivineAndHumanSciences : Prop
  moderatorsAttendToContinuedSpiritualFormation : Prop
  definitiveIncorporation : Prop
  constitutionSpecifiesLegalEffect : Prop
  specifiedLegalEffectEquivalentToPerpetual : Prop
  associateFaithfulBoundAsConstitutionsProvide : Prop
  associatesSeekPerfectionInInstituteSpirit : Prop
  associatesParticipateInInstituteMission : Prop
  temporaryIncorporationPeriodExpired : Prop
  memberFreelyLeavesAtExpiry : Prop
  majorModeratorExcludesFromRenewal : Prop
  councilHeardBeforeExclusion : Prop
  justCauseForExclusion : Prop
  temporaryMemberFreelyPetitionsDeparture : Prop
  graveCauseForDeparture : Prop
  supremeModeratorGrantsDepartureIndult : Prop
  councilConsentsToDepartureIndult : Prop
  perpetuallyIncorporatedMemberWishesToDepart : Prop
  instituteOfPontificalRight : Prop
  apostolicSeeDepartureIndultSoughtThroughSupremeModerator : Prop
  nonPontificalInstitute : Prop
  diocesanBishopAuthorityDefinedByConstitutions : Prop
  instituteIncardinatedCleric : Prop
  canon693ProcedureObserved : Prop
  legitimateDepartureIndultGranted : Prop
  bondsAndIncorporationRightsObligationsCease : Prop
  transferBetweenSecularInstitutes : Prop
  canons684and685TransferConditionsObserved : Prop
  transferBetweenDifferentFormsOfLife : Prop
  apostolicSeeTransferPermission : Prop
  apostolicSeeMandatesObserved : Prop

def AdditionalAdmissionImpedimentByCanon721p2 (d : SecularProbationAndDeparture) : Prop :=
  (d.constitutionsSetAdditionalValidityImpediment ∧ d.additionalValidityImpedimentPresent) →
    ¬ d.initialProbationValid

def InitialProbationProgramByCanon722p1 (d : SecularProbationAndDeparture) : Prop :=
  d.candidateLearnsDivineAndInstituteVocation ∧ d.candidatePracticesInstituteSpiritAndLife

def CandidateFormationByCanon722p2 (d : SecularProbationAndDeparture) : Prop :=
  d.candidateFormsForEvangelicalCounsels ∧ d.candidatePreparedForWholeLifeAsApostolate ∧
    d.evangelizationFormFitsPurposeSpiritCharacter

def ProbationDurationByCanon722p3 (d : SecularProbationAndDeparture) : Prop :=
  d.constitutionsDefineInitialProbationMode ∧ d.constitutionsDefineInitialProbationDuration ∧
    d.initialProbationAtLeastTwoYears

def DefinitiveIncorporationEffectsByCanon723p4 (d : SecularProbationAndDeparture) : Prop :=
  (d.definitiveIncorporation ∧ d.constitutionSpecifiesLegalEffect) →
    d.specifiedLegalEffectEquivalentToPerpetual

def ContinuingSecularFormationByCanon724p1 (d : SecularProbationAndDeparture) : Prop :=
  d.firstSacredBondsAssumed → d.formationContinuesAfterFirstBonds

def IntegralSecularFormationByCanon724p2 (d : SecularProbationAndDeparture) : Prop :=
  d.formationIncludesDivineAndHumanSciences ∧ d.moderatorsAttendToContinuedSpiritualFormation

def SecularInstituteAssociationByCanon725 (d : SecularProbationAndDeparture) : Prop :=
  d.associateFaithfulBoundAsConstitutionsProvide ∧ d.associatesSeekPerfectionInInstituteSpirit ∧
    d.associatesParticipateInInstituteMission

def EndTemporaryIncorporationByCanon726p1 (d : SecularProbationAndDeparture) : Prop :=
  d.temporaryIncorporationPeriodExpired →
    (d.memberFreelyLeavesAtExpiry ∨
      (d.majorModeratorExcludesFromRenewal ∧ d.councilHeardBeforeExclusion ∧ d.justCauseForExclusion))

def TemporaryDepartureIndultByCanon726p2 (d : SecularProbationAndDeparture) : Prop :=
  (d.temporaryMemberFreelyPetitionsDeparture ∧ d.graveCauseForDeparture) →
    (d.supremeModeratorGrantsDepartureIndult ∧ d.councilConsentsToDepartureIndult)

def PerpetualSecularDepartureByCanon727p1 (d : SecularProbationAndDeparture) : Prop :=
  (d.perpetuallyIncorporatedMemberWishesToDepart ∧ d.instituteOfPontificalRight) →
    d.apostolicSeeDepartureIndultSoughtThroughSupremeModerator

def NonPontificalDepartureRouteByCanon727p1 (d : SecularProbationAndDeparture) : Prop :=
  (d.perpetuallyIncorporatedMemberWishesToDepart ∧ d.nonPontificalInstitute) →
    d.diocesanBishopAuthorityDefinedByConstitutions

def ClericalDepartureCrossReferenceByCanon727p2 (d : SecularProbationAndDeparture) : Prop :=
  d.instituteIncardinatedCleric → d.canon693ProcedureObserved

def LegitimateDepartureEffectsByCanon728 (d : SecularProbationAndDeparture) : Prop :=
  d.legitimateDepartureIndultGranted → d.bondsAndIncorporationRightsObligationsCease

def SecularTransferByCanon730 (d : SecularProbationAndDeparture) : Prop :=
  (d.transferBetweenSecularInstitutes → d.canons684and685TransferConditionsObserved) ∧
    (d.transferBetweenDifferentFormsOfLife →
      (d.apostolicSeeTransferPermission ∧ d.apostolicSeeMandatesObserved))

theorem canon721p2_constitutional_validity_impediment_precludes_initial_probation
    (d : SecularProbationAndDeparture) (h : AdditionalAdmissionImpedimentByCanon721p2 d)
    (setByConstitutions : d.constitutionsSetAdditionalValidityImpediment)
    (present : d.additionalValidityImpedimentPresent) : ¬ d.initialProbationValid :=
  h ⟨setByConstitutions, present⟩

theorem canon722p1_initial_probation_forms_vocation_knowledge_and_institute_practice
    (d : SecularProbationAndDeparture) (h : InitialProbationProgramByCanon722p1 d) :
    d.candidateLearnsDivineAndInstituteVocation ∧ d.candidatePracticesInstituteSpiritAndLife := h

theorem canon722p2_formation_integrates_counsels_life_and_fitting_apostolate
    (d : SecularProbationAndDeparture) (h : CandidateFormationByCanon722p2 d) :
    d.candidateFormsForEvangelicalCounsels ∧ d.candidatePreparedForWholeLifeAsApostolate ∧
      d.evangelizationFormFitsPurposeSpiritCharacter := h

theorem canon722p3_constitutions_set_probation_with_two_year_minimum
    (d : SecularProbationAndDeparture) (h : ProbationDurationByCanon722p3 d) :
    d.constitutionsDefineInitialProbationMode ∧ d.constitutionsDefineInitialProbationDuration ∧
      d.initialProbationAtLeastTwoYears := h

theorem canon723p4_definitive_incorporation_equates_only_constitutional_effects
    (d : SecularProbationAndDeparture) (h : DefinitiveIncorporationEffectsByCanon723p4 d)
    (definitive : d.definitiveIncorporation) (specified : d.constitutionSpecifiesLegalEffect) :
    d.specifiedLegalEffectEquivalentToPerpetual := h ⟨definitive, specified⟩

theorem canon724p1_formation_continues_after_first_sacred_bonds
    (d : SecularProbationAndDeparture) (h : ContinuingSecularFormationByCanon724p1 d)
    (bonds : d.firstSacredBondsAssumed) : d.formationContinuesAfterFirstBonds := h bonds

theorem canon724p2_institute_moderators_provide_integral_continuing_formation
    (d : SecularProbationAndDeparture) (h : IntegralSecularFormationByCanon724p2 d) :
    d.formationIncludesDivineAndHumanSciences ∧ d.moderatorsAttendToContinuedSpiritualFormation := h

theorem canon725_associated_faithful_share_institute_spirit_and_mission
    (d : SecularProbationAndDeparture) (h : SecularInstituteAssociationByCanon725 d) :
    d.associateFaithfulBoundAsConstitutionsProvide ∧ d.associatesSeekPerfectionInInstituteSpirit ∧
      d.associatesParticipateInInstituteMission := h

theorem canon726p1_expired_temporary_incorporation_allows_departure_or_cause_based_exclusion
    (d : SecularProbationAndDeparture) (h : EndTemporaryIncorporationByCanon726p1 d)
    (expired : d.temporaryIncorporationPeriodExpired) :
    d.memberFreelyLeavesAtExpiry ∨
      (d.majorModeratorExcludesFromRenewal ∧ d.councilHeardBeforeExclusion ∧ d.justCauseForExclusion) := h expired

theorem canon726p2_departure_indult_requires_free_request_grave_cause_and_council_consent
    (d : SecularProbationAndDeparture) (h : TemporaryDepartureIndultByCanon726p2 d)
    (petition : d.temporaryMemberFreelyPetitionsDeparture) (cause : d.graveCauseForDeparture) :
    d.supremeModeratorGrantsDepartureIndult ∧ d.councilConsentsToDepartureIndult := h ⟨petition, cause⟩

theorem canon727p1_pontifical_institute_departure_route_is_reserved_through_moderator
    (d : SecularProbationAndDeparture) (h : PerpetualSecularDepartureByCanon727p1 d)
    (wishesToDepart : d.perpetuallyIncorporatedMemberWishesToDepart)
    (pontifical : d.instituteOfPontificalRight) :
    d.apostolicSeeDepartureIndultSoughtThroughSupremeModerator := h ⟨wishesToDepart, pontifical⟩

theorem canon727p1_nonpontifical_departure_authority_follows_constitutions
    (d : SecularProbationAndDeparture) (h : NonPontificalDepartureRouteByCanon727p1 d)
    (wishesToDepart : d.perpetuallyIncorporatedMemberWishesToDepart)
    (nonPontifical : d.nonPontificalInstitute) :
    d.diocesanBishopAuthorityDefinedByConstitutions := h ⟨wishesToDepart, nonPontifical⟩

theorem canon727p2_institute_incardinated_cleric_observes_canon693
    (d : SecularProbationAndDeparture) (h : ClericalDepartureCrossReferenceByCanon727p2 d)
    (cleric : d.instituteIncardinatedCleric) : d.canon693ProcedureObserved := h cleric

theorem canon728_legitimate_departure_indult_ends_incorporation_rights_and_obligations
    (d : SecularProbationAndDeparture) (h : LegitimateDepartureEffectsByCanon728 d)
    (indult : d.legitimateDepartureIndultGranted) :
    d.bondsAndIncorporationRightsObligationsCease := h indult

theorem canon730_transfer_between_forms_requires_see_permission_and_obedience_to_mandates
    (d : SecularProbationAndDeparture) (h : SecularTransferByCanon730 d)
    (betweenForms : d.transferBetweenDifferentFormsOfLife) :
    d.apostolicSeeTransferPermission ∧ d.apostolicSeeMandatesObserved :=
  h.2 betweenForms

/-! Society clauses 731-745 preserve the society's own proper law while
separating common-life status, clerical obligations, internal governance,
ecclesiastical oversight, goods, departure, transfer, and exclaustration. -/
structure SocietyMemberAndGovernance where
  societyWithCounselBond : Prop
  memberAssumesEvangelicalCounselsByConstitutionalBond : Prop
  norms578to597and606Apply : Prop
  societyNaturePreserved : Prop
  norms598to602Apply : Prop
  societyBelongsToCanon731p2Class : Prop
  houseErectionConsent : Prop
  oratoryRight : Prop
  eucharistCelebratedAndReservedThere : Prop
  governanceByConstitutions : Prop
  governanceRespectsCanons617to633 : Prop
  properLawDeterminesAdmissionProbationIncorporationFormation : Prop
  admissionConditions642to645Observed : Prop
  properLawDefinesProbationAndFormation : Prop
  doctrinalSpiritualApostolicFormation : Prop
  formationAdaptedToSocietyNatureAndMission : Prop
  memberRecognizesVocationAndPreparesForMission : Prop
  clericInSociety : Prop
  secularClericStudyAndOrdersNormsObserved : Prop
  incorporationDefinesMemberRightsAndObligations : Prop
  societyCaresForMemberVocation : Prop
  societyMemberCleric : Prop
  commonClericalObligationsApply : Prop
  exceptionEvidentFromNatureOrContext : Prop
  internalMatter : Prop
  memberSubjectToProperModerator : Prop
  publicWorshipOrPastoralOrApostolicMatter : Prop
  memberSubjectToDiocesanBishop : Prop
  memberIncardinatedInDiocese : Prop
  constitutionsOrAgreementDefineBishopRelation : Prop
  memberLivesInHouseOrLegitimateCommunity : Prop
  observesCommonLife : Prop
  absenceGovernedByProperLaw : Prop
  societyJuridicPerson : Prop
  partsAndHousesJuridicPersonsUnlessException : Prop
  constitutionsProvidePersonalityException : Prop
  memberAdministersOwnGoodsUnderProperLaw : Prop
  societyAcquiresMemberGoodsGivenOnItsBehalf : Prop
  memberNotDefinitivelyIncorporated : Prop
  departureOrDismissalGovernedByConstitutions : Prop
  definitivelyIncorporated : Prop
  departureIndultGranted : Prop
  supremeModeratorGrantsIndultWithCouncilConsent : Prop
  departureReservedToHolySee : Prop
  apostolicSeeDepartureIndultGranted : Prop
  canon693PreservedForIncardinatedCleric : Prop
  incorporationRightsAndObligationsCease : Prop
  transferToAnotherSociety : Prop
  supremeModeratorWithCouncilGrantsTransferPermission : Prop
  societyRightsAndObligationsSuspendedDuringTransfer : Prop
  rightToReturnBeforeDefinitiveIncorporation : Prop
  transferBetweenSocietyAndInstitute : Prop
  apostolicSeeTransferPermissionRequired : Prop
  apostolicSeeTransferMandatesObserved : Prop
  outOfSocietyIndultGranted : Prop
  moderatorCouncilConsent : Prop
  outOfSocietyDurationAtMostThreeYears : Prop
  irreconcilableRightsAndObligationsSuspended : Prop
  memberRemainsUnderModeratorCare : Prop
  clericMember : Prop
  placeOrdinaryConsentsToResidence : Prop
  clericRemainsUnderPlaceOrdinaryCare : Prop

def SocietyCounselBondByCanon731p2 (s : SocietyMemberAndGovernance) : Prop :=
  (s.societyWithCounselBond ∧ s.societyBelongsToCanon731p2Class) →
    s.memberAssumesEvangelicalCounselsByConstitutionalBond

def ConsecratedLifeNormsByCanon732 (s : SocietyMemberAndGovernance) : Prop :=
  s.norms578to597and606Apply ∧ s.societyNaturePreserved ∧
    (s.societyBelongsToCanon731p2Class → s.norms598to602Apply)

def SocietyOratoryRightByCanon733p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.houseErectionConsent → (s.oratoryRight ∧ s.eucharistCelebratedAndReservedThere)

def SocietyGovernanceByCanon734 (s : SocietyMemberAndGovernance) : Prop :=
  s.governanceByConstitutions ∧ s.governanceRespectsCanons617to633

def SocietyAdmissionAndFormationByCanon735p1 (s : SocietyMemberAndGovernance) : Prop :=
  s.properLawDeterminesAdmissionProbationIncorporationFormation

def SocietyAdmissionConditionsByCanon735p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.admissionConditions642to645Observed

def SocietyFormationProgramByCanon735p3 (s : SocietyMemberAndGovernance) : Prop :=
  s.properLawDefinesProbationAndFormation ∧ s.doctrinalSpiritualApostolicFormation ∧
    s.formationAdaptedToSocietyNatureAndMission ∧ s.memberRecognizesVocationAndPreparesForMission

def SocietyClericStudyByCanon736p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.clericInSociety → s.secularClericStudyAndOrdersNormsObserved

def SocietyIncorporationByCanon737 (s : SocietyMemberAndGovernance) : Prop :=
  s.incorporationDefinesMemberRightsAndObligations ∧ s.societyCaresForMemberVocation

def CommonClericalObligationsByCanon739 (s : SocietyMemberAndGovernance) : Prop :=
  (s.societyMemberCleric ∧ ¬ s.exceptionEvidentFromNatureOrContext) → s.commonClericalObligationsApply

def SocietyInternalAuthorityByCanon738p1 (s : SocietyMemberAndGovernance) : Prop :=
  s.internalMatter → s.memberSubjectToProperModerator

def SocietyExternalAuthorityByCanon738p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.publicWorshipOrPastoralOrApostolicMatter → s.memberSubjectToDiocesanBishop

def DiocesanIncardinateRelationByCanon738p3 (s : SocietyMemberAndGovernance) : Prop :=
  s.memberIncardinatedInDiocese → s.constitutionsOrAgreementDefineBishopRelation

def SocietyResidenceByCanon740 (s : SocietyMemberAndGovernance) : Prop :=
  s.memberLivesInHouseOrLegitimateCommunity ∧ s.observesCommonLife ∧ s.absenceGovernedByProperLaw

def SocietyJuridicPersonGoodsByCanon741p1 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyJuridicPerson ∧
    (¬ s.constitutionsProvidePersonalityException → s.partsAndHousesJuridicPersonsUnlessException)

def SocietyMemberGoodsByCanon741p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.memberAdministersOwnGoodsUnderProperLaw ∧ s.societyAcquiresMemberGoodsGivenOnItsBehalf

def SocietyDepartureByCanon742 (s : SocietyMemberAndGovernance) : Prop :=
  s.memberNotDefinitivelyIncorporated → s.departureOrDismissalGovernedByConstitutions

def SocietyDefinitiveDepartureByCanon743 (s : SocietyMemberAndGovernance) : Prop :=
  (s.definitivelyIncorporated ∧ s.departureIndultGranted) →
    ((s.departureReservedToHolySee → s.apostolicSeeDepartureIndultGranted) ∧
      (¬ s.departureReservedToHolySee → s.supremeModeratorGrantsIndultWithCouncilConsent) ∧
      s.canon693PreservedForIncardinatedCleric ∧ s.incorporationRightsAndObligationsCease)

def SocietyTransferByCanon744p1 (s : SocietyMemberAndGovernance) : Prop :=
  (s.definitivelyIncorporated ∧ s.transferToAnotherSociety) →
    (s.supremeModeratorWithCouncilGrantsTransferPermission ∧
      s.societyRightsAndObligationsSuspendedDuringTransfer ∧ s.rightToReturnBeforeDefinitiveIncorporation)

def SocietyTransferByCanon744p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.transferBetweenSocietyAndInstitute →
    (s.apostolicSeeTransferPermissionRequired ∧ s.apostolicSeeTransferMandatesObserved)

def SocietyExclaustrationByCanon745 (s : SocietyMemberAndGovernance) : Prop :=
  (s.definitivelyIncorporated ∧ s.outOfSocietyIndultGranted ∧ s.moderatorCouncilConsent) →
    (s.outOfSocietyDurationAtMostThreeYears ∧ s.irreconcilableRightsAndObligationsSuspended ∧
      s.memberRemainsUnderModeratorCare ∧
      (s.clericMember → s.placeOrdinaryConsentsToResidence ∧ s.clericRemainsUnderPlaceOrdinaryCare))

/- Canon 746 refers to each of cc.694–704 for a definitively incorporated
society member. The choice of an appropriate adaptation is a separate
interpretive input; observance is a separate factual input. In particular,
a dismissal ground does not itself establish defense or recourse. -/
inductive Canon746ReferencedNorm where
  | c694GroundAndDeclaration | c695MandatoryGroundAndProof | c696OtherGround
  | c697Warnings | c698Defense | c699CompetentDecision | c700NoticeAndRecourse
  | c701DismissalEffects | c702Equity | c703UrgentRemoval | c704Report
  deriving DecidableEq

inductive Canon746Treatment where
  | retain | adapt
  deriving DecidableEq

structure Canon746Adaptation where
  treatment : Canon746ReferencedNorm → Canon746Treatment
  originalNormObserved : Canon746ReferencedNorm → Prop
  adaptedNormObserved : Canon746ReferencedNorm → Prop

def Canon746RequirementAt (a : Canon746Adaptation)
    (norm : Canon746ReferencedNorm) : Prop :=
  match a.treatment norm with
  | .retain => a.originalNormObserved norm
  | .adapt => a.adaptedNormObserved norm

def SocietyDismissalByCanon746 (s : SocietyMemberAndGovernance)
    (a : Canon746Adaptation) : Prop :=
  s.definitivelyIncorporated → ∀ norm : Canon746ReferencedNorm,
    Canon746RequirementAt a norm

theorem canon746_retained_defense_requires_observed_defense
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (definitive : s.definitivelyIncorporated)
    (retained : a.treatment .c698Defense = .retain) :
    a.originalNormObserved .c698Defense := by
  simpa [Canon746RequirementAt, retained] using rule definitive .c698Defense

theorem canon746_adapted_recoursal_route_requires_observance
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (definitive : s.definitivelyIncorporated)
    (adapted : a.treatment .c700NoticeAndRecourse = .adapt) :
    a.adaptedNormObserved .c700NoticeAndRecourse := by
  simpa [Canon746RequirementAt, adapted] using rule definitive .c700NoticeAndRecourse

theorem canon746_missing_retained_defense_blocks_compliant_dismissal
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (definitive : s.definitivelyIncorporated)
    (retained : a.treatment .c698Defense = .retain)
    (noDefense : ¬ a.originalNormObserved .c698Defense) :
    ¬ SocietyDismissalByCanon746 s a := by
  intro rule
  exact noDefense (canon746_retained_defense_requires_observed_defense
    s a rule definitive retained)

theorem canon746_all_referenced_norms_have_conditional_observance
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (definitive : s.definitivelyIncorporated)
    (norm : Canon746ReferencedNorm) :
    Canon746RequirementAt a norm := rule definitive norm

theorem canon731p2_society_counsels_are_assumed_by_constitutional_bond
    (s : SocietyMemberAndGovernance) (h : SocietyCounselBondByCanon731p2 s)
    (counselSociety : s.societyWithCounselBond) (societyClass : s.societyBelongsToCanon731p2Class) :
    s.memberAssumesEvangelicalCounselsByConstitutionalBond := h ⟨counselSociety, societyClass⟩

theorem canon732_consecrated_life_norms_preserve_society_nature
    (s : SocietyMemberAndGovernance) (h : ConsecratedLifeNormsByCanon732 s) :
    s.norms578to597and606Apply ∧ s.societyNaturePreserved ∧
      (s.societyBelongsToCanon731p2Class → s.norms598to602Apply) := h

theorem canon733p2_house_consent_entails_oratory_and_eucharistic_use
    (s : SocietyMemberAndGovernance) (h : SocietyOratoryRightByCanon733p2 s)
    (consent : s.houseErectionConsent) : s.oratoryRight ∧ s.eucharistCelebratedAndReservedThere := h consent

theorem canon734_society_constitutions_set_governance_under_applicable_norms
    (s : SocietyMemberAndGovernance) (h : SocietyGovernanceByCanon734 s) :
    s.governanceByConstitutions ∧ s.governanceRespectsCanons617to633 := h

theorem canon735p1_proper_law_sets_admission_probation_incorporation_and_formation
    (s : SocietyMemberAndGovernance) (h : SocietyAdmissionAndFormationByCanon735p1 s) :
    s.properLawDeterminesAdmissionProbationIncorporationFormation := h

theorem canon735p2_society_admission_observes_canon642_to_645_conditions
    (s : SocietyMemberAndGovernance) (h : SocietyAdmissionConditionsByCanon735p2 s) :
    s.admissionConditions642to645Observed := h

theorem canon735p3_formation_tracks_society_purpose_and_prepares_for_mission
    (s : SocietyMemberAndGovernance) (h : SocietyFormationProgramByCanon735p3 s) :
    s.properLawDefinesProbationAndFormation ∧ s.doctrinalSpiritualApostolicFormation ∧
      s.formationAdaptedToSocietyNatureAndMission ∧ s.memberRecognizesVocationAndPreparesForMission := h

theorem canon736p2_secular_cleric_studies_and_orders_norms_apply
    (s : SocietyMemberAndGovernance) (h : SocietyClericStudyByCanon736p2 s)
    (cleric : s.clericInSociety) : s.secularClericStudyAndOrdersNormsObserved := h cleric

theorem canon737_incorporation_assigns_member_rights_and_society_care
    (s : SocietyMemberAndGovernance) (h : SocietyIncorporationByCanon737 s) :
    s.incorporationDefinesMemberRightsAndObligations ∧ s.societyCaresForMemberVocation := h

theorem canon739_common_clerical_obligations_apply_unless_contextual_exception
    (s : SocietyMemberAndGovernance) (h : CommonClericalObligationsByCanon739 s)
    (cleric : s.societyMemberCleric) (noException : ¬ s.exceptionEvidentFromNatureOrContext) :
    s.commonClericalObligationsApply := h ⟨cleric, noException⟩

theorem canon738p1_internal_society_matters_follow_proper_moderator
    (s : SocietyMemberAndGovernance) (h : SocietyInternalAuthorityByCanon738p1 s)
    (internal : s.internalMatter) : s.memberSubjectToProperModerator := h internal

theorem canon738p2_public_worship_and_apostolic_work_follow_diocesan_bishop
    (s : SocietyMemberAndGovernance) (h : SocietyExternalAuthorityByCanon738p2 s)
    (external : s.publicWorshipOrPastoralOrApostolicMatter) : s.memberSubjectToDiocesanBishop := h external

theorem canon738p3_diocesan_incardination_relation_is_defined_by_proper_instrument
    (s : SocietyMemberAndGovernance) (h : DiocesanIncardinateRelationByCanon738p3 s)
    (incardinated : s.memberIncardinatedInDiocese) : s.constitutionsOrAgreementDefineBishopRelation := h incardinated

theorem canon740_members_observe_properly_governed_common_residence
    (s : SocietyMemberAndGovernance) (h : SocietyResidenceByCanon740 s) :
    s.memberLivesInHouseOrLegitimateCommunity ∧ s.observesCommonLife ∧ s.absenceGovernedByProperLaw := h

theorem canon741p1_society_is_juridic_person_and_parts_follow_constitutional_exception
    (s : SocietyMemberAndGovernance) (h : SocietyJuridicPersonGoodsByCanon741p1 s) :
    s.societyJuridicPerson ∧
      (¬ s.constitutionsProvidePersonalityException → s.partsAndHousesJuridicPersonsUnlessException) := h

theorem canon741p2_goods_received_on_society_behalf_accrue_to_society
    (s : SocietyMemberAndGovernance) (h : SocietyMemberGoodsByCanon741p2 s) :
    s.memberAdministersOwnGoodsUnderProperLaw ∧ s.societyAcquiresMemberGoodsGivenOnItsBehalf := h

theorem canon742_departure_and_dismissal_of_nondefinitive_member_follow_constitutions
    (s : SocietyMemberAndGovernance) (h : SocietyDepartureByCanon742 s)
    (member : s.memberNotDefinitivelyIncorporated) : s.departureOrDismissalGovernedByConstitutions := h member

theorem canon743_departure_indult_ends_incorporation_effects_with_clerical_reservation
    (s : SocietyMemberAndGovernance) (h : SocietyDefinitiveDepartureByCanon743 s)
    (definitive : s.definitivelyIncorporated) (indult : s.departureIndultGranted) :
    (s.departureReservedToHolySee → s.apostolicSeeDepartureIndultGranted) ∧
      (¬ s.departureReservedToHolySee → s.supremeModeratorGrantsIndultWithCouncilConsent) ∧
      s.canon693PreservedForIncardinatedCleric ∧ s.incorporationRightsAndObligationsCease :=
  let result := h ⟨definitive, indult⟩
  ⟨result.1, result.2.1, result.2.2.1, result.2.2.2⟩

theorem canon744p1_transfer_suspends_society_rights_but_preserves_return_route
    (s : SocietyMemberAndGovernance) (h : SocietyTransferByCanon744p1 s)
    (definitive : s.definitivelyIncorporated) (transfer : s.transferToAnotherSociety) :
    s.supremeModeratorWithCouncilGrantsTransferPermission ∧
      s.societyRightsAndObligationsSuspendedDuringTransfer ∧ s.rightToReturnBeforeDefinitiveIncorporation :=
  h ⟨definitive, transfer⟩

theorem canon744p2_cross_form_society_transfer_requires_see_permission_and_mandates
    (s : SocietyMemberAndGovernance) (h : SocietyTransferByCanon744p2 s)
    (transfer : s.transferBetweenSocietyAndInstitute) :
    s.apostolicSeeTransferPermissionRequired ∧ s.apostolicSeeTransferMandatesObserved := h transfer

theorem canon745_out_of_society_indult_limits_duration_and_preserves_care
    (s : SocietyMemberAndGovernance) (h : SocietyExclaustrationByCanon745 s)
    (definitive : s.definitivelyIncorporated) (indult : s.outOfSocietyIndultGranted)
    (consent : s.moderatorCouncilConsent) :
    s.outOfSocietyDurationAtMostThreeYears ∧ s.irreconcilableRightsAndObligationsSuspended ∧
      s.memberRemainsUnderModeratorCare ∧
      (s.clericMember → s.placeOrdinaryConsentsToResidence ∧ s.clericRemainsUnderPlaceOrdinaryCare) :=
  h ⟨definitive, indult, consent⟩

end CanonLaw.Stage4.SecularInstitutesAndSocieties
