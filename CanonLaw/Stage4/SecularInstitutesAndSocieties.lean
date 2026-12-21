import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.ReligiousFormationAndProfession
import CanonLaw.Stage4.ReligiousSeparation
import CanonLaw.Stage4.ReligiousDismissal
import CanonLaw.Stage4.ReligiousGovernanceAndTransfer
import CanonLaw.Stage4.JuridicPersons

/-! Book II, cc.710-730 and 731-746. Secular institutes preserve members'
canonical condition while consecrating them in the world; societies of
apostolic life have their own incorporation and governance without importing
religious vows as a defining condition. -/
namespace CanonLaw.Stage4.SecularInstitutesAndSocieties

inductive CanonicalLayClericalCondition
  | lay
  | clerical
  deriving DecidableEq

structure SecularInstituteMember where
  consecratedBySacredBond : Prop
  membersInstituteIsInstituteOfConsecratedLife : Prop
  memberIsChristianFaithful : Prop
  livesInWorld : Prop
  canonicalConditionBeforeConsecration : CanonicalLayClericalCondition
  canonicalConditionResultingFromConsecrationAlone : CanonicalLayClericalCondition
  prescriptsForInstitutesOfConsecratedLifeObserved : Prop
  layMember : Prop
  clericalMember : Prop
  evangelizesFromWorld : Prop
  strivesForPerfectionOfCharity : Prop
  seeksToContributeToSanctificationOfWorldEspeciallyFromWithin : Prop
  expressesOwnConsecrationInApostolicActivity : Prop
  exercisesOwnConsecrationInApostolicActivity : Prop
  strivesLikeLeavenToImbueAllThingsWithGospelSpirit : Prop
  strivesForStrengtheningOfBodyOfChrist : Prop
  strivesForGrowthOfBodyOfChrist : Prop
  properConstitutionsObserved : Prop
  clericIncardinatedInDiocese : Prop
  diocesanIncardinatedMemberSubjectToOwnDiocesanBishop : Prop
  mattersRegardingConsecratedLifeInOwnInstitutePreserved : Prop
  clericIncardinatedInInstitute : Prop
  incardinationInInstituteByApostolicSeeGrantUnderCanon266p3 : Prop
  clericAssignedToProperInstituteWorks : Prop
  clericAssignedToInstituteGovernance : Prop
  clericSubjectToBishopLikeReligious : Prop
  definitivelyIncorporatedInInstituteAtDesignation : Prop
  designatedAsSupremeModerator : Prop
  activeParticipationInInstitute : Prop
  participationInInstituteAccordingToProperLaw : Prop
  secularDepartureIndultGranted : Prop
  incorporatedInSecularInstitute : Prop
  secularBondsAndRightsCease : Prop

def SecularInstituteByCanon710 (m : SecularInstituteMember) : Prop :=
  m.incorporatedInSecularInstitute →
    m.membersInstituteIsInstituteOfConsecratedLife ∧ m.memberIsChristianFaithful ∧
    m.livesInWorld ∧ m.strivesForPerfectionOfCharity ∧
    m.seeksToContributeToSanctificationOfWorldEspeciallyFromWithin

def CanonicalConditionByCanon711 (m : SecularInstituteMember) : Prop :=
  m.incorporatedInSecularInstitute ∧ m.consecratedBySacredBond →
    m.canonicalConditionResultingFromConsecrationAlone = m.canonicalConditionBeforeConsecration ∧
    m.prescriptsForInstitutesOfConsecratedLifeObserved

def SecularApostolateByCanon713 (m : SecularInstituteMember) : Prop :=
  m.incorporatedInSecularInstitute →
    m.expressesOwnConsecrationInApostolicActivity ∧ m.exercisesOwnConsecrationInApostolicActivity ∧
    m.strivesLikeLeavenToImbueAllThingsWithGospelSpirit ∧
    m.strivesForStrengtheningOfBodyOfChrist ∧ m.strivesForGrowthOfBodyOfChrist

def SecularLifeByCanon714 (m : SecularInstituteMember) : Prop :=
  m.livesInWorld ∧ m.properConstitutionsObserved

def ClericalMemberAttachmentByCanon715p1 (m : SecularInstituteMember) : Prop :=
  m.clericalMember ∧ m.clericIncardinatedInDiocese →
    m.diocesanIncardinatedMemberSubjectToOwnDiocesanBishop ∧
    m.mattersRegardingConsecratedLifeInOwnInstitutePreserved

def InstituteIncardinationRouteByCanon715p2 (m : SecularInstituteMember) : Prop :=
  m.clericalMember ∧ m.clericIncardinatedInInstitute ∧
    m.incardinationInInstituteByApostolicSeeGrantUnderCanon266p3

def SecularModeratorEligibilityByCanon717p2 (m : SecularInstituteMember) : Prop :=
  m.designatedAsSupremeModerator → m.definitivelyIncorporatedInInstituteAtDesignation

def SecularMemberParticipationByCanon716p1 (m : SecularInstituteMember) : Prop :=
  m.incorporatedInSecularInstitute →
    m.activeParticipationInInstitute ∧ m.participationInInstituteAccordingToProperLaw

structure SecularMemberCommunion (Member : Type) where
  membersOfSameSecularInstitute : Member → Member → Prop
  preserveCommunionWithOneAnother : Member → Member → Prop
  solicitouslyCareForUnityOfSpirit : Member → Member → Prop
  solicitouslyCareForGenuineFraternity : Member → Member → Prop

def SecularMemberCommunionByCanon716p2 {Member : Type} (s : SecularMemberCommunion Member) : Prop :=
  ∀ first second, s.membersOfSameSecularInstitute first second →
    s.preserveCommunionWithOneAnother first second ∧
    s.solicitouslyCareForUnityOfSpirit first second ∧
    s.solicitouslyCareForGenuineFraternity first second

def SecularDepartureEffectsByCanon728 (m : SecularInstituteMember) : Prop :=
  (m.secularDepartureIndultGranted ∧ m.incorporatedInSecularInstitute) → m.secularBondsAndRightsCease

theorem canon711_consecration_alone_preserves_lay_or_clerical_condition
    (m : SecularInstituteMember) (h : CanonicalConditionByCanon711 m)
    (member : m.incorporatedInSecularInstitute) (consecrated : m.consecratedBySacredBond) :
    m.canonicalConditionResultingFromConsecrationAlone = m.canonicalConditionBeforeConsecration ∧
    m.prescriptsForInstitutesOfConsecratedLifeObserved := h ⟨member, consecrated⟩

theorem canon715p1_diocesan_incardinated_clerical_member_subject_to_bishop_with_reservation
    (m : SecularInstituteMember) (h : ClericalMemberAttachmentByCanon715p1 m)
    (cleric : m.clericalMember) (incardinated : m.clericIncardinatedInDiocese) :
    m.diocesanIncardinatedMemberSubjectToOwnDiocesanBishop ∧
    m.mattersRegardingConsecratedLifeInOwnInstitutePreserved := h ⟨cleric, incardinated⟩

theorem canon717p2_designation_as_supreme_moderator_requires_definitive_incorporation
    (m : SecularInstituteMember) (h : SecularModeratorEligibilityByCanon717p2 m)
    (designation : m.designatedAsSupremeModerator) : m.definitivelyIncorporatedInInstituteAtDesignation := h designation

structure SecularInstituteFormation where
  candidateCompletedAgeYears : Nat
  currentlyBoundBySacredBondInConsecratedLifeInstitute : Prop
  incorporatedInSocietyOfApostolicLife : Prop
  continuingMarriage : Prop
  candidateHasMaturityNecessaryToLeadProperInstituteLifeRightly : Prop
  candidateActuallyReceivedToInitialProbation : Prop
  validlyAdmittedToProbation : Prop
  initialProbationTimeElapsed : Prop
  candidateJudgedSuitableAfterProbation : Prop
  candidateAssumesChastityCounselStrengthenedBySacredBond : Prop
  candidateAssumesPovertyCounselStrengthenedBySacredBond : Prop
  candidateAssumesObedienceCounselStrengthenedBySacredBond : Prop
  candidateDepartsFromInstituteAfterProbation : Prop
  firstIncorporationOccurs : Prop
  firstIncorporationIsTemporary : Prop
  firstIncorporationTermAccordingToConstitutions : Prop
  firstIncorporationTermFullYears : Nat
  firstTemporaryIncorporationPeriodElapsed : Prop
  memberJudgedSuitableAfterTemporaryIncorporation : Prop
  admittedToPerpetualIncorporation : Prop
  admittedToDefinitiveIncorporation : Prop
  definitiveIncorporationUsesTemporaryBonds : Prop
  definitiveIncorporationTemporaryBondsAlwaysToBeRenewed : Prop

/-- Canon 97 paragraph 1 defines majority at eighteen completed years. -/
def SecularInstituteFormation.candidateOfAgeOfMajority (f : SecularInstituteFormation) : Prop :=
  18 ≤ f.candidateCompletedAgeYears

def InvalidInitialProbationByCanon721p1 (f : SecularInstituteFormation) : Prop :=
  (¬ f.candidateOfAgeOfMajority ∨ (f.currentlyBoundBySacredBondInConsecratedLifeInstitute ∨ f.incorporatedInSocietyOfApostolicLife) ∨ f.continuingMarriage) →
    ¬ f.validlyAdmittedToProbation

def ProbationMaturityByCanon721p3 (f : SecularInstituteFormation) : Prop :=
  f.candidateActuallyReceivedToInitialProbation → f.candidateHasMaturityNecessaryToLeadProperInstituteLifeRightly

theorem canon721p3_initial_probation_requires_necessary_maturity
    (f : SecularInstituteFormation) (h : ProbationMaturityByCanon721p3 f)
    (received : f.candidateActuallyReceivedToInitialProbation) :
    f.candidateHasMaturityNecessaryToLeadProperInstituteLifeRightly := h received

def FirstIncorporationByCanon723p1 (f : SecularInstituteFormation) : Prop :=
  f.initialProbationTimeElapsed ∧ f.candidateJudgedSuitableAfterProbation →
    (f.candidateAssumesChastityCounselStrengthenedBySacredBond ∧
      f.candidateAssumesPovertyCounselStrengthenedBySacredBond ∧
      f.candidateAssumesObedienceCounselStrengthenedBySacredBond) ∨
    f.candidateDepartsFromInstituteAfterProbation

def SecularInstituteFormation.temporaryIncorporationAtLeastFiveYears (f : SecularInstituteFormation) : Prop :=
  5 ≤ f.firstIncorporationTermFullYears

def MinimumTemporaryIncorporationByCanon723p2 (f : SecularInstituteFormation) : Prop :=
  f.firstIncorporationOccurs → f.firstIncorporationIsTemporary ∧
    f.firstIncorporationTermAccordingToConstitutions ∧ f.temporaryIncorporationAtLeastFiveYears

def FurtherIncorporationByCanon723p3 (f : SecularInstituteFormation) : Prop :=
  (f.firstTemporaryIncorporationPeriodElapsed ∧ f.memberJudgedSuitableAfterTemporaryIncorporation →
    f.admittedToPerpetualIncorporation ∨ f.admittedToDefinitiveIncorporation) ∧
  (f.admittedToDefinitiveIncorporation → f.definitiveIncorporationUsesTemporaryBonds ∧
    f.definitiveIncorporationTemporaryBondsAlwaysToBeRenewed)

theorem initial_probation_impediments_preclude_valid_admission
    (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (impediment : ¬ f.candidateOfAgeOfMajority ∨ (f.currentlyBoundBySacredBondInConsecratedLifeInstitute ∨ f.incorporatedInSocietyOfApostolicLife) ∨ f.continuingMarriage) :
    ¬ f.validlyAdmittedToProbation := h impediment

theorem canon721p1i1_candidate_below_legal_majority_not_validly_admitted
    (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (belowMajority : ¬ f.candidateOfAgeOfMajority) : ¬ f.validlyAdmittedToProbation :=
  h (Or.inl belowMajority)

theorem canon721p1i2_sacred_bond_or_society_incorporation_precludes_valid_admission
    (f : SecularInstituteFormation) (h : InvalidInitialProbationByCanon721p1 f)
    (bond : f.currentlyBoundBySacredBondInConsecratedLifeInstitute ∨ f.incorporatedInSocietyOfApostolicLife) :
    ¬ f.validlyAdmittedToProbation := h (Or.inr (Or.inl bond))

theorem canon723p1_suitable_candidate_after_elapsed_probation_assumes_counsels_or_departs
    (f : SecularInstituteFormation) (h : FirstIncorporationByCanon723p1 f)
    (elapsed : f.initialProbationTimeElapsed) (suitable : f.candidateJudgedSuitableAfterProbation) :
    (f.candidateAssumesChastityCounselStrengthenedBySacredBond ∧
      f.candidateAssumesPovertyCounselStrengthenedBySacredBond ∧
      f.candidateAssumesObedienceCounselStrengthenedBySacredBond) ∨
    f.candidateDepartsFromInstituteAfterProbation :=
  h ⟨elapsed, suitable⟩

theorem temporary_incorporation_in_secular_institute_has_five_year_minimum
    (f : SecularInstituteFormation) (h : MinimumTemporaryIncorporationByCanon723p2 f)
    (first : f.firstIncorporationOccurs) : f.firstIncorporationIsTemporary ∧
    f.firstIncorporationTermAccordingToConstitutions ∧ f.temporaryIncorporationAtLeastFiveYears := h first

structure SocietyOfApostolicLife where
  societyResemblesInstitutesOfConsecratedLife : Prop
  pursuesApostolicPurposeProperToSociety : Prop
  fraternalLifeInCommonAccordingToSocietysProperWay : Prop
  strivesForPerfectionOfCharityThroughObservanceOfConstitutions : Prop
  withoutReligiousVows : Prop
  constitutionsMaySpecifyOtherBond : Prop
  competentSocietyAuthority : Prop
  diocesanBishopPriorWrittenConsent : Prop
  houseErected : Prop
  localCommunityEstablished : Prop
  suppressionOfHouseOrLocalCommunityUnderConsideration : Prop
  diocesanBishopConsultedAboutSuppression : Prop
  societysProperLawDeterminesAdmission : Prop
  societysProperLawDeterminesProbation : Prop
  societysProperLawDeterminesIncorporation : Prop
  societysProperLawDeterminesFormation : Prop
  clericalSociety : Prop
  memberIsClericOfThisSociety : Prop
  clericIncardinatedInSociety : Prop
  constitutionsProvideOtherwiseForThisClericsIncardination : Prop
  memberBelongsToThisSociety : Prop
  matterConcernsInternalLife : Prop
  matterConcernsSocietyDiscipline : Prop
  memberSubjectToProperModeratorAccordingToConstitutions : Prop
  matterConcernsPublicWorship : Prop
  matterConcernsCareOfSouls : Prop
  matterConcernsOtherApostolicWorks : Prop
  memberSubjectToDiocesanBishopInThisMatter : Prop
  authorityReferenceCanonConsidered : Nat → Prop
  memberIncardinatedInDiocese : Prop
  constitutionsDefineMemberRelationWithOwnBishop : Prop
  particularAgreementDefinesMemberRelationWithOwnBishop : Prop
  memberResidesInHouse : Prop
  memberResidesInLegitimatelyEstablishedCommunity : Prop
  memberObservesCommonLifeAccordingToProperLaw : Prop
  properLawGovernsAbsencesFromHouseOrCommunity : Prop
  memberAbsentFromHouseOrCommunity : Prop
  memberAbsenceAuthorizedAccordingToProperLaw : Prop
  propertyEntity : Type
  thisSocietyEntity : propertyEntity
  entityIsPartOfThisSociety : propertyEntity → Prop
  entityIsHouseOfThisSociety : propertyEntity → Prop
  constitutionsProvidePersonalityExceptionForEntity : propertyEntity → Prop
  entityIsJuridicPerson : propertyEntity → Prop
  entityCanAcquireTemporalGoods : propertyEntity → Prop
  entityCanPossessTemporalGoods : propertyEntity → Prop
  entityCanAdministerTemporalGoods : propertyEntity → Prop
  entityCanAlienateTemporalGoods : propertyEntity → Prop
  entityGoodsCapacitySubjectToBookV : propertyEntity → Prop
  entityGoodsCapacitySubjectToCanon636 : propertyEntity → Prop
  entityGoodsCapacitySubjectToCanon638 : propertyEntity → Prop
  entityGoodsCapacitySubjectToCanon639 : propertyEntity → Prop
  entityGoodsCapacitySubjectToProperLaw : propertyEntity → Prop
  memberCanAcquireTemporalGoods : Prop
  memberCanPossessTemporalGoods : Prop
  memberCanAdministerTemporalGoods : Prop
  memberCanDisposeOfTemporalGoods : Prop
  memberGoodsCapacitySubjectToProperLaw : Prop
  temporalGood : Type
  goodComesToMemberOnAccountOfSociety : temporalGood → Prop
  goodAcquiredBySociety : temporalGood → Prop

def SocietyCharacterByCanon731 (s : SocietyOfApostolicLife) : Prop :=
  s.societyResemblesInstitutesOfConsecratedLife ∧ s.withoutReligiousVows ∧
    s.pursuesApostolicPurposeProperToSociety ∧ s.fraternalLifeInCommonAccordingToSocietysProperWay ∧
    s.strivesForPerfectionOfCharityThroughObservanceOfConstitutions

def SocietyHouseErectionAuthorizedByCanon733p1 (s : SocietyOfApostolicLife) : Prop :=
  s.competentSocietyAuthority ∧ s.diocesanBishopPriorWrittenConsent

def SocietyHouseByCanon733p1 (s : SocietyOfApostolicLife) : Prop :=
  (s.houseErected ∨ s.localCommunityEstablished → SocietyHouseErectionAuthorizedByCanon733p1 s) ∧
  (s.suppressionOfHouseOrLocalCommunityUnderConsideration → s.diocesanBishopConsultedAboutSuppression)

def SocietyFormationByCanon735p1 (s : SocietyOfApostolicLife) : Prop :=
  s.societysProperLawDeterminesAdmission ∧ s.societysProperLawDeterminesProbation ∧
    s.societysProperLawDeterminesIncorporation ∧ s.societysProperLawDeterminesFormation

def ClericalSocietyIncardinationByCanon736p1 (s : SocietyOfApostolicLife) : Prop :=
  (s.clericalSociety ∧ s.memberIsClericOfThisSociety ∧
    ¬ s.constitutionsProvideOtherwiseForThisClericsIncardination) → s.clericIncardinatedInSociety

def SocietyInternalAuthorityCaseByCanon738p1 (s : SocietyOfApostolicLife) : Prop :=
  s.memberBelongsToThisSociety ∧
    (s.matterConcernsInternalLife ∨ s.matterConcernsSocietyDiscipline) →
    s.memberSubjectToProperModeratorAccordingToConstitutions

def Canon738p2ReferencedNorm (canon : Nat) : Prop :=
  679 ≤ canon ∧ canon ≤ 683

def SocietyExternalAuthorityCaseByCanon738p2 (s : SocietyOfApostolicLife) : Prop :=
  s.memberBelongsToThisSociety ∧
    (s.matterConcernsPublicWorship ∨ s.matterConcernsCareOfSouls ∨ s.matterConcernsOtherApostolicWorks) →
    s.memberSubjectToDiocesanBishopInThisMatter ∧
      (∀ canon, Canon738p2ReferencedNorm canon → s.authorityReferenceCanonConsidered canon)

def SocietyAuthorityByCanon738 (s : SocietyOfApostolicLife) : Prop :=
  SocietyInternalAuthorityCaseByCanon738p1 s ∧ SocietyExternalAuthorityCaseByCanon738p2 s

def SocietyCommonLifeByCanon740 (s : SocietyOfApostolicLife) : Prop :=
  s.memberBelongsToThisSociety →
    (s.memberResidesInHouse ∨ s.memberResidesInLegitimatelyEstablishedCommunity ∨
      (s.memberAbsentFromHouseOrCommunity ∧ s.memberAbsenceAuthorizedAccordingToProperLaw)) ∧
    s.memberObservesCommonLifeAccordingToProperLaw ∧
    s.properLawGovernsAbsencesFromHouseOrCommunity ∧
    (s.memberAbsentFromHouseOrCommunity → s.memberAbsenceAuthorizedAccordingToProperLaw)

def SocietyGoodsCapacityByCanon741p1 (s : SocietyOfApostolicLife) (entity : s.propertyEntity) : Prop :=
  s.entityCanAcquireTemporalGoods entity ∧ s.entityCanPossessTemporalGoods entity ∧
  s.entityCanAdministerTemporalGoods entity ∧ s.entityCanAlienateTemporalGoods entity ∧
  s.entityGoodsCapacitySubjectToBookV entity ∧ s.entityGoodsCapacitySubjectToCanon636 entity ∧
  s.entityGoodsCapacitySubjectToCanon638 entity ∧ s.entityGoodsCapacitySubjectToCanon639 entity ∧
  s.entityGoodsCapacitySubjectToProperLaw entity

def SocietyPersonalityByCanon741p1 (s : SocietyOfApostolicLife) : Prop :=
  s.entityIsJuridicPerson s.thisSocietyEntity ∧
  (∀ entity, (s.entityIsPartOfThisSociety entity ∨ s.entityIsHouseOfThisSociety entity) →
    ¬ s.constitutionsProvidePersonalityExceptionForEntity entity → s.entityIsJuridicPerson entity) ∧
  (∀ entity, (entity = s.thisSocietyEntity ∨ s.entityIsPartOfThisSociety entity ∨
    s.entityIsHouseOfThisSociety entity) → s.entityIsJuridicPerson entity →
    SocietyGoodsCapacityByCanon741p1 s entity)

def SocietyGoodsByCanon741p2 (s : SocietyOfApostolicLife) : Prop :=
  s.memberBelongsToThisSociety →
    s.memberCanAcquireTemporalGoods ∧ s.memberCanPossessTemporalGoods ∧
    s.memberCanAdministerTemporalGoods ∧ s.memberCanDisposeOfTemporalGoods ∧
    s.memberGoodsCapacitySubjectToProperLaw ∧
    (∀ good, s.goodComesToMemberOnAccountOfSociety good → s.goodAcquiredBySociety good)

theorem society_of_apostolic_life_is_not_defined_by_religious_vows
    (s : SocietyOfApostolicLife) (h : SocietyCharacterByCanon731 s) :
    s.societyResemblesInstitutesOfConsecratedLife ∧ s.withoutReligiousVows ∧
      s.pursuesApostolicPurposeProperToSociety ∧ s.fraternalLifeInCommonAccordingToSocietysProperWay ∧
      s.strivesForPerfectionOfCharityThroughObservanceOfConstitutions := h

theorem society_house_requires_written_diocesan_consent
    (s : SocietyOfApostolicLife) (h : SocietyHouseByCanon733p1 s)
    (erectedOrEstablished : s.houseErected ∨ s.localCommunityEstablished) :
    SocietyHouseErectionAuthorizedByCanon733p1 s := h.1 erectedOrEstablished

theorem canon733p1_suppression_consideration_requires_bishop_consultation
    (s : SocietyOfApostolicLife) (h : SocietyHouseByCanon733p1 s)
    (suppression : s.suppressionOfHouseOrLocalCommunityUnderConsideration) :
    s.diocesanBishopConsultedAboutSuppression := h.2 suppression

theorem clerical_society_members_are_incardinated_unless_constitutions_provide_otherwise
    (s : SocietyOfApostolicLife) (h : ClericalSocietyIncardinationByCanon736p1 s)
    (clerical : s.clericalSociety) (memberCleric : s.memberIsClericOfThisSociety)
    (noException : ¬ s.constitutionsProvideOtherwiseForThisClericsIncardination) :
    s.clericIncardinatedInSociety := h ⟨clerical, memberCleric, noException⟩

theorem society_member_has_separate_internal_and_external_authority_lines
    (s : SocietyOfApostolicLife) (h : SocietyAuthorityByCanon738 s) :
    SocietyInternalAuthorityCaseByCanon738p1 s ∧ SocietyExternalAuthorityCaseByCanon738p2 s := h

theorem secular_institute_departure_indult_ends_sacred_bond_effects
    (m : SecularInstituteMember) (h : SecularDepartureEffectsByCanon728 m)
    (indult : m.secularDepartureIndultGranted) (incorporated : m.incorporatedInSecularInstitute) :
    m.secularBondsAndRightsCease := h ⟨indult, incorporated⟩

theorem canon710_secular_institute_is_consecrated_life_seeking_charity_and_sanctification
    (m : SecularInstituteMember) (h : SecularInstituteByCanon710 m)
    (member : m.incorporatedInSecularInstitute) :
    m.membersInstituteIsInstituteOfConsecratedLife ∧ m.memberIsChristianFaithful ∧
    m.livesInWorld ∧ m.strivesForPerfectionOfCharity ∧
    m.seeksToContributeToSanctificationOfWorldEspeciallyFromWithin := h member

theorem canon713p1_secular_consecration_is_expressed_through_gospel_imbued_apostolate
    (m : SecularInstituteMember) (h : SecularApostolateByCanon713 m)
    (member : m.incorporatedInSecularInstitute) :
    m.expressesOwnConsecrationInApostolicActivity ∧ m.exercisesOwnConsecrationInApostolicActivity ∧
    m.strivesLikeLeavenToImbueAllThingsWithGospelSpirit ∧
    m.strivesForStrengtheningOfBodyOfChrist ∧ m.strivesForGrowthOfBodyOfChrist := h member

theorem canon716p1_members_participate_actively_in_life_of_institute_under_proper_law
    (m : SecularInstituteMember) (h : SecularMemberParticipationByCanon716p1 m)
    (member : m.incorporatedInSecularInstitute) :
    m.activeParticipationInInstitute ∧ m.participationInInstituteAccordingToProperLaw := h member

theorem canon716p2_members_of_same_institute_preserve_communion_and_care_for_fraternity
    {Member : Type} (s : SecularMemberCommunion Member) (h : SecularMemberCommunionByCanon716p2 s)
    (first second : Member) (same : s.membersOfSameSecularInstitute first second) :
    s.preserveCommunionWithOneAnother first second ∧
    s.solicitouslyCareForUnityOfSpirit first second ∧
    s.solicitouslyCareForGenuineFraternity first second := h first second same

theorem canon723p3_elapsed_temporary_incorporation_and_suitable_judgment_require_further_admission
    (f : SecularInstituteFormation) (h : FurtherIncorporationByCanon723p3 f)
    (elapsed : f.firstTemporaryIncorporationPeriodElapsed)
    (suitable : f.memberJudgedSuitableAfterTemporaryIncorporation) :
    f.admittedToPerpetualIncorporation ∨ f.admittedToDefinitiveIncorporation := h.1 ⟨elapsed, suitable⟩

theorem canon723p3_definitive_incorporation_uses_continually_renewable_temporary_bonds
    (f : SecularInstituteFormation) (h : FurtherIncorporationByCanon723p3 f)
    (definitive : f.admittedToDefinitiveIncorporation) :
    f.definitiveIncorporationUsesTemporaryBonds ∧ f.definitiveIncorporationTemporaryBondsAlwaysToBeRenewed :=
  h.2 definitive

/-! Clauses 712-720 keep the institute's constitutive sacred bond, member
apostolate, clerical subjection, governance, goods, spiritual life, and
admission competence as separate typed conditions. -/
inductive SecularAdmissionPurpose
  | probation
  | temporarySacredBonds
  | perpetualSacredBonds
  | definitiveSacredBonds
  | other
  deriving DecidableEq

structure SecularConstitutionAndLife where
  constitutionsEstablishSacredBonds : Prop
  sacredBondsAssumeChastityCounsel : Prop
  sacredBondsAssumePovertyCounsel : Prop
  sacredBondsAssumeObedienceCounsel : Prop
  constitutionsDefineObligationsArisingFromSameBonds : Prop
  properSecularityPreservedInWayOfLife : Prop
  canon598ConstitutionAndObservanceRequirementsPreserved : Prop
  canon599ChastityRequirementPreserved : Prop
  canon600PovertyRequirementPreserved : Prop
  canon601ObedienceRequirementPreserved : Prop
  layMember : Prop
  layParticipatesInChurchEvangelizationInWorld : Prop
  layParticipatesInChurchEvangelizationFromWorld : Prop
  layWitnessesChristianLife : Prop
  layWitnessesFidelityToOwnConsecration : Prop
  layOffersAssistanceToOrderTemporalThingsAccordingToGod : Prop
  layOffersAssistanceToInformWorldByPowerOfGospel : Prop
  layOffersCooperationInEcclesialCommunityServiceAccordingToOwnSecularWayOfLife : Prop
  clericalMember : Prop
  clericWitnessesConsecratedLifeEspeciallyInPresbyterium : Prop
  clericHelpsBrothersByParticularApostolicCharityThroughWitness : Prop
  clericSanctifiesWorldBySacredMinistryAmongPeopleOfGod : Prop
  constitutionsDefineGovernanceMode : Prop
  constitutionsDefineModeratorTerm : Prop
  constitutionsDefineModeratorDesignation : Prop
  placedInChargeOfGovernanceOfInstitute : Prop
  takesCareThatInstituteUnityOfSpiritIsPreserved : Prop
  takesCareThatActiveParticipationOfMembersIsPromoted : Prop
  administrationOfInstituteGoodsExpressesEvangelicalPoverty : Prop
  administrationOfInstituteGoodsFostersEvangelicalPoverty : Prop
  administrationOfInstituteGoodsGovernedByBookV : Prop
  administrationOfInstituteGoodsGovernedByInstituteProperLaw : Prop
  properLawDefinesInstituteObligationsTowardWorkingMembers : Prop
  properLawDefinesEspeciallyFinancialObligationsTowardWorkingMembers : Prop
  diligentPrayer : Prop
  fittingScriptureReading : Prop
  annualRetreat : Prop
  otherSpiritualExercisesUnderProperLaw : Prop
  dailyEucharisticCelebrationPossible : Prop
  eucharisticCelebrationDaily : Prop
  eucharisticCelebrationSourceOfWholeConsecratedLife : Prop
  eucharisticCelebrationStrengthOfWholeConsecratedLife : Prop
  approachesSacramentOfPenanceFreely : Prop
  receivesSacramentOfPenanceFrequently : Prop
  obtainsNecessaryConscienceDirectionFreely : Prop
  freeToSeekSuchCounselEvenFromOwnModerators : Prop
  wishesToSeekSuchCounselFromOwnModerators : Prop
  actuallySeeksSuchCounselFromOwnModerators : Prop
  proposedAdmissionPurpose : SecularAdmissionPurpose
  actualAdmissionUnderCanon720 : Prop
  admissionActorIsMajorModerator : Prop
  admissionActorActsWithOwnCouncil : Prop
  admissionAuthorityAccordingToConstitutions : Prop

def SacredBondConstitutionByCanon712 (s : SecularConstitutionAndLife) : Prop :=
  s.constitutionsEstablishSacredBonds ∧ s.sacredBondsAssumeChastityCounsel ∧
    s.sacredBondsAssumePovertyCounsel ∧ s.sacredBondsAssumeObedienceCounsel ∧
    s.constitutionsDefineObligationsArisingFromSameBonds ∧ s.properSecularityPreservedInWayOfLife ∧
    s.canon598ConstitutionAndObservanceRequirementsPreserved ∧ s.canon599ChastityRequirementPreserved ∧
    s.canon600PovertyRequirementPreserved ∧ s.canon601ObedienceRequirementPreserved

def LaySecularApostolateByCanon713p2 (s : SecularConstitutionAndLife) : Prop :=
  s.layMember →
    s.layParticipatesInChurchEvangelizationInWorld ∧ s.layParticipatesInChurchEvangelizationFromWorld ∧
    ((s.layWitnessesChristianLife ∧ s.layWitnessesFidelityToOwnConsecration) ∨
      (s.layOffersAssistanceToOrderTemporalThingsAccordingToGod ∧
        s.layOffersAssistanceToInformWorldByPowerOfGospel)) ∧
    s.layOffersCooperationInEcclesialCommunityServiceAccordingToOwnSecularWayOfLife

def ClericalSecularApostolateByCanon713p3 (s : SecularConstitutionAndLife) : Prop :=
  s.clericalMember → (s.clericWitnessesConsecratedLifeEspeciallyInPresbyterium ∧
    s.clericHelpsBrothersByParticularApostolicCharityThroughWitness ∧
    s.clericSanctifiesWorldBySacredMinistryAmongPeopleOfGod)

def InstituteClericBishopDependenceByCanon715p2 (m : SecularInstituteMember) : Prop :=
  InstituteIncardinationRouteByCanon715p2 m ∧
    (m.clericAssignedToProperInstituteWorks ∨ m.clericAssignedToInstituteGovernance) →
    m.clericSubjectToBishopLikeReligious

def SecularGovernanceConstitutionByCanon717p1 (s : SecularConstitutionAndLife) : Prop :=
  s.constitutionsDefineGovernanceMode ∧ s.constitutionsDefineModeratorTerm ∧
    s.constitutionsDefineModeratorDesignation

def ModeratorParticipationDutyByCanon717p3 (s : SecularConstitutionAndLife) : Prop :=
  s.placedInChargeOfGovernanceOfInstitute →
    s.takesCareThatInstituteUnityOfSpiritIsPreserved ∧
    s.takesCareThatActiveParticipationOfMembersIsPromoted

def SecularGoodsAdministrationByCanon718 (s : SecularConstitutionAndLife) : Prop :=
  s.administrationOfInstituteGoodsExpressesEvangelicalPoverty ∧
    s.administrationOfInstituteGoodsFostersEvangelicalPoverty ∧
    s.administrationOfInstituteGoodsGovernedByBookV ∧
    s.administrationOfInstituteGoodsGovernedByInstituteProperLaw ∧
    s.properLawDefinesInstituteObligationsTowardWorkingMembers ∧
    s.properLawDefinesEspeciallyFinancialObligationsTowardWorkingMembers

def SecularSpiritualLifeByCanon719p1 (s : SecularConstitutionAndLife) : Prop :=
  s.diligentPrayer ∧ s.fittingScriptureReading ∧ s.annualRetreat ∧
    s.otherSpiritualExercisesUnderProperLaw

def SecularEucharisticLifeByCanon719p2 (s : SecularConstitutionAndLife) : Prop :=
  s.eucharisticCelebrationSourceOfWholeConsecratedLife ∧
    s.eucharisticCelebrationStrengthOfWholeConsecratedLife ∧
    (s.dailyEucharisticCelebrationPossible → s.eucharisticCelebrationDaily)

def SecularPenanceByCanon719p3 (s : SecularConstitutionAndLife) : Prop :=
  s.approachesSacramentOfPenanceFreely ∧ s.receivesSacramentOfPenanceFrequently

def SecularConscienceDirectionByCanon719p4 (s : SecularConstitutionAndLife) : Prop :=
  s.obtainsNecessaryConscienceDirectionFreely ∧
    s.freeToSeekSuchCounselEvenFromOwnModerators ∧
    (s.actuallySeeksSuchCounselFromOwnModerators → s.wishesToSeekSuchCounselFromOwnModerators)

/-- The right is conferred independently of actual admission. The
constitution-defined manner of the moderator's acting with own council is supplied. -/
def SecularAdmissionRightByCanon720 (s : SecularConstitutionAndLife) : Prop :=
  (s.proposedAdmissionPurpose = .probation ∨
    s.proposedAdmissionPurpose = .temporarySacredBonds ∨
    s.proposedAdmissionPurpose = .perpetualSacredBonds ∨
    s.proposedAdmissionPurpose = .definitiveSacredBonds) ∧
  s.admissionActorIsMajorModerator ∧ s.admissionActorActsWithOwnCouncil ∧
    s.admissionAuthorityAccordingToConstitutions

def SecularAdmissionCompetenceByCanon720 (s : SecularConstitutionAndLife) : Prop :=
  s.actualAdmissionUnderCanon720 → SecularAdmissionRightByCanon720 s

theorem canon712_constitutions_define_sacred_bond_effects_and_preserve_secularity
    (s : SecularConstitutionAndLife) (h : SacredBondConstitutionByCanon712 s) :
    s.constitutionsEstablishSacredBonds ∧ s.sacredBondsAssumeChastityCounsel ∧
    s.sacredBondsAssumePovertyCounsel ∧ s.sacredBondsAssumeObedienceCounsel ∧
    s.constitutionsDefineObligationsArisingFromSameBonds ∧ s.properSecularityPreservedInWayOfLife ∧
    s.canon598ConstitutionAndObservanceRequirementsPreserved ∧ s.canon599ChastityRequirementPreserved ∧
    s.canon600PovertyRequirementPreserved ∧ s.canon601ObedienceRequirementPreserved := h

theorem canon713p2_lay_apostolate_through_witness_or_assistance_and_ecclesial_service
    (s : SecularConstitutionAndLife) (h : LaySecularApostolateByCanon713p2 s)
    (lay : s.layMember) :
    s.layParticipatesInChurchEvangelizationInWorld ∧ s.layParticipatesInChurchEvangelizationFromWorld ∧
    ((s.layWitnessesChristianLife ∧ s.layWitnessesFidelityToOwnConsecration) ∨
      (s.layOffersAssistanceToOrderTemporalThingsAccordingToGod ∧
        s.layOffersAssistanceToInformWorldByPowerOfGospel)) ∧
    s.layOffersCooperationInEcclesialCommunityServiceAccordingToOwnSecularWayOfLife := h lay

theorem canon713p3_clerical_member_sanctifies_world_in_sacred_ministry
    (s : SecularConstitutionAndLife) (h : ClericalSecularApostolateByCanon713p3 s)
    (cleric : s.clericalMember) :
    s.clericWitnessesConsecratedLifeEspeciallyInPresbyterium ∧
    s.clericHelpsBrothersByParticularApostolicCharityThroughWitness ∧
    s.clericSanctifiesWorldBySacredMinistryAmongPeopleOfGod := h cleric

theorem canon715p2_institute_incardination_and_assignment_condition_bishop_dependence
    (m : SecularInstituteMember) (h : InstituteClericBishopDependenceByCanon715p2 m)
    (incardinated : InstituteIncardinationRouteByCanon715p2 m)
    (assigned : m.clericAssignedToProperInstituteWorks ∨ m.clericAssignedToInstituteGovernance) :
    m.clericSubjectToBishopLikeReligious := h ⟨incardinated, assigned⟩

theorem canon717p1_constitutions_define_governance_term_and_designation
    (s : SecularConstitutionAndLife) (h : SecularGovernanceConstitutionByCanon717p1 s) :
    s.constitutionsDefineGovernanceMode ∧ s.constitutionsDefineModeratorTerm ∧
      s.constitutionsDefineModeratorDesignation := h

theorem canon717p3_moderators_preserve_unity_and_promote_participation
    (s : SecularConstitutionAndLife) (h : ModeratorParticipationDutyByCanon717p3 s)
    (governor : s.placedInChargeOfGovernanceOfInstitute) :
    s.takesCareThatInstituteUnityOfSpiritIsPreserved ∧
    s.takesCareThatActiveParticipationOfMembersIsPromoted := h governor

theorem canon718_proper_law_governs_goods_and_worker_obligations
    (s : SecularConstitutionAndLife) (h : SecularGoodsAdministrationByCanon718 s) :
    s.administrationOfInstituteGoodsExpressesEvangelicalPoverty ∧
    s.administrationOfInstituteGoodsFostersEvangelicalPoverty ∧
    s.administrationOfInstituteGoodsGovernedByBookV ∧
    s.administrationOfInstituteGoodsGovernedByInstituteProperLaw ∧
    s.properLawDefinesInstituteObligationsTowardWorkingMembers ∧
    s.properLawDefinesEspeciallyFinancialObligationsTowardWorkingMembers := h

theorem canon719p1_spiritual_practices_are_jointly_prescribed
    (s : SecularConstitutionAndLife) (h : SecularSpiritualLifeByCanon719p1 s) :
    s.diligentPrayer ∧ s.fittingScriptureReading ∧ s.annualRetreat ∧
      s.otherSpiritualExercisesUnderProperLaw := h

theorem canon719p2_eucharist_source_and_strength_with_daily_celebration_if_possible
    (s : SecularConstitutionAndLife) (h : SecularEucharisticLifeByCanon719p2 s) :
    s.eucharisticCelebrationSourceOfWholeConsecratedLife ∧
    s.eucharisticCelebrationStrengthOfWholeConsecratedLife ∧
    (s.dailyEucharisticCelebrationPossible → s.eucharisticCelebrationDaily) := h

theorem canon719p3_penitential_access_is_free_and_frequent
    (s : SecularConstitutionAndLife) (h : SecularPenanceByCanon719p3 s) :
    s.approachesSacramentOfPenanceFreely ∧ s.receivesSacramentOfPenanceFrequently := h

theorem canon719p4_conscience_direction_and_moderator_counsel_are_free
    (s : SecularConstitutionAndLife) (h : SecularConscienceDirectionByCanon719p4 s) :
    s.obtainsNecessaryConscienceDirectionFreely ∧
    s.freeToSeekSuchCounselEvenFromOwnModerators ∧
    (s.actuallySeeksSuchCounselFromOwnModerators → s.wishesToSeekSuchCounselFromOwnModerators) := h

theorem canon720_admission_authority_is_major_moderator_with_council_under_constitutions
    (s : SecularConstitutionAndLife) (h : SecularAdmissionCompetenceByCanon720 s)
    (admission : s.actualAdmissionUnderCanon720) : SecularAdmissionRightByCanon720 s :=
  h admission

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
  initialProbationOrderedTowardBetterUnderstandingOfOwnInstituteSpecificDivineVocation : Prop
  initialProbationOrderedTowardTrainingInInstituteSpirit : Prop
  initialProbationOrderedTowardTrainingInInstituteWayOfLife : Prop
  candidateProperlyFormedToLeadLifeAccordingToEvangelicalCounsels : Prop
  candidateTaughtToTurnWholeLifeIntoApostolate : Prop
  candidateEmploysEvangelizationFormsBetterRespondingToInstitutePurpose : Prop
  candidateEmploysEvangelizationFormsBetterRespondingToInstituteSpirit : Prop
  candidateEmploysEvangelizationFormsBetterRespondingToInstituteCharacter : Prop
  constitutionsDefineInitialProbationMode : Prop
  constitutionsDefineInitialProbationDuration : Prop
  constitutionPrescribedInitialProbationFullYears : Nat
  initialProbationCompletedYearsBeforeFirstSacredBonds : Nat
  constitutionPrescribedProbationDurationCompletedBeforeFirstBonds : Prop
  firstSacredBondsAssumed : Prop
  formationContinuesWithoutInterruptionAfterFirstBonds : Prop
  formationAfterFirstBondsAccordingToConstitutions : Prop
  formationSubjectIsSecularInstituteMember : Prop
  memberFormedInDivineThings : Prop
  memberFormedInHumanThings : Prop
  divineAndHumanFormationProceedConcurrently : Prop
  instituteModeratorsTakeSeriousCareOfMembersContinuingSpiritualFormation : Prop
  proposedAssociateIsOtherChristianFaithful : Prop
  proposedAssociationBondDeterminedInConstitutions : Prop
  actualAssociationUnderCanon725Occurs : Prop
  associateFaithfulBoundAsConstitutionsProvide : Prop
  associatesSeekPerfectionInInstituteSpirit : Prop
  associatesParticipateInInstituteMission : Prop
  temporaryIncorporationPeriodExpired : Prop
  memberFreeToLeaveAtExpiry : Prop
  exclusionFromSacredBondRenewalUnderCanon726p1Occurs : Prop
  exclusionActorIsMajorModerator : Prop
  majorModeratorsOwnCouncilHeardBeforeExclusion : Prop
  justCauseForExclusion : Prop
  memberTemporarilyIncorporated : Prop
  memberFreelyPetitionsDepartureIndult : Prop
  graveCauseForDeparture : Prop
  temporaryDepartureIndultGrantedUnderCanon726p2 : Prop
  departureIndultGrantorIsSupremeModerator : Prop
  supremeModeratorsOwnCouncilConsentsToDepartureIndult : Prop
  perpetuallyIncorporatedMemberWishesToDepart : Prop
  instituteOfPontificalRight : Prop
  apostolicSeeDepartureIndultSoughtThroughSupremeModerator : Prop
  departureSeriouslyConsideredBeforeLord : Prop
  departureIndultSoughtFromDiocesanBishop : Prop
  diocesanBishopAuthorityDefinedByConstitutions : Prop
  instituteIncardinatedCleric : Prop
  canon693DepartureCase : CanonLaw.Stage4.ReligiousSeparation.DepartureCase
  legitimateDepartureIndultGranted : Prop
  departureItem : Type
  bondOfIncorporation : departureItem → Prop
  rightArisesFromIncorporation : departureItem → Prop
  obligationArisesFromIncorporation : departureItem → Prop
  departureItemCeases : departureItem → Prop
  secularTransferOccurs : Prop
  transferOriginForm : CanonLaw.Stage4.ReligiousGovernanceAndTransfer.CanonicalInstituteForm
  transferDestinationForm : CanonLaw.Stage4.ReligiousGovernanceAndTransfer.CanonicalInstituteForm
  transferIsToAnotherInstitute : Prop
  transferMemberPerpetuallyIncorporatedAtOrigin : Prop
  transferMemberDefinitiveIncorporationEquivalentForThisEffectByCanon723p4 : Prop
  adaptedTransferCase : CanonLaw.Stage4.ReligiousGovernanceAndTransfer.InstituteTransfer
  receivingProperLawDefinesProbationTime : Prop
  receivingProperLawDefinesProbationManner : Prop
  probationPrecedesNewIncorporation : Prop
  admittedToPerpetualIncorporationInReceiving : Prop
  memberRefusesNewPerpetualIncorporation : Prop
  competentSuperiorsDoNotAdmitToNewPerpetualIncorporation : Prop
  newIncorporationOccurs : Prop
  originSacredBondsRemainBeforeNewIncorporation : Prop
  oldSacredBondsCeaseOnNewIncorporation : Prop
  apostolicSeeTransferPermission : Prop
  apostolicSeeMandatesObserved : Prop

/-- Canon 721 paragraph 2 conveys constitutional competence for the same
three categories of admission provision as canon 643 paragraph 2. Its
exercise is distinct from the existence of a validity impediment. -/
def SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2
    (kind : ReligiousFormationAndProfession.ProperLawAdmissionProvisionKind) : Prop :=
  ReligiousFormationAndProfession.ProperLawAdmissionProvisionAuthorizedByCanon643p2 kind

theorem canon721p2_constitutions_may_establish_impediments_or_conditions :
    SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2 .additionalNonInvalidatingImpediment ∧
    SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2 .additionalInvalidatingImpediment ∧
    SecularConstitutionAdmissionProvisionAuthorizedByCanon721p2 .attachedCondition :=
  ReligiousFormationAndProfession.canon643p2_proper_law_may_establish_impediments_or_conditions

def AdditionalAdmissionImpedimentByCanon721p2 (d : SecularProbationAndDeparture) : Prop :=
  (d.constitutionsSetAdditionalValidityImpediment ∧ d.additionalValidityImpedimentPresent) →
    ¬ d.initialProbationValid

def InitialProbationProgramByCanon722p1 (d : SecularProbationAndDeparture) : Prop :=
  d.initialProbationOrderedTowardBetterUnderstandingOfOwnInstituteSpecificDivineVocation ∧
    d.initialProbationOrderedTowardTrainingInInstituteSpirit ∧
    d.initialProbationOrderedTowardTrainingInInstituteWayOfLife

def CandidateFormationByCanon722p2 (d : SecularProbationAndDeparture) : Prop :=
  d.candidateProperlyFormedToLeadLifeAccordingToEvangelicalCounsels ∧
    d.candidateTaughtToTurnWholeLifeIntoApostolate ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstitutePurpose ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteSpirit ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteCharacter

def ProbationDurationByCanon722p3 (d : SecularProbationAndDeparture) : Prop :=
  d.constitutionsDefineInitialProbationMode ∧ d.constitutionsDefineInitialProbationDuration ∧
    2 ≤ d.constitutionPrescribedInitialProbationFullYears ∧
    (d.firstSacredBondsAssumed →
      2 ≤ d.initialProbationCompletedYearsBeforeFirstSacredBonds ∧
      d.constitutionPrescribedProbationDurationCompletedBeforeFirstBonds)

structure DefinitiveSecularIncorporationEffects (Effect : Type) where
  constitutionsProvideForDefinitiveIncorporation : Prop
  definitiveIncorporation : Prop
  constitutionsSpecifyJuridicEffectForEquivalence : Effect → Prop
  definitiveIncorporationEffectEquivalentToPerpetual : Effect → Prop

/-- The equivalence applies to each constitutionally specified juridic
effect. The constitutions must specify such effects. -/
def DefinitiveIncorporationEffectsByCanon723p4 {Effect : Type}
    (d : DefinitiveSecularIncorporationEffects Effect) : Prop :=
  (d.constitutionsProvideForDefinitiveIncorporation ∨ d.definitiveIncorporation →
    ∃ effect, d.constitutionsSpecifyJuridicEffectForEquivalence effect) ∧
  (d.definitiveIncorporation →
    ∀ effect, d.constitutionsSpecifyJuridicEffectForEquivalence effect →
      d.definitiveIncorporationEffectEquivalentToPerpetual effect)

def ContinuingSecularFormationByCanon724p1 (d : SecularProbationAndDeparture) : Prop :=
  d.firstSacredBondsAssumed →
    d.formationContinuesWithoutInterruptionAfterFirstBonds ∧
    d.formationAfterFirstBondsAccordingToConstitutions

def IntegralSecularFormationByCanon724p2 (d : SecularProbationAndDeparture) : Prop :=
  d.formationSubjectIsSecularInstituteMember →
    d.memberFormedInDivineThings ∧ d.memberFormedInHumanThings ∧
    d.divineAndHumanFormationProceedConcurrently ∧
    d.instituteModeratorsTakeSeriousCareOfMembersContinuingSpiritualFormation

/-- The institute's faculty to associate other faithful by a bond
determined in its constitutions does not itself imply actual association. -/
def SecularInstituteAssociationAuthorizedByCanon725 (d : SecularProbationAndDeparture) : Prop :=
  d.proposedAssociateIsOtherChristianFaithful ∧ d.proposedAssociationBondDeterminedInConstitutions

def SecularInstituteAssociationByCanon725 (d : SecularProbationAndDeparture) : Prop :=
  d.actualAssociationUnderCanon725Occurs →
    SecularInstituteAssociationAuthorizedByCanon725 d ∧
    d.associateFaithfulBoundAsConstitutionsProvide ∧ d.associatesSeekPerfectionInInstituteSpirit ∧
    d.associatesParticipateInInstituteMission

def ExclusionFromBondRenewalAuthorizedByCanon726p1 (d : SecularProbationAndDeparture) : Prop :=
  d.temporaryIncorporationPeriodExpired ∧ d.exclusionActorIsMajorModerator ∧
    d.majorModeratorsOwnCouncilHeardBeforeExclusion ∧ d.justCauseForExclusion

def EndTemporaryIncorporationByCanon726p1 (d : SecularProbationAndDeparture) : Prop :=
  (d.temporaryIncorporationPeriodExpired → d.memberFreeToLeaveAtExpiry) ∧
  (d.exclusionFromSacredBondRenewalUnderCanon726p1Occurs →
    ExclusionFromBondRenewalAuthorizedByCanon726p1 d)

def TemporaryDepartureIndultAuthorizedByCanon726p2 (d : SecularProbationAndDeparture) : Prop :=
  d.memberTemporarilyIncorporated ∧ d.memberFreelyPetitionsDepartureIndult ∧
    d.graveCauseForDeparture ∧ d.departureIndultGrantorIsSupremeModerator ∧
    d.supremeModeratorsOwnCouncilConsentsToDepartureIndult

def TemporaryDepartureIndultByCanon726p2 (d : SecularProbationAndDeparture) : Prop :=
  d.temporaryDepartureIndultGrantedUnderCanon726p2 → TemporaryDepartureIndultAuthorizedByCanon726p2 d

/-- An episcopal route is additional, for a non-pontifical institute
and according to its constitutions. -/
def NonPontificalDepartureRouteByCanon727p1 (d : SecularProbationAndDeparture) : Prop :=
  d.perpetuallyIncorporatedMemberWishesToDepart ∧
    ¬ d.instituteOfPontificalRight ∧ d.diocesanBishopAuthorityDefinedByConstitutions

def PerpetualSecularDepartureByCanon727p1 (d : SecularProbationAndDeparture) : Prop :=
  (d.perpetuallyIncorporatedMemberWishesToDepart →
    d.departureSeriouslyConsideredBeforeLord ∧
      (d.apostolicSeeDepartureIndultSoughtThroughSupremeModerator ∨
        (d.departureIndultSoughtFromDiocesanBishop ∧ NonPontificalDepartureRouteByCanon727p1 d))) ∧
  ((d.perpetuallyIncorporatedMemberWishesToDepart ∧ d.departureIndultSoughtFromDiocesanBishop) →
    NonPontificalDepartureRouteByCanon727p1 d)

def ClericalDepartureCrossReferenceByCanon727p2 (d : SecularProbationAndDeparture) : Prop :=
  d.instituteIncardinatedCleric →
    d.canon693DepartureCase.memberIsCleric ∧
      CanonLaw.Stage4.ReligiousSeparation.ClericDepartureByCanon693 d.canon693DepartureCase ∧
      CanonLaw.Stage4.ReligiousSeparation.AdExperimentumIncardinationByCanon693 d.canon693DepartureCase ∧
      (d.legitimateDepartureIndultGranted → d.canon693DepartureCase.indultGranted)

def LegitimateDepartureEffectsByCanon728 (d : SecularProbationAndDeparture) : Prop :=
  d.legitimateDepartureIndultGranted →
    (∀ item, d.bondOfIncorporation item → d.departureItemCeases item) ∧
    (∀ item, d.rightArisesFromIncorporation item → d.departureItemCeases item) ∧
    (∀ item, d.obligationArisesFromIncorporation item → d.departureItemCeases item)

def SecularToSecularTransferScopeByCanon730 (d : SecularProbationAndDeparture) : Prop :=
  d.transferOriginForm = .secularInstitute ∧ d.transferDestinationForm = .secularInstitute ∧
    d.transferIsToAnotherInstitute

def SecularCrossFormTransferScopeByCanon730 (d : SecularProbationAndDeparture) : Prop :=
  (d.transferOriginForm = .secularInstitute ∧
    (d.transferDestinationForm = .religiousInstitute ∨ d.transferDestinationForm = .societyOfApostolicLife)) ∨
  ((d.transferOriginForm = .religiousInstitute ∨ d.transferOriginForm = .societyOfApostolicLife) ∧
    d.transferDestinationForm = .secularInstitute)

/-- The cited prescripts of canons 684 paragraphs 1, 2, 4 and 685 are
applied in the secular-institute setting with the appropriate sacred
bonds and incorporation. The common grant and probation facts are shared
with the cross-referenced model. -/
def SecularToSecularTransferConditionsByCanon730 (d : SecularProbationAndDeparture) : Prop :=
  ((d.transferMemberPerpetuallyIncorporatedAtOrigin ∨
      d.transferMemberDefinitiveIncorporationEquivalentForThisEffectByCanon723p4) →
    CanonLaw.Stage4.ReligiousGovernanceAndTransfer.TransferGrantAndConsentRequirementsByCanon684p1
      d.adaptedTransferCase) ∧
  (d.admittedToPerpetualIncorporationInReceiving →
    CanonLaw.Stage4.ReligiousGovernanceAndTransfer.ProbationRequirementForAdmissionByCanon684p2
      d.adaptedTransferCase) ∧
  ((d.memberRefusesNewPerpetualIncorporation ∨ d.competentSuperiorsDoNotAdmitToNewPerpetualIncorporation) ∧
      ¬ d.adaptedTransferCase.memberObtainedIndultOfSecularization →
    d.adaptedTransferCase.memberReturnsToOriginInstitute) ∧
  d.receivingProperLawDefinesProbationTime ∧ d.receivingProperLawDefinesProbationManner ∧
  (d.newIncorporationOccurs → d.probationPrecedesNewIncorporation) ∧
  (¬ d.newIncorporationOccurs → d.originSacredBondsRemainBeforeNewIncorporation ∧
    d.adaptedTransferCase.originRightsSuspended ∧ d.adaptedTransferCase.originObligationsSuspended) ∧
  (d.adaptedTransferCase.probationStarted → d.adaptedTransferCase.memberObservesProperLawOfReceivingInstitute) ∧
  (d.newIncorporationOccurs → d.oldSacredBondsCeaseOnNewIncorporation ∧
    d.adaptedTransferCase.oldRightsCeaseOnNewProfession ∧ d.adaptedTransferCase.oldObligationsCeaseOnNewProfession)

def SecularTransferByCanon730 (d : SecularProbationAndDeparture) : Prop :=
  (d.secularTransferOccurs ∧ SecularToSecularTransferScopeByCanon730 d →
    SecularToSecularTransferConditionsByCanon730 d) ∧
  (d.secularTransferOccurs ∧ SecularCrossFormTransferScopeByCanon730 d →
    d.apostolicSeeTransferPermission ∧ d.apostolicSeeMandatesObserved)

theorem canon721p2_constitutional_validity_impediment_precludes_initial_probation
    (d : SecularProbationAndDeparture) (h : AdditionalAdmissionImpedimentByCanon721p2 d)
    (setByConstitutions : d.constitutionsSetAdditionalValidityImpediment)
    (present : d.additionalValidityImpedimentPresent) : ¬ d.initialProbationValid :=
  h ⟨setByConstitutions, present⟩

theorem canon722p1_initial_probation_forms_vocation_knowledge_and_institute_practice
    (d : SecularProbationAndDeparture) (h : InitialProbationProgramByCanon722p1 d) :
    d.initialProbationOrderedTowardBetterUnderstandingOfOwnInstituteSpecificDivineVocation ∧
    d.initialProbationOrderedTowardTrainingInInstituteSpirit ∧
    d.initialProbationOrderedTowardTrainingInInstituteWayOfLife := h

theorem canon722p2_formation_integrates_counsels_life_and_fitting_apostolate
    (d : SecularProbationAndDeparture) (h : CandidateFormationByCanon722p2 d) :
    d.candidateProperlyFormedToLeadLifeAccordingToEvangelicalCounsels ∧
    d.candidateTaughtToTurnWholeLifeIntoApostolate ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstitutePurpose ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteSpirit ∧
    d.candidateEmploysEvangelizationFormsBetterRespondingToInstituteCharacter := h

theorem canon722p3_constitutions_set_probation_with_two_year_minimum
    (d : SecularProbationAndDeparture) (h : ProbationDurationByCanon722p3 d) :
    d.constitutionsDefineInitialProbationMode ∧ d.constitutionsDefineInitialProbationDuration ∧
    2 ≤ d.constitutionPrescribedInitialProbationFullYears ∧
    (d.firstSacredBondsAssumed →
      2 ≤ d.initialProbationCompletedYearsBeforeFirstSacredBonds ∧
      d.constitutionPrescribedProbationDurationCompletedBeforeFirstBonds) := h

theorem canon723p4_definitive_incorporation_equates_specified_constitutional_effects
    {Effect : Type} (d : DefinitiveSecularIncorporationEffects Effect)
    (h : DefinitiveIncorporationEffectsByCanon723p4 d)
    (definitive : d.definitiveIncorporation) (effect : Effect)
    (specified : d.constitutionsSpecifyJuridicEffectForEquivalence effect) :
    d.definitiveIncorporationEffectEquivalentToPerpetual effect := h.2 definitive effect specified

theorem canon724p1_formation_continues_after_first_sacred_bonds
    (d : SecularProbationAndDeparture) (h : ContinuingSecularFormationByCanon724p1 d)
    (bonds : d.firstSacredBondsAssumed) :
    d.formationContinuesWithoutInterruptionAfterFirstBonds ∧
    d.formationAfterFirstBondsAccordingToConstitutions := h bonds

theorem canon724p2_institute_moderators_provide_integral_continuing_formation
    (d : SecularProbationAndDeparture) (h : IntegralSecularFormationByCanon724p2 d)
    (member : d.formationSubjectIsSecularInstituteMember) :
    d.memberFormedInDivineThings ∧ d.memberFormedInHumanThings ∧
    d.divineAndHumanFormationProceedConcurrently ∧
    d.instituteModeratorsTakeSeriousCareOfMembersContinuingSpiritualFormation := h member

theorem canon725_associated_faithful_share_institute_spirit_and_mission
    (d : SecularProbationAndDeparture) (h : SecularInstituteAssociationByCanon725 d)
    (associated : d.actualAssociationUnderCanon725Occurs) :
    SecularInstituteAssociationAuthorizedByCanon725 d ∧
    d.associateFaithfulBoundAsConstitutionsProvide ∧ d.associatesSeekPerfectionInInstituteSpirit ∧
    d.associatesParticipateInInstituteMission := h associated

theorem canon726p1_member_free_to_leave_at_expiry
    (d : SecularProbationAndDeparture) (h : EndTemporaryIncorporationByCanon726p1 d)
    (expired : d.temporaryIncorporationPeriodExpired) : d.memberFreeToLeaveAtExpiry := h.1 expired

theorem canon726p1_exclusion_from_renewal_requires_expiry_and_licensed_conditions
    (d : SecularProbationAndDeparture) (h : EndTemporaryIncorporationByCanon726p1 d)
    (excluded : d.exclusionFromSacredBondRenewalUnderCanon726p1Occurs) :
    ExclusionFromBondRenewalAuthorizedByCanon726p1 d := h.2 excluded

theorem canon726p2_departure_indult_requires_free_request_grave_cause_and_council_consent
    (d : SecularProbationAndDeparture) (h : TemporaryDepartureIndultByCanon726p2 d)
    (grant : d.temporaryDepartureIndultGrantedUnderCanon726p2) :
    TemporaryDepartureIndultAuthorizedByCanon726p2 d := h grant

theorem canon727p1_pontifical_institute_departure_route_is_reserved_through_moderator
    (d : SecularProbationAndDeparture) (h : PerpetualSecularDepartureByCanon727p1 d)
    (wishesToDepart : d.perpetuallyIncorporatedMemberWishesToDepart)
    (pontifical : d.instituteOfPontificalRight) :
    d.apostolicSeeDepartureIndultSoughtThroughSupremeModerator := by
  rcases (h.1 wishesToDepart).2 with apostolic | episcopal
  · exact apostolic
  · exact False.elim (episcopal.2.2.1 pontifical)

theorem canon727p1_nonpontifical_departure_authority_follows_constitutions
    (d : SecularProbationAndDeparture) (h : PerpetualSecularDepartureByCanon727p1 d)
    (wishesToDepart : d.perpetuallyIncorporatedMemberWishesToDepart)
    (bishopRoute : d.departureIndultSoughtFromDiocesanBishop) :
    NonPontificalDepartureRouteByCanon727p1 d := h.2 ⟨wishesToDepart, bishopRoute⟩

theorem canon727p1_departure_request_requires_serious_deliberation
    (d : SecularProbationAndDeparture) (h : PerpetualSecularDepartureByCanon727p1 d)
    (wishes : d.perpetuallyIncorporatedMemberWishesToDepart) :
    d.departureSeriouslyConsideredBeforeLord := (h.1 wishes).1

theorem canon727p2_institute_incardinated_cleric_observes_canon693
    (d : SecularProbationAndDeparture) (h : ClericalDepartureCrossReferenceByCanon727p2 d)
    (cleric : d.instituteIncardinatedCleric) :
    d.canon693DepartureCase.memberIsCleric ∧
      CanonLaw.Stage4.ReligiousSeparation.ClericDepartureByCanon693 d.canon693DepartureCase ∧
      CanonLaw.Stage4.ReligiousSeparation.AdExperimentumIncardinationByCanon693 d.canon693DepartureCase ∧
      (d.legitimateDepartureIndultGranted → d.canon693DepartureCase.indultGranted) :=
  h cleric

theorem canon728_legitimate_departure_indult_ends_incorporation_rights_and_obligations
    (d : SecularProbationAndDeparture) (h : LegitimateDepartureEffectsByCanon728 d)
    (indult : d.legitimateDepartureIndultGranted) :
    (∀ item, d.bondOfIncorporation item → d.departureItemCeases item) ∧
    (∀ item, d.rightArisesFromIncorporation item → d.departureItemCeases item) ∧
    (∀ item, d.obligationArisesFromIncorporation item → d.departureItemCeases item) := h indult

theorem canon730_transfer_between_forms_requires_see_permission_and_obedience_to_mandates
    (d : SecularProbationAndDeparture) (h : SecularTransferByCanon730 d)
    (transfer : d.secularTransferOccurs) (betweenForms : SecularCrossFormTransferScopeByCanon730 d) :
    d.apostolicSeeTransferPermission ∧ d.apostolicSeeMandatesObserved := h.2 ⟨transfer, betweenForms⟩

theorem canon730_secular_to_secular_transfer_observes_specified_prescripts
    (d : SecularProbationAndDeparture) (h : SecularTransferByCanon730 d)
    (transfer : d.secularTransferOccurs) (scope : SecularToSecularTransferScopeByCanon730 d) :
    SecularToSecularTransferConditionsByCanon730 d := h.1 ⟨transfer, scope⟩

/-! Society clauses 731-745 preserve the society's own proper law while
separating common-life status, clerical obligations, internal governance,
ecclesiastical oversight, goods, departure, transfer, and exclaustration. -/
inductive SocietyDepartureGrantor
  | supremeModerator
  | holySee
  | other
  deriving DecidableEq

structure SocietyMemberAndGovernance where
  societyConstitutionsDefineEvangelicalCounselBond : Prop
  memberAssumesEvangelicalCounselsByConstitutionalBond : Prop
  consecratedLifeCanonAppliesToSociety : Nat → Prop
  societyNaturePreservedInApplication : Nat → Prop
  societyCase : SocietyOfApostolicLife
  rightToHaveAtLeastOratoryInThatHouse : Prop
  rightIncludesOratoryForEucharisticCelebration : Prop
  rightIncludesOratoryForEucharisticReservation : Prop
  oratoryActuallyEstablishedInThatHouse : Prop
  eucharisticCelebrationPrescribedForThatOratory : Prop
  eucharisticReservationPrescribedForThatOratory : Prop
  governanceByConstitutions : Prop
  governanceCanonObservedAccordingToSocietyNature : Nat → Prop
  societyAdmissionOccurs : Prop
  adaptedAdmissionCandidate : CanonLaw.Stage4.ReligiousFormationAndProfession.NovitiateAdmission
  properLawDeterminesMannerOfProbationAndFormation : Prop
  programProvidesDoctrinalFormation : Prop
  programProvidesSpiritualFormation : Prop
  programProvidesApostolicFormation : Prop
  programMannerAdaptedToSocietyPurpose : Prop
  programMannerAdaptedToSocietyCharacter : Prop
  programAimsAtMembersRecognitionOfDivineVocation : Prop
  programSuitablyPreparesMembersForSocietyMission : Prop
  programSuitablyPreparesMembersForSocietyLife : Prop
  societyStudyProgramMatterConcernsClericOrCandidate : Prop
  societyReceptionOfOrdersMatterConcernsCandidate : Prop
  secularClericStudyNormsObserved : Prop
  secularClericReceptionOfOrdersNormsObserved : Prop
  memberIncorporatedInSociety : Prop
  incorporationItem : Type
  constitutionDefinesIncorporationRight : incorporationItem → Prop
  constitutionDefinesIncorporationObligation : incorporationItem → Prop
  memberBearsIncorporationRight : incorporationItem → Prop
  memberBearsIncorporationObligation : incorporationItem → Prop
  societyCaresToLeadMemberToPurposeOfProperVocationAccordingToConstitutions : Prop
  commonClericalObligation : Type
  isCommonClericalObligation : commonClericalObligation → Prop
  exceptionEvidentFromNatureOfObligation : commonClericalObligation → Prop
  exceptionEvidentFromContextOfObligation : commonClericalObligation → Prop
  memberBearsCommonClericalObligation : commonClericalObligation → Prop
  departureOfNondefinitiveMemberGovernedBySocietyConstitutions : Prop
  dismissalOfNondefinitiveMemberGovernedBySocietyConstitutions : Prop
  definitivelyIncorporated : Prop
  departureIndultGrantedUnderCanon743 : Prop
  departureGrantorUnderCanon743 : SocietyDepartureGrantor
  supremeModeratorsOwnCouncilConsentsToDepartureIndult : Prop
  constitutionsReserveDepartureIndultToHolySee : Prop
  departureCanon693Case : CanonLaw.Stage4.ReligiousSeparation.DepartureCase
  incorporationRightCeasesOnIndult : incorporationItem → Prop
  incorporationObligationCeasesOnIndult : incorporationItem → Prop
  proposedTransferIsToAnotherSocietyOfApostolicLife : Prop
  transferPermissionGrantedUnderCanon744p1 : Prop
  transferPermissionGrantorIsSupremeModerator : Prop
  supremeModeratorsOwnCouncilConsentsToTransferPermission : Prop
  transferToAnotherSocietyHasBegun : Prop
  memberDefinitivelyIncorporatedInNewSociety : Prop
  memberHasReturnedToOriginSociety : Prop
  originSocietyRightSuspendedDuringTransfer : incorporationItem → Prop
  originSocietyObligationSuspendedDuringTransfer : incorporationItem → Prop
  rightToReturnToOriginSocietyBeforeNewDefinitiveIncorporation : Prop
  societyCrossFormTransferOccurs : Prop
  societyTransferOriginForm : CanonLaw.Stage4.ReligiousGovernanceAndTransfer.CanonicalInstituteForm
  societyTransferDestinationForm : CanonLaw.Stage4.ReligiousGovernanceAndTransfer.CanonicalInstituteForm
  apostolicSeePermissionObtainedForThisTransfer : Prop
  apostolicSeeTransferMandatesForThisTransferObserved : Prop
  outOfSocietyIndultGrantedUnderCanon745 : Prop
  outOfSocietyIndultOperativeForMember : Prop
  outOfSocietyIndultGrantorIsSupremeModerator : Prop
  supremeModeratorsOwnCouncilConsentsToOutOfSocietyIndult : Prop
  outOfSocietyIndultCompletedYears : Nat
  outOfSocietyIndultHasResidualTimeBeyondCompletedYears : Prop
  incorporationRightIncompatibleWithNewCondition : incorporationItem → Prop
  incorporationObligationIncompatibleWithNewCondition : incorporationItem → Prop
  incorporationRightSuspendedUnderOutOfSocietyIndult : incorporationItem → Prop
  incorporationObligationSuspendedUnderOutOfSocietyIndult : incorporationItem → Prop
  memberRemainsUnderOwnModeratorsCare : Prop
  ordinaryOfPlaceOfIntendedResidenceConsentsToIndult : Prop
  memberRemainsUnderOrdinaryOfPlaceOfResidenceCare : Prop
  memberRemainsDependentOnOrdinaryOfPlaceOfResidence : Prop
  dismissalCaseUnderCanon746ConcernsMember : Prop

def SocietyCounselBondByCanon731p2 (s : SocietyMemberAndGovernance) : Prop :=
  (s.societyConstitutionsDefineEvangelicalCounselBond ∧ s.societyCase.memberBelongsToThisSociety) →
    s.memberAssumesEvangelicalCounselsByConstitutionalBond

def Canon732OrdinarilyReferencedNorm (canon : Nat) : Prop :=
  (578 ≤ canon ∧ canon ≤ 597) ∨ canon = 606

def Canon732CounselSocietyReferencedNorm (canon : Nat) : Prop :=
  598 ≤ canon ∧ canon ≤ 602

def ConsecratedLifeNormsByCanon732 (s : SocietyMemberAndGovernance) : Prop :=
  (∀ canon, Canon732OrdinarilyReferencedNorm canon →
    s.consecratedLifeCanonAppliesToSociety canon ∧ s.societyNaturePreservedInApplication canon) ∧
  (s.societyConstitutionsDefineEvangelicalCounselBond →
    ∀ canon, Canon732CounselSocietyReferencedNorm canon → s.consecratedLifeCanonAppliesToSociety canon)

def SocietyOratoryRightByCanon733p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.diocesanBishopPriorWrittenConsent →
    s.rightToHaveAtLeastOratoryInThatHouse ∧
    s.rightIncludesOratoryForEucharisticCelebration ∧ s.rightIncludesOratoryForEucharisticReservation ∧
    (s.oratoryActuallyEstablishedInThatHouse →
      s.eucharisticCelebrationPrescribedForThatOratory ∧ s.eucharisticReservationPrescribedForThatOratory)

def Canon734GovernanceReferencedNorm (canon : Nat) : Prop :=
  617 ≤ canon ∧ canon ≤ 633

def SocietyGovernanceByCanon734 (s : SocietyMemberAndGovernance) : Prop :=
  s.governanceByConstitutions ∧
    (∀ canon, Canon734GovernanceReferencedNorm canon →
      s.governanceCanonObservedAccordingToSocietyNature canon)

def SocietyAdmissionAndFormationByCanon735p1 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyFormationByCanon735p1 s.societyCase

/-- Apply the conditions of cc.642-645 to a society admission. The
trigger in the religious admission record is adapted to the actual society
admission event; this imports no canon 641 rule about naming its actor. -/
def SocietyAdmissionCaseByCanon735p2 (s : SocietyMemberAndGovernance) :
    CanonLaw.Stage4.ReligiousFormationAndProfession.NovitiateAdmission :=
  { s.adaptedAdmissionCandidate with majorSuperiorAdmits := s.societyAdmissionOccurs }

def SocietyAdmissionConditionsByCanon735p2 (s : SocietyMemberAndGovernance) : Prop :=
  let c := SocietyAdmissionCaseByCanon735p2 s
  CanonLaw.Stage4.ReligiousFormationAndProfession.AdmissionQualityByCanon642 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.InvalidAdmissionByCanon643p1 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.InvalidAdmissionFromProperLawByCanon643p2 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.ClericConsultationByCanon644 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.DebtAdmissionProhibitionByCanon644 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.AdmissionDocumentsByCanon645p1 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.PriorAdmissionTestimonialByCanon645p2 c ∧
  CanonLaw.Stage4.ReligiousFormationAndProfession.AdditionalSuitabilityEvidenceByCanon645p3 c ∧
  (c.superiorRequestsAdditionalInformation →
    CanonLaw.Stage4.ReligiousFormationAndProfession.ConfidentialAdmissionInformationByCanon645p4 c .ordinary) ∧
  (s.societyAdmissionOccurs → c.properLawAdmissionNormObserved)

def SocietyFormationProgramByCanon735p3 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.societysProperLawDeterminesProbation ∧ s.societyCase.societysProperLawDeterminesFormation ∧
    s.properLawDeterminesMannerOfProbationAndFormation ∧
    s.programProvidesDoctrinalFormation ∧ s.programProvidesSpiritualFormation ∧
    s.programProvidesApostolicFormation ∧
    s.programMannerAdaptedToSocietyPurpose ∧ s.programMannerAdaptedToSocietyCharacter ∧
    s.programAimsAtMembersRecognitionOfDivineVocation ∧
    s.programSuitablyPreparesMembersForSocietyMission ∧ s.programSuitablyPreparesMembersForSocietyLife

def SocietyClericStudyByCanon736p2 (s : SocietyMemberAndGovernance) : Prop :=
  (s.societyStudyProgramMatterConcernsClericOrCandidate → s.secularClericStudyNormsObserved) ∧
  (s.societyReceptionOfOrdersMatterConcernsCandidate → s.secularClericReceptionOfOrdersNormsObserved) ∧
  ClericalSocietyIncardinationByCanon736p1 s.societyCase

def SocietyIncorporationByCanon737 (s : SocietyMemberAndGovernance) : Prop :=
  (s.definitivelyIncorporated → s.memberIncorporatedInSociety) ∧
  (s.memberIncorporatedInSociety →
    (∀ item, s.constitutionDefinesIncorporationRight item → s.memberBearsIncorporationRight item) ∧
    (∀ item, s.constitutionDefinesIncorporationObligation item → s.memberBearsIncorporationObligation item) ∧
    s.societyCaresToLeadMemberToPurposeOfProperVocationAccordingToConstitutions)

def CommonClericalObligationsByCanon739 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety →
    (∀ item, s.constitutionDefinesIncorporationObligation item → s.memberBearsIncorporationObligation item) ∧
    (∀ obligation, s.isCommonClericalObligation obligation →
      ¬ s.exceptionEvidentFromNatureOfObligation obligation →
      ¬ s.exceptionEvidentFromContextOfObligation obligation →
      s.memberBearsCommonClericalObligation obligation)

def SocietyInternalAuthorityByCanon738p1 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyInternalAuthorityCaseByCanon738p1 s.societyCase

def SocietyExternalAuthorityByCanon738p2 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyExternalAuthorityCaseByCanon738p2 s.societyCase

def DiocesanIncardinateRelationByCanon738p3 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety ∧ s.societyCase.memberIncardinatedInDiocese →
    s.societyCase.constitutionsDefineMemberRelationWithOwnBishop ∨
      s.societyCase.particularAgreementDefinesMemberRelationWithOwnBishop

def SocietyResidenceByCanon740 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyCommonLifeByCanon740 s.societyCase

def SocietyJuridicPersonGoodsByCanon741p1 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyPersonalityByCanon741p1 s.societyCase

def SocietyMemberGoodsByCanon741p2 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyGoodsByCanon741p2 s.societyCase

def SocietyDepartureByCanon742 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety ∧ ¬ s.definitivelyIncorporated →
    s.departureOfNondefinitiveMemberGovernedBySocietyConstitutions ∧
    s.dismissalOfNondefinitiveMemberGovernedBySocietyConstitutions

def SocietyDepartureAuthorityByCanon743 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety ∧ s.definitivelyIncorporated ∧
    ((s.departureGrantorUnderCanon743 = .supremeModerator ∧
      ¬ s.constitutionsReserveDepartureIndultToHolySee ∧
      s.supremeModeratorsOwnCouncilConsentsToDepartureIndult) ∨
      (s.departureGrantorUnderCanon743 = .holySee ∧ s.constitutionsReserveDepartureIndultToHolySee))

def SocietyDepartureCanon693PreservedByCanon743 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety ∧ s.societyCase.memberIsClericOfThisSociety →
    s.departureCanon693Case.memberIsCleric ∧
    (s.departureCanon693Case.indultGranted ↔ s.departureIndultGrantedUnderCanon743) ∧
    CanonLaw.Stage4.ReligiousSeparation.ClericDepartureByCanon693 s.departureCanon693Case ∧
    CanonLaw.Stage4.ReligiousSeparation.AdExperimentumIncardinationByCanon693 s.departureCanon693Case

def SocietyDepartureEffectsByCanon743 (s : SocietyMemberAndGovernance) : Prop :=
  (∀ item, s.constitutionDefinesIncorporationRight item → s.incorporationRightCeasesOnIndult item) ∧
  (∀ item, s.constitutionDefinesIncorporationObligation item → s.incorporationObligationCeasesOnIndult item)

def SocietyDefinitiveDepartureByCanon743 (s : SocietyMemberAndGovernance) : Prop :=
  SocietyDepartureCanon693PreservedByCanon743 s ∧
  (s.departureIndultGrantedUnderCanon743 →
    SocietyDepartureAuthorityByCanon743 s ∧ SocietyDepartureEffectsByCanon743 s)

def SocietyTransferPermissionAuthorityByCanon744p1 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety ∧ s.definitivelyIncorporated ∧
    s.proposedTransferIsToAnotherSocietyOfApostolicLife ∧
    s.transferPermissionGrantorIsSupremeModerator ∧ s.supremeModeratorsOwnCouncilConsentsToTransferPermission

def SocietyTransferInterimByCanon744p1 (s : SocietyMemberAndGovernance) : Prop :=
  s.transferToAnotherSocietyHasBegun ∧ ¬ s.memberDefinitivelyIncorporatedInNewSociety ∧
    ¬ s.memberHasReturnedToOriginSociety

def SocietyTransferEffectsByCanon744p1 (s : SocietyMemberAndGovernance) : Prop :=
  (∀ item, s.constitutionDefinesIncorporationRight item → s.originSocietyRightSuspendedDuringTransfer item) ∧
  (∀ item, s.constitutionDefinesIncorporationObligation item → s.originSocietyObligationSuspendedDuringTransfer item) ∧
  s.rightToReturnToOriginSocietyBeforeNewDefinitiveIncorporation

def SocietyTransferByCanon744p1 (s : SocietyMemberAndGovernance) : Prop :=
  (s.transferPermissionGrantedUnderCanon744p1 → SocietyTransferPermissionAuthorityByCanon744p1 s) ∧
  (s.transferToAnotherSocietyHasBegun → s.transferPermissionGrantedUnderCanon744p1) ∧
  (SocietyTransferInterimByCanon744p1 s → SocietyTransferEffectsByCanon744p1 s)

def SocietyCrossFormTransferScopeByCanon744p2 (s : SocietyMemberAndGovernance) : Prop :=
  (s.societyTransferOriginForm = .societyOfApostolicLife ∧
    (s.societyTransferDestinationForm = .religiousInstitute ∨ s.societyTransferDestinationForm = .secularInstitute)) ∨
  ((s.societyTransferOriginForm = .religiousInstitute ∨ s.societyTransferOriginForm = .secularInstitute) ∧
    s.societyTransferDestinationForm = .societyOfApostolicLife)

def SocietyTransferByCanon744p2 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCrossFormTransferOccurs ∧ SocietyCrossFormTransferScopeByCanon744p2 s →
    s.apostolicSeePermissionObtainedForThisTransfer ∧ s.apostolicSeeTransferMandatesForThisTransferObserved

def SocietyOutOfSocietyIndultDurationByCanon745 (s : SocietyMemberAndGovernance) : Prop :=
  s.outOfSocietyIndultCompletedYears ≤ 3 ∧
  (s.outOfSocietyIndultCompletedYears = 3 → ¬ s.outOfSocietyIndultHasResidualTimeBeyondCompletedYears)

def SocietyOutOfSocietyIndultAuthorizedByCanon745 (s : SocietyMemberAndGovernance) : Prop :=
  s.societyCase.memberBelongsToThisSociety ∧ s.definitivelyIncorporated ∧
  s.outOfSocietyIndultGrantorIsSupremeModerator ∧ s.supremeModeratorsOwnCouncilConsentsToOutOfSocietyIndult ∧
  SocietyOutOfSocietyIndultDurationByCanon745 s ∧
  (s.societyCase.memberIsClericOfThisSociety → s.ordinaryOfPlaceOfIntendedResidenceConsentsToIndult)

def SocietyOutOfSocietyIndultEffectsByCanon745 (s : SocietyMemberAndGovernance) : Prop :=
  (∀ item, s.constitutionDefinesIncorporationRight item → s.incorporationRightIncompatibleWithNewCondition item →
    s.incorporationRightSuspendedUnderOutOfSocietyIndult item) ∧
  (∀ item, s.constitutionDefinesIncorporationObligation item →
    s.incorporationObligationIncompatibleWithNewCondition item → s.incorporationObligationSuspendedUnderOutOfSocietyIndult item) ∧
  s.memberRemainsUnderOwnModeratorsCare ∧
  (s.societyCase.memberIsClericOfThisSociety →
    s.memberRemainsUnderOrdinaryOfPlaceOfResidenceCare ∧ s.memberRemainsDependentOnOrdinaryOfPlaceOfResidence)

def SocietyExclaustrationByCanon745 (s : SocietyMemberAndGovernance) : Prop :=
  (s.outOfSocietyIndultGrantedUnderCanon745 → SocietyOutOfSocietyIndultAuthorizedByCanon745 s) ∧
  (s.outOfSocietyIndultOperativeForMember → s.outOfSocietyIndultGrantedUnderCanon745 ∧
    SocietyOutOfSocietyIndultEffectsByCanon745 s)

/-- Conditional representation of the reported reserved extension above
three years. This is a separate potential authority path, not an assertion
that the secondary-source reported 2025 Dicastery response is verified.
The original grant under canon 745 and the extension are distinct. -/
structure SocietyOutOfSocietyExtensionCase where
  originalIndultWasLegitimatelyGrantedUnderCanon745 : Prop
  totalCompletedYearsAfterProposedExtension : Nat
  totalHasResidualTimeBeyondCompletedYears : Prop
  applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument : Prop
  dicasteryApprovesThisExtension : Prop
  actualReservedExtensionGranted : Prop

def SocietyReservedExtensionExceedsThreeYearLimit (e : SocietyOutOfSocietyExtensionCase) : Prop :=
  3 < e.totalCompletedYearsAfterProposedExtension ∨
  (e.totalCompletedYearsAfterProposedExtension = 3 ∧ e.totalHasResidualTimeBeyondCompletedYears)

def QualifiedSocietyReservedExtensionAuthority (e : SocietyOutOfSocietyExtensionCase) : Prop :=
  e.originalIndultWasLegitimatelyGrantedUnderCanon745 ∧
  SocietyReservedExtensionExceedsThreeYearLimit e ∧
  e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument ∧ e.dicasteryApprovesThisExtension

/-- Article 124 sections 1 and 2(2) of Praedicate Evangelium assign the
Dicastery competence to extend absence beyond the term granted by supreme
Moderators, according to law, within its jurisdiction over Institutes and
Societies of Apostolic Life. The applicability of that authority to the
particular absence remains a case input; competence is not actual approval. -/
def SocietyReservedExtensionCompetenceByPraedicateEvangeliumArticle124
    (e : SocietyOutOfSocietyExtensionCase)
    (article124ApplicableToThisCanon745Absence : Prop)
    (extensionBeyondTermGrantedBySupremeModerator : Prop) : Prop :=
  (e.originalIndultWasLegitimatelyGrantedUnderCanon745 ∧
    SocietyReservedExtensionExceedsThreeYearLimit e ∧
    article124ApplicableToThisCanon745Absence ∧ extensionBeyondTermGrantedBySupremeModerator) →
    e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument

theorem canon745_article124_competence_for_qualified_reserved_extension
    (e : SocietyOutOfSocietyExtensionCase)
    (articleApplicable beyondGrantedTerm : Prop)
    (rule : SocietyReservedExtensionCompetenceByPraedicateEvangeliumArticle124 e articleApplicable beyondGrantedTerm)
    (original : e.originalIndultWasLegitimatelyGrantedUnderCanon745)
    (beyondThreeYears : SocietyReservedExtensionExceedsThreeYearLimit e)
    (applies : articleApplicable) (beyond : beyondGrantedTerm) :
    e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument :=
  rule ⟨original, beyondThreeYears, applies, beyond⟩

def SocietyReservedExtensionConditionalRule (e : SocietyOutOfSocietyExtensionCase) : Prop :=
  e.actualReservedExtensionGranted → QualifiedSocietyReservedExtensionAuthority e

theorem society_reserved_extension_requires_qualified_primary_authority
    (e : SocietyOutOfSocietyExtensionCase) (rule : SocietyReservedExtensionConditionalRule e)
    (grant : e.actualReservedExtensionGranted) :
    e.applicableDicasteryExtensionAuthorityEstablishedFromPrimaryInstrument ∧ e.dicasteryApprovesThisExtension :=
  (rule grant).2.2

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
  treatmentEstablishedAsAppropriateForNormAndSociety : Canon746ReferencedNorm → Prop
  originalNormObserved : Canon746ReferencedNorm → Prop
  adaptedNormObserved : Canon746ReferencedNorm → Prop
  canon694Case : CanonLaw.Stage4.ReligiousDismissal.C694Case
  canon694DeclarationReadingEstablishedAsApplicable : CanonLaw.Stage4.ReligiousDismissal.C694DeclarationReading → Prop
  absenceFromCurrentlyAssignedSocietyHouse : Prop
  absenceFromCurrentlyAssignedLegitimateSocietyCommunityOtherThanHouse : Prop

def Canon746RequirementAt (a : Canon746Adaptation)
    (norm : Canon746ReferencedNorm) : Prop :=
  a.treatmentEstablishedAsAppropriateForNormAndSociety norm ∧
    (match a.treatment norm with
    | .retain => a.originalNormObserved norm
    | .adapt => a.adaptedNormObserved norm)

/-- The official 8 September 2019 circular, n.2, expressly includes
illegitimately absent and unlocatable members of societies of apostolic
life. Canon 740 governs their absences from house or community. -/
def Canon746AdaptedCanon694AbsenceScope (s : SocietyMemberAndGovernance)
    (a : Canon746Adaptation) : Prop :=
  s.societyCase.memberAbsentFromHouseOrCommunity ∧
    ¬ s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw ∧
    (a.absenceFromCurrentlyAssignedSocietyHouse ∨
      a.absenceFromCurrentlyAssignedLegitimateSocietyCommunityOtherThanHouse)

def Canon746AdaptedCanon694Case (s : SocietyMemberAndGovernance) (a : Canon746Adaptation) :
    CanonLaw.Stage4.ReligiousDismissal.C694Case :=
  { a.canon694Case with
    memberOfInstitute := s.societyCase.memberBelongsToThisSociety ∧ s.definitivelyIncorporated
    absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2 := Canon746AdaptedCanon694AbsenceScope s a }

def Canon746AdaptedCanon694Rules (s : SocietyMemberAndGovernance) (a : Canon746Adaptation) : Prop :=
  let c := Canon746AdaptedCanon694Case s a
  CanonLaw.Stage4.ReligiousDismissal.C694AutomaticDismissalBy2019Witness c ∧
    CanonLaw.Stage4.ReligiousDismissal.C694Declaration c ∧
    CanonLaw.Stage4.ReligiousDismissal.C694p3Confirmation c ∧
    CanonLaw.Stage4.ReligiousDismissal.C694SearchAndUnlocatabilityDeclarationBy2019Circular c ∧
    (∀ reading, a.canon694DeclarationReadingEstablishedAsApplicable reading →
      CanonLaw.Stage4.ReligiousDismissal.C694ConcurrentDeclarationByReading c reading)

def SocietyDismissalByCanon746 (s : SocietyMemberAndGovernance)
    (a : Canon746Adaptation) : Prop :=
  (s.dismissalCaseUnderCanon746ConcernsMember →
     s.societyCase.memberBelongsToThisSociety ∧ s.definitivelyIncorporated ∧
     (∀ norm : Canon746ReferencedNorm, Canon746RequirementAt a norm)) ∧
  Canon746AdaptedCanon694Rules s a

theorem canon746_retained_defense_requires_observed_defense
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (dismissalCase : s.dismissalCaseUnderCanon746ConcernsMember)
    (retained : a.treatment .c698Defense = .retain) :
    a.originalNormObserved .c698Defense := by
  have required := ((rule.1 dismissalCase).2.2 .c698Defense).2
  simpa [Canon746RequirementAt, retained] using required

theorem canon746_adapted_recoursal_route_requires_observance
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (dismissalCase : s.dismissalCaseUnderCanon746ConcernsMember)
    (adapted : a.treatment .c700NoticeAndRecourse = .adapt) :
    a.adaptedNormObserved .c700NoticeAndRecourse := by
  have required := ((rule.1 dismissalCase).2.2 .c700NoticeAndRecourse).2
  simpa [Canon746RequirementAt, adapted] using required

theorem canon746_missing_retained_defense_blocks_compliant_dismissal
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (dismissalCase : s.dismissalCaseUnderCanon746ConcernsMember)
    (retained : a.treatment .c698Defense = .retain)
    (noDefense : ¬ a.originalNormObserved .c698Defense) :
    ¬ SocietyDismissalByCanon746 s a := by
  intro rule
  exact noDefense (canon746_retained_defense_requires_observed_defense
    s a rule dismissalCase retained)

theorem canon746_all_referenced_norms_have_conditional_observance
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (dismissalCase : s.dismissalCaseUnderCanon746ConcernsMember)
    (norm : Canon746ReferencedNorm) : Canon746RequirementAt a norm :=
  (rule.1 dismissalCase).2.2 norm

theorem canon746_qualified_concurrent_ground_reading_applies_to_adapted_declaration
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (reading : CanonLaw.Stage4.ReligiousDismissal.C694DeclarationReading)
    (qualified : a.canon694DeclarationReadingEstablishedAsApplicable reading) :
    CanonLaw.Stage4.ReligiousDismissal.C694ConcurrentDeclarationByReading
      (Canon746AdaptedCanon694Case s a) reading :=
  rule.2.2.2.2.2 reading qualified

theorem canon746_adapted_absence_ground_reuses_canon694_conditions
    (s : SocietyMemberAndGovernance) (a : Canon746Adaptation)
    (rule : SocietyDismissalByCanon746 s a)
    (member : s.societyCase.memberBelongsToThisSociety) (definitive : s.definitivelyIncorporated)
    (absence : Canon746AdaptedCanon694AbsenceScope s a)
    (months : 12 ≤ a.canon694Case.continuousAbsenceCompletedMonths)
    (unlocatability : a.canon694Case.sameMemberUnlocatableThroughoutRequiredContinuousPeriod)
    (timing : CanonLaw.Stage4.ReligiousDismissal.C694AbsenceTimingBy2019Circular a.canon694Case) :
    a.canon694Case.memberHeldDismissedIpsoFacto :=
  rule.2.1 ⟨⟨member, definitive⟩, Or.inr (Or.inr ⟨absence, months, unlocatability, timing⟩)⟩

theorem canon731p2_society_counsels_are_assumed_by_constitutional_bond
    (s : SocietyMemberAndGovernance) (h : SocietyCounselBondByCanon731p2 s)
    (counselSociety : s.societyConstitutionsDefineEvangelicalCounselBond) (member : s.societyCase.memberBelongsToThisSociety) :
    s.memberAssumesEvangelicalCounselsByConstitutionalBond := h ⟨counselSociety, member⟩

theorem canon732_consecrated_life_norms_preserve_society_nature
    (s : SocietyMemberAndGovernance) (h : ConsecratedLifeNormsByCanon732 s)
    (canon : Nat) (norm : Canon732OrdinarilyReferencedNorm canon) :
    s.consecratedLifeCanonAppliesToSociety canon ∧ s.societyNaturePreservedInApplication canon :=
  h.1 canon norm

theorem canon732_counsel_bond_societies_observe_additional_referenced_norms
    (s : SocietyMemberAndGovernance) (h : ConsecratedLifeNormsByCanon732 s)
    (counselBond : s.societyConstitutionsDefineEvangelicalCounselBond)
    (canon : Nat) (norm : Canon732CounselSocietyReferencedNorm canon) :
    s.consecratedLifeCanonAppliesToSociety canon := h.2 counselBond canon norm

theorem canon733p2_house_consent_entails_oratory_and_eucharistic_use
    (s : SocietyMemberAndGovernance) (h : SocietyOratoryRightByCanon733p2 s)
    (consent : s.societyCase.diocesanBishopPriorWrittenConsent) :
    s.rightToHaveAtLeastOratoryInThatHouse ∧
    s.rightIncludesOratoryForEucharisticCelebration ∧ s.rightIncludesOratoryForEucharisticReservation ∧
    (s.oratoryActuallyEstablishedInThatHouse →
      s.eucharisticCelebrationPrescribedForThatOratory ∧ s.eucharisticReservationPrescribedForThatOratory) :=
  h consent

theorem canon734_society_constitutions_set_governance_under_applicable_norms
    (s : SocietyMemberAndGovernance) (h : SocietyGovernanceByCanon734 s) :
    s.governanceByConstitutions ∧
    (∀ canon, Canon734GovernanceReferencedNorm canon →
      s.governanceCanonObservedAccordingToSocietyNature canon) := h

theorem canon735p1_proper_law_sets_admission_probation_incorporation_and_formation
    (s : SocietyMemberAndGovernance) (h : SocietyAdmissionAndFormationByCanon735p1 s) :
    SocietyFormationByCanon735p1 s.societyCase := h

theorem canon735p2_society_admission_observes_canon642_to_645_conditions
    (s : SocietyMemberAndGovernance) (h : SocietyAdmissionConditionsByCanon735p2 s) :
    CanonLaw.Stage4.ReligiousFormationAndProfession.InvalidAdmissionByCanon643p1
      (SocietyAdmissionCaseByCanon735p2 s) ∧
    CanonLaw.Stage4.ReligiousFormationAndProfession.AdmissionDocumentsByCanon645p1
      (SocietyAdmissionCaseByCanon735p2 s) := ⟨h.2.1, h.2.2.2.2.2.1⟩

theorem canon735p3_formation_tracks_society_purpose_and_prepares_for_mission
    (s : SocietyMemberAndGovernance) (h : SocietyFormationProgramByCanon735p3 s) :
    s.societyCase.societysProperLawDeterminesProbation ∧ s.societyCase.societysProperLawDeterminesFormation ∧
    s.properLawDeterminesMannerOfProbationAndFormation ∧
    s.programProvidesDoctrinalFormation ∧ s.programProvidesSpiritualFormation ∧
    s.programProvidesApostolicFormation ∧
    s.programMannerAdaptedToSocietyPurpose ∧ s.programMannerAdaptedToSocietyCharacter ∧
    s.programAimsAtMembersRecognitionOfDivineVocation ∧
    s.programSuitablyPreparesMembersForSocietyMission ∧ s.programSuitablyPreparesMembersForSocietyLife := h

theorem canon736p2_secular_cleric_studies_and_orders_norms_apply
    (s : SocietyMemberAndGovernance) (h : SocietyClericStudyByCanon736p2 s)
    (study : s.societyStudyProgramMatterConcernsClericOrCandidate)
    (orders : s.societyReceptionOfOrdersMatterConcernsCandidate) :
    s.secularClericStudyNormsObserved ∧ s.secularClericReceptionOfOrdersNormsObserved ∧
      ClericalSocietyIncardinationByCanon736p1 s.societyCase :=
  ⟨h.1 study, h.2.1 orders, h.2.2⟩

theorem canon737_incorporation_assigns_member_rights_and_society_care
    (s : SocietyMemberAndGovernance) (h : SocietyIncorporationByCanon737 s)
    (incorporated : s.memberIncorporatedInSociety) :
    (∀ item, s.constitutionDefinesIncorporationRight item → s.memberBearsIncorporationRight item) ∧
    (∀ item, s.constitutionDefinesIncorporationObligation item → s.memberBearsIncorporationObligation item) ∧
    s.societyCaresToLeadMemberToPurposeOfProperVocationAccordingToConstitutions := h.2 incorporated

theorem canon739_common_clerical_obligations_apply_unless_contextual_exception
    (s : SocietyMemberAndGovernance) (h : CommonClericalObligationsByCanon739 s)
    (member : s.societyCase.memberBelongsToThisSociety) (obligation : s.commonClericalObligation)
    (common : s.isCommonClericalObligation obligation)
    (noNatureException : ¬ s.exceptionEvidentFromNatureOfObligation obligation)
    (noContextException : ¬ s.exceptionEvidentFromContextOfObligation obligation) :
    s.memberBearsCommonClericalObligation obligation := (h member).2 obligation common noNatureException noContextException

theorem canon738p1_internal_society_matters_follow_proper_moderator
    (s : SocietyMemberAndGovernance) (h : SocietyInternalAuthorityByCanon738p1 s)
    (member : s.societyCase.memberBelongsToThisSociety)
    (internal : s.societyCase.matterConcernsInternalLife ∨ s.societyCase.matterConcernsSocietyDiscipline) :
    s.societyCase.memberSubjectToProperModeratorAccordingToConstitutions := h ⟨member, internal⟩

theorem canon738p2_public_worship_and_apostolic_work_follow_diocesan_bishop
    (s : SocietyMemberAndGovernance) (h : SocietyExternalAuthorityByCanon738p2 s)
    (member : s.societyCase.memberBelongsToThisSociety)
    (external : s.societyCase.matterConcernsPublicWorship ∨ s.societyCase.matterConcernsCareOfSouls ∨
      s.societyCase.matterConcernsOtherApostolicWorks) :
    s.societyCase.memberSubjectToDiocesanBishopInThisMatter ∧
      (∀ canon, Canon738p2ReferencedNorm canon → s.societyCase.authorityReferenceCanonConsidered canon) :=
  h ⟨member, external⟩

theorem canon738p3_diocesan_incardination_relation_is_defined_by_proper_instrument
    (s : SocietyMemberAndGovernance) (h : DiocesanIncardinateRelationByCanon738p3 s)
    (member : s.societyCase.memberBelongsToThisSociety)
    (incardinated : s.societyCase.memberIncardinatedInDiocese) :
    s.societyCase.constitutionsDefineMemberRelationWithOwnBishop ∨
      s.societyCase.particularAgreementDefinesMemberRelationWithOwnBishop :=
  h ⟨member, incardinated⟩

theorem canon740_members_observe_properly_governed_common_residence
    (s : SocietyMemberAndGovernance) (h : SocietyResidenceByCanon740 s)
    (member : s.societyCase.memberBelongsToThisSociety) :
    (s.societyCase.memberResidesInHouse ∨ s.societyCase.memberResidesInLegitimatelyEstablishedCommunity ∨
      (s.societyCase.memberAbsentFromHouseOrCommunity ∧ s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw)) ∧
    s.societyCase.memberObservesCommonLifeAccordingToProperLaw ∧
    s.societyCase.properLawGovernsAbsencesFromHouseOrCommunity ∧
    (s.societyCase.memberAbsentFromHouseOrCommunity → s.societyCase.memberAbsenceAuthorizedAccordingToProperLaw) :=
  h member

theorem canon741p1_society_is_juridic_person_and_parts_follow_constitutional_exception
    (s : SocietyMemberAndGovernance) (h : SocietyJuridicPersonGoodsByCanon741p1 s) :
    s.societyCase.entityIsJuridicPerson s.societyCase.thisSocietyEntity ∧
    (∀ entity, (s.societyCase.entityIsPartOfThisSociety entity ∨
      s.societyCase.entityIsHouseOfThisSociety entity) →
      ¬ s.societyCase.constitutionsProvidePersonalityExceptionForEntity entity →
      s.societyCase.entityIsJuridicPerson entity) := ⟨h.1, h.2.1⟩

theorem canon741p1_juridic_entities_have_conditioned_goods_capacity
    (s : SocietyMemberAndGovernance) (h : SocietyJuridicPersonGoodsByCanon741p1 s)
    (entity : s.societyCase.propertyEntity)
    (scope : entity = s.societyCase.thisSocietyEntity ∨
      s.societyCase.entityIsPartOfThisSociety entity ∨ s.societyCase.entityIsHouseOfThisSociety entity)
    (person : s.societyCase.entityIsJuridicPerson entity) :
    SocietyGoodsCapacityByCanon741p1 s.societyCase entity := h.2.2 entity scope person

theorem canon741p2_goods_received_on_society_behalf_accrue_to_society
    (s : SocietyMemberAndGovernance) (h : SocietyMemberGoodsByCanon741p2 s)
    (member : s.societyCase.memberBelongsToThisSociety) (good : s.societyCase.temporalGood)
    (received : s.societyCase.goodComesToMemberOnAccountOfSociety good) :
    s.societyCase.goodAcquiredBySociety good := (h member).2.2.2.2.2 good received

theorem canon741p2_member_goods_capacity_is_subject_to_proper_law
    (s : SocietyMemberAndGovernance) (h : SocietyMemberGoodsByCanon741p2 s)
    (member : s.societyCase.memberBelongsToThisSociety) :
    s.societyCase.memberCanAcquireTemporalGoods ∧ s.societyCase.memberCanPossessTemporalGoods ∧
    s.societyCase.memberCanAdministerTemporalGoods ∧ s.societyCase.memberCanDisposeOfTemporalGoods ∧
    s.societyCase.memberGoodsCapacitySubjectToProperLaw :=
  ⟨(h member).1, (h member).2.1, (h member).2.2.1, (h member).2.2.2.1, (h member).2.2.2.2.1⟩

theorem canon742_departure_and_dismissal_of_nondefinitive_member_follow_constitutions
    (s : SocietyMemberAndGovernance) (h : SocietyDepartureByCanon742 s)
    (member : s.societyCase.memberBelongsToThisSociety) (notDefinitive : ¬ s.definitivelyIncorporated) :
    s.departureOfNondefinitiveMemberGovernedBySocietyConstitutions ∧
    s.dismissalOfNondefinitiveMemberGovernedBySocietyConstitutions := h ⟨member, notDefinitive⟩

theorem canon743_departure_indult_ends_incorporation_effects_with_clerical_reservation
    (s : SocietyMemberAndGovernance) (h : SocietyDefinitiveDepartureByCanon743 s)
    (indult : s.departureIndultGrantedUnderCanon743) :
    SocietyDepartureAuthorityByCanon743 s ∧ SocietyDepartureEffectsByCanon743 s ∧
    SocietyDepartureCanon693PreservedByCanon743 s :=
  ⟨(h.2 indult).1, (h.2 indult).2, h.1⟩

theorem canon744p1_transfer_suspends_society_rights_but_preserves_return_route
    (s : SocietyMemberAndGovernance) (h : SocietyTransferByCanon744p1 s)
    (interim : SocietyTransferInterimByCanon744p1 s) : SocietyTransferEffectsByCanon744p1 s :=
  h.2.2 interim

theorem canon744p1_actual_transfer_requires_supreme_moderator_permission_and_own_council
    (s : SocietyMemberAndGovernance) (h : SocietyTransferByCanon744p1 s)
    (transfer : s.transferToAnotherSocietyHasBegun) : SocietyTransferPermissionAuthorityByCanon744p1 s :=
  h.1 (h.2.1 transfer)

theorem canon744p2_cross_form_society_transfer_requires_see_permission_and_mandates
    (s : SocietyMemberAndGovernance) (h : SocietyTransferByCanon744p2 s)
    (transfer : s.societyCrossFormTransferOccurs) (scope : SocietyCrossFormTransferScopeByCanon744p2 s) :
    s.apostolicSeePermissionObtainedForThisTransfer ∧ s.apostolicSeeTransferMandatesForThisTransferObserved :=
  h ⟨transfer, scope⟩

theorem canon745_out_of_society_indult_limits_duration_and_preserves_care
    (s : SocietyMemberAndGovernance) (h : SocietyExclaustrationByCanon745 s)
    (operative : s.outOfSocietyIndultOperativeForMember) :
    SocietyOutOfSocietyIndultAuthorizedByCanon745 s ∧ SocietyOutOfSocietyIndultEffectsByCanon745 s :=
  ⟨h.1 (h.2 operative).1, (h.2 operative).2⟩

theorem canon745_actual_grant_requires_supreme_moderator_own_council_and_duration
    (s : SocietyMemberAndGovernance) (h : SocietyExclaustrationByCanon745 s)
    (grant : s.outOfSocietyIndultGrantedUnderCanon745) :
    SocietyOutOfSocietyIndultAuthorizedByCanon745 s := h.1 grant

end CanonLaw.Stage4.SecularInstitutesAndSocieties
