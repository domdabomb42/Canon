import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.Governance

/-! Book IV, cc.834-848. Public liturgy, sacramental access, authority over
validity requirements versus licit celebration, and preparation are modeled
as distinct canonical relations. These predicates do not certify a concrete
sacrament's theological validity. -/
namespace CanonLaw.Stage4.SacramentalFoundations

structure LiturgicalAuthorityByCanon838 where
  liturgicalModerationDependsSolelyOnChurchAuthority : Prop
  apostolicSeeHasAuthorityForLiturgicalModeration : Prop
  diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw : Prop

def LiturgicalModerationByCanon838p1 (a : LiturgicalAuthorityByCanon838) : Prop :=
  a.liturgicalModerationDependsSolelyOnChurchAuthority ∧
    a.apostolicSeeHasAuthorityForLiturgicalModeration ∧
    a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw

theorem canon838p1_archive_allocates_liturgical_moderation_authority
    (a : LiturgicalAuthorityByCanon838) (rule : LiturgicalModerationByCanon838p1 a) :
    a.liturgicalModerationDependsSolelyOnChurchAuthority ∧
      a.apostolicSeeHasAuthorityForLiturgicalModeration ∧
      a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw := rule

theorem canon838p1_magnum_principium_2017_allocates_liturgical_moderation_authority
    (a : LiturgicalAuthorityByCanon838) (rule : LiturgicalModerationByCanon838p1 a) :
    a.liturgicalModerationDependsSolelyOnChurchAuthority ∧
      a.apostolicSeeHasAuthorityForLiturgicalModeration ∧
      a.diocesanBishopHasAuthorityForLiturgicalModerationAsProvidedByLaw := rule

structure UniversalLiturgicalAuthority2017Case where
  apostolicSeeHasCompetenceToOrderSacredLiturgyOfUniversalChurch : Prop
  apostolicSeeHasCompetenceToPublishLiturgicalBooks : Prop
  adaptation : Type
  adaptationApprovedByEpiscopalConferenceAccordingToLaw : adaptation → Prop
  recognitioOfAdaptationBelongsToApostolicSee : adaptation → Prop
  apostolicSeeChargedWithVigilanceForFaithfulObservanceOfLiturgicalRegulationsEverywhere : Prop

def UniversalLiturgicalAuthorityByCanon838p2_2017 (a : UniversalLiturgicalAuthority2017Case) : Prop :=
  a.apostolicSeeHasCompetenceToOrderSacredLiturgyOfUniversalChurch ∧
    a.apostolicSeeHasCompetenceToPublishLiturgicalBooks ∧
    (∀ adaptation, a.adaptationApprovedByEpiscopalConferenceAccordingToLaw adaptation →
      a.recognitioOfAdaptationBelongsToApostolicSee adaptation) ∧
    a.apostolicSeeChargedWithVigilanceForFaithfulObservanceOfLiturgicalRegulationsEverywhere

/-- The pinned consolidated archive p2 has the same wording as the
2017 amendment. The original promulgated 1983 text is a distinct historical witness. -/
def UniversalLiturgicalAuthorityByCanon838p2 (a : UniversalLiturgicalAuthority2017Case) : Prop :=
  UniversalLiturgicalAuthorityByCanon838p2_2017 a

theorem canon838p2_archive_see_competence_for_lawfully_approved_adaptation
    (a : UniversalLiturgicalAuthority2017Case) (rule : UniversalLiturgicalAuthorityByCanon838p2 a)
    (adaptation : a.adaptation) (approved : a.adaptationApprovedByEpiscopalConferenceAccordingToLaw adaptation) :
    a.recognitioOfAdaptationBelongsToApostolicSee adaptation := rule.2.2.1 adaptation approved

theorem canon838p2_magnum_principium_2017_see_competence_and_recognitio
    (a : UniversalLiturgicalAuthority2017Case) (rule : UniversalLiturgicalAuthorityByCanon838p2_2017 a)
    (adaptation : a.adaptation) (approved : a.adaptationApprovedByEpiscopalConferenceAccordingToLaw adaptation) :
    a.recognitioOfAdaptationBelongsToApostolicSee adaptation := rule.2.2.1 adaptation approved

/-- Separate 2021 executory decree nn. 41-43. Applicability of that
supplementary rule and the concrete adaptation classification are supplied. -/
structure RecognitioCaseByPostquamSummusPontifex2021 where
  decree2021Applies : Prop
  adaptationNotProvidedForInTypicalLiturgicalBooks : Prop
  adaptationRequiresRecognitioAfterConferenceApproval : Prop
  actualRecognitioByApostolicSee : Prop
  conferenceLawfullyApprovedAdaptationBeforeRecognitio : Prop
  recognitioInvolvesReviewOfApprovedTextAndLegitimateProcedure : Prop
  recognitioTakesAccountOfCultureTraditionAndPastoralNeeds : Prop
  adaptationCongruentWithRomanRiteSafeguardingSubstantialUnity : Prop
  adaptationFullyConformsToCatholicFaith : Prop

def SupplementaryRecognitioByPostquamSummusPontifex2021
    (a : RecognitioCaseByPostquamSummusPontifex2021) : Prop :=
  a.decree2021Applies ∧ a.adaptationNotProvidedForInTypicalLiturgicalBooks →
    a.adaptationRequiresRecognitioAfterConferenceApproval ∧
      (a.actualRecognitioByApostolicSee →
        a.conferenceLawfullyApprovedAdaptationBeforeRecognitio ∧
        a.recognitioInvolvesReviewOfApprovedTextAndLegitimateProcedure ∧
        a.recognitioTakesAccountOfCultureTraditionAndPastoralNeeds ∧
        a.adaptationCongruentWithRomanRiteSafeguardingSubstantialUnity ∧
        a.adaptationFullyConformsToCatholicFaith)

theorem canon838p2_2021_extra_typical_adaptation_needs_recognitio_after_conference_approval
    (a : RecognitioCaseByPostquamSummusPontifex2021)
    (rule : SupplementaryRecognitioByPostquamSummusPontifex2021 a)
    (scope : a.decree2021Applies ∧ a.adaptationNotProvidedForInTypicalLiturgicalBooks) :
    a.adaptationRequiresRecognitioAfterConferenceApproval := (rule scope).1

structure ConferenceLiturgicalAuthority2017Case where
  conferenceResponsibleToPrepareFaithfulVernacularVersionsWithinDefinedLimits : Prop
  conferenceCompetentToApproveSuchVersions : Prop
  conferenceCompetentToPublishLiturgicalBooksForOwnRegions : Prop
  conferenceActuallyApprovesVersion : Prop
  versionFaithfullyPreparedInVernacular : Prop
  versionSuitablyAccommodatedWithinDefinedLimits : Prop
  conferenceActuallyPublishesLiturgicalBook : Prop
  bookContainsVersionsApprovedByThisConference : Prop
  publishedForRegionWithinConferenceResponsibility : Prop
  apostolicSeeConfirmationOfThisBookObtainedBeforePublication : Prop

def ConferenceLiturgicalAuthorityByCanon838p3_2017 (a : ConferenceLiturgicalAuthority2017Case) : Prop :=
  a.conferenceResponsibleToPrepareFaithfulVernacularVersionsWithinDefinedLimits ∧
  a.conferenceCompetentToApproveSuchVersions ∧
  a.conferenceCompetentToPublishLiturgicalBooksForOwnRegions ∧
  (a.conferenceActuallyApprovesVersion →
    a.versionFaithfullyPreparedInVernacular ∧ a.versionSuitablyAccommodatedWithinDefinedLimits) ∧
  (a.conferenceActuallyPublishesLiturgicalBook →
    a.bookContainsVersionsApprovedByThisConference ∧
      a.versionFaithfullyPreparedInVernacular ∧ a.versionSuitablyAccommodatedWithinDefinedLimits ∧
      a.publishedForRegionWithinConferenceResponsibility ∧
      a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication)

/-- The consolidated archive reproduces the 2017 amendment, not the
original 1983 recognition wording. -/
def ConferenceLiturgicalAuthorityByCanon838p3 (a : ConferenceLiturgicalAuthority2017Case) : Prop :=
  ConferenceLiturgicalAuthorityByCanon838p3_2017 a

theorem canon838p3_archive_conference_publication_needs_prior_confirmation
    (a : ConferenceLiturgicalAuthority2017Case) (rule : ConferenceLiturgicalAuthorityByCanon838p3 a)
    (published : a.conferenceActuallyPublishesLiturgicalBook) :
    a.bookContainsVersionsApprovedByThisConference ∧
      a.versionFaithfullyPreparedInVernacular ∧ a.versionSuitablyAccommodatedWithinDefinedLimits ∧
      a.publishedForRegionWithinConferenceResponsibility ∧
      a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication := rule.2.2.2.2 published

theorem canon838p3_magnum_principium_2017_conference_publication_needs_prior_confirmation
    (a : ConferenceLiturgicalAuthority2017Case) (rule : ConferenceLiturgicalAuthorityByCanon838p3_2017 a)
    (published : a.conferenceActuallyPublishesLiturgicalBook) :
    a.bookContainsVersionsApprovedByThisConference ∧
      a.versionFaithfullyPreparedInVernacular ∧ a.versionSuitablyAccommodatedWithinDefinedLimits ∧
      a.publishedForRegionWithinConferenceResponsibility ∧
      a.apostolicSeeConfirmationOfThisBookObtainedBeforePublication := rule.2.2.2.2 published

structure ConfirmatioCaseByPostquamSummusPontifex2021 where
  decree2021Applies : Prop
  translationOfLiturgicalOrBiblicalTexts : Prop
  adaptationAlreadyProvidedForInTypicalLiturgicalBooks : Prop
  liturgicalBookActuallyPublished : Prop
  confirmationOfThisBookObtainedBeforePublication : Prop
  actualConfirmatioByApostolicSee : Prop
  legitimateConferenceApprovalProcedureCompletedBeforeConfirmatio : Prop
  reviewLanguageAdoptionAndExtentOfUse : Prop
  reviewTranslationCriteria : Prop
  reviewTextualIntegrityAndCorrespondenceWithTypicalBooks : Prop
  reviewImplementationOfOptionsAlreadyProvidedFor : Prop
  lectionary : Prop
  lectionaryPericopesAndApparatusCorrespondToTypicalRomanRiteOrdering : Prop
  translationOfSacramentalFormula : Prop
  supremePontiffApprovalOfTranslatedFormulaBeforeConfirmatio : Prop

def SupplementaryConfirmatioByPostquamSummusPontifex2021
    (a : ConfirmatioCaseByPostquamSummusPontifex2021) : Prop :=
  a.decree2021Applies ∧
    (a.translationOfLiturgicalOrBiblicalTexts ∨ a.adaptationAlreadyProvidedForInTypicalLiturgicalBooks) →
      (a.liturgicalBookActuallyPublished → a.confirmationOfThisBookObtainedBeforePublication) ∧
      (a.actualConfirmatioByApostolicSee →
        a.legitimateConferenceApprovalProcedureCompletedBeforeConfirmatio ∧
        a.reviewLanguageAdoptionAndExtentOfUse ∧ a.reviewTranslationCriteria ∧
        a.reviewTextualIntegrityAndCorrespondenceWithTypicalBooks ∧
        a.reviewImplementationOfOptionsAlreadyProvidedFor ∧
        (a.lectionary → a.lectionaryPericopesAndApparatusCorrespondToTypicalRomanRiteOrdering) ∧
        (a.translationOfSacramentalFormula → a.supremePontiffApprovalOfTranslatedFormulaBeforeConfirmatio))

theorem canon838p3_2021_confirmation_uses_lawful_approval_and_required_checks
    (a : ConfirmatioCaseByPostquamSummusPontifex2021)
    (rule : SupplementaryConfirmatioByPostquamSummusPontifex2021 a)
    (scope : a.decree2021Applies ∧
      (a.translationOfLiturgicalOrBiblicalTexts ∨ a.adaptationAlreadyProvidedForInTypicalLiturgicalBooks))
    (granted : a.actualConfirmatioByApostolicSee) :
    a.legitimateConferenceApprovalProcedureCompletedBeforeConfirmatio ∧
      a.reviewLanguageAdoptionAndExtentOfUse ∧ a.reviewTranslationCriteria ∧
      a.reviewTextualIntegrityAndCorrespondenceWithTypicalBooks ∧
      a.reviewImplementationOfOptionsAlreadyProvidedFor :=
  let h := (rule scope).2 granted
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem canon838p3_2021_confirmation_of_sacramental_formula_requires_prior_papal_approval
    (a : ConfirmatioCaseByPostquamSummusPontifex2021)
    (rule : SupplementaryConfirmatioByPostquamSummusPontifex2021 a)
    (scope : a.decree2021Applies ∧
      (a.translationOfLiturgicalOrBiblicalTexts ∨ a.adaptationAlreadyProvidedForInTypicalLiturgicalBooks))
    (granted : a.actualConfirmatioByApostolicSee) (formula : a.translationOfSacramentalFormula) :
    a.supremePontiffApprovalOfTranslatedFormulaBeforeConfirmatio :=
  ((rule scope).2 granted).2.2.2.2.2.2 formula

structure DiocesanLiturgicalAuthorityCase where
  diocesanBishop : Prop
  churchEntrustedToThisBishop : Prop
  bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence : Prop
  norm : Type
  normConcernsLiturgy : norm → Prop
  normWithinBishopsLegalCompetence : norm → Prop
  bishopActuallyIssuedNormForEntrustedChurch : norm → Prop
  person : Type
  personSubjectToNormInEntrustedChurch : person → Prop
  personBoundByNorm : person → norm → Prop

def DiocesanLiturgicalAuthorityByCanon838p4 (a : DiocesanLiturgicalAuthorityCase) : Prop :=
  a.diocesanBishop ∧ a.churchEntrustedToThisBishop →
    a.bishopHasAuthorityToIssueLiturgicalNormsWithinCompetence ∧
      (∀ n, a.normConcernsLiturgy n → a.normWithinBishopsLegalCompetence n →
        a.bishopActuallyIssuedNormForEntrustedChurch n →
          ∀ p, a.personSubjectToNormInEntrustedChurch p → a.personBoundByNorm p n)

theorem canon838p4_archive_bishop_issues_binding_norms_within_competence
    (a : DiocesanLiturgicalAuthorityCase) (rule : DiocesanLiturgicalAuthorityByCanon838p4 a)
    (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (n : a.norm) (liturgical : a.normConcernsLiturgy n) (competent : a.normWithinBishopsLegalCompetence n)
    (issued : a.bishopActuallyIssuedNormForEntrustedChurch n) (p : a.person)
    (subject : a.personSubjectToNormInEntrustedChurch p) :
    a.personBoundByNorm p n := (rule scope).2 n liturgical competent issued p subject

theorem canon838p4_magnum_principium_2017_bishop_issues_binding_norms_within_competence
    (a : DiocesanLiturgicalAuthorityCase) (rule : DiocesanLiturgicalAuthorityByCanon838p4 a)
    (scope : a.diocesanBishop ∧ a.churchEntrustedToThisBishop)
    (n : a.norm) (liturgical : a.normConcernsLiturgy n) (competent : a.normWithinBishopsLegalCompetence n)
    (issued : a.bishopActuallyIssuedNormForEntrustedChurch n) (p : a.person)
    (subject : a.personSubjectToNormInEntrustedChurch p) :
    a.personBoundByNorm p n := (rule scope).2 n liturgical competent issued p subject

inductive SacramentKind where
  | baptism | confirmation | eucharist | penance | anointing | orders | matrimony
  deriving DecidableEq, Repr

inductive SanctifyingRole where
  | bishop | presbyter | deacon | faithful | parent
  deriving DecidableEq, Repr

/-- Source-relative theological description; the supplied propositions do not
constitute an independent judgment of sacramental validity. -/
structure SanctifyingLiturgyByCanon834p1 where
  exercisesChristPriestlyOffice : Prop
  sanctificationSignifiedByVisibleSigns : Prop
  sanctificationEffectedInMannerProperToEachSign : Prop
  wholePublicWorshipOfGodByMysticalBodyHeadAndMembers : Prop
  churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy : Prop

def SanctifyingLiturgy (l : SanctifyingLiturgyByCanon834p1) : Prop :=
  l.exercisesChristPriestlyOffice ∧ l.sanctificationSignifiedByVisibleSigns ∧
    l.sanctificationEffectedInMannerProperToEachSign ∧
    l.wholePublicWorshipOfGodByMysticalBodyHeadAndMembers ∧
    l.churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy

theorem canon834p1_liturgy_exercises_christ_priestly_office_and_sanctifies_by_signs
    (l : SanctifyingLiturgyByCanon834p1) (h : SanctifyingLiturgy l) :
    l.exercisesChristPriestlyOffice ∧ l.sanctificationSignifiedByVisibleSigns ∧
    l.sanctificationEffectedInMannerProperToEachSign ∧
    l.wholePublicWorshipOfGodByMysticalBodyHeadAndMembers ∧
    l.churchFulfillsSanctifyingFunctionInParticularWayThroughSacredLiturgy := h

structure PublicLiturgicalAct where
  personsLegitimatelyDeputated : Prop
  actsApprovedByEcclesiasticalAuthority : Prop
  performedInNameOfChurch : Prop

def PublicWorshipByCanon834p2 (a : PublicLiturgicalAct) : Prop :=
  a.personsLegitimatelyDeputated /\ a.actsApprovedByEcclesiasticalAuthority /\
    a.performedInNameOfChurch

theorem canon834p2_public_worship_requires_deputated_persons_and_approved_act
    (a : PublicLiturgicalAct) (h : PublicWorshipByCanon834p2 a) :
    a.personsLegitimatelyDeputated /\ a.actsApprovedByEcclesiasticalAuthority /\
      a.performedInNameOfChurch := h

structure SanctifyingMinistryByCanon835 where
  bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch : Prop
  bishopsExerciseSanctifyingFunctionInFirstPlace : Prop
  bishopsAreHighPriests : Prop
  bishopsPrincipalDispensersOfMysteriesOfGod : Prop
  presbyterServesUnderBishopAuthority : Prop
  presbytersExerciseSanctifyingFunction : Prop
  presbytersShareInChristsPriesthood : Prop
  presbytersAreChristsMinisters : Prop
  presbytersConsecratedToCelebrateDivineWorship : Prop
  presbytersConsecratedToSanctifyPeople : Prop
  deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts : Prop
  otherFaithfulHaveOwnPartInSanctifyingFunction : Prop
  otherFaithfulActivelyParticipateInLiturgyInOwnWay : Prop
  otherFaithfulParticipationEspeciallyEucharistic : Prop
  parentsShareInSanctifyingFunctionInParticularWay : Prop
  parentsLeadConjugalLifeInChristianSpirit : Prop
  parentsProvideChristianEducationOfChildren : Prop

def BishopLiturgicalModerationByCanon835p1 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch ∧
    m.bishopsExerciseSanctifyingFunctionInFirstPlace ∧ m.bishopsAreHighPriests ∧
    m.bishopsPrincipalDispensersOfMysteriesOfGod

def PresbyterSanctifyingMinistryByCanon835p2 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.presbyterServesUnderBishopAuthority ∧ m.presbytersExerciseSanctifyingFunction ∧
    m.presbytersShareInChristsPriesthood ∧ m.presbytersAreChristsMinisters ∧
    m.presbytersConsecratedToCelebrateDivineWorship ∧ m.presbytersConsecratedToSanctifyPeople

def DeaconSanctifyingParticipationByCanon835p3 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts

def OtherFaithfulSanctifyingRoleByCanon835p4 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.otherFaithfulHaveOwnPartInSanctifyingFunction ∧
    m.otherFaithfulActivelyParticipateInLiturgyInOwnWay ∧
    m.otherFaithfulParticipationEspeciallyEucharistic

def ParentSanctifyingRoleByCanon835p4 (m : SanctifyingMinistryByCanon835) : Prop :=
  m.parentsShareInSanctifyingFunctionInParticularWay ∧
    m.parentsLeadConjugalLifeInChristianSpirit ∧ m.parentsProvideChristianEducationOfChildren

def FaithfulSanctifyingParticipationByCanon835p4 (m : SanctifyingMinistryByCanon835) : Prop :=
  OtherFaithfulSanctifyingRoleByCanon835p4 m ∧ ParentSanctifyingRoleByCanon835p4 m

def SanctifyingRolesByCanon835 (m : SanctifyingMinistryByCanon835) : Prop :=
  BishopLiturgicalModerationByCanon835p1 m ∧ PresbyterSanctifyingMinistryByCanon835p2 m ∧
    DeaconSanctifyingParticipationByCanon835p3 m ∧ FaithfulSanctifyingParticipationByCanon835p4 m

theorem canon835p1_bishop_moderates_promotes_and_guards_liturgy
    (m : SanctifyingMinistryByCanon835) (h : BishopLiturgicalModerationByCanon835p1 m) :
    m.bishopModeratesPromotesAndGuardsEntireLiturgicalLifeInEntrustedChurch ∧
      m.bishopsExerciseSanctifyingFunctionInFirstPlace ∧ m.bishopsAreHighPriests ∧
      m.bishopsPrincipalDispensersOfMysteriesOfGod := h

theorem canon835p2_presbyter_sanctifies_under_bishop_authority
    (m : SanctifyingMinistryByCanon835) (h : PresbyterSanctifyingMinistryByCanon835p2 m) :
    m.presbyterServesUnderBishopAuthority ∧ m.presbytersExerciseSanctifyingFunction ∧
      m.presbytersShareInChristsPriesthood ∧ m.presbytersAreChristsMinisters ∧
      m.presbytersConsecratedToCelebrateDivineWorship ∧ m.presbytersConsecratedToSanctifyPeople := h

theorem canon835p3_deacon_participates_according_to_law
    (m : SanctifyingMinistryByCanon835) (h : DeaconSanctifyingParticipationByCanon835p3 m) :
    m.deaconsHavePartInCelebrationOfDivineWorshipAccordingToLegalPrescripts := h

theorem canon835p4_faithful_and_parents_participate_in_sanctifying_mission
    (m : SanctifyingMinistryByCanon835) (h : FaithfulSanctifyingParticipationByCanon835p4 m) :
    OtherFaithfulSanctifyingRoleByCanon835p4 m ∧ ParentSanctifyingRoleByCanon835p4 m := h

theorem canon835_distinguishes_episcopal_presbyteral_diaconal_and_faithful_roles
    (m : SanctifyingMinistryByCanon835) (h : SanctifyingRolesByCanon835 m) :
    BishopLiturgicalModerationByCanon835p1 m ∧ PresbyterSanctifyingMinistryByCanon835p2 m ∧
      DeaconSanctifyingParticipationByCanon835p3 m ∧ FaithfulSanctifyingParticipationByCanon835p4 m := h

structure FaithGroundedWorshipByCanon836 where
  worshipProceedsFromFaith : Prop
  worshipRestsOnFaith : Prop
  christianWorshipExercisesCommonPriesthoodOfFaithful : Prop
  sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith : Prop
  ministryOfWordEspeciallyServesThisCharge : Prop
  ministryOfWordGivesBirthToFaithAndNourishesFaith : Prop

def FaithGroundedWorship (w : FaithGroundedWorshipByCanon836) : Prop :=
  w.worshipProceedsFromFaith ∧ w.worshipRestsOnFaith ∧
    w.christianWorshipExercisesCommonPriesthoodOfFaithful ∧
    w.sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith ∧
    w.ministryOfWordEspeciallyServesThisCharge ∧ w.ministryOfWordGivesBirthToFaithAndNourishesFaith

theorem canon836_ministers_nourish_faith_that_underlies_worship
    (w : FaithGroundedWorshipByCanon836) (h : FaithGroundedWorship w) :
    w.worshipProceedsFromFaith ∧ w.worshipRestsOnFaith ∧
      w.christianWorshipExercisesCommonPriesthoodOfFaithful ∧
      w.sacredMinistersChargedDiligentlyToArouseAndEnlightenFaith ∧
      w.ministryOfWordEspeciallyServesThisCharge ∧ w.ministryOfWordGivesBirthToFaithAndNourishesFaith := h

structure OtherSanctifyingMeansByCanon839 where
  churchSanctifiesByPrayersPetitioningGodForFaithfulToBeSanctifiedInTruth : Prop
  churchSanctifiesByWorksOfPenance : Prop
  churchSanctifiesByWorksOfCharity : Prop
  worksOfPenanceAndCharityGreatlyHelpRootKingdomOfChristInSouls : Prop
  worksOfPenanceAndCharityGreatlyHelpStrengthenKingdomOfChristInSouls : Prop
  worksOfPenanceAndCharityContributeToSalvationOfWorld : Prop

/-- Describes prayers and works as additional sanctifying means of the
Church, without requiring every individual action to use all of them. -/
def OtherSanctifyingMeansByCanon839p1 (m : OtherSanctifyingMeansByCanon839) : Prop :=
  m.churchSanctifiesByPrayersPetitioningGodForFaithfulToBeSanctifiedInTruth ∧
  m.churchSanctifiesByWorksOfPenance ∧ m.churchSanctifiesByWorksOfCharity ∧
  m.worksOfPenanceAndCharityGreatlyHelpRootKingdomOfChristInSouls ∧
  m.worksOfPenanceAndCharityGreatlyHelpStrengthenKingdomOfChristInSouls ∧
  m.worksOfPenanceAndCharityContributeToSalvationOfWorld

structure DevotionalNormOversightCase where
  ordinary : Type
  devotion : Type
  localOrdinaryHasOversightOf : ordinary → devotion → Prop
  isPrayerOfChristianPeople : devotion → Prop
  isPiousExerciseOfChristianPeople : devotion → Prop
  isSacredExerciseOfChristianPeople : devotion → Prop
  chargedToEnsureFullConformityWithChurchNorms : ordinary → devotion → Prop
  actuallyFullyConformsToChurchNorms : devotion → Prop

/-- The local ordinary's charge of care applies to each covered devotional
activity; the duty does not itself establish actual conformity. -/
def DevotionalNormOversightByCanon839p2 (m : DevotionalNormOversightCase) : Prop :=
  ∀ ordinary devotion, m.localOrdinaryHasOversightOf ordinary devotion →
    (m.isPrayerOfChristianPeople devotion ∨ m.isPiousExerciseOfChristianPeople devotion ∨
      m.isSacredExerciseOfChristianPeople devotion) →
    m.chargedToEnsureFullConformityWithChurchNorms ordinary devotion

theorem canon839p1_prayer_penitence_and_charity_are_sanctifying_means
    (m : OtherSanctifyingMeansByCanon839) (h : OtherSanctifyingMeansByCanon839p1 m) :
    m.churchSanctifiesByPrayersPetitioningGodForFaithfulToBeSanctifiedInTruth ∧
      m.churchSanctifiesByWorksOfPenance ∧ m.churchSanctifiesByWorksOfCharity ∧
      m.worksOfPenanceAndCharityGreatlyHelpRootKingdomOfChristInSouls ∧
      m.worksOfPenanceAndCharityGreatlyHelpStrengthenKingdomOfChristInSouls ∧
      m.worksOfPenanceAndCharityContributeToSalvationOfWorld := h

theorem canon839p2_ordinary_preserves_conformity_of_devotions_to_norms
    (m : DevotionalNormOversightCase) (h : DevotionalNormOversightByCanon839p2 m)
    (ordinary : m.ordinary) (devotion : m.devotion)
    (oversight : m.localOrdinaryHasOversightOf ordinary devotion)
    (covered : m.isPrayerOfChristianPeople devotion ∨ m.isPiousExerciseOfChristianPeople devotion ∨
      m.isSacredExerciseOfChristianPeople devotion) :
    m.chargedToEnsureFullConformityWithChurchNorms ordinary devotion :=
  h ordinary devotion oversight covered

structure NewCovenantSacramentByCanon840 where
  institutedByChristTheLord : Prop
  entrustedToChurch : Prop
  actionsOfChristAndChurch : Prop
  areSignsAndMeans : Prop
  expressFaith : Prop
  strengthenFaith : Prop
  renderWorshipToGod : Prop
  effectHumanSanctification : Prop
  contributeGreatlyToEstablishEcclesialCommunion : Prop
  contributeGreatlyToStrengthenEcclesialCommunion : Prop
  contributeGreatlyToManifestEcclesialCommunion : Prop
  celebration : Type
  participant : Type
  sacredMinisterInCelebration : celebration → participant → Prop
  otherChristianFaithfulInCelebration : celebration → participant → Prop
  owesGreatestVeneration : celebration → participant → Prop
  owesDueDiligence : celebration → participant → Prop
  actuallyUsesGreatestVeneration : celebration → participant → Prop
  actuallyUsesDueDiligence : celebration → participant → Prop

/-- Canon 840 describes the sacraments and imposes a duty of veneration
and diligence on participants. Concrete observance and validity are separate. -/
def SacramentalCelebrationByCanon840 (s : NewCovenantSacramentByCanon840) : Prop :=
  s.institutedByChristTheLord ∧ s.entrustedToChurch ∧ s.actionsOfChristAndChurch ∧
  s.areSignsAndMeans ∧ s.expressFaith ∧ s.strengthenFaith ∧
  s.renderWorshipToGod ∧ s.effectHumanSanctification ∧
  s.contributeGreatlyToEstablishEcclesialCommunion ∧
  s.contributeGreatlyToStrengthenEcclesialCommunion ∧
  s.contributeGreatlyToManifestEcclesialCommunion ∧
  (∀ celebration participant,
    (s.sacredMinisterInCelebration celebration participant ∨
      s.otherChristianFaithfulInCelebration celebration participant) →
    s.owesGreatestVeneration celebration participant ∧
      s.owesDueDiligence celebration participant)

theorem canon840_sacraments_express_faith_and_build_communion_with_due_care
    (s : NewCovenantSacramentByCanon840) (h : SacramentalCelebrationByCanon840 s)
    (celebration : s.celebration) (participant : s.participant)
    (covered : s.sacredMinisterInCelebration celebration participant ∨
      s.otherChristianFaithfulInCelebration celebration participant) :
    s.expressFaith ∧ s.strengthenFaith ∧
      s.contributeGreatlyToEstablishEcclesialCommunion ∧
      s.contributeGreatlyToStrengthenEcclesialCommunion ∧
      s.contributeGreatlyToManifestEcclesialCommunion ∧
      s.owesGreatestVeneration celebration participant ∧
      s.owesDueDiligence celebration participant := by
  rcases h with ⟨_, _, _, _, express, strengthen, _, _, establish, maintain, manifest, duty⟩
  exact ⟨express, strengthen, establish, maintain, manifest, duty celebration participant covered⟩

structure LiturgicalAssemblyByCanon837 where
  celebrationIsEcclesialNotPrivate : Prop
  churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops : Prop
  belongsToWholeChurchBody : Prop
  manifestsAndAffectsWholeChurchBody : Prop
  touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation : Prop
  liturgicalActionByNatureEntailsCommonCelebration : Prop
  commonCelebrationPossible : Prop
  boundToCelebrateWithPresenceOfFaithful : Prop
  boundToCelebrateWithActiveParticipationOfFaithful : Prop

def EcclesialNatureByCanon837p1 (a : LiturgicalAssemblyByCanon837) : Prop :=
  a.celebrationIsEcclesialNotPrivate ∧
    a.churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops ∧
    a.belongsToWholeChurchBody ∧ a.manifestsAndAffectsWholeChurchBody ∧
    a.touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation

def CommonParticipationByCanon837p2 (a : LiturgicalAssemblyByCanon837) : Prop :=
  a.liturgicalActionByNatureEntailsCommonCelebration ∧ a.commonCelebrationPossible →
    a.boundToCelebrateWithPresenceOfFaithful ∧ a.boundToCelebrateWithActiveParticipationOfFaithful

def EcclesialLiturgicalAssembly (a : LiturgicalAssemblyByCanon837) : Prop :=
  EcclesialNatureByCanon837p1 a ∧ CommonParticipationByCanon837p2 a

theorem canon837_liturgy_is_ecclesial_and_fosters_common_active_participation
    (a : LiturgicalAssemblyByCanon837) (h : EcclesialLiturgicalAssembly a) :
    EcclesialNatureByCanon837p1 a ∧ CommonParticipationByCanon837p2 a := h

theorem canon837p1_liturgy_is_the_action_of_the_whole_church
    (a : LiturgicalAssemblyByCanon837) (h : EcclesialNatureByCanon837p1 a) :
    a.celebrationIsEcclesialNotPrivate ∧
    a.churchIsSacramentOfUnityHolyPeopleGatheredAndOrderedUnderBishops ∧
    a.belongsToWholeChurchBody ∧ a.manifestsAndAffectsWholeChurchBody ∧
    a.touchesIndividualMembersDifferentlyAccordingToOrderFunctionAndActualParticipation := h

theorem canon837p2_common_celebration_requires_presence_and_active_participation
    (a : LiturgicalAssemblyByCanon837) (rule : CommonParticipationByCanon837p2 a)
    (scope : a.liturgicalActionByNatureEntailsCommonCelebration ∧ a.commonCelebrationPossible) :
    a.boundToCelebrateWithPresenceOfFaithful ∧ a.boundToCelebrateWithActiveParticipationOfFaithful := rule scope

inductive SacramentalNormDomain where
  | validityRequirements
  | licitCelebration
  | licitAdministration
  | licitReception
  | celebrationOrder
  deriving DecidableEq, Repr

/-- Required authority role, which can be occupied by the same authority
in distinct norm domains. -/
inductive NormMakingAuthority where
  | supremeEcclesiasticalAuthority
  | competentEcclesiasticalAuthority
  deriving DecidableEq, Repr

def authorityForSacramentalNormDomain : SacramentalNormDomain -> NormMakingAuthority
  | .validityRequirements => .supremeEcclesiasticalAuthority
  | .licitCelebration => .competentEcclesiasticalAuthority
  | .licitAdministration => .competentEcclesiasticalAuthority
  | .licitReception => .competentEcclesiasticalAuthority
  | .celebrationOrder => .competentEcclesiasticalAuthority

theorem canon841_validity_rulemaking_is_reserved_separately
    (domain : SacramentalNormDomain) (validity : domain = .validityRequirements) :
    authorityForSacramentalNormDomain domain = .supremeEcclesiasticalAuthority := by
  cases domain <;> simp_all [authorityForSacramentalNormDomain]

theorem canon841_licit_rulemaking_uses_competent_authority
    (domain : SacramentalNormDomain) (liceity : domain ≠ .validityRequirements) :
    authorityForSacramentalNormDomain domain = .competentEcclesiasticalAuthority := by
  cases domain <;> simp_all [authorityForSacramentalNormDomain]

structure SacramentalNormAuthorityByCanon841 where
  sacramentsSameForUniversalChurch : Prop
  sacramentsBelongToDivineDeposit : Prop
  authority : Type
  isSupremeEcclesiasticalAuthority : authority → Prop
  competentUnderCanon838p3p4 : authority → SacramentalNormDomain → Prop
  mayApproveValidityRequirements : authority → Prop
  mayDefineValidityRequirements : authority → Prop
  mayDetermineRules : authority → SacramentalNormDomain → Prop

def SacramentalNormAllocation (n : SacramentalNormAuthorityByCanon841) : Prop :=
  n.sacramentsSameForUniversalChurch ∧ n.sacramentsBelongToDivineDeposit ∧
    (∀ a, (n.mayApproveValidityRequirements a ↔ n.isSupremeEcclesiasticalAuthority a) ∧
      (n.mayDefineValidityRequirements a ↔ n.isSupremeEcclesiasticalAuthority a) ∧
      (n.mayDetermineRules a .validityRequirements ↔ n.isSupremeEcclesiasticalAuthority a)) ∧
    (∀ a domain, domain ≠ .validityRequirements →
      (n.mayDetermineRules a domain ↔
        n.isSupremeEcclesiasticalAuthority a ∨ n.competentUnderCanon838p3p4 a domain))

theorem canon841_separates_supreme_validity_norms_from_licit_use_norms
    (n : SacramentalNormAuthorityByCanon841) (h : SacramentalNormAllocation n)
    (a : n.authority) (domain : SacramentalNormDomain) (licit : domain ≠ .validityRequirements) :
    (n.mayApproveValidityRequirements a ↔ n.isSupremeEcclesiasticalAuthority a) ∧
      (n.mayDefineValidityRequirements a ↔ n.isSupremeEcclesiasticalAuthority a) ∧
      (n.mayDetermineRules a domain ↔
        n.isSupremeEcclesiasticalAuthority a ∨ n.competentUnderCanon838p3p4 a domain) :=
  ⟨(h.2.2.1 a).1, (h.2.2.1 a).2.1, h.2.2.2 a domain licit⟩

structure SacramentalAccessByCanon842 where
  baptismConfirmationAndMostHolyEucharistInterrelated : Prop
  baptismReceived : Prop
  confirmationReceived : Prop
  mostHolyEucharistReceived : Prop
  fullChristianInitiation : Prop

structure OtherSacramentAdmissionCase where
  sacrament : SacramentKind
  baptismReceivedBeforeAdmission : Prop
  admissionAttempted : Prop
  validlyAdmitted : Prop

/-- Baptism is a necessary condition for valid admission to the other
sacraments. This does not decide any remaining validity requirements. -/
def OtherSacramentAdmission (a : OtherSacramentAdmissionCase) : Prop :=
  a.sacrament ≠ .baptism → a.validlyAdmitted → a.baptismReceivedBeforeAdmission

def FullInitiation (a : SacramentalAccessByCanon842) : Prop :=
  a.fullChristianInitiation

/-- The source asserts the interrelation and necessity of all three
sacraments for full Christian initiation. -/
def InitiationSacramentsByCanon842p2 (a : SacramentalAccessByCanon842) : Prop :=
  a.baptismConfirmationAndMostHolyEucharistInterrelated ∧
    (FullInitiation a → a.baptismReceived ∧ a.confirmationReceived ∧ a.mostHolyEucharistReceived)

theorem canon842p1_baptism_is_required_for_admission_to_other_sacraments
    (a : OtherSacramentAdmissionCase) (h : OtherSacramentAdmission a)
    (other : a.sacrament ≠ .baptism) (admitted : a.validlyAdmitted) :
    a.baptismReceivedBeforeAdmission := h other admitted

theorem canon842p1_unbaptized_person_cannot_be_admitted_under_this_rule
    (a : OtherSacramentAdmissionCase) (h : OtherSacramentAdmission a)
    (other : a.sacrament ≠ .baptism) (notBaptized : Not a.baptismReceivedBeforeAdmission) :
    Not a.validlyAdmitted :=
  fun admitted => notBaptized (h other admitted)

theorem canon842p2_full_initiation_names_baptism_confirmation_and_eucharist
    (a : SacramentalAccessByCanon842) (rule : InitiationSacramentsByCanon842p2 a)
    (h : FullInitiation a) :
    a.baptismReceived ∧ a.confirmationReceived ∧ a.mostHolyEucharistReceived := rule.2 h

structure SacramentalRequestByCanon843 where
  sacredMinisterToWhomRequestMade : Prop
  opportunePetition : Prop
  recipientProperlyDisposed : Prop
  recipientNotProhibitedByLaw : Prop
  sacredMinisterOwesNonDenial : Prop
  ministerAdministers : Prop

structure SacramentalPreparationCaseByCanon843 where
  actor : Type
  request : Type
  pastorOfSouls : actor → Prop
  otherChristianFaithful : actor → Prop
  careWithinRespectiveEcclesiasticalFunction : actor → request → Prop
  seeksSacrament : request → Prop
  owesCareForProperEvangelization : actor → request → Prop
  owesCareForCatecheticalPreparation : actor → request → Prop
  owesAttentionToNormsIssuedByCompetentAuthority : actor → request → Prop
  actuallyPreparedByEvangelizationAndCatechesis : request → Prop

def MustAdministerRequestedSacrament (r : SacramentalRequestByCanon843) : Prop :=
  (r.sacredMinisterToWhomRequestMade ∧ r.opportunePetition ∧
    r.recipientProperlyDisposed ∧ r.recipientNotProhibitedByLaw) →
    r.sacredMinisterOwesNonDenial

def SacramentalPreparationDuty (r : SacramentalPreparationCaseByCanon843) : Prop :=
  ∀ actor request, (r.pastorOfSouls actor ∨ r.otherChristianFaithful actor) →
    r.careWithinRespectiveEcclesiasticalFunction actor request →
    r.seeksSacrament request →
    r.owesCareForProperEvangelization actor request ∧
    r.owesCareForCatecheticalPreparation actor request ∧
    r.owesAttentionToNormsIssuedByCompetentAuthority actor request

theorem canon843p1_qualified_request_must_not_be_denied
    (r : SacramentalRequestByCanon843) (h : MustAdministerRequestedSacrament r)
    (request : r.sacredMinisterToWhomRequestMade ∧ r.opportunePetition ∧
      r.recipientProperlyDisposed ∧ r.recipientNotProhibitedByLaw) :
    r.sacredMinisterOwesNonDenial := h request

def nonqualifiedRequestByCanon843 : SacramentalRequestByCanon843 where
  sacredMinisterToWhomRequestMade := True
  opportunePetition := True
  recipientProperlyDisposed := True
  recipientNotProhibitedByLaw := False
  sacredMinisterOwesNonDenial := False
  ministerAdministers := False

theorem canon843p1_prohibition_blocks_the_mandatory_request_route :
    MustAdministerRequestedSacrament nonqualifiedRequestByCanon843 /\
      Not nonqualifiedRequestByCanon843.sacredMinisterOwesNonDenial := by
  constructor
  · intro qualified
    exact False.elim qualified.2.2.2
  · exact id

example : Not nonqualifiedRequestByCanon843.sacredMinisterOwesNonDenial := by
  exact (canon843p1_prohibition_blocks_the_mandatory_request_route).2

theorem canon843p2_pastoral_office_includes_evangilization_and_catechesis
    (r : SacramentalPreparationCaseByCanon843) (h : SacramentalPreparationDuty r)
    (actor : r.actor) (request : r.request)
    (covered : r.pastorOfSouls actor ∨ r.otherChristianFaithful actor)
    (office : r.careWithinRespectiveEcclesiasticalFunction actor request)
    (seeks : r.seeksSacrament request) :
    r.owesCareForProperEvangelization actor request ∧
      r.owesCareForCatecheticalPreparation actor request ∧
      r.owesAttentionToNormsIssuedByCompetentAuthority actor request :=
  h actor request covered office seeks

/-- Facts of one identified sacramental-sharing case. The licit
administration and reception facts concern this minister, recipient and
sacrament, and are independent of permission under a specified rule. -/
structure SacramentalAccessByCanon844 where
  person : Type
  church : Type
  minister : person
  recipient : person
  ministerChurch : church
  recipientChurch : church
  sacrament : SacramentKind
  isCatholicMinister : person → Prop
  isCatholicFaithful : person → Prop
  isNonCatholicChurchMinister : person → church → Prop
  isMemberOfChurch : person → church → Prop
  sacramentValidInChurch : church → SacramentKind → Prop
  ministerAdministersLicitly : Prop
  recipientReceivesLicitly : Prop
  physicallyImpossibleToApproachCatholicMinister : Prop
  morallyImpossibleToApproachCatholicMinister : Prop
  necessityRequiresReception : Prop
  trueSpiritualAdvantageSuggestsReception : Prop
  recipientMayReceiveUnderCanon844p2 : Prop
  ministerMayAdministerUnderCanon844p3 : Prop
  ministerMayAdministerUnderCanon844p4 : Prop
  dangerOfErrorAvoided : Prop
  dangerOfIndifferentismAvoided : Prop
  isEasternChurchWithoutFullCommunion : church → Prop
  recipientSeeksOnOwnAccord : Prop
  recipientProperlyDisposed : Prop
  apostolicSeeJudgesChurchEquivalentInSacramentalCondition : church → Prop
  isOtherChristianWithoutFullCommunionWithCatholicChurch : person → Prop
  dangerOfDeath : Prop
  /-- Reviewed grave and pressing necessity in this recipient/sacrament case,
  judged by the diocesan bishop or episcopal conference. -/
  graveNecessityJudgedByBishopOrConference : Prop
  /-- The recipient cannot approach a minister of the recipient's own community
  for the actual requested sacrament. -/
  cannotApproachOwnCommunityMinister : Prop
  /-- Manifestation of Catholic faith concerning the actual requested sacrament. -/
  recipientManifestsCatholicSacramentalFaith : Prop
  qualifiedSubstituteBaptismMinisterUnderCanon861p2 : Prop
  lawfulRecipientRouteUnderBaptismCanons864To869 : Prop
  mixedMarriageSpecificNormsAuthorizeThisCase : Prop

def SacramentalAccessByCanon844.catholicMinister (a : SacramentalAccessByCanon844) : Prop :=
  a.isCatholicMinister a.minister

def SacramentalAccessByCanon844.catholicFaithfulRecipient (a : SacramentalAccessByCanon844) : Prop :=
  a.isCatholicFaithful a.recipient

def SacramentalAccessByCanon844.nonCatholicMinister (a : SacramentalAccessByCanon844) : Prop :=
  a.isNonCatholicChurchMinister a.minister a.ministerChurch ∧ Not a.catholicMinister

def SacramentalAccessByCanon844.nonCatholicMinisterSacramentValid (a : SacramentalAccessByCanon844) : Prop :=
  a.sacramentValidInChurch a.ministerChurch a.sacrament

def SacramentalAccessByCanon844.eligiblePenanceEucharistOrAnointing (a : SacramentalAccessByCanon844) : Prop :=
  a.sacrament = .penance ∨ a.sacrament = .eucharist ∨ a.sacrament = .anointing

def SacramentalAccessByCanon844.easternChurchWithoutFullCommunion (a : SacramentalAccessByCanon844) : Prop :=
  a.isMemberOfChurch a.recipient a.recipientChurch ∧
  a.isEasternChurchWithoutFullCommunion a.recipientChurch

def SacramentalAccessByCanon844.apostolicSeeJudgesOtherChurchEquivalent (a : SacramentalAccessByCanon844) : Prop :=
  a.isMemberOfChurch a.recipient a.recipientChurch ∧
  a.apostolicSeeJudgesChurchEquivalentInSacramentalCondition a.recipientChurch

def SacramentalAccessByCanon844.recipientIsOtherChristianWithoutFullCommunion
    (a : SacramentalAccessByCanon844) : Prop :=
  a.isOtherChristianWithoutFullCommunionWithCatholicChurch a.recipient

/-- Same-case conditions for the reception exception preserved by paragraph 1. -/
def Canon844p2Exception (a : SacramentalAccessByCanon844) : Prop :=
  a.catholicFaithfulRecipient ∧ a.nonCatholicMinister ∧
    a.nonCatholicMinisterSacramentValid ∧ a.eligiblePenanceEucharistOrAnointing ∧
    (a.physicallyImpossibleToApproachCatholicMinister ∨ a.morallyImpossibleToApproachCatholicMinister) ∧
    (a.necessityRequiresReception ∨ a.trueSpiritualAdvantageSuggestsReception) ∧
    a.dangerOfErrorAvoided ∧ a.dangerOfIndifferentismAvoided

/-- Same-case conditions for the two administration exception routes. -/
def Canon844p3Exception (a : SacramentalAccessByCanon844) : Prop :=
  a.catholicMinister ∧ a.eligiblePenanceEucharistOrAnointing ∧
    (a.easternChurchWithoutFullCommunion ∨ a.apostolicSeeJudgesOtherChurchEquivalent) ∧
    a.recipientSeeksOnOwnAccord ∧ a.recipientProperlyDisposed

def Canon844p4Exception (a : SacramentalAccessByCanon844) : Prop :=
  a.catholicMinister ∧ a.eligiblePenanceEucharistOrAnointing ∧
    a.recipientIsOtherChristianWithoutFullCommunion ∧
    (a.dangerOfDeath ∨ a.graveNecessityJudgedByBishopOrConference) ∧
    a.cannotApproachOwnCommunityMinister ∧ a.recipientSeeksOnOwnAccord ∧
    a.recipientManifestsCatholicSacramentalFaith ∧ a.recipientProperlyDisposed

def PreservedBaptismMinisterRouteByCanon844p1 (a : SacramentalAccessByCanon844) : Prop :=
  a.sacrament = .baptism ∧ a.qualifiedSubstituteBaptismMinisterUnderCanon861p2

/-- Specific recipient and mixed-marriage provisions have their own
requirements (cc. 864-869 and 1124-1127); these are supplied qualified
case facts, not permissions inferred from c. 844. -/
def PreservedBaptismRecipientRouteByCanon844p1 (a : SacramentalAccessByCanon844) : Prop :=
  a.sacrament = .baptism ∧ a.lawfulRecipientRouteUnderBaptismCanons864To869

def PreservedMixedMarriageRouteByCanon844p1 (a : SacramentalAccessByCanon844) : Prop :=
  a.sacrament = .matrimony ∧ a.mixedMarriageSpecificNormsAuthorizeThisCase

/-- Directional necessary conditions with the same-event statutory exception
routes preserved. Baptism and mixed marriage also have specific recipient
or celebration rules; no sufficiency for validity or liceity is asserted. -/
def CatholicOnlySacramentalLiceityByCanon844p1 (a : SacramentalAccessByCanon844) : Prop :=
  (a.catholicMinister ∧ a.ministerAdministersLicitly →
    a.catholicFaithfulRecipient ∨ Canon844p3Exception a ∨ Canon844p4Exception a ∨
    PreservedBaptismRecipientRouteByCanon844p1 a ∨
    PreservedMixedMarriageRouteByCanon844p1 a) ∧
  (a.catholicFaithfulRecipient ∧ a.recipientReceivesLicitly →
    a.catholicMinister ∨ Canon844p2Exception a ∨
    PreservedBaptismMinisterRouteByCanon844p1 a ∨ PreservedMixedMarriageRouteByCanon844p1 a)

theorem canon844p1_catholic_administration_preserves_statutory_exceptions
    (a : SacramentalAccessByCanon844) (h : CatholicOnlySacramentalLiceityByCanon844p1 a)
    (minister : a.catholicMinister) (licit : a.ministerAdministersLicitly) :
    a.catholicFaithfulRecipient ∨ Canon844p3Exception a ∨ Canon844p4Exception a ∨
      PreservedBaptismRecipientRouteByCanon844p1 a ∨
      PreservedMixedMarriageRouteByCanon844p1 a := h.1 ⟨minister, licit⟩

theorem canon844p1_catholic_reception_preserves_statutory_exceptions
    (a : SacramentalAccessByCanon844) (h : CatholicOnlySacramentalLiceityByCanon844p1 a)
    (recipient : a.catholicFaithfulRecipient) (licit : a.recipientReceivesLicitly) :
    a.catholicMinister ∨ Canon844p2Exception a ∨
      PreservedBaptismMinisterRouteByCanon844p1 a ∨ PreservedMixedMarriageRouteByCanon844p1 a :=
  h.2 ⟨recipient, licit⟩

/-- The provision supplies permission under this route. Facts of actual
receipt and actual liceity under all applicable law remain separate. -/
def NonCatholicMinisterReceptionByCanon844p2 (a : SacramentalAccessByCanon844) : Prop :=
  Canon844p2Exception a → a.recipientMayReceiveUnderCanon844p2

theorem canon844p2_qualified_catholic_reception_is_permitted
    (a : SacramentalAccessByCanon844) (rule : NonCatholicMinisterReceptionByCanon844p2 a)
    (qualified : Canon844p2Exception a) : a.recipientMayReceiveUnderCanon844p2 :=
  rule qualified

/-- Supplementary 1993 Ecumenical Directory nn.124 and 132. The
directory's applicability and legally classified case circumstances are
provided; neither proposition guarantees a sacrament's validity. -/
structure EcumenicalDirectory1993ReceptionCase where
  sharing : SacramentalAccessByCanon844
  directoryApplies : Prop
  legitimatelyDesiresCommunionWithEasternChristians : Prop
  easternChurchRestrictsSacramentalCommunionToItsOwnMembers : Prop
  owesCareToAvoidScandalAndSuspicionThroughNeglectOfEasternUsage : Prop
  owesRespectForEasternDisciplineAsFarAsPossible : Prop
  owesAbstentionFromRestrictedCommunion : Prop
  requestInCircumstancesUnderDirectory130And131 : Prop
  lawfullyRequestsThisSacramentUnderDirectory132 : Prop
  actualMinisterKnownValidlyOrdainedAccordingToCatholicTeaching : Prop

def EasternDisciplineByEcumenicalDirectory1993n124 (c : EcumenicalDirectory1993ReceptionCase) : Prop :=
  c.directoryApplies ∧ c.sharing.catholicFaithfulRecipient ∧ c.sharing.sacrament = .eucharist ∧
    c.sharing.isEasternChurchWithoutFullCommunion c.sharing.ministerChurch →
    c.owesCareToAvoidScandalAndSuspicionThroughNeglectOfEasternUsage ∧
    (c.legitimatelyDesiresCommunionWithEasternChristians →
      c.owesRespectForEasternDisciplineAsFarAsPossible ∧
      (c.easternChurchRestrictsSacramentalCommunionToItsOwnMembers →
        c.owesAbstentionFromRestrictedCommunion))

def RequestConditionByEcumenicalDirectory1993n132 (c : EcumenicalDirectory1993ReceptionCase) : Prop :=
  c.directoryApplies ∧ c.sharing.catholicFaithfulRecipient ∧
    c.sharing.eligiblePenanceEucharistOrAnointing ∧
    c.requestInCircumstancesUnderDirectory130And131 ∧ c.lawfullyRequestsThisSacramentUnderDirectory132 →
    c.sharing.nonCatholicMinisterSacramentValid ∨ c.actualMinisterKnownValidlyOrdainedAccordingToCatholicTeaching

theorem directory1993n124_requires_respecting_eastern_restriction
    (c : EcumenicalDirectory1993ReceptionCase) (rule : EasternDisciplineByEcumenicalDirectory1993n124 c)
    (scope : c.directoryApplies ∧ c.sharing.catholicFaithfulRecipient ∧ c.sharing.sacrament = .eucharist ∧
      c.sharing.isEasternChurchWithoutFullCommunion c.sharing.ministerChurch)
    (desire : c.legitimatelyDesiresCommunionWithEasternChristians)
    (restricted : c.easternChurchRestrictsSacramentalCommunionToItsOwnMembers) :
    c.owesAbstentionFromRestrictedCommunion := ((rule scope).2 desire).2 restricted

theorem directory1993n132_lawful_request_requires_valid_church_or_ordained_minister
    (c : EcumenicalDirectory1993ReceptionCase) (rule : RequestConditionByEcumenicalDirectory1993n132 c)
    (scope : c.directoryApplies ∧ c.sharing.catholicFaithfulRecipient ∧
      c.sharing.eligiblePenanceEucharistOrAnointing ∧
      c.requestInCircumstancesUnderDirectory130And131 ∧ c.lawfullyRequestsThisSacramentUnderDirectory132) :
    c.sharing.nonCatholicMinisterSacramentValid ∨ c.actualMinisterKnownValidlyOrdainedAccordingToCatholicTeaching :=
  rule scope

/-- The statutory administration route for the three specified sacraments
and either named Church category. Permission under this paragraph is
separate from actual administration and full liceity under applicable law. -/
def EasternChurchCatholicMinisterByCanon844p3 (a : SacramentalAccessByCanon844) : Prop :=
  a.ministerMayAdministerUnderCanon844p3 ↔ Canon844p3Exception a

theorem canon844p3_named_church_member_has_scoped_administration_permission
    (a : SacramentalAccessByCanon844) (rule : EasternChurchCatholicMinisterByCanon844p3 a)
    (qualified : Canon844p3Exception a) : a.ministerMayAdministerUnderCanon844p3 :=
  rule.mpr qualified

/-- Supplementary 1993 Ecumenical Directory n.125, a distinct reviewed
Eastern administration case; its disciplinary duties are not inferred to
apply to all other Churches or to establish actual sacramental liceity. -/
structure EcumenicalDirectory1993AdministrationCase where
  sharing : SacramentalAccessByCanon844
  directoryApplies : Prop
  owesDueConsiderationForEasternDisciplineOfOwnFaithful : Prop
  owesAvoidanceOfAnyAppearanceOfProselytism : Prop

def EasternAdministrationDisciplineByEcumenicalDirectory1993n125
    (c : EcumenicalDirectory1993AdministrationCase) : Prop :=
  c.directoryApplies ∧ c.sharing.catholicMinister ∧ c.sharing.eligiblePenanceEucharistOrAnointing ∧
    c.sharing.easternChurchWithoutFullCommunion ∧ c.sharing.recipientSeeksOnOwnAccord ∧
    c.sharing.recipientProperlyDisposed →
    c.owesDueConsiderationForEasternDisciplineOfOwnFaithful ∧ c.owesAvoidanceOfAnyAppearanceOfProselytism

theorem directory1993n125_eastern_administration_requires_discipline_and_avoids_proselytism
    (c : EcumenicalDirectory1993AdministrationCase)
    (rule : EasternAdministrationDisciplineByEcumenicalDirectory1993n125 c)
    (scope : c.directoryApplies ∧ c.sharing.catholicMinister ∧ c.sharing.eligiblePenanceEucharistOrAnointing ∧
      c.sharing.easternChurchWithoutFullCommunion ∧ c.sharing.recipientSeeksOnOwnAccord ∧
      c.sharing.recipientProperlyDisposed) :
    c.owesDueConsiderationForEasternDisciplineOfOwnFaithful ∧ c.owesAvoidanceOfAnyAppearanceOfProselytism := rule scope

def OtherChristianDangerReceptionByCanon844p4 (a : SacramentalAccessByCanon844) : Prop :=
  a.ministerMayAdministerUnderCanon844p4 ↔ Canon844p4Exception a

theorem canon844p4_qualified_recipient_has_scoped_administration_permission
    (a : SacramentalAccessByCanon844) (rule : OtherChristianDangerReceptionByCanon844p4 a)
    (qualified : Canon844p4Exception a) : a.ministerMayAdministerUnderCanon844p4 :=
  rule.mpr qualified

/-- Supplementary Directory nn.130–131. The facts refer to the actual case
and requested sacrament. The established local norm route is prior to the
fallback; this neither infers actual liceity nor validates an unreviewed norm. -/
structure EcumenicalDirectory1993OtherChristianCase where
  sharing : SacramentalAccessByCanon844
  directoryApplies : Prop
  isBaptized : sharing.person → Prop
  establishedNormsForThisCaseExist : Prop
  individualCaseConformsToEstablishedNorms : Prop
  individualCaseConformsToDirectoryNorms : Prop
  ministerJudgesIndividualCase : Prop
  ministerActuallyAdministersThisSacrament : Prop
  diocesanBishopStronglyRecommendedToEstablishGeneralNormsTakingRelevantNormsIntoAccount : Prop

def Directory1993n130IndividualCaseNormCompliance (c : EcumenicalDirectory1993OtherChristianCase) : Prop :=
  (c.establishedNormsForThisCaseExist → c.individualCaseConformsToEstablishedNorms) ∧
  (Not c.establishedNormsForThisCaseExist → c.individualCaseConformsToDirectoryNorms)

def OtherChristianAdministrationByEcumenicalDirectory1993nn130And131
    (c : EcumenicalDirectory1993OtherChristianCase) : Prop :=
  (c.directoryApplies ∧ c.sharing.catholicMinister ∧ c.sharing.eligiblePenanceEucharistOrAnointing ∧
    c.sharing.recipientIsOtherChristianWithoutFullCommunion) →
      ((c.ministerJudgesIndividualCase ∨ c.ministerActuallyAdministersThisSacrament) →
        Directory1993n130IndividualCaseNormCompliance c) ∧
      (c.ministerActuallyAdministersThisSacrament →
        Canon844p4Exception c.sharing ∧ c.isBaptized c.sharing.recipient) ∧
      (Not c.sharing.dangerOfDeath →
        c.diocesanBishopStronglyRecommendedToEstablishGeneralNormsTakingRelevantNormsIntoAccount)

theorem directory1993nn130And131_actual_administration_requires_norms_and_baptized_qualified_recipient
    (c : EcumenicalDirectory1993OtherChristianCase)
    (rule : OtherChristianAdministrationByEcumenicalDirectory1993nn130And131 c)
    (scope : c.directoryApplies ∧ c.sharing.catholicMinister ∧ c.sharing.eligiblePenanceEucharistOrAnointing ∧
      c.sharing.recipientIsOtherChristianWithoutFullCommunion)
    (actual : c.ministerActuallyAdministersThisSacrament) :
    Directory1993n130IndividualCaseNormCompliance c ∧
      Canon844p4Exception c.sharing ∧ c.isBaptized c.sharing.recipient :=
  ⟨(rule scope).1 (Or.inr actual), (rule scope).2.1 actual⟩

/-- A consultation about the same general norm and its actual interested
Church/community, in the ordered sequence of acts (not merely calendar date). -/
structure GeneralSacramentalNormByCanon844p5 where
  authority : Type
  churchOrCommunity : Type
  consultation : Type
  issuingAuthority : authority
  isDiocesanBishop : authority → Prop
  isEpiscopalConference : authority → Prop
  normConcernsParagraph2 : Prop
  normConcernsParagraph3 : Prop
  normConcernsParagraph4 : Prop
  generalNormActuallyIssued : Prop
  issuanceSequence : Nat
  isInterestedNonCatholicChurchOrCommunity : churchOrCommunity → Prop
  isAtLeastLocalCompetentAuthorityOf : authority → churchOrCommunity → Prop
  consultationConcernsThisNorm : consultation → Prop
  consultationActuallyOccurred : consultation → Prop
  consultedAuthority : consultation → authority
  consultedChurchOrCommunity : consultation → churchOrCommunity
  consultationSequence : consultation → Nat

def GeneralSacramentalNormByCanon844p5.issuedWithinScope (n : GeneralSacramentalNormByCanon844p5) : Prop :=
  (n.isDiocesanBishop n.issuingAuthority ∨ n.isEpiscopalConference n.issuingAuthority) ∧
    (n.normConcernsParagraph2 ∨ n.normConcernsParagraph3 ∨ n.normConcernsParagraph4) ∧
    n.generalNormActuallyIssued

def GeneralSacramentalNormByCanon844p5.priorConsultationWithInterestedAuthority
    (n : GeneralSacramentalNormByCanon844p5) (church : n.churchOrCommunity) : Prop :=
  ∃ event : n.consultation, n.consultationConcernsThisNorm event ∧ n.consultationActuallyOccurred event ∧
    n.consultedChurchOrCommunity event = church ∧
    n.isAtLeastLocalCompetentAuthorityOf (n.consultedAuthority event) church ∧
    n.consultationSequence event < n.issuanceSequence

def NonCatholicConsultationByCanon844p5 (n : GeneralSacramentalNormByCanon844p5) : Prop :=
  n.issuedWithinScope → ∀ church : n.churchOrCommunity, n.isInterestedNonCatholicChurchOrCommunity church →
    n.priorConsultationWithInterestedAuthority church

theorem canon844p5_actual_general_norm_requires_each_interested_authority_consulted_prior
    (n : GeneralSacramentalNormByCanon844p5) (rule : NonCatholicConsultationByCanon844p5 n)
    (issued : n.issuedWithinScope) (church : n.churchOrCommunity)
    (interested : n.isInterestedNonCatholicChurchOrCommunity church) :
    n.priorConsultationWithInterestedAuthority church := rule issued church interested

structure ApprovedRitualByCanon846 where
  person : Type
  liturgicalBook : Type
  rite : Type
  minister : person
  sacrament : SacramentKind
  actualCelebratedRite : rite
  isOwnRiteOf : person → rite → Prop
  celebrationConformsToRite : rite → Prop
  actualSacramentalCelebration : Prop
  /-- The books governing this celebration, as reviewed for the actual
  sacrament and rite. A distinct book's approval does not establish theirs. -/
  governingBook : liturgicalBook → Prop
  approvedByCompetentAuthority : liturgicalBook → Prop
  observedFaithfully : liturgicalBook → Prop
  addsOnOwnAuthority : person → liturgicalBook → Prop
  omitsOnOwnAuthority : person → liturgicalBook → Prop
  changesOnOwnAuthority : person → liturgicalBook → Prop

def ApprovedBooksAndNoPrivateAlterationByCanon846p1 (r : ApprovedRitualByCanon846) : Prop :=
  r.actualSacramentalCelebration → (∃ book, r.governingBook book) ∧
    ∀ book : r.liturgicalBook, r.governingBook book →
      r.approvedByCompetentAuthority book ∧ r.observedFaithfully book ∧
        (∀ person : r.person, Not (r.addsOnOwnAuthority person book) ∧
          Not (r.omitsOnOwnAuthority person book) ∧ Not (r.changesOnOwnAuthority person book))

def ApprovedRitualByCanon846.properRiteObserved (r : ApprovedRitualByCanon846) : Prop :=
  r.isOwnRiteOf r.minister r.actualCelebratedRite ∧ r.celebrationConformsToRite r.actualCelebratedRite

def MinisterUsesProperRiteByCanon846p2 (r : ApprovedRitualByCanon846) : Prop :=
  r.actualSacramentalCelebration → r.properRiteObserved

/-- Supplementary route under a reviewed application of CCEO c.674 §2 or
the Dicastery for Eastern Churches' 2024 practice concerning biritual grants.
The supplied facts identify the effective actual grant, not a request or
automatic renewal; the CCEO is not imported wholesale into the Latin Code. -/
structure BiritualCelebrationByDicastery2024 where
  celebration : ApprovedRitualByCanon846
  grant : Type
  supplementarySourceApplies : Prop
  actualIndividualGrantFromApostolicSee : grant → Prop
  grantHolder : grant → celebration.person
  grantedAdditionalRite : grant → celebration.rite
  grantCoversSacrament : grant → SacramentKind → Prop
  /-- The grant's reviewed term is at most five years under the stated
  administrative practice, and actual celebration occurs during its effective
  term (including any renewal only by an effective new rescript). -/
  grantTermNoMoreThanFiveYears : grant → Prop
  grantInEffectAtThisCelebration : grant → Prop
  otherReviewedApplicableLawAuthorizesThisCelebration : Prop

def BiritualCelebrationByDicastery2024.hasEffectiveIndividualGrant
    (c : BiritualCelebrationByDicastery2024) : Prop :=
  ∃ grant, c.actualIndividualGrantFromApostolicSee grant ∧ c.grantHolder grant = c.celebration.minister ∧
    c.grantedAdditionalRite grant = c.celebration.actualCelebratedRite ∧
    c.grantCoversSacrament grant c.celebration.sacrament ∧
    c.grantTermNoMoreThanFiveYears grant ∧ c.grantInEffectAtThisCelebration grant

def OwnOrAuthorizedRiteByBiritualGuidance2024 (c : BiritualCelebrationByDicastery2024) : Prop :=
  c.supplementarySourceApplies ∧ c.celebration.actualSacramentalCelebration →
    (c.celebration.isOwnRiteOf c.celebration.minister c.celebration.actualCelebratedRite ∨
      c.hasEffectiveIndividualGrant ∨ c.otherReviewedApplicableLawAuthorizesThisCelebration) ∧
    c.celebration.celebrationConformsToRite c.celebration.actualCelebratedRite

theorem biritual_guidance2024_nonown_rite_requires_reviewed_law_or_individual_effective_grant
    (c : BiritualCelebrationByDicastery2024) (rule : OwnOrAuthorizedRiteByBiritualGuidance2024 c)
    (scope : c.supplementarySourceApplies ∧ c.celebration.actualSacramentalCelebration)
    (otherRite : Not (c.celebration.isOwnRiteOf c.celebration.minister c.celebration.actualCelebratedRite)) :
    c.hasEffectiveIndividualGrant ∨ c.otherReviewedApplicableLawAuthorizesThisCelebration := by
  rcases (rule scope).1 with own | grantOrLaw
  · exact False.elim (otherRite own)
  · exact grantOrLaw

def RitualFidelity (r : ApprovedRitualByCanon846) : Prop :=
  ApprovedBooksAndNoPrivateAlterationByCanon846p1 r ∧ MinisterUsesProperRiteByCanon846p2 r

/-- The character of sacred orders is specific to the degree of the sacrament
(cf. c.1009 §1). This is an identifier, not an independent validity decision. -/
inductive SacredOrderDegreeByCanon845 where
  | diaconate | presbyterate | episcopate
  deriving DecidableEq

inductive SacramentalCharacterKindByCanon845 where
  | baptism | confirmation | orders (degree : SacredOrderDegreeByCanon845)
  deriving DecidableEq

structure CharacterBearingSacramentByCanon845 where
  person : Type
  recipient : person
  sacrament : SacramentKind
  orderDegree : SacredOrderDegreeByCanon845
  /-- Supplied reviewed character evidence in the identified recipient and
  character kind; this predicate does not establish sacramental validity. -/
  characterPreviouslyImprinted : person → SacramentalCharacterKindByCanon845 → Prop
  /-- A claim of actual repetition of this identified sacramental conferral,
  distinct from an external attempt to celebrate its rite. -/
  repeated : Prop
  externalCelebrationAttempted : Prop
  diligentInquiryCompletedFor : person → SacramentalCharacterKindByCanon845 → Prop
  prudentResidualDoubtOfActualPriorConferralFor : person → SacramentalCharacterKindByCanon845 → Prop
  prudentResidualDoubtOfValidPriorConferralFor : person → SacramentalCharacterKindByCanon845 → Prop
  conditionalConferralOwed : Prop
  conferralActuallyAttempted : Prop
  actualConferralAttemptUsesCondition : Prop

def CharacterBearingSacramentByCanon845.characterKind (s : CharacterBearingSacramentByCanon845) :
    Option SacramentalCharacterKindByCanon845 :=
  match s.sacrament with
  | .baptism => some .baptism
  | .confirmation => some .confirmation
  | .orders => some (.orders s.orderDegree)
  | _ => none

def CharacterBearingSacramentByCanon845.baptismConfirmationOrOrders
    (s : CharacterBearingSacramentByCanon845) : Prop := s.characterKind ≠ none

def CharacterBearingSacramentByCanon845.sacramentalCharacterImprinted
    (s : CharacterBearingSacramentByCanon845) : Prop :=
  ∃ kind, s.characterKind = some kind ∧ s.characterPreviouslyImprinted s.recipient kind

def CharacterBearingSacramentByCanon845.prudentDoubtAfterDiligentInquiry
    (s : CharacterBearingSacramentByCanon845) : Prop :=
  ∃ kind, s.characterKind = some kind ∧ s.diligentInquiryCompletedFor s.recipient kind ∧
    (s.prudentResidualDoubtOfActualPriorConferralFor s.recipient kind ∨
      s.prudentResidualDoubtOfValidPriorConferralFor s.recipient kind)

def NonRepeatableSacramentByCanon845p1 (s : CharacterBearingSacramentByCanon845) : Prop :=
  (s.baptismConfirmationOrOrders /\ s.sacramentalCharacterImprinted) -> Not s.repeated

def ConditionalConferralByCanon845p2 (s : CharacterBearingSacramentByCanon845) : Prop :=
  s.prudentDoubtAfterDiligentInquiry → s.conditionalConferralOwed ∧
    (s.conferralActuallyAttempted → s.actualConferralAttemptUsesCondition)

theorem canon845p1_character_bearing_sacrament_is_not_repeated
    (s : CharacterBearingSacramentByCanon845) (h : NonRepeatableSacramentByCanon845p1 s)
    (character : s.baptismConfirmationOrOrders /\ s.sacramentalCharacterImprinted) :
    Not s.repeated := h character

theorem canon845p2_prudent_residual_doubt_uses_conditional_conferral
    (s : CharacterBearingSacramentByCanon845) (h : ConditionalConferralByCanon845p2 s)
    (doubt : s.prudentDoubtAfterDiligentInquiry) : s.conditionalConferralOwed := (h doubt).1

theorem canon845p2_actual_attempt_with_prudent_residual_doubt_is_conditional
    (s : CharacterBearingSacramentByCanon845) (h : ConditionalConferralByCanon845p2 s)
    (doubt : s.prudentDoubtAfterDiligentInquiry) (attempt : s.conferralActuallyAttempted) :
    s.actualConferralAttemptUsesCondition := (h doubt).2 attempt

structure SacredOilUseByCanon847 where
  person : Type
  oil : Type
  minister : person
  sacrament : SacramentKind
  actualSacramentAdministered : Prop
  sacredOilRequiredForThisSacrament : Prop
  ministerUsesOil : person → oil → Prop
  oilPressedFromOlivesOrOtherPlants : oil → Prop
  isBishop : person → Prop
  isPresbyter : person → Prop
  isLegallyEquivalentToDiocesanBishop : person → Prop
  consecratesOil : person → oil → Prop
  blessesOil : person → oil → Prop
  blessesOilDuringThisSacramentalCelebration : person → oil → Prop
  necessityForPresbyterAnointingOilBlessing : Prop
  qualifyingConsecrationOrBlessingIsRecent : person → oil → Prop
  oilIsOld : oil → Prop
  necessityForOlderOil : oil → Prop

def SacredOilUseByCanon847.bishopConsecratesOrBlesses
    (o : SacredOilUseByCanon847) (actor : o.person) (oil : o.oil) : Prop :=
  o.isBishop actor ∧ (o.consecratesOil actor oil ∨ o.blessesOil actor oil)

def SacredOilUseByCanon847.authorityEquivalentBlessesAnointingOilByCanon999n1
    (o : SacredOilUseByCanon847) (actor : o.person) (oil : o.oil) : Prop :=
  o.sacrament = .anointing ∧ o.isLegallyEquivalentToDiocesanBishop actor ∧ o.blessesOil actor oil

def SacredOilUseByCanon847.presbyterBlessesAnointingOilByCanon999n2
    (o : SacredOilUseByCanon847) (actor : o.person) (oil : o.oil) : Prop :=
  o.sacrament = .anointing ∧ o.necessityForPresbyterAnointingOilBlessing ∧
    o.isPresbyter actor ∧ o.blessesOil actor oil ∧ o.blessesOilDuringThisSacramentalCelebration actor oil

def SacredOilUseByCanon847.authorizedOilConsecrationOrBlessing
    (o : SacredOilUseByCanon847) (actor : o.person) (oil : o.oil) : Prop :=
  o.bishopConsecratesOrBlesses actor oil ∨ o.authorityEquivalentBlessesAnointingOilByCanon999n1 actor oil ∨
    o.presbyterBlessesAnointingOilByCanon999n2 actor oil

def SacredOilUseByCanon847.administrationWithinScope (o : SacredOilUseByCanon847) : Prop :=
  o.actualSacramentAdministered ∧ o.sacredOilRequiredForThisSacrament

def SacredOilUseByCanon847p1 (o : SacredOilUseByCanon847) : Prop :=
  o.administrationWithinScope → (∃ oil, o.ministerUsesOil o.minister oil) ∧
    ∀ oil : o.oil, o.ministerUsesOil o.minister oil →
      o.oilPressedFromOlivesOrOtherPlants oil ∧
      (∃ actor, o.authorizedOilConsecrationOrBlessing actor oil ∧
        (Not (o.oilIsOld oil) → o.qualifyingConsecrationOrBlessingIsRecent actor oil)) ∧
      (o.oilIsOld oil → o.necessityForOlderOil oil)

/-- The supplying bishop, procuring pastor and the sacred oils entrusted to
that pastor are identified. Required custody concerns oils still entrusted to
the pastor, rather than oils already lawfully consumed or removed. -/
structure SacredOilCustodyCaseByCanon847p2 where
  person : Type
  oil : Type
  pastor : person
  isPastor : person → Prop
  isOwnBishopOf : person → person → Prop
  sacredOilNeededByPastor : person → oil → Prop
  owesProcurementFrom : person → oil → person → Prop
  actuallyObtainsSacredOilFrom : person → oil → person → Prop
  sacredOilStillRequiresCustodyBy : person → oil → Prop
  owesDecentCustody : person → oil → Prop
  owesDiligentPreservation : person → oil → Prop
  actuallyMaintainsDecentCustody : person → oil → Prop
  actuallyPreservesDiligently : person → oil → Prop

def SacredOilCustodyByCanon847p2 (c : SacredOilCustodyCaseByCanon847p2) : Prop :=
  c.isPastor c.pastor →
    (∀ oil : c.oil, c.sacredOilNeededByPastor c.pastor oil →
      ∃ bishop, c.isOwnBishopOf c.pastor bishop ∧ c.owesProcurementFrom c.pastor oil bishop) ∧
    (∀ (oil : c.oil) (bishop : c.person), c.actuallyObtainsSacredOilFrom c.pastor oil bishop →
      c.isOwnBishopOf c.pastor bishop ∧ c.owesDecentCustody c.pastor oil ∧ c.owesDiligentPreservation c.pastor oil) ∧
    (∀ oil : c.oil, c.sacredOilStillRequiresCustodyBy c.pastor oil →
      c.owesDecentCustody c.pastor oil ∧ c.owesDiligentPreservation c.pastor oil ∧
        c.actuallyMaintainsDecentCustody c.pastor oil ∧ c.actuallyPreservesDiligently c.pastor oil)

theorem canon847p1_old_oil_is_confined_to_necessity_exception
    (o : SacredOilUseByCanon847) (h : SacredOilUseByCanon847p1 o)
    (scope : o.administrationWithinScope) (oil : o.oil) (used : o.ministerUsesOil o.minister oil)
    (old : o.oilIsOld oil) : o.necessityForOlderOil oil := ((h scope).2 oil used).2.2 old

theorem canon847p1_non_old_oil_must_be_recent
    (o : SacredOilUseByCanon847) (h : SacredOilUseByCanon847p1 o)
    (scope : o.administrationWithinScope) (oil : o.oil) (used : o.ministerUsesOil o.minister oil)
    (notOld : Not (o.oilIsOld oil)) :
    ∃ actor, o.authorizedOilConsecrationOrBlessing actor oil ∧ o.qualifyingConsecrationOrBlessingIsRecent actor oil := by
  obtain ⟨actor, authorized, recent⟩ := ((h scope).2 oil used).2.1
  exact ⟨actor, authorized, recent notOld⟩

theorem canon847p1_used_oil_must_be_plant_oil_with_specific_blessing_authority
    (o : SacredOilUseByCanon847) (h : SacredOilUseByCanon847p1 o)
    (scope : o.administrationWithinScope) (oil : o.oil) (used : o.ministerUsesOil o.minister oil) :
    o.oilPressedFromOlivesOrOtherPlants oil ∧
      (∃ actor, o.authorizedOilConsecrationOrBlessing actor oil) := by
  obtain ⟨plant, ⟨actor, authorized, _⟩, _⟩ := (h scope).2 oil used
  exact ⟨plant, actor, authorized⟩

theorem canon847p2_pastor_obtains_and_carefully_preserves_sacred_oils
    (c : SacredOilCustodyCaseByCanon847p2) (h : SacredOilCustodyByCanon847p2 c)
    (pastor : c.isPastor c.pastor) (oil : c.oil) (bishop : c.person)
    (obtained : c.actuallyObtainsSacredOilFrom c.pastor oil bishop) :
    c.isOwnBishopOf c.pastor bishop ∧ c.owesDecentCustody c.pastor oil ∧
      c.owesDiligentPreservation c.pastor oil := (h pastor).2.1 oil bishop obtained

theorem canon847p2_needed_oil_procurement_duty_exists_without_actual_acquisition
    (c : SacredOilCustodyCaseByCanon847p2) (h : SacredOilCustodyByCanon847p2 c)
    (pastor : c.isPastor c.pastor) (oil : c.oil) (needed : c.sacredOilNeededByPastor c.pastor oil) :
    ∃ bishop, c.isOwnBishopOf c.pastor bishop ∧ c.owesProcurementFrom c.pastor oil bishop :=
  (h pastor).1 oil needed

theorem canon846_sacramental_celebration_is_bound_to_approved_books_and_rite
    (r : ApprovedRitualByCanon846) (h : RitualFidelity r) :
    ApprovedBooksAndNoPrivateAlterationByCanon846p1 r ∧ MinisterUsesProperRiteByCanon846p2 r := h

theorem canon846p1_minister_may_not_add_omit_or_change_approved_rite
    (r : ApprovedRitualByCanon846) (h : ApprovedBooksAndNoPrivateAlterationByCanon846p1 r)
    (actual : r.actualSacramentalCelebration) (book : r.liturgicalBook) (governs : r.governingBook book)
    (person : r.person) :
    Not (r.addsOnOwnAuthority person book) ∧ Not (r.omitsOnOwnAuthority person book) ∧
    Not (r.changesOnOwnAuthority person book) := ((h actual).2 book governs).2.2 person

theorem canon846p1_each_governing_book_is_approved_and_observed_faithfully
    (r : ApprovedRitualByCanon846) (h : ApprovedBooksAndNoPrivateAlterationByCanon846p1 r)
    (actual : r.actualSacramentalCelebration) (book : r.liturgicalBook) (governs : r.governingBook book) :
    r.approvedByCompetentAuthority book ∧ r.observedFaithfully book :=
  ⟨((h actual).2 book governs).1, ((h actual).2 book governs).2.1⟩

theorem canon846p2_minister_observes_own_rite
    (r : ApprovedRitualByCanon846) (h : MinisterUsesProperRiteByCanon846p2 r)
    (actual : r.actualSacramentalCelebration) :
    r.isOwnRiteOf r.minister r.actualCelebratedRite ∧ r.celebrationConformsToRite r.actualCelebratedRite := h actual

structure SacramentalOfferingByCanon848 where
  person : Type
  request : Type
  minister : person
  recipient : person
  sacrament : SacramentKind
  /-- The second person is the intended recipient of the sacramental aid;
  the request itself can be directed to that person or to someone else. -/
  actuallyRequestsForSacramentalAdministration : person → person → SacramentKind → request → Prop
  /-- The competent authority's definition covers the actual kind, amount
  and purpose of the requested offering in the case under review. -/
  requestWithinCompetentAuthorityDefinition : request → Prop
  /-- All demands in the same case taken together must stay within the
  competent authority's definition. Separate individually permissible demands
  cannot be used to bypass the permitted offering in aggregate. -/
  completeDemandBundleWithinCompetentAuthorityDefinition : Prop
  takesCareToPreventNeedyDeprivationBecauseOfPoverty : Prop
  personIsPoor : person → Prop
  deniedSacramentalAidBecauseOfPoverty : person → SacramentKind → Prop

def SacramentalOfferingByCanon848.requestedInThisCase (o : SacramentalOfferingByCanon848) (r : o.request) : Prop :=
  o.actuallyRequestsForSacramentalAdministration o.minister o.recipient o.sacrament r

def SacramentalOfferingRule (o : SacramentalOfferingByCanon848) : Prop :=
  (∀ r : o.request, o.requestedInThisCase r → o.requestWithinCompetentAuthorityDefinition r) ∧
  ((∃ r, o.requestedInThisCase r) → o.completeDemandBundleWithinCompetentAuthorityDefinition) ∧
  o.takesCareToPreventNeedyDeprivationBecauseOfPoverty ∧
  (o.personIsPoor o.recipient → Not (o.deniedSacramentalAidBecauseOfPoverty o.recipient o.sacrament))

theorem canon848_poverty_cannot_be_a_ground_to_deny_sacramental_aid
    (o : SacramentalOfferingByCanon848) (h : SacramentalOfferingRule o)
    (poor : o.personIsPoor o.recipient) : Not (o.deniedSacramentalAidBecauseOfPoverty o.recipient o.sacrament) :=
  h.2.2.2 poor

theorem canon848_actual_offering_requests_must_be_defined_by_competent_authority
    (o : SacramentalOfferingByCanon848) (h : SacramentalOfferingRule o)
    (r : o.request) (requested : o.requestedInThisCase r) :
    o.requestWithinCompetentAuthorityDefinition r ∧ o.completeDemandBundleWithinCompetentAuthorityDefinition :=
  ⟨h.1 r requested, h.2.1 ⟨r, requested⟩⟩

theorem canon848_unauthorized_request_blocks_offering_rule
    (o : SacramentalOfferingByCanon848) (r : o.request) (requested : o.requestedInThisCase r)
    (unauthorized : Not (o.requestWithinCompetentAuthorityDefinition r)) : Not (SacramentalOfferingRule o) :=
  fun rule => unauthorized (rule.1 r requested)

end CanonLaw.Stage4.SacramentalFoundations
