import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.ParticularChurches

/-! Book IV, cc.849-896. The present baptismal batch models admission,
preparation, ministerial competence, place, and registers. Concrete validity
judgments remain separate from the stated rule conditions. -/
namespace CanonLaw.Stage4.BaptismAndConfirmation

structure BaptismalDiscipline where
  recipientCompletedYears : Nat
  recipientHasAttainedUseOfReason : Prop
  adultExpressesWill : Prop
  adultAdequatelyInstructed : Prop
  adultCatechumenateCompleted : Prop
  adultRepentsOfSins : Prop
  adultInDangerOfDeath : Prop
  adultKnowsSomePrincipalTruths : Prop
  adultPromisesChristianLife : Prop
  infantBaptizedWithinFirstWeeks : Prop
  parentsSeekBaptismSoonAfterBirth : Prop
  infantInImmediateDangerBaptizedWithoutDelay : Prop
  parentsFulfillBaptismalCareDuty : Prop
  urgentNecessity : Prop
  notSuiCompos : Prop
  adultNormsApplied : Prop
  treatedAsInfantForBaptism : Prop
  parentalConsent : Prop
  foundedHopeOfCatholicUpbringing : Prop
  foundedHopeWhollyAbsent : Prop
  baptismDeferredUnderParticularLaw : Prop
  infantInDangerOfDeath : Prop
  infantBaptismIsLicit : Prop
  parentsObject : Prop
  nonCatholicParentsPetition : Prop
  accessToOwnMinisterPhysicallyOrMorallyImpossible : Prop
  foundlingBaptismUnknownAfterDiligentInquiry : Prop
  foundlingBaptized : Prop
  abortedFetusAlive : Prop
  baptismAsFarAsPossible : Prop
  sponsorAssigned : Prop
  sponsorAidsAdultInitiation : Prop
  sponsorPresentsInfantWithParents : Prop
  sponsorSupportsChristianLife : Prop
  sponsorCount : Nat
  oneMaleAndOneFemaleSponsor : Prop
  sponsorDesignatedByCandidateOrParents : Prop
  sponsorSuitableAndIntendsOffice : Prop
  sponsorAgeAtLeastSixteen : Prop
  diocesanBishopSetsOtherAge : Prop
  otherAgeRequirementMet : Prop
  pastorAdmitsJustCauseAgeException : Prop
  sponsorCatholicConfirmedAndCommunicated : Prop
  sponsorLifeConformsToFaithAndOffice : Prop
  sponsorHasLegitimatelyImposedOrDeclaredPenalty : Prop
  sponsorIsCandidateParent : Prop
  sponsorIsCandidateMotherOrFather : Prop
  nonCatholicSponsor : Prop
  nonCatholicSponsorAccompaniesCatholicSponsorAsWitness : Prop
  ministerRecordsBaptism : Prop
  baptismalWitnessPresentWhenNoSponsor : Prop
  nonprejudicialReliableWitnessOrAdultOath : Prop
  recordContainsMinisterParentsSponsorsAndWitnesses : Prop
  recordContainsPlaceDateAndBirthDetails : Prop
  childIsAdopted : Prop
  adoptiveParentsRecorded : Prop
  civilRegionRecordsNaturalParents : Prop
  naturalParentsRecordedWhenCivilNormRequires : Prop
  adoptionActRecordedAccordingToCivilAndConferenceNorms : Prop
  nonpastoralMinisterNotifiesParishPastor : Prop
  baptismMinisterIsNeitherPastorNorPresent : Prop
  baptismEnteredInParishRegister : Prop
  parentDutyToSeekBaptismFulfilled : Prop
  adultBaptized : Prop
  graveReasonAgainstImmediateInitiation : Prop
  confirmedImmediatelyAfterAdultBaptism : Prop
  participatesInEucharistAfterAdultBaptism : Prop
  receivesCommunionAfterAdultBaptism : Prop
  childOfUnmarriedMother : Prop
  motherMaternityPubliclyEstablished : Prop
  motherVoluntarilyRequestsNameEntry : Prop
  motherRequestInWriting : Prop
  motherRequestBeforeTwoWitnesses : Prop
  motherNameEntered : Prop
  fatherPaternityProvenByPublicDocument : Prop
  fatherDeclarationBeforePastorAndTwoWitnesses : Prop
  fatherNameEntered : Prop
  fatherOrParentsNamesOmittedWhenUnproven : Prop
  baptismValidityDoubtAfterSeriousInvestigation : Prop
  conditionalBaptismConferred : Prop
  baptizedInNonCatholicCommunity : Prop
  nonCatholicMatterExamined : Prop
  nonCatholicFormExamined : Prop
  adultBaptizedIntentExamined : Prop
  ministerBaptizingIntentExamined : Prop
  seriousReasonToDoubtNonCatholicValidity : Prop
  adultTaughtBaptismDoctrineBeforeConditionalBaptism : Prop
  doubtfulValidityReasonsExplainedToAdultOrParents : Prop

/-- Canon 852 §1's adult-baptism route, with infancy bounded by c.97 §2.
Completed years and attained use of reason concern the same recipient at
assessment. Attained reason is a supplied finding; age alone does not entail
actual use of reason. This does not decide the c.852 §2 assimilation route. -/
def BaptismalDiscipline.adultRecipient (b : BaptismalDiscipline) : Prop :=
  7 ≤ b.recipientCompletedYears ∧ b.recipientHasAttainedUseOfReason

/-- Source-relative characterization and necessary conditions of baptism.
The valid-conferral premise is a supplied reviewed judgment about the same
event and recipient. The propositions do not derive sacramental validity,
nor determine an individual's salvation from the doctrinal necessity statement. -/
structure BaptismConferralByCanon849 where
  person : Type
  conferral : Type
  recipient : person
  minister : person
  baptism : conferral
  baptismGatewayToSacraments : Prop
  baptismNecessaryForSalvationInFactOrVoto : Prop
  /-- The doctrinal effects stated by the canon as a characterization of
  baptism. These descriptions do not decide an individual recipient's
  subjective disposition or the fruitfulness of a particular celebration. -/
  baptismFreesFromSins : Prop
  baptismRegeneratesAsChildOfGod : Prop
  baptismConfiguresToChristByIndelibleCharacter : Prop
  baptismIncorporatesIntoChurch : Prop
  validlyConferred : conferral → person → Prop
  actuallyWashWithWater : conferral → person → Prop
  washingUsesTrueWater : conferral → person → Prop
  conferralUsesDueVerbalForm : conferral → person → Prop
  ministerIntendsToDoWhatChurchDoes : person → conferral → Prop

def BaptismConferralByCanon849.matterAndFormRequiredForValidity (b : BaptismConferralByCanon849) : Prop :=
  b.actuallyWashWithWater b.baptism b.recipient ∧ b.washingUsesTrueWater b.baptism b.recipient ∧
    b.conferralUsesDueVerbalForm b.baptism b.recipient

def BaptismNatureByCanon849 (b : BaptismConferralByCanon849) : Prop :=
  b.baptismGatewayToSacraments ∧ b.baptismNecessaryForSalvationInFactOrVoto ∧
  b.baptismFreesFromSins ∧ b.baptismRegeneratesAsChildOfGod ∧
  b.baptismConfiguresToChristByIndelibleCharacter ∧ b.baptismIncorporatesIntoChurch ∧
  (b.validlyConferred b.baptism b.recipient → b.matterAndFormRequiredForValidity)

/-- Canon 864 concerns capacity to receive, separate from any specific
administration's liceity or validity. Actual prior valid baptism is a
reviewed premise concerning the same candidate, event and time. -/
structure BaptismCapacityCaseByCanon864 where
  conferral : BaptismConferralByCanon849
  assessmentTime : Nat
  isHuman : conferral.person -> Prop
  actualBaptismAdministrationAt : conferral.conferral -> conferral.person -> Nat -> Prop
  unbaptizedStatusEstablishedAt : conferral.person -> Nat -> Prop

def BaptismCapacityCaseByCanon864.priorValidBaptism (b : BaptismCapacityCaseByCanon864) : Prop :=
  Exists (fun e => Exists (fun t => t < b.assessmentTime /\
    b.actualBaptismAdministrationAt e b.conferral.recipient t /\ b.conferral.validlyConferred e b.conferral.recipient))

def CandidateEligibleByCanon864 (b : BaptismCapacityCaseByCanon864) : Prop :=
  b.isHuman b.conferral.recipient /\ Not b.priorValidBaptism

/-- Case-evidence policy: absent proof of a prior baptism does not, by
itself, establish that a person's prior baptism status was reviewed. This
check does not add a sacramental capacity requirement to the canon. -/
def CandidateCapacityEstablishedByCanon864 (b : BaptismCapacityCaseByCanon864) : Prop :=
  CandidateEligibleByCanon864 b /\ b.unbaptizedStatusEstablishedAt b.conferral.recipient b.assessmentTime

theorem canon849_recognized_valid_conferral_requires_washing_true_water_and_due_words
    (b : BaptismConferralByCanon849) (h : BaptismNatureByCanon849 b)
    (valid : b.validlyConferred b.baptism b.recipient) :
    b.matterAndFormRequiredForValidity := h.2.2.2.2.2.2 valid

theorem canon849_baptism_has_stated_doctrinal_effects
    (b : BaptismConferralByCanon849) (h : BaptismNatureByCanon849 b) :
    b.baptismFreesFromSins ∧ b.baptismRegeneratesAsChildOfGod ∧
      b.baptismConfiguresToChristByIndelibleCharacter ∧ b.baptismIncorporatesIntoChurch :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Exact formula cases from the 2008 and 2020 CDF responsa, identified by
review of the spoken words. The other case includes all unclassified forms
and does not express any conclusion about their validity. -/
inductive BaptismFormulaIdentifiedByCDFResponsa where
  | creatorRedeemerSanctifier
  | creatorLiberatorSustainer
  | weBaptizeTrinitarian
  | other
  deriving DecidableEq

structure BaptismSupplementaryAuthorityCaseByCanon849 where
  conferral : BaptismConferralByCanon849
  gestisVerbisque2024Applies : Prop
  matterOrFormAlteredInThisCelebration : Prop
  validityOfAlteredCelebrationIsDoubtful : Prop
  alteredCelebrationDiscernmentWithinDDFCompetence : Prop
  responsum2008Applies : Prop
  responsum2020Applies : Prop
  actualCelebrationAttempted : conferral.conferral → conferral.person → Prop
  identifiedFormulaUsed : conferral.conferral → conferral.person → BaptismFormulaIdentifiedByCDFResponsa
  /-- Absolute baptism required following the identified defective attempt,
  not a premise that it actually occurred or that an already fulfilled
  requirement continues at a later assessment. -/
  absoluteBaptismRequiredFollowingAttempt : conferral.conferral → conferral.person → Prop

def BaptismValidityRequiresIntentionByGestisVerbisque2024 (c : BaptismSupplementaryAuthorityCaseByCanon849) : Prop :=
  c.gestisVerbisque2024Applies → c.conferral.validlyConferred c.conferral.baptism c.conferral.recipient →
    c.conferral.ministerIntendsToDoWhatChurchDoes c.conferral.minister c.conferral.baptism

def DoubtfulBaptismAlterationDiscernmentByGestisVerbisque2024
    (c : BaptismSupplementaryAuthorityCaseByCanon849) : Prop :=
  c.gestisVerbisque2024Applies ∧ c.matterOrFormAlteredInThisCelebration ∧
    c.validityOfAlteredCelebrationIsDoubtful → c.alteredCelebrationDiscernmentWithinDDFCompetence

def BaptismFormulaRejectedByCDFResponsa (c : BaptismSupplementaryAuthorityCaseByCanon849) : Prop :=
  c.actualCelebrationAttempted c.conferral.baptism c.conferral.recipient ∧
  ((c.responsum2008Applies ∧
    (c.identifiedFormulaUsed c.conferral.baptism c.conferral.recipient = .creatorRedeemerSanctifier ∨
     c.identifiedFormulaUsed c.conferral.baptism c.conferral.recipient = .creatorLiberatorSustainer)) ∨
   (c.responsum2020Applies ∧
    c.identifiedFormulaUsed c.conferral.baptism c.conferral.recipient = .weBaptizeTrinitarian))

def BaptismFormulaResponsesByCDF2008And2020 (c : BaptismSupplementaryAuthorityCaseByCanon849) : Prop :=
  BaptismFormulaRejectedByCDFResponsa c →
    Not (c.conferral.conferralUsesDueVerbalForm c.conferral.baptism c.conferral.recipient) ∧
      Not (c.conferral.validlyConferred c.conferral.baptism c.conferral.recipient) ∧
      c.absoluteBaptismRequiredFollowingAttempt c.conferral.baptism c.conferral.recipient

theorem cdf_2008_2020_identified_rejected_baptism_formula_requires_absolute_baptism
    (c : BaptismSupplementaryAuthorityCaseByCanon849) (rule : BaptismFormulaResponsesByCDF2008And2020 c)
    (rejected : BaptismFormulaRejectedByCDFResponsa c) :
    Not (c.conferral.conferralUsesDueVerbalForm c.conferral.baptism c.conferral.recipient) ∧
      Not (c.conferral.validlyConferred c.conferral.baptism c.conferral.recipient) ∧
      c.absoluteBaptismRequiredFollowingAttempt c.conferral.baptism c.conferral.recipient := rule rejected

def AdultPreparationByCanon865p1 (b : BaptismalDiscipline) : Prop :=
  b.adultRecipient -> (b.adultExpressesWill /\ b.adultAdequatelyInstructed /\
    b.adultCatechumenateCompleted /\ b.adultRepentsOfSins)

def AdultDangerPreparationByCanon865p2 (b : BaptismalDiscipline) : Prop :=
  (b.adultRecipient /\ b.adultInDangerOfDeath) ->
    (b.adultKnowsSomePrincipalTruths /\ b.adultExpressesWill /\ b.adultPromisesChristianLife)

/-- Actual administration and its governing baptismal order. In urgency
the canon relaxes the obligation of nonessential ceremonial requirements;
it does not require an omission of permitted nonessential ceremonies. -/
structure BaptismalOrderCaseByCanon850 where
  conferral : BaptismConferralByCanon849
  book : Type
  actualBaptismalAdministrationAttempted : Prop
  urgentNecessity : Prop
  governingBaptismalBook : book → Prop
  bookApprovedByCompetentAuthority : book → Prop
  actualAdministrationFollowsOrderPrescribedBy : book → Prop
  otherReviewedValidityRequirementsObserved : Prop
  nonessentialCeremoniesObligatoryInThisCase : Prop
  permittedNonessentialCeremoniesObserved : Prop

def BaptismalOrderCaseByCanon850.approvedBaptismalOrderObserved (b : BaptismalOrderCaseByCanon850) : Prop :=
  (∃ book, b.governingBaptismalBook book) ∧
  ∀ book : b.book, b.governingBaptismalBook book →
    b.bookApprovedByCompetentAuthority book ∧ b.actualAdministrationFollowsOrderPrescribedBy book

def BaptismalOrderCaseByCanon850.essentialValidityRequirementsObserved (b : BaptismalOrderCaseByCanon850) : Prop :=
  b.conferral.matterAndFormRequiredForValidity ∧
    b.conferral.ministerIntendsToDoWhatChurchDoes b.conferral.minister b.conferral.baptism ∧
    b.otherReviewedValidityRequirementsObserved

def BaptismalOrderByCanon850 (b : BaptismalOrderCaseByCanon850) : Prop :=
  b.actualBaptismalAdministrationAttempted →
  (Not b.urgentNecessity → b.approvedBaptismalOrderObserved) ∧
  (b.urgentNecessity → b.essentialValidityRequirementsObserved ∧ Not b.nonessentialCeremoniesObligatoryInThisCase)

/-- General preparation obligation for the intended or attempted celebration.
The preparation due in the reviewed circumstances is a distinct case fact;
the detailed adult and infant preparation routes occur in the numbered items. -/
structure BaptismPreparationCaseByCanon851 where
  conferral : BaptismConferralByCanon849
  celebrationIntended : Prop
  actualCelebrationAttempted : Prop
  properPreparationOwed : Prop
  actualPreparationProvidedAsDueInCircumstances : Prop

def BaptismPreparationByCanon851 (b : BaptismPreparationCaseByCanon851) : Prop :=
  (b.celebrationIntended ∨ b.actualCelebrationAttempted) →
    b.properPreparationOwed ∧ (b.actualCelebrationAttempted → b.actualPreparationProvidedAsDueInCircumstances)

/-- The adult-baptism route concerns the intending candidate and the
competent episcopal conference's adapted order and applicable special norms.
Feasibility and whether a stage is already due are reviewed case facts. -/
structure AdultCatechumenateCaseByCanon851maini1 where
  preparation : BaptismPreparationCaseByCanon851
  stage : Type
  conference : Type
  relevantConference : conference
  adultBaptismNormsApplyTo : preparation.conferral.person → Prop
  intendsToReceiveBaptism : preparation.conferral.person → Prop
  catechumenateAdmissionOwed : preparation.conferral.person → Prop
  admissionDueAtAssessment : Prop
  actuallyAdmittedToCatechumenate : preparation.conferral.person → Prop
  stagePrescribedByAdaptedOrderOf : conference → stage → Prop
  stagePossibleFor : preparation.conferral.person → stage → Prop
  stageDueAtAssessment : stage → Prop
  progressionOwed : preparation.conferral.person → stage → Prop
  actuallyLedThroughStage : preparation.conferral.person → stage → Prop
  actualProgressionConformsToAdaptedOrderOf : preparation.conferral.person → stage → conference → Prop
  actualProgressionConformsToApplicableSpecialNormsOf : preparation.conferral.person → stage → conference → Prop

def AdultCatechumenateCaseByCanon851maini1.intendingAdult (c : AdultCatechumenateCaseByCanon851maini1) : Prop :=
  c.adultBaptismNormsApplyTo c.preparation.conferral.recipient ∧ c.intendsToReceiveBaptism c.preparation.conferral.recipient

def AdultCatechumenateByCanon851maini1 (c : AdultCatechumenateCaseByCanon851maini1) : Prop :=
  c.intendingAdult →
    c.catechumenateAdmissionOwed c.preparation.conferral.recipient ∧
    (c.admissionDueAtAssessment → c.actuallyAdmittedToCatechumenate c.preparation.conferral.recipient) ∧
    (∀ stage : c.stage, c.stagePrescribedByAdaptedOrderOf c.relevantConference stage →
      c.stagePossibleFor c.preparation.conferral.recipient stage →
      c.progressionOwed c.preparation.conferral.recipient stage ∧
        (c.stageDueAtAssessment stage → c.actuallyLedThroughStage c.preparation.conferral.recipient stage)) ∧
    (∀ stage : c.stage, c.actuallyLedThroughStage c.preparation.conferral.recipient stage →
      c.actualProgressionConformsToAdaptedOrderOf c.preparation.conferral.recipient stage c.relevantConference ∧
      c.actualProgressionConformsToApplicableSpecialNormsOf c.preparation.conferral.recipient stage c.relevantConference)

structure InfantPreparationCaseByCanon851maini2 where
  preparation : BaptismPreparationCaseByCanon851
  family : Type
  pastor : preparation.conferral.person
  infantBaptismRouteApplies : Prop
  isResponsiblePastorFor : preparation.conferral.person → preparation.conferral.person → Prop
  isParentOf : preparation.conferral.person → preparation.conferral.person → Prop
  willUndertakeSponsorFor : preparation.conferral.person → preparation.conferral.person → Prop
  owesInstructionInMeaning : preparation.conferral.person → Prop
  owesInstructionInObligations : preparation.conferral.person → Prop
  instructionDueAtAssessment : preparation.conferral.person → Prop
  properlyTaughtMeaning : preparation.conferral.person → Prop
  properlyTaughtObligations : preparation.conferral.person → Prop
  pastorOwesCareForParent : preparation.conferral.person → preparation.conferral.person → Prop
  entrustedByPastorForPreparation : preparation.conferral.person → preparation.conferral.person → Prop
  actualPastoralAdviceProvidedTo : preparation.conferral.person → preparation.conferral.person → Prop
  actualCommonPrayerProvidedWith : preparation.conferral.person → preparation.conferral.person → Prop
  pastorOwesGatheringSeveralFamilies : preparation.conferral.person → Prop
  familyGatheringDueAtAssessment : Prop
  actuallyGatheredSeveralFamiliesForPreparation : preparation.conferral.person → Prop
  familyConcernedInPreparation : family → Prop
  visitingFamilyIsPossible : family → Prop
  familyVisitDueAtAssessment : family → Prop
  pastorOwesFamilyVisit : preparation.conferral.person → family → Prop
  actuallyVisitedFamilyForPreparation : preparation.conferral.person → family → Prop

def InfantPreparationCaseByCanon851maini2.parentOrFutureSponsor
    (c : InfantPreparationCaseByCanon851maini2) (person : c.preparation.conferral.person) : Prop :=
  c.isParentOf person c.preparation.conferral.recipient ∨ c.willUndertakeSponsorFor person c.preparation.conferral.recipient

def InfantPreparationCaseByCanon851maini2.pastorOrEntrustedByPastor
    (c : InfantPreparationCaseByCanon851maini2) (actor : c.preparation.conferral.person) : Prop :=
  actor = c.pastor ∨ c.entrustedByPastorForPreparation c.pastor actor

def InfantPreparationByCanon851maini2 (c : InfantPreparationCaseByCanon851maini2) : Prop :=
  c.infantBaptismRouteApplies →
    (∀ person : c.preparation.conferral.person, c.parentOrFutureSponsor person →
      c.owesInstructionInMeaning person ∧ c.owesInstructionInObligations person ∧
      (c.instructionDueAtAssessment person → c.properlyTaughtMeaning person ∧ c.properlyTaughtObligations person)) ∧
    (c.isResponsiblePastorFor c.pastor c.preparation.conferral.recipient ∧
      (∀ parent : c.preparation.conferral.person, c.isParentOf parent c.preparation.conferral.recipient →
        c.pastorOwesCareForParent c.pastor parent ∧
        (c.instructionDueAtAssessment parent →
          (∃ actor, c.pastorOrEntrustedByPastor actor ∧ c.actualPastoralAdviceProvidedTo actor parent) ∧
          (∃ actor, c.pastorOrEntrustedByPastor actor ∧ c.actualCommonPrayerProvidedWith actor parent))) ∧
      c.pastorOwesGatheringSeveralFamilies c.pastor ∧
      (c.familyGatheringDueAtAssessment → ∃ actor, c.pastorOrEntrustedByPastor actor ∧
        c.actuallyGatheredSeveralFamiliesForPreparation actor) ∧
      (∀ family : c.family, c.familyConcernedInPreparation family → c.visitingFamilyIsPossible family →
        c.pastorOwesFamilyVisit c.pastor family ∧
        (c.familyVisitDueAtAssessment family → ∃ actor, c.pastorOrEntrustedByPastor actor ∧
          c.actuallyVisitedFamilyForPreparation actor family)))

def AdultNormsByCanon852p1 (b : BaptismalDiscipline) : Prop :=
  b.adultRecipient -> b.adultNormsApplied

def IncapableAssimilationByCanon852p2 (b : BaptismalDiscipline) : Prop :=
  b.notSuiCompos -> b.treatedAsInfantForBaptism

/-- This rule concerns the water intended or actually used for the same
baptism, outside a reviewed case of necessity. Applicable liturgical
prescripts govern its blessing; compliance is distinct from validity. -/
structure BaptismalWaterCaseByCanon853 where
  conferral : BaptismConferralByCanon849
  water : Type
  necessityInConferral : conferral.conferral -> conferral.person -> Prop
  waterDesignatedForBaptism : conferral.conferral -> conferral.person -> water -> Prop
  waterActuallyUsedForBaptism : conferral.conferral -> conferral.person -> water -> Prop
  owesBlessingAccordingToLiturgicalBooks : conferral.conferral -> conferral.person -> water -> Prop
  waterBlessed : water -> Prop
  blessingConformsToApplicableLiturgicalBooks : conferral.conferral -> conferral.person -> water -> Prop

/-- When the same event includes actual washing with water, its water must
be identified in the case. This is an event-data coherence condition. -/
def BaptismalWaterCaseByCanon853.coherentActualWater (b : BaptismalWaterCaseByCanon853) : Prop :=
  b.conferral.actuallyWashWithWater b.conferral.baptism b.conferral.recipient ->
    Exists (fun w => b.waterActuallyUsedForBaptism b.conferral.baptism b.conferral.recipient w)

def BaptismalWaterByCanon853 (b : BaptismalWaterCaseByCanon853) : Prop :=
  b.coherentActualWater /\
  (Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient) ->
    forall w, (b.waterDesignatedForBaptism b.conferral.baptism b.conferral.recipient w \/
      b.waterActuallyUsedForBaptism b.conferral.baptism b.conferral.recipient w) ->
      b.owesBlessingAccordingToLiturgicalBooks b.conferral.baptism b.conferral.recipient w /\
      (b.waterActuallyUsedForBaptism b.conferral.baptism b.conferral.recipient w ->
        b.waterBlessed w /\ b.blessingConformsToApplicableLiturgicalBooks b.conferral.baptism b.conferral.recipient w))

/-- The reviewed competent episcopal conference and its applicable mode
prescripts concern this baptism and recipient. Both source methods are
available alternatives; this is a discipline rule, not a validity test. -/
structure BaptismModeCaseByCanon854 where
  conferral : BaptismConferralByCanon849
  conference : Type
  prescript : Type
  competentConference : conference
  celebrationIntended : Prop
  actualAdministrationAttempted : Prop
  owesImmersionOrPouring : Prop
  actualImmersion : conferral.conferral -> conferral.person -> Prop
  actualPouring : conferral.conferral -> conferral.person -> Prop
  applicableModePrescript : conference -> conferral.conferral -> conferral.person -> prescript -> Prop
  owesObservanceOfModePrescript : conference -> conferral.conferral -> conferral.person -> prescript -> Prop
  actualObservanceOfModePrescript : conference -> conferral.conferral -> conferral.person -> prescript -> Prop

def BaptismModeCaseByCanon854.actualBaptismModeRelevant (b : BaptismModeCaseByCanon854) : Prop :=
  b.actualAdministrationAttempted \/ b.conferral.actuallyWashWithWater b.conferral.baptism b.conferral.recipient

def BaptismalModeByCanon854 (b : BaptismModeCaseByCanon854) : Prop :=
  (b.celebrationIntended \/ b.actualBaptismModeRelevant) ->
    b.owesImmersionOrPouring /\
    (forall p, b.applicableModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p ->
      b.owesObservanceOfModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p) /\
    (b.actualBaptismModeRelevant ->
      (b.actualImmersion b.conferral.baptism b.conferral.recipient \/ b.actualPouring b.conferral.baptism b.conferral.recipient) /\
      forall p, b.applicableModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p ->
        b.actualObservanceOfModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p)

def ConditionalBaptismByCanon869p1 (b : BaptismalDiscipline) : Prop :=
  b.baptismValidityDoubtAfterSeriousInvestigation -> b.conditionalBaptismConferred

def NonCatholicConditionalBaptismByCanon869p2 (b : BaptismalDiscipline) : Prop :=
  b.baptizedInNonCatholicCommunity ->
    (b.conditionalBaptismConferred ->
      (b.nonCatholicMatterExamined /\ b.nonCatholicFormExamined /\
        b.adultBaptizedIntentExamined /\ b.ministerBaptizingIntentExamined /\
        b.seriousReasonToDoubtNonCatholicValidity))

def ConditionalBaptismInstructionByCanon869p3 (b : BaptismalDiscipline) : Prop :=
  b.baptismValidityDoubtAfterSeriousInvestigation ->
    (b.adultTaughtBaptismDoctrineBeforeConditionalBaptism /\
      b.doubtfulValidityReasonsExplainedToAdultOrParents)

/-- Canon 855's care duty concerns the actual candidate's parents, sponsors
and responsible pastor. The reviewed alien-to-Christian-sensibility criterion
is negative; it is not a prescribed list of conventional Christian names. -/
structure BaptismalNameCaseByCanon855 where
  conferral : BaptismConferralByCanon849
  name : Type
  pastor : conferral.person
  namingInBaptismRelevant : Prop
  isParentOfCandidate : conferral.person -> conferral.person -> Prop
  isSponsorForCandidate : conferral.person -> conferral.person -> conferral.conferral -> Prop
  owesCareToAvoidAlienName : conferral.person -> conferral.person -> conferral.conferral -> Prop
  careDueAtAssessment : conferral.person -> Prop
  actualDueCareProvided : conferral.person -> conferral.person -> conferral.conferral -> Prop
  nameActuallyGiven : conferral.conferral -> conferral.person -> name -> Prop
  alienToChristianSensibility : name -> Prop

def BaptismalNameCaseByCanon855.responsibleForName (b : BaptismalNameCaseByCanon855)
    (actor : b.conferral.person) : Prop :=
  b.isParentOfCandidate actor b.conferral.recipient \/
  b.isSponsorForCandidate actor b.conferral.recipient b.conferral.baptism \/ actor = b.pastor

def BaptismalNameByCanon855 (b : BaptismalNameCaseByCanon855) : Prop :=
  (b.namingInBaptismRelevant \/ Exists (fun n => b.nameActuallyGiven b.conferral.baptism b.conferral.recipient n)) ->
    forall actor, b.responsibleForName actor ->
      b.owesCareToAvoidAlienName actor b.conferral.recipient b.conferral.baptism /\
      (b.careDueAtAssessment actor -> b.actualDueCareProvided actor b.conferral.recipient b.conferral.baptism)

/-- The stated objective of the care duty, checked separately from whether a
particular responsible person has exercised due care. -/
def BaptismalNameOutcomeByCanon855 (b : BaptismalNameCaseByCanon855) : Prop :=
  forall n, b.nameActuallyGiven b.conferral.baptism b.conferral.recipient n ->
    Not (b.alienToChristianSensibility n)

/-- Canon 856's day criterion permits celebration on any day. The ordinary
Sunday and feasible Easter Vigil recommendations are distinct from permission,
actual scheduling, and compliance with other baptismal rules. -/
structure BaptismalDayCaseByCanon856 where
  day : Type
  permittedAsFarAsDayCriterion : day -> Prop
  ordinarySundayCelebrationRecommended : Prop
  easterVigilCelebrationPossible : Prop
  easterVigilCelebrationRecommended : Prop

def BaptismalDayByCanon856 (b : BaptismalDayCaseByCanon856) : Prop :=
  (forall d, b.permittedAsFarAsDayCriterion d) /\
  b.ordinarySundayCelebrationRecommended /\
  (b.easterVigilCelebrationPossible -> b.easterVigilCelebrationRecommended)

/-- Canon 857 p1 identifies the proper category of place outside a reviewed
case of necessity for this baptism. The category alone neither confers
permission to use a particular church nor resolves the distinct alternative
place cases in cc.859-860. -/
structure BaptismalPlaceCaseByCanon857p1 where
  conferral : BaptismConferralByCanon849
  place : Type
  celebrationPlace : place
  necessityInConferral : conferral.conferral -> conferral.person -> Prop
  isChurch : place -> Prop
  isOratory : place -> Prop
  isProperPlaceCategoryByCanon857p1 : place -> Prop

def BaptismalPlaceByCanon857p1 (b : BaptismalPlaceCaseByCanon857p1) : Prop :=
  Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient) ->
    forall p, Iff (b.isProperPlaceCategoryByCanon857p1 p) (b.isChurch p \/ b.isOratory p)

/-- The adult route excludes a reviewed non-sui-compos status, which
triggers the special infant assimilation of c.852 p2. The infant route
requires positive age or juridical status evidence, not a failure to prove
the adult route. These are routes for baptism, not general capacity tests. -/
def BaptismalDiscipline.adultRouteForBaptism (b : BaptismalDiscipline) : Prop :=
  b.adultRecipient /\ Not b.notSuiCompos

def BaptismalDiscipline.infantRouteForBaptism (b : BaptismalDiscipline) : Prop :=
  b.recipientCompletedYears < 7 \/ b.notSuiCompos

/-- Assessment of the proposed or actual site of one baptism. The discipline
facts refer to the site case's recipient. The proper parish identifications
are reviewed under the applicable domicile/family circumstances; they are
not deduced merely from age or the site being a church. -/
structure BaptismalParishCaseByCanon857p2 where
  discipline : BaptismalDiscipline
  site : BaptismalPlaceCaseByCanon857p1
  ownParishChurchOf : site.conferral.person -> site.place -> Prop
  parentsProperParishChurchOf : site.conferral.person -> site.place -> Prop
  justCauseSuggestsDifferentPlace : site.conferral.conferral -> site.conferral.person -> site.place -> Prop

/-- The classification disjunction is case-evidence completeness, not a
canonical offence if a case has insufficient facts. The remaining clauses
are the ordinary site rules and their reviewed just-cause alternative. -/
def BaptismalParishByCanon857p2 (b : BaptismalParishCaseByCanon857p2) : Prop :=
  (b.discipline.adultRouteForBaptism \/ b.discipline.infantRouteForBaptism) /\
  (b.discipline.adultRouteForBaptism ->
    b.ownParishChurchOf b.site.conferral.recipient b.site.celebrationPlace \/
    b.justCauseSuggestsDifferentPlace b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace) /\
  (b.discipline.infantRouteForBaptism ->
    b.parentsProperParishChurchOf b.site.conferral.recipient b.site.celebrationPlace \/
    b.justCauseSuggestsDifferentPlace b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace)

theorem canon857p2_reviewed_baptism_routes_are_disjoint (b : BaptismalDiscipline) :
    Not (b.adultRouteForBaptism /\ b.infantRouteForBaptism) := by
  intro h
  cases h.2 with
  | inl infancy => exact (Nat.not_lt_of_ge h.1.1.1) infancy
  | inr nonSui => exact h.1.2 nonSui

/-- Every parish church has its own font obligation. The separate saving
clause protects each reviewed cumulative baptismal-font right already
acquired by another church, independently of current font possession. -/
structure ParishFontCaseByCanon858p1 where
  church : Type
  font : Type
  right : Type
  isParishChurch : church -> Prop
  owesBaptismalFont : church -> Prop
  hasBaptismalFont : church -> font -> Prop
  cumulativeFontRightAlreadyAcquiredByOtherChurch : church -> right -> Prop
  acquiredCumulativeFontRightPreserved : church -> right -> Prop

def ParishFontByCanon858p1 (b : ParishFontCaseByCanon858p1) : Prop :=
  (forall c, b.isParishChurch c -> b.owesBaptismalFont c /\ Exists (fun f => b.hasBaptismalFont c f)) /\
  (forall c r, b.cumulativeFontRightAlreadyAcquiredByOtherChurch c r -> b.acquiredCumulativeFontRightPreserved c r)

/-- The local ordinary's two facultative routes concern this parish, site
and decision. Hearing the local pastor precedes the decision; the provision
requires hearing, not consent. Permit or order does not itself install a font. -/
structure AdditionalFontCaseByCanon858p2 where
  person : Type
  parish : Type
  site : Type
  decisionActor : person
  localPastor : person
  affectedParish : parish
  parishChurch : site
  additionalSite : site
  decisionTime : Nat
  isLocalOrdinaryFor : person -> parish -> Prop
  isLocalPastorFor : person -> parish -> Prop
  isParishChurchOf : site -> parish -> Prop
  isChurch : site -> Prop
  isOratory : site -> Prop
  withinParishBoundaries : site -> parish -> Prop
  forConvenienceOfFaithful : person -> parish -> site -> Prop
  heardPastorForThisSite : person -> person -> parish -> site -> Nat -> Prop
  facultyToPermitFontByThisCanon : Prop
  facultyToOrderFontByThisCanon : Prop
  actuallyPermitsFontUnderThisCanon : Prop
  actuallyOrdersFontUnderThisCanon : Prop

def AdditionalFontCaseByCanon858p2.facultyConditions (b : AdditionalFontCaseByCanon858p2) : Prop :=
  b.isLocalOrdinaryFor b.decisionActor b.affectedParish /\
  b.isLocalPastorFor b.localPastor b.affectedParish /\
  b.isParishChurchOf b.parishChurch b.affectedParish /\
  Not (b.additionalSite = b.parishChurch) /\
  (b.isChurch b.additionalSite \/ b.isOratory b.additionalSite) /\
  b.withinParishBoundaries b.additionalSite b.affectedParish /\
  b.forConvenienceOfFaithful b.decisionActor b.affectedParish b.additionalSite /\
  Exists (fun t => t < b.decisionTime /\
    b.heardPastorForThisSite b.decisionActor b.localPastor b.affectedParish b.additionalSite t)

def AdditionalFontByCanon858p2 (b : AdditionalFontCaseByCanon858p2) : Prop :=
  (b.facultyConditions -> b.facultyToPermitFontByThisCanon /\ b.facultyToOrderFontByThisCanon) /\
  ((b.facultyToPermitFontByThisCanon \/ b.facultyToOrderFontByThisCanon) -> b.facultyConditions) /\
  (b.actuallyPermitsFontUnderThisCanon -> b.facultyConditions) /\
  (b.actuallyOrdersFontUnderThisCanon -> b.facultyConditions)

/-- The reviewed ordinary destinations in this case are the relevant parish
church and any applicable other church/oratory of c.858 p2. That relation
requires the reviewed qualifying site, not merely an ordinary's theoretical
faculty. Both own access and conveyance without grave inconvenience are
considered for the same intended recipient at each reviewed destination. -/
structure BaptismAccessCaseByCanon859 where
  site : BaptismalPlaceCaseByCanon857p1
  parishChurchReferenceFor : site.conferral.person -> site.place -> Prop
  qualifyingCanon858p2ReferenceFor : site.conferral.person -> site.place -> Prop
  distanceCausesGraveAccessInconvenience : site.conferral.person -> site.place -> Prop
  otherCircumstancesCauseGraveAccessInconvenience : site.conferral.person -> site.place -> Prop
  canGoWithoutGraveInconvenience : site.conferral.person -> site.place -> Prop
  canBeBroughtWithoutGraveInconvenience : site.conferral.person -> site.place -> Prop
  nearerThanReference : site.place -> site.place -> Prop
  fittingOtherLocationFor : site.conferral.person -> site.place -> Prop
  owesBaptismAtQualifyingAlternative : Prop
  alternativeBaptismDueAtAssessment : Prop
  actualBaptismAdministrationAttempted : Prop
  actualBaptismAdministrationPerformed : Prop
  permittedByThisLocationRule : site.place -> Prop

def BaptismAccessCaseByCanon859.ordinaryReference (b : BaptismAccessCaseByCanon859) (p : b.site.place) : Prop :=
  b.parishChurchReferenceFor b.site.conferral.recipient p \/ b.qualifyingCanon858p2ReferenceFor b.site.conferral.recipient p

def BaptismAccessCaseByCanon859.graveAccessTrigger (b : BaptismAccessCaseByCanon859) : Prop :=
  (Exists b.ordinaryReference) /\
  (forall p, b.ordinaryReference p ->
    (b.distanceCausesGraveAccessInconvenience b.site.conferral.recipient p \/
      b.otherCircumstancesCauseGraveAccessInconvenience b.site.conferral.recipient p) /\
    Not (b.canGoWithoutGraveInconvenience b.site.conferral.recipient p) /\
    Not (b.canBeBroughtWithoutGraveInconvenience b.site.conferral.recipient p))

def BaptismAccessCaseByCanon859.qualifyingAlternative (b : BaptismAccessCaseByCanon859) (p : b.site.place) : Prop :=
  Not (b.ordinaryReference p) /\
  (((b.site.isChurch p \/ b.site.isOratory p) /\
    Exists (fun reference => b.ordinaryReference reference /\ b.nearerThanReference p reference)) \/
    b.fittingOtherLocationFor b.site.conferral.recipient p)

/-- The canon provides permission and an obligation to use a qualifying
alternative; it does not require choosing every permitted site. Timing of
performance is supplied as a reviewed case fact. The permit is only as to
this location criterion and does not decide sacramental validity. -/
def InconvenientDistanceByCanon859 (b : BaptismAccessCaseByCanon859) : Prop :=
  (b.graveAccessTrigger -> b.owesBaptismAtQualifyingAlternative /\
    (b.alternativeBaptismDueAtAssessment -> b.actualBaptismAdministrationPerformed) /\
    ((b.actualBaptismAdministrationAttempted \/ b.actualBaptismAdministrationPerformed \/
      b.site.conferral.actuallyWashWithWater b.site.conferral.baptism b.site.conferral.recipient) ->
      b.qualifyingAlternative b.site.celebrationPlace)) /\
  (forall p, Iff (b.permittedByThisLocationRule p) (b.graveAccessTrigger /\ b.qualifyingAlternative p))

/-- The private-house restriction concerns the same actual administration.
A qualifying prior permission is issued by the competent local ordinary
for a grave cause and applies to this recipient, baptism and house at
administration. Times represent the reviewed event ordering. -/
structure PrivateHomeBaptismCaseByCanon860p1 where
  site : BaptismalPlaceCaseByCanon857p1
  administrationTime : Nat
  actualAdministrationAttempted : Prop
  actualAdministrationPerformed : Prop
  isPrivateHouse : site.place -> Prop
  localOrdinaryAtGrantForPlace : site.conferral.person -> site.place -> Nat -> Prop
  actuallyIssuedApplicablePermission : site.conferral.person -> site.conferral.conferral -> site.conferral.person -> site.place -> Nat -> Prop
  graveCauseForThisPermission : site.conferral.person -> site.conferral.conferral -> site.conferral.person -> site.place -> Nat -> Prop

def PrivateHomeBaptismCaseByCanon860p1.priorGraveCausePermission (b : PrivateHomeBaptismCaseByCanon860p1) : Prop :=
  Exists (fun ordinary => Exists (fun t => t < b.administrationTime /\
    b.localOrdinaryAtGrantForPlace ordinary b.site.celebrationPlace t /\
    b.actuallyIssuedApplicablePermission ordinary b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace t /\
    b.graveCauseForThisPermission ordinary b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace t))

def PrivateHomeBaptismCaseByCanon860p1.actualPrivateHomeAdministration (b : PrivateHomeBaptismCaseByCanon860p1) : Prop :=
  b.isPrivateHouse b.site.celebrationPlace /\
    (b.actualAdministrationAttempted \/ b.actualAdministrationPerformed \/
      b.site.conferral.actuallyWashWithWater b.site.conferral.baptism b.site.conferral.recipient)

def PrivateHomeBaptismByCanon860p1 (b : PrivateHomeBaptismCaseByCanon860p1) : Prop :=
  b.actualPrivateHomeAdministration ->
    b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient \/ b.priorGraveCausePermission

/-- The default hospital restriction yields within the scope of a reviewed
operative otherwise-determination of the competent diocesan bishop. The
content of such a determination must be observed; mere existence of a
bishop's norm cannot waive the restriction. Its legal applicability and
content, including consistency with higher law, are supplied review facts. -/
structure HospitalBaptismCaseByCanon860p2 where
  site : BaptismalPlaceCaseByCanon857p1
  determination : Type
  administrationTime : Nat
  actualAdministrationAttempted : Prop
  actualAdministrationPerformed : Prop
  isHospital : site.place -> Prop
  compellingPastoralReasonFor : site.conferral.conferral -> site.conferral.person -> site.place -> Prop
  bishopCompetentForSiteAtIssue : site.conferral.person -> site.place -> Nat -> Prop
  actuallyIssuedOtherwiseDetermination : determination -> site.conferral.person -> Nat -> Prop
  determinationOperativeFor : determination -> site.conferral.conferral -> site.conferral.person -> site.place -> Nat -> Prop
  actualAdministrationConformsToDetermination : determination -> site.conferral.conferral -> site.conferral.person -> site.place -> Prop

def HospitalBaptismCaseByCanon860p2.applicableDetermination (b : HospitalBaptismCaseByCanon860p2)
    (d : b.determination) : Prop :=
  b.determinationOperativeFor d b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace b.administrationTime /\
  Exists (fun bishop => Exists (fun t => t < b.administrationTime /\
    b.bishopCompetentForSiteAtIssue bishop b.site.celebrationPlace t /\ b.actuallyIssuedOtherwiseDetermination d bishop t))

def HospitalBaptismCaseByCanon860p2.actualHospitalAdministration (b : HospitalBaptismCaseByCanon860p2) : Prop :=
  b.isHospital b.site.celebrationPlace /\
    (b.actualAdministrationAttempted \/ b.actualAdministrationPerformed \/
      b.site.conferral.actuallyWashWithWater b.site.conferral.baptism b.site.conferral.recipient)

def HospitalBaptismByCanon860p2 (b : HospitalBaptismCaseByCanon860p2) : Prop :=
  b.actualHospitalAdministration ->
    ((Not (Exists (fun d => b.applicableDetermination d))) ->
      b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient \/
      b.compellingPastoralReasonFor b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace) /\
    (forall d, b.applicableDetermination d ->
      b.actualAdministrationConformsToDetermination d b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace)

/-- The ordinary minister class is defined by the listed orders, apart from
availability or actual exercise. Canon 530 n.1's special entrustment to the
actual parish pastor is independently preserved. Neither clause alone is a
judgment of the lawfulness or validity of a particular administration. -/
structure OrdinaryBaptismMinisterCaseByCanon861p1 where
  conferral : BaptismConferralByCanon849
  parish : Type
  isBishop : conferral.person -> Prop
  isPresbyter : conferral.person -> Prop
  isDeacon : conferral.person -> Prop
  ordinaryMinisterForBaptism : conferral.person -> Prop
  relevantParishForBaptism : conferral.conferral -> conferral.person -> parish -> Prop
  isPastorForParish : conferral.person -> parish -> Prop
  baptismAdministrationEspeciallyEntrustedTo : conferral.person -> parish -> Prop

def OrdinaryBaptismMinisterCaseByCanon861p1.hasListedOrder (b : OrdinaryBaptismMinisterCaseByCanon861p1)
    (actor : b.conferral.person) : Prop :=
  b.isBishop actor \/ b.isPresbyter actor \/ b.isDeacon actor

def OrdinaryBaptismMinisterByCanon861p1 (b : OrdinaryBaptismMinisterCaseByCanon861p1) : Prop :=
  (forall actor, Iff (b.ordinaryMinisterForBaptism actor) (b.hasListedOrder actor)) /\
  (forall parish pastor, b.relevantParishForBaptism b.conferral.baptism b.conferral.recipient parish ->
    b.isPastorForParish pastor parish -> b.baptismAdministrationEspeciallyEntrustedTo pastor parish)

/-- Two statutory readings of the scope of deputatus in catechista aliusve.
The separate reviewed Article 11 authority can require deputation outside
necessity regardless of the selected statutory reading. -/
inductive BaptismDeputationReadingByCanon861p2 where
  | bothCatechistAndOther
  | otherPersonOnly

structure SubstituteBaptismCaseByCanon861p2 where
  ordinaryCase : OrdinaryBaptismMinisterCaseByCanon861p1
  administrationTime : Nat
  ordinaryMinisterAvailabilityReviewed : Prop
  relevantOrdinaryMinister : ordinaryCase.conferral.person -> ordinaryCase.conferral.conferral -> ordinaryCase.conferral.person -> Prop
  absentForBaptism : ordinaryCase.conferral.person -> ordinaryCase.conferral.conferral -> ordinaryCase.conferral.person -> Prop
  impededForBaptism : ordinaryCase.conferral.person -> ordinaryCase.conferral.conferral -> ordinaryCase.conferral.person -> Prop
  isHuman : ordinaryCase.conferral.person -> Prop
  isCatechist : ordinaryCase.conferral.person -> Prop
  necessityForBaptism : ordinaryCase.conferral.conferral -> ordinaryCase.conferral.person -> Prop
  localOrdinaryCompetentAtDeputation : ordinaryCase.conferral.person -> ordinaryCase.conferral.conferral -> Nat -> Prop
  issuedApplicableDeputationTo : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> ordinaryCase.conferral.conferral -> ordinaryCase.conferral.person -> Nat -> Prop
  grantConcededInHabitualForm : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> Nat -> Prop
  sourcePermissionFor : ordinaryCase.conferral.person -> Prop
  actualAdministrationClaimedUnderCanon861p2 : Prop
  article11Of1997InstructionApplies : Prop
  isNonOrdainedFaithful : ordinaryCase.conferral.person -> Prop
  isChristianFaithful : ordinaryCase.conferral.person -> Prop
  pastorOfSoulsFor : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> Prop
  parishPastorFor : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> Prop
  owesCareForCorrectBaptismInstruction : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> Prop
  instructionCareDueAtAssessment : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> Prop
  actualDueCareForCorrectBaptismInstruction : ordinaryCase.conferral.person -> ordinaryCase.conferral.person -> Prop

def SubstituteBaptismCaseByCanon861p2.ordinaryUnavailable (b : SubstituteBaptismCaseByCanon861p2) : Prop :=
  b.ordinaryMinisterAvailabilityReviewed /\
    forall m, b.ordinaryCase.hasListedOrder m ->
      b.relevantOrdinaryMinister m b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient ->
      b.absentForBaptism m b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient \/
      b.impededForBaptism m b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient

def SubstituteBaptismCaseByCanon861p2.qualifyingDeputation (b : SubstituteBaptismCaseByCanon861p2)
    (m ordinary : b.ordinaryCase.conferral.person) (t : Nat) : Prop :=
  t < b.administrationTime /\
  b.localOrdinaryCompetentAtDeputation ordinary b.ordinaryCase.conferral.baptism t /\
  b.issuedApplicableDeputationTo ordinary m b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient t

def SubstituteBaptismCaseByCanon861p2.wasDeputized (b : SubstituteBaptismCaseByCanon861p2)
    (m : b.ordinaryCase.conferral.person) : Prop :=
  Exists (fun ordinary => Exists (fun t => b.qualifyingDeputation m ordinary t))

def SubstituteBaptismCaseByCanon861p2.substituteRoute (b : SubstituteBaptismCaseByCanon861p2)
    (reading : BaptismDeputationReadingByCanon861p2) (m : b.ordinaryCase.conferral.person) : Prop :=
  b.ordinaryUnavailable /\ b.isHuman m /\
  (match reading with
  | .bothCatechistAndOther => b.wasDeputized m
  | .otherPersonOnly => b.isCatechist m \/ b.wasDeputized m)

def SubstituteBaptismCaseByCanon861p2.necessityRoute (b : SubstituteBaptismCaseByCanon861p2)
    (m : b.ordinaryCase.conferral.person) : Prop :=
  b.ordinaryUnavailable /\ b.isHuman m /\
  b.necessityForBaptism b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient /\
  b.ordinaryCase.conferral.ministerIntendsToDoWhatChurchDoes m b.ordinaryCase.conferral.baptism

def BaptismInstructionCareByCanon861p2 (b : SubstituteBaptismCaseByCanon861p2) : Prop :=
  forall pastor faithful, b.isChristianFaithful faithful ->
  (b.pastorOfSoulsFor pastor faithful \/ b.parishPastorFor pastor faithful) ->
  b.owesCareForCorrectBaptismInstruction pastor faithful /\
    (b.instructionCareDueAtAssessment pastor faithful -> b.actualDueCareForCorrectBaptismInstruction pastor faithful)

def SubstituteBaptismMinisterByCanon861p2 (b : SubstituteBaptismCaseByCanon861p2)
    (reading : BaptismDeputationReadingByCanon861p2) : Prop :=
  (forall m, Iff (b.sourcePermissionFor m) (b.substituteRoute reading m \/ b.necessityRoute m)) /\
  (b.actualAdministrationClaimedUnderCanon861p2 -> b.sourcePermissionFor b.ordinaryCase.conferral.minister) /\
  BaptismInstructionCareByCanon861p2 b

/-- Article 11 of the 1997 instruction, for a reviewed covered case. This
is distinct from the statutory readings and from an evaluation of all
requirements of an actual baptism. -/
def NonOrdainedDeputationByEcclesiaeDeMysterioArticle11 (b : SubstituteBaptismCaseByCanon861p2) : Prop :=
  b.article11Of1997InstructionApplies ->
  Not (b.necessityForBaptism b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient) ->
  forall m, b.isNonOrdainedFaithful m -> b.sourcePermissionFor m ->
    b.ordinaryUnavailable /\ Exists (fun ordinary => Exists (fun t =>
      b.qualifyingDeputation m ordinary t /\ Not (b.grantConcededInHabitualForm ordinary m t)))

/-- This is the territory limitation for the actual minister's baptism.
The appropriate licensor and scope of an actual applicable grant are
reviewed facts. Every actual recipient is covered, including the minister's
own subjects. Necessity affects this limitation, not other conditions. -/
structure TerritorialBaptismCaseByCanon862 where
  site : BaptismalPlaceCaseByCanon857p1
  territory : Type
  administrationTime : Nat
  actualAdministrationAttempted : Prop
  actualAdministrationPerformed : Prop
  territorialContextReviewed : Prop
  relevantTerritoryAtSite : site.place -> territory -> Prop
  isTerritoryOfAnotherFor : site.conferral.person -> territory -> Prop
  competentToGrantLicenseAt : site.conferral.person -> territory -> Nat -> Prop
  actuallyIssuedApplicableLicense : site.conferral.person -> site.conferral.person -> site.conferral.conferral -> site.conferral.person -> territory -> Nat -> Prop

def TerritorialBaptismCaseByCanon862.actualAdministration (b : TerritorialBaptismCaseByCanon862) : Prop :=
  b.actualAdministrationAttempted \/ b.actualAdministrationPerformed \/
    b.site.conferral.actuallyWashWithWater b.site.conferral.baptism b.site.conferral.recipient

def TerritorialBaptismCaseByCanon862.dueTerritorialLicense (b : TerritorialBaptismCaseByCanon862)
    (territory : b.territory) : Prop :=
  Exists (fun grantor => Exists (fun t => t < b.administrationTime /\
    b.competentToGrantLicenseAt grantor territory t /\
    b.actuallyIssuedApplicableLicense grantor b.site.conferral.minister b.site.conferral.baptism
      b.site.conferral.recipient territory t))

/-- Review completeness is a case-evidence condition. Its absence does not
establish a legal breach or a finding about actual territorial jurisdiction. -/
def TerritorialFacultyByCanon862 (b : TerritorialBaptismCaseByCanon862) : Prop :=
  b.actualAdministration ->
  Not (b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient) ->
  b.territorialContextReviewed /\
    forall territory, b.relevantTerritoryAtSite b.site.celebrationPlace territory ->
      b.isTerritoryOfAnotherFor b.site.conferral.minister territory -> b.dueTerritorialLicense territory

/-- For the same candidate and baptism, fourteen completed years is the
express minimum referral scope among those in the adult baptism route.
This does not preclude referral of a younger adult-route candidate. Actual
referral and the bishop's operative judgment are distinct reviewed facts. -/
structure AdultReferralCaseByCanon863 where
  discipline : BaptismalDiscipline
  conferral : BaptismConferralByCanon849
  diocesanBishop : conferral.person
  administrationTime : Nat
  intendedBaptism : Prop
  actualAdministrationAttempted : Prop
  actualAdministrationPerformed : Prop
  isCompetentDiocesanBishopFor : conferral.person -> conferral.conferral -> conferral.person -> Prop
  owesReferralTo : conferral.person -> conferral.conferral -> conferral.person -> Prop
  referralDueAtAssessment : Prop
  actualReferralMadeToAt : conferral.person -> conferral.conferral -> conferral.person -> Nat -> Prop
  operativeJudgmentOfPersonalExpediencyAt : conferral.person -> conferral.conferral -> conferral.person -> Nat -> Prop
  owesPersonalAdministrationBy : conferral.person -> conferral.conferral -> conferral.person -> Prop
  personalAdministrationDueAtAssessment : Prop

def AdultReferralCaseByCanon863.actualAdministration (b : AdultReferralCaseByCanon863) : Prop :=
  b.actualAdministrationAttempted \/ b.actualAdministrationPerformed \/
    b.conferral.actuallyWashWithWater b.conferral.baptism b.conferral.recipient

def AdultReferralCaseByCanon863.adultBaptismRelevant (b : AdultReferralCaseByCanon863) : Prop :=
  b.discipline.adultRouteForBaptism /\ (b.intendedBaptism \/ b.actualAdministration)

def AdultReferralCaseByCanon863.timelyReferralToBishop (b : AdultReferralCaseByCanon863) : Prop :=
  Exists (fun t => t < b.administrationTime /\
    b.actualReferralMadeToAt b.diocesanBishop b.conferral.baptism b.conferral.recipient t)

def AdultReferralCaseByCanon863.bishopJudgedPersonalAdministrationExpedient (b : AdultReferralCaseByCanon863) : Prop :=
  Exists (fun t => t < b.administrationTime /\
    b.operativeJudgmentOfPersonalExpediencyAt b.diocesanBishop b.conferral.baptism b.conferral.recipient t)

def AdultReferralByCanon863 (b : AdultReferralCaseByCanon863) : Prop :=
  (b.adultBaptismRelevant -> 14 <= b.discipline.recipientCompletedYears ->
    b.isCompetentDiocesanBishopFor b.diocesanBishop b.conferral.baptism b.conferral.recipient /\
    b.owesReferralTo b.diocesanBishop b.conferral.baptism b.conferral.recipient /\
    ((b.referralDueAtAssessment \/ b.actualAdministration) -> b.timelyReferralToBishop)) /\
  (b.adultBaptismRelevant -> (14 <= b.discipline.recipientCompletedYears \/ b.timelyReferralToBishop) ->
    b.isCompetentDiocesanBishopFor b.diocesanBishop b.conferral.baptism b.conferral.recipient ->
    b.bishopJudgedPersonalAdministrationExpedient ->
    b.owesPersonalAdministrationBy b.diocesanBishop b.conferral.baptism b.conferral.recipient /\
    (b.personalAdministrationDueAtAssessment -> b.actualAdministrationPerformed /\ b.conferral.minister = b.diocesanBishop) /\
    (b.actualAdministration -> b.conferral.minister = b.diocesanBishop))

def AdultBaptismInDangerByCanon865p2 (b : BaptismalDiscipline) : Prop :=
  AdultDangerPreparationByCanon865p2 b

def InfantBaptismConsentByCanon868p1i1 (b : BaptismalDiscipline) : Prop :=
  b.parentalConsent

def InfantBaptismHopeByCanon868p1i2 (b : BaptismalDiscipline) : Prop :=
  b.foundedHopeOfCatholicUpbringing \/
    (b.foundedHopeWhollyAbsent /\ b.baptismDeferredUnderParticularLaw)

def InfantBaptismLiceityByCanon868p1 (b : BaptismalDiscipline) : Prop :=
  InfantBaptismConsentByCanon868p1i1 b /\ InfantBaptismHopeByCanon868p1i2 b

def InfantBaptismDangerByCanon868p2 (b : BaptismalDiscipline) : Prop :=
  b.infantInDangerOfDeath -> b.infantBaptismIsLicit

def ParentalBaptismDutyByCanon867p1 (b : BaptismalDiscipline) : Prop :=
  b.parentsFulfillBaptismalCareDuty /\ b.parentsSeekBaptismSoonAfterBirth

def ImmediateInfantBaptismByCanon867p2 (b : BaptismalDiscipline) : Prop :=
  b.infantInImmediateDangerBaptizedWithoutDelay

def NonCatholicInfantBaptismByCanon868p3 (b : BaptismalDiscipline) : Prop :=
  b.nonCatholicParentsPetition /\ b.accessToOwnMinisterPhysicallyOrMorallyImpossible

def UnknownBaptismByCanon870 (b : BaptismalDiscipline) : Prop :=
  b.foundlingBaptismUnknownAfterDiligentInquiry -> b.foundlingBaptized

def LivingAbortedFetusByCanon871 (b : BaptismalDiscipline) : Prop :=
  b.abortedFetusAlive -> b.baptismAsFarAsPossible

def SponsorOfficeByCanon872 (b : BaptismalDiscipline) : Prop :=
  b.sponsorAssigned -> (b.sponsorAidsAdultInitiation /\ b.sponsorPresentsInfantWithParents /\
    b.sponsorSupportsChristianLife)

def SponsorNumberByCanon873 (b : BaptismalDiscipline) : Prop :=
  b.sponsorCount = 1 /\ (b.sponsorCount = 2 -> b.oneMaleAndOneFemaleSponsor)

def SponsorAppointmentByCanon874p1i1 (b : BaptismalDiscipline) : Prop :=
  b.sponsorDesignatedByCandidateOrParents /\ b.sponsorSuitableAndIntendsOffice

def SponsorAgeByCanon874p1i2 (b : BaptismalDiscipline) : Prop :=
  b.sponsorAgeAtLeastSixteen \/ (b.diocesanBishopSetsOtherAge /\ b.otherAgeRequirementMet) \/
    b.pastorAdmitsJustCauseAgeException

def AdultInitiationAfterBaptismByCanon866 (b : BaptismalDiscipline) : Prop :=
  (b.adultBaptized /\ Not b.graveReasonAgainstImmediateInitiation) ->
    (b.confirmedImmediatelyAfterAdultBaptism /\ b.participatesInEucharistAfterAdultBaptism /\
      b.receivesCommunionAfterAdultBaptism)

def SponsorCatholicStatusByCanon874p1i3 (b : BaptismalDiscipline) : Prop :=
  b.sponsorCatholicConfirmedAndCommunicated /\ b.sponsorLifeConformsToFaithAndOffice

def SponsorPenaltyAndParentBarByCanon874p1i4 (b : BaptismalDiscipline) : Prop :=
  Not b.sponsorHasLegitimatelyImposedOrDeclaredPenalty

def SponsorParentBarByCanon874p1i5 (b : BaptismalDiscipline) : Prop :=
  Not b.sponsorIsCandidateMotherOrFather

def SponsorQualificationByCanon874p1 (b : BaptismalDiscipline) : Prop :=
  SponsorAppointmentByCanon874p1i1 b /\ SponsorAgeByCanon874p1i2 b /\
  SponsorCatholicStatusByCanon874p1i3 b /\ SponsorPenaltyAndParentBarByCanon874p1i4 b /\
  SponsorParentBarByCanon874p1i5 b

def NonCatholicSponsorWitnessByCanon874p2 (b : BaptismalDiscipline) : Prop :=
  b.nonCatholicSponsor -> b.nonCatholicSponsorAccompaniesCatholicSponsorAsWitness

def BaptismProofByCanon875 (b : BaptismalDiscipline) : Prop :=
  b.baptismalWitnessPresentWhenNoSponsor

def BaptismEvidenceByCanon876 (b : BaptismalDiscipline) : Prop :=
  b.nonprejudicialReliableWitnessOrAdultOath

def BaptismRegisterByCanon877p1 (b : BaptismalDiscipline) : Prop :=
  b.recordContainsMinisterParentsSponsorsAndWitnesses /\ b.recordContainsPlaceDateAndBirthDetails

def MotherNameEntryConditionByCanon877p2 (b : BaptismalDiscipline) : Prop :=
  b.motherMaternityPubliclyEstablished \/
    (b.motherVoluntarilyRequestsNameEntry /\
      (b.motherRequestInWriting \/ b.motherRequestBeforeTwoWitnesses))

def FatherPaternityProofByCanon877p2 (b : BaptismalDiscipline) : Prop :=
  b.fatherPaternityProvenByPublicDocument \/ b.fatherDeclarationBeforePastorAndTwoWitnesses

def UnmarriedMotherRegisterByCanon877p2 (b : BaptismalDiscipline) : Prop :=
  (b.childOfUnmarriedMother ->
    ((MotherNameEntryConditionByCanon877p2 b -> b.motherNameEntered) /\
      (FatherPaternityProofByCanon877p2 b -> b.fatherNameEntered) /\
      (Not (FatherPaternityProofByCanon877p2 b) ->
        b.fatherOrParentsNamesOmittedWhenUnproven)))

def AdoptionRecordByCanon877p3 (b : BaptismalDiscipline) : Prop :=
  b.adoptionActRecordedAccordingToCivilAndConferenceNorms /\
    (b.childIsAdopted -> (b.adoptiveParentsRecorded /\
      (b.civilRegionRecordsNaturalParents -> b.naturalParentsRecordedWhenCivilNormRequires)))

def OutsideMinisterNotificationByCanon878 (b : BaptismalDiscipline) : Prop :=
  (b.baptismMinisterIsNeitherPastorNorPresent -> b.nonpastoralMinisterNotifiesParishPastor) /\
    b.baptismEnteredInParishRegister

theorem canon864_baptism_candidate_is_human_and_not_previously_baptized
    (b : BaptismCapacityCaseByCanon864) :
    Iff (CandidateEligibleByCanon864 b) (b.isHuman b.conferral.recipient /\ Not b.priorValidBaptism) := Iff.rfl

theorem canon864_established_capacity_has_reviewed_status
    (b : BaptismCapacityCaseByCanon864) (h : CandidateCapacityEstablishedByCanon864 b) :
    b.unbaptizedStatusEstablishedAt b.conferral.recipient b.assessmentTime := h.2

theorem canon865p1_adult_baptism_includes_will_instruction_catechumenate_and_repentance
    (b : BaptismalDiscipline) (h : AdultPreparationByCanon865p1 b)
    (adult : b.adultRecipient) :
    b.adultExpressesWill /\ b.adultAdequatelyInstructed /\ b.adultCatechumenateCompleted /\
      b.adultRepentsOfSins := h adult

theorem canon865p2_danger_route_has_distinct_minimal_conditions
    (b : BaptismalDiscipline) (h : AdultBaptismInDangerByCanon865p2 b)
    (adultAtRisk : b.adultRecipient /\ b.adultInDangerOfDeath) :
    b.adultKnowsSomePrincipalTruths /\ b.adultExpressesWill /\ b.adultPromisesChristianLife := h adultAtRisk

theorem canon850_approved_order_is_default_and_necessity_retains_essentials
    (b : BaptismalOrderCaseByCanon850) (h : BaptismalOrderByCanon850 b)
    (actual : b.actualBaptismalAdministrationAttempted) :
    (Not b.urgentNecessity → b.approvedBaptismalOrderObserved) ∧
      (b.urgentNecessity → b.essentialValidityRequirementsObserved ∧ Not b.nonessentialCeremoniesObligatoryInThisCase) := h actual

theorem canon850_urgent_case_missing_essential_requirement_blocks_route
    (b : BaptismalOrderCaseByCanon850) (actual : b.actualBaptismalAdministrationAttempted)
    (urgent : b.urgentNecessity) (missing : Not b.essentialValidityRequirementsObserved) :
    Not (BaptismalOrderByCanon850 b) := fun rule => missing ((rule actual).2 urgent).1

theorem canon851_due_preparation_owed_for_planned_or_attempted_baptism
    (b : BaptismPreparationCaseByCanon851) (h : BaptismPreparationByCanon851 b)
    (scope : b.celebrationIntended ∨ b.actualCelebrationAttempted) : b.properPreparationOwed := (h scope).1

theorem canon851maini1_adult_is_admitted_to_catechumenate_and_led_through_initiation
    (c : AdultCatechumenateCaseByCanon851maini1) (h : AdultCatechumenateByCanon851maini1 c)
    (adult : c.intendingAdult) (stage : c.stage)
    (prescribed : c.stagePrescribedByAdaptedOrderOf c.relevantConference stage)
    (possible : c.stagePossibleFor c.preparation.conferral.recipient stage) :
    c.catechumenateAdmissionOwed c.preparation.conferral.recipient ∧ c.progressionOwed c.preparation.conferral.recipient stage :=
  ⟨(h adult).1, ((h adult).2.2.1 stage prescribed possible).1⟩

theorem canon851maini1_actual_progression_observes_the_relevant_conference_order_and_norms
    (c : AdultCatechumenateCaseByCanon851maini1) (h : AdultCatechumenateByCanon851maini1 c)
    (adult : c.intendingAdult) (stage : c.stage) (progressed : c.actuallyLedThroughStage c.preparation.conferral.recipient stage) :
    c.actualProgressionConformsToAdaptedOrderOf c.preparation.conferral.recipient stage c.relevantConference ∧
      c.actualProgressionConformsToApplicableSpecialNormsOf c.preparation.conferral.recipient stage c.relevantConference :=
  (h adult).2.2.2 stage progressed

theorem canon851maini2_parents_and_sponsors_receive_preparation
    (c : InfantPreparationCaseByCanon851maini2) (h : InfantPreparationByCanon851maini2 c)
    (infant : c.infantBaptismRouteApplies) (person : c.preparation.conferral.person)
    (relevant : c.parentOrFutureSponsor person) :
    c.owesInstructionInMeaning person ∧ c.owesInstructionInObligations person ∧
      (c.instructionDueAtAssessment person → c.properlyTaughtMeaning person ∧ c.properlyTaughtObligations person) :=
  (h infant).1 person relevant

theorem canon851maini2_pastor_ensures_parent_advice_and_common_prayer_personally_or_through_others
    (c : InfantPreparationCaseByCanon851maini2) (h : InfantPreparationByCanon851maini2 c)
    (infant : c.infantBaptismRouteApplies) (parent : c.preparation.conferral.person)
    (isParent : c.isParentOf parent c.preparation.conferral.recipient) (due : c.instructionDueAtAssessment parent) :
    (∃ actor, c.pastorOrEntrustedByPastor actor ∧ c.actualPastoralAdviceProvidedTo actor parent) ∧
    (∃ actor, c.pastorOrEntrustedByPastor actor ∧ c.actualCommonPrayerProvidedWith actor parent) :=
  ((h infant).2.2.1 parent isParent).2 due

theorem canon851maini2_possible_family_visit_is_owed
    (c : InfantPreparationCaseByCanon851maini2) (h : InfantPreparationByCanon851maini2 c)
    (infant : c.infantBaptismRouteApplies) (family : c.family)
    (concerned : c.familyConcernedInPreparation family) (possible : c.visitingFamilyIsPossible family) :
    c.pastorOwesFamilyVisit c.pastor family := ((h infant).2.2.2.2.2 family concerned possible).1

theorem canon852p1_adult_route_needs_completed_seven_and_attained_reason
    (b : BaptismalDiscipline) : b.adultRecipient ↔
      7 ≤ b.recipientCompletedYears ∧ b.recipientHasAttainedUseOfReason := Iff.rfl

theorem canon852p1_adult_baptism_norms_apply_after_infancy_and_rational_use
    (b : BaptismalDiscipline) (h : AdultNormsByCanon852p1 b) (adult : b.adultRecipient) :
    b.adultNormsApplied := h adult

theorem canon852p2_not_sui_compos_person_is_assimilated_to_infant_for_baptism
    (b : BaptismalDiscipline) (h : IncapableAssimilationByCanon852p2 b)
    (state : b.notSuiCompos) : b.treatedAsInfantForBaptism := h state

theorem canon853_water_to_be_used_owes_blessing_according_to_liturgical_books
    (b : BaptismalWaterCaseByCanon853) (h : BaptismalWaterByCanon853 b)
    (ordinary : Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient))
    (w : b.water) (designated : b.waterDesignatedForBaptism b.conferral.baptism b.conferral.recipient w) :
    b.owesBlessingAccordingToLiturgicalBooks b.conferral.baptism b.conferral.recipient w :=
  (h.2 ordinary w (Or.inl designated)).1

theorem canon853_water_is_blessed_outside_necessity
    (b : BaptismalWaterCaseByCanon853) (h : BaptismalWaterByCanon853 b)
    (ordinary : Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient))
    (w : b.water) (used : b.waterActuallyUsedForBaptism b.conferral.baptism b.conferral.recipient w) :
    b.waterBlessed w /\ b.blessingConformsToApplicableLiturgicalBooks b.conferral.baptism b.conferral.recipient w :=
  (h.2 ordinary w (Or.inr used)).2 used

theorem canon854_immersion_or_infusion_observes_conference_prescripts
    (b : BaptismModeCaseByCanon854) (h : BaptismalModeByCanon854 b)
    (actual : b.actualBaptismModeRelevant) :
    (b.actualImmersion b.conferral.baptism b.conferral.recipient \/ b.actualPouring b.conferral.baptism b.conferral.recipient) /\
    forall p, b.applicableModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p ->
      b.actualObservanceOfModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p :=
  (h (Or.inr actual)).2.2 actual

theorem canon854_intended_baptism_owes_mode_and_conference_prescripts
    (b : BaptismModeCaseByCanon854) (h : BaptismalModeByCanon854 b) (intended : b.celebrationIntended) :
    b.owesImmersionOrPouring /\
      forall p, b.applicableModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p ->
        b.owesObservanceOfModePrescript b.competentConference b.conferral.baptism b.conferral.recipient p :=
  And.intro (h (Or.inl intended)).1 (h (Or.inl intended)).2.1

theorem canon855_responsible_persons_owe_care_for_baptismal_name
    (b : BaptismalNameCaseByCanon855) (h : BaptismalNameByCanon855 b)
    (relevant : b.namingInBaptismRelevant \/ Exists (fun n => b.nameActuallyGiven b.conferral.baptism b.conferral.recipient n))
    (actor : b.conferral.person) (responsible : b.responsibleForName actor) :
    b.owesCareToAvoidAlienName actor b.conferral.recipient b.conferral.baptism /\
      (b.careDueAtAssessment actor -> b.actualDueCareProvided actor b.conferral.recipient b.conferral.baptism) :=
  h relevant actor responsible

theorem canon855_baptismal_name_is_not_alien_to_christian_sense
    (b : BaptismalNameCaseByCanon855) (h : BaptismalNameOutcomeByCanon855 b)
    (n : b.name) (given : b.nameActuallyGiven b.conferral.baptism b.conferral.recipient n) :
    Not (b.alienToChristianSensibility n) := h n given

theorem canon856_any_day_permitted_as_far_as_day_criterion
    (b : BaptismalDayCaseByCanon856) (h : BaptismalDayByCanon856 b) (d : b.day) :
    b.permittedAsFarAsDayCriterion d := h.1 d

theorem canon856_sunday_or_easter_vigil_is_recommended_ordinary_timing
    (b : BaptismalDayCaseByCanon856) (h : BaptismalDayByCanon856 b) :
    b.ordinarySundayCelebrationRecommended /\
      (b.easterVigilCelebrationPossible -> b.easterVigilCelebrationRecommended) := h.2

theorem canon857p1_proper_baptism_place_is_church_or_oratory_except_necessity
    (b : BaptismalPlaceCaseByCanon857p1) (h : BaptismalPlaceByCanon857p1 b)
    (ordinary : Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient)) (p : b.place) :
    Iff (b.isProperPlaceCategoryByCanon857p1 p) (b.isChurch p \/ b.isOratory p) := h ordinary p

theorem canon857p1_actual_place_proper_category_requires_church_or_oratory
    (b : BaptismalPlaceCaseByCanon857p1) (h : BaptismalPlaceByCanon857p1 b)
    (ordinary : Not (b.necessityInConferral b.conferral.baptism b.conferral.recipient))
    (proper : b.isProperPlaceCategoryByCanon857p1 b.celebrationPlace) :
    b.isChurch b.celebrationPlace \/ b.isOratory b.celebrationPlace := (h ordinary b.celebrationPlace).mp proper

theorem canon857p2_parish_assignment_distinguishes_adult_and_infant
    (b : BaptismalParishCaseByCanon857p2) (h : BaptismalParishByCanon857p2 b) :
    (b.discipline.adultRouteForBaptism ->
      b.ownParishChurchOf b.site.conferral.recipient b.site.celebrationPlace \/
      b.justCauseSuggestsDifferentPlace b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace) /\
    (b.discipline.infantRouteForBaptism ->
      b.parentsProperParishChurchOf b.site.conferral.recipient b.site.celebrationPlace \/
      b.justCauseSuggestsDifferentPlace b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace) := h.2

theorem canon858p1_every_parish_church_owes_and_has_font
    (b : ParishFontCaseByCanon858p1) (h : ParishFontByCanon858p1 b) (c : b.church)
    (parish : b.isParishChurch c) : b.owesBaptismalFont c /\ Exists (fun f => b.hasBaptismalFont c f) := h.1 c parish

theorem canon858p1_parish_font_preserves_acquired_other_font_rights
    (b : ParishFontCaseByCanon858p1) (h : ParishFontByCanon858p1 b) (c : b.church) (r : b.right)
    (acquired : b.cumulativeFontRightAlreadyAcquiredByOtherChurch c r) :
    b.acquiredCumulativeFontRightPreserved c r := h.2 c r acquired

theorem canon858p2_ordinary_may_order_or_permit_other_font_after_hearing_pastor
    (b : AdditionalFontCaseByCanon858p2) (h : AdditionalFontByCanon858p2 b)
    (basis : b.facultyConditions) : b.facultyToPermitFontByThisCanon /\ b.facultyToOrderFontByThisCanon := h.1 basis

theorem canon858p2_claimed_source_faculty_requires_conditions
    (b : AdditionalFontCaseByCanon858p2) (h : AdditionalFontByCanon858p2 b)
    (claimed : b.facultyToPermitFontByThisCanon \/ b.facultyToOrderFontByThisCanon) : b.facultyConditions := h.2.1 claimed

theorem canon858p2_actual_source_route_requires_conditions
    (b : AdditionalFontCaseByCanon858p2) (h : AdditionalFontByCanon858p2 b)
    (actual : b.actuallyPermitsFontUnderThisCanon \/ b.actuallyOrdersFontUnderThisCanon) : b.facultyConditions :=
  actual.elim h.2.2.1 h.2.2.2

theorem canon859_serious_access_inconvenience_routes_to_nearer_decent_place
    (b : BaptismAccessCaseByCanon859) (h : InconvenientDistanceByCanon859 b)
    (inconvenience : b.graveAccessTrigger)
    (actual : b.actualBaptismAdministrationAttempted \/ b.actualBaptismAdministrationPerformed \/
      b.site.conferral.actuallyWashWithWater b.site.conferral.baptism b.site.conferral.recipient) :
    b.qualifyingAlternative b.site.celebrationPlace := (h.1 inconvenience).2.2 actual

theorem canon859_qualifying_case_owes_alternative_baptism
    (b : BaptismAccessCaseByCanon859) (h : InconvenientDistanceByCanon859 b)
    (inconvenience : b.graveAccessTrigger) : b.owesBaptismAtQualifyingAlternative := (h.1 inconvenience).1

theorem canon859_location_permission_requires_access_trigger_and_alternative
    (b : BaptismAccessCaseByCanon859) (h : InconvenientDistanceByCanon859 b) (p : b.site.place) :
    Iff (b.permittedByThisLocationRule p) (b.graveAccessTrigger /\ b.qualifyingAlternative p) := h.2 p

theorem canon859_due_actual_administration_required_in_qualifying_case
    (b : BaptismAccessCaseByCanon859) (h : InconvenientDistanceByCanon859 b)
    (inconvenience : b.graveAccessTrigger) (due : b.alternativeBaptismDueAtAssessment) :
    b.actualBaptismAdministrationPerformed := (h.1 inconvenience).2.1 due

theorem canon860p1_private_home_baptism_requires_necessity_or_prior_grave_cause_permission
    (b : PrivateHomeBaptismCaseByCanon860p1) (h : PrivateHomeBaptismByCanon860p1 b)
    (home : b.actualPrivateHomeAdministration) :
    b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient \/ b.priorGraveCausePermission := h home

theorem canon860p1_nonnecessity_home_baptism_requires_ordinary_permission_for_grave_cause
    (b : PrivateHomeBaptismCaseByCanon860p1) (h : PrivateHomeBaptismByCanon860p1 b)
    (home : b.actualPrivateHomeAdministration)
    (ordinary : Not (b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient)) :
    b.priorGraveCausePermission := (h home).elim (fun necessity => False.elim (ordinary necessity)) id

theorem canon860p2_default_hospital_baptism_requires_necessity_or_compelling_pastoral_reason
    (b : HospitalBaptismCaseByCanon860p2) (h : HospitalBaptismByCanon860p2 b)
    (hospital : b.actualHospitalAdministration) (noDetermination : Not (Exists (fun d => b.applicableDetermination d))) :
    b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient \/
      b.compellingPastoralReasonFor b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace :=
  (h hospital).1 noDetermination

theorem canon860p2_hospital_baptism_observes_bishop_rule_and_exceptions
    (b : HospitalBaptismCaseByCanon860p2) (h : HospitalBaptismByCanon860p2 b)
    (hospital : b.actualHospitalAdministration) (d : b.determination) (applicable : b.applicableDetermination d) :
    b.actualAdministrationConformsToDetermination d b.site.conferral.baptism b.site.conferral.recipient b.site.celebrationPlace :=
  (h hospital).2 d applicable

theorem canon861p1_ordinary_baptism_minister_is_bishop_presbyter_or_deacon
    (b : OrdinaryBaptismMinisterCaseByCanon861p1) (h : OrdinaryBaptismMinisterByCanon861p1 b)
    (actor : b.conferral.person) : Iff (b.ordinaryMinisterForBaptism actor) (b.hasListedOrder actor) := h.1 actor

theorem canon861p1_preserves_baptism_entrustment_to_actual_parish_pastor
    (b : OrdinaryBaptismMinisterCaseByCanon861p1) (h : OrdinaryBaptismMinisterByCanon861p1 b)
    (parish : b.parish) (pastor : b.conferral.person)
    (relevant : b.relevantParishForBaptism b.conferral.baptism b.conferral.recipient parish)
    (office : b.isPastorForParish pastor parish) : b.baptismAdministrationEspeciallyEntrustedTo pastor parish :=
  h.2 parish pastor relevant office

theorem canon861p2_substitute_minister_route_requires_absence_and_deputation
    (b : SubstituteBaptismCaseByCanon861p2) (m : b.ordinaryCase.conferral.person)
    (routed : b.substituteRoute .bothCatechistAndOther m) : b.ordinaryUnavailable /\ b.wasDeputized m :=
  And.intro routed.1 routed.2.2

theorem canon861p2_other_only_reading_preserves_distinct_catechist_route
    (b : SubstituteBaptismCaseByCanon861p2) (m : b.ordinaryCase.conferral.person)
    (unavailable : b.ordinaryUnavailable) (human : b.isHuman m) (catechist : b.isCatechist m) :
    b.substituteRoute .otherPersonOnly m := And.intro unavailable (And.intro human (Or.inl catechist))

theorem canon861p2_any_person_may_baptize_in_necessity_with_right_intention
    (b : SubstituteBaptismCaseByCanon861p2) (reading : BaptismDeputationReadingByCanon861p2)
    (h : SubstituteBaptismMinisterByCanon861p2 b reading) (m : b.ordinaryCase.conferral.person)
    (case : b.necessityRoute m) : b.sourcePermissionFor m := (h.1 m).mpr (Or.inr case)

theorem canon861p2_claimed_actual_minister_needs_one_source_route
    (b : SubstituteBaptismCaseByCanon861p2) (reading : BaptismDeputationReadingByCanon861p2)
    (h : SubstituteBaptismMinisterByCanon861p2 b reading) (actual : b.actualAdministrationClaimedUnderCanon861p2) :
    b.substituteRoute reading b.ordinaryCase.conferral.minister \/ b.necessityRoute b.ordinaryCase.conferral.minister :=
  (h.1 b.ordinaryCase.conferral.minister).mp (h.2.1 actual)

theorem canon861p2_pastoral_instruction_care_applies_independently
    (b : SubstituteBaptismCaseByCanon861p2) (reading : BaptismDeputationReadingByCanon861p2)
    (h : SubstituteBaptismMinisterByCanon861p2 b reading) : BaptismInstructionCareByCanon861p2 b := h.2.2

theorem ecclesiae_de_mysterio_article11_covered_nonordained_route_needs_deputation
    (b : SubstituteBaptismCaseByCanon861p2) (h : NonOrdainedDeputationByEcclesiaeDeMysterioArticle11 b)
    (applies : b.article11Of1997InstructionApplies)
    (ordinary : Not (b.necessityForBaptism b.ordinaryCase.conferral.baptism b.ordinaryCase.conferral.recipient))
    (m : b.ordinaryCase.conferral.person) (nonOrdained : b.isNonOrdainedFaithful m) (permit : b.sourcePermissionFor m) :
    b.ordinaryUnavailable /\ Exists (fun grantor => Exists (fun t =>
      b.qualifyingDeputation m grantor t /\ Not (b.grantConcededInHabitualForm grantor m t))) :=
  h applies ordinary m nonOrdained permit

theorem canon862_other_territory_requires_license_outside_necessity
    (b : TerritorialBaptismCaseByCanon862) (h : TerritorialFacultyByCanon862 b)
    (actual : b.actualAdministration)
    (ordinary : Not (b.site.necessityInConferral b.site.conferral.baptism b.site.conferral.recipient))
    (territory : b.territory) (relevant : b.relevantTerritoryAtSite b.site.celebrationPlace territory)
    (outside : b.isTerritoryOfAnotherFor b.site.conferral.minister territory) : b.dueTerritorialLicense territory :=
  (h actual ordinary).2 territory relevant outside

theorem canon863_adult_at_fourteen_is_referred_for_bishop_judgment
    (b : AdultReferralCaseByCanon863) (h : AdultReferralByCanon863 b)
    (adult : b.adultBaptismRelevant) (age : 14 <= b.discipline.recipientCompletedYears)
    (due : b.referralDueAtAssessment \/ b.actualAdministration) : b.timelyReferralToBishop := (h.1 adult age).2.2 due

theorem canon863_bishop_positive_judgment_owes_personal_administration
    (b : AdultReferralCaseByCanon863) (h : AdultReferralByCanon863 b) (adult : b.adultBaptismRelevant)
    (inScope : 14 <= b.discipline.recipientCompletedYears \/ b.timelyReferralToBishop)
    (competent : b.isCompetentDiocesanBishopFor b.diocesanBishop b.conferral.baptism b.conferral.recipient)
    (judged : b.bishopJudgedPersonalAdministrationExpedient) :
    b.owesPersonalAdministrationBy b.diocesanBishop b.conferral.baptism b.conferral.recipient :=
  (h.2 adult inScope competent judged).1

theorem canon863_due_personal_administration_uses_same_bishop
    (b : AdultReferralCaseByCanon863) (h : AdultReferralByCanon863 b) (adult : b.adultBaptismRelevant)
    (inScope : 14 <= b.discipline.recipientCompletedYears \/ b.timelyReferralToBishop)
    (competent : b.isCompetentDiocesanBishopFor b.diocesanBishop b.conferral.baptism b.conferral.recipient)
    (judged : b.bishopJudgedPersonalAdministrationExpedient) (due : b.personalAdministrationDueAtAssessment) :
    b.actualAdministrationPerformed /\ b.conferral.minister = b.diocesanBishop :=
  (h.2 adult inScope competent judged).2.1 due

theorem canon868p1i1_infant_baptism_requires_parental_consent
    (b : BaptismalDiscipline) (h : InfantBaptismConsentByCanon868p1i1 b) : b.parentalConsent := h

theorem canon868p1i2_infant_baptism_requires_founded_hope
    (b : BaptismalDiscipline) (h : InfantBaptismHopeByCanon868p1i2 b) :
    b.foundedHopeOfCatholicUpbringing \/ (b.foundedHopeWhollyAbsent /\ b.baptismDeferredUnderParticularLaw) := h

theorem canon868p1_infant_baptism_liceity_requires_consent_and_founded_hope_route
    (b : BaptismalDiscipline) (h : InfantBaptismLiceityByCanon868p1 b) :
    InfantBaptismConsentByCanon868p1i1 b /\ InfantBaptismHopeByCanon868p1i2 b := h

theorem canon868p2_danger_case_allows_infant_baptism_even_over_parental_objection
    (b : BaptismalDiscipline) (h : InfantBaptismDangerByCanon868p2 b)
    (danger : b.infantInDangerOfDeath) : b.infantBaptismIsLicit := h danger

theorem canon866_adult_baptized_is_immediately_initiated_unless_grave_reason
    (b : BaptismalDiscipline) (h : AdultInitiationAfterBaptismByCanon866 b)
    (noGraveReason : b.adultBaptized /\ Not b.graveReasonAgainstImmediateInitiation) :
    b.confirmedImmediatelyAfterAdultBaptism /\ b.participatesInEucharistAfterAdultBaptism /\
      b.receivesCommunionAfterAdultBaptism := h noGraveReason

theorem canon867p1_parents_seek_baptism_soon_and_fulfill_care_duty
    (b : BaptismalDiscipline) (h : ParentalBaptismDutyByCanon867p1 b) :
    b.parentsFulfillBaptismalCareDuty /\ b.parentsSeekBaptismSoonAfterBirth := h

theorem canon867p2_infant_in_danger_is_baptized_without_delay
    (b : BaptismalDiscipline) (h : ImmediateInfantBaptismByCanon867p2 b) :
    b.infantInImmediateDangerBaptizedWithoutDelay := h

theorem canon868p3_non_catholic_infant_route_requires_request_and_no_access
    (b : BaptismalDiscipline) (h : NonCatholicInfantBaptismByCanon868p3 b) :
    b.nonCatholicParentsPetition /\ b.accessToOwnMinisterPhysicallyOrMorallyImpossible := h

theorem canon870_foundling_is_baptized_when_prior_baptism_remains_unknown
    (b : BaptismalDiscipline) (h : UnknownBaptismByCanon870 b)
    (unknown : b.foundlingBaptismUnknownAfterDiligentInquiry) : b.foundlingBaptized := h unknown

theorem canon871_living_aborted_fetus_is_baptized_as_far_as_possible
    (b : BaptismalDiscipline) (h : LivingAbortedFetusByCanon871 b)
    (alive : b.abortedFetusAlive) : b.baptismAsFarAsPossible := h alive

theorem canon872_sponsor_supports_initiation_and_baptismal_life
    (b : BaptismalDiscipline) (h : SponsorOfficeByCanon872 b)
    (sponsor : b.sponsorAssigned) :
    b.sponsorAidsAdultInitiation /\ b.sponsorPresentsInfantWithParents /\ b.sponsorSupportsChristianLife := h sponsor

theorem canon873_sponsor_count_is_one_or_mixed_pair
    (b : BaptismalDiscipline) (h : SponsorNumberByCanon873 b) :
    b.sponsorCount = 1 /\ (b.sponsorCount = 2 -> b.oneMaleAndOneFemaleSponsor) := h

theorem canon874p1i1_sponsor_is_designated_and_willing
    (b : BaptismalDiscipline) (h : SponsorAppointmentByCanon874p1i1 b) :
    b.sponsorDesignatedByCandidateOrParents /\ b.sponsorSuitableAndIntendsOffice := h

theorem canon874p1i2_sponsor_age_rule_contains_local_exception
    (b : BaptismalDiscipline) (h : SponsorAgeByCanon874p1i2 b) :
    b.sponsorAgeAtLeastSixteen \/ (b.diocesanBishopSetsOtherAge /\ b.otherAgeRequirementMet) \/
      b.pastorAdmitsJustCauseAgeException := h

theorem canon874p1i3_sponsor_is_confirmed_communicated_and_congruent_in_life
    (b : BaptismalDiscipline) (h : SponsorCatholicStatusByCanon874p1i3 b) :
    b.sponsorCatholicConfirmedAndCommunicated /\ b.sponsorLifeConformsToFaithAndOffice := h

theorem canon874p1i4_sponsor_is_not_bound_by_legitimately_imposed_or_declared_penalty
    (b : BaptismalDiscipline) (h : SponsorPenaltyAndParentBarByCanon874p1i4 b) :
    Not b.sponsorHasLegitimatelyImposedOrDeclaredPenalty := h

theorem canon874p1i5_candidate_parent_cannot_be_sponsor
    (b : BaptismalDiscipline) (h : SponsorParentBarByCanon874p1i5 b) :
    Not b.sponsorIsCandidateMotherOrFather := h

theorem canon874p1_sponsor_qualifications_are_conjunctive_and_distinct
    (b : BaptismalDiscipline) (h : SponsorQualificationByCanon874p1 b) :
    SponsorAppointmentByCanon874p1i1 b /\ SponsorAgeByCanon874p1i2 b /\
    SponsorCatholicStatusByCanon874p1i3 b /\ SponsorPenaltyAndParentBarByCanon874p1i4 b /\
    SponsorParentBarByCanon874p1i5 b := h

theorem canon874p2_non_catholic_baptized_person_is_witness_only_with_catholic_sponsor
    (b : BaptismalDiscipline) (h : NonCatholicSponsorWitnessByCanon874p2 b)
    (nonCatholic : b.nonCatholicSponsor) : b.nonCatholicSponsorAccompaniesCatholicSponsorAsWitness := h nonCatholic

theorem canon875_baptismal_witness_supports_proof_without_sponsor
    (b : BaptismalDiscipline) (h : BaptismProofByCanon875 b) : b.baptismalWitnessPresentWhenNoSponsor := h

theorem canon876_nonprejudicial_reliable_witness_or_adult_oath_can_prove_baptism
    (b : BaptismalDiscipline) (h : BaptismEvidenceByCanon876 b) : b.nonprejudicialReliableWitnessOrAdultOath := h

theorem canon877p1_baptism_register_records_identity_ministry_and_place_time
    (b : BaptismalDiscipline) (h : BaptismRegisterByCanon877p1 b) :
    b.recordContainsMinisterParentsSponsorsAndWitnesses /\ b.recordContainsPlaceDateAndBirthDetails := h

theorem canon877p3_adoption_record_observes_civil_and_conference_norms
    (b : BaptismalDiscipline) (h : AdoptionRecordByCanon877p3 b) :
    b.adoptionActRecordedAccordingToCivilAndConferenceNorms /\
      (b.childIsAdopted -> (b.adoptiveParentsRecorded /\
        (b.civilRegionRecordsNaturalParents -> b.naturalParentsRecordedWhenCivilNormRequires))) := h

theorem canon878_outside_baptism_minister_notifies_parish_for_registration
    (b : BaptismalDiscipline) (h : OutsideMinisterNotificationByCanon878 b) :
    (b.baptismMinisterIsNeitherPastorNorPresent -> b.nonpastoralMinisterNotifiesParishPastor) /\
      b.baptismEnteredInParishRegister := h

/-! Confirmation discipline is modeled apart from sacramental validity. The
validity-bearing propositions in cc.879, 880 §1, 882, and 889 §1 remain
unmapped pending the qualified review required by the repository rules. -/
structure ConfirmationDiscipline where
  confirmationImprintsCharacter : Prop
  baptizedContinueChristianInitiation : Prop
  confirmationGivesSpiritGift : Prop
  confirmationBindsMorePerfectlyToChurch : Prop
  confirmationStrengthensAndObligesWitness : Prop
  confirmationSpreadsAndDefendsFaith : Prop
  chrismConsecratedByBishop : Prop
  confirmationMinisterIsBishop : Prop
  presbyterHasFacultyByLawOrCompetentGrant : Prop
  authorityEquivalentToDiocesanBishopWithinJurisdiction : Prop
  presbyterBaptizesAdultByOfficeOrBishopMandate : Prop
  presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate : Prop
  pastorConfirmsPersonInDangerOfDeath : Prop
  anyPresbyterConfirmsPersonInDangerOfDeath : Prop
  ministerHasTerritorialOrPersonalFaculty : Prop
  confirmationCelebratedInChurchWithinMass : Prop
  justAndReasonableCauseForOtherPlaceOrTime : Prop
  otherPlaceIsDignified : Prop
  diocesanBishopPersonallyOrThroughOtherBishopProvides : Prop
  necessityAllowsDelegationToPresbyter : Prop
  graveCauseAllowsCaseSpecificDelegation : Prop
  delegatedPresbyterIsSuitable : Prop
  diocesanBishopOwesProvisionForSubjects : Prop
  facultiedPresbyterUsesFacultyForBeneficiaries : Prop
  ownDioceseNonSubjectHasNoExpressOrdinaryProhibition : Prop
  bishopAdministersConfirmationOutsideOwnDiocese : Prop
  recipientIsBishopsOwnSubject : Prop
  outsideDioceseHasPresumedOrExpressLicense : Prop
  designatedTerritory : Prop
  nonSubjectInDesignatedTerritoryHasNoProhibition : Prop
  exemptPlaceWithinTerritory : Prop
  candidateBaptized : Prop
  candidateNotPreviouslyConfirmed : Prop
  candidateOfReason : Prop
  candidateProperlyInstructed : Prop
  candidateProperlyDisposed : Prop
  candidateRenewsBaptismalPromises : Prop
  dangerOfDeath : Prop
  candidateReceivesTimelyFormation : Prop
  conferenceSetsDifferentAge : Prop
  conferenceAgeRequirementMet : Prop
  candidateAtAgeOfDiscretion : Prop
  ministerJudgesEarlierAgePrudent : Prop
  sponsorPresentWhenPossible : Prop
  sponsorFulfillsWitnessAndSupportRole : Prop
  sponsorsConformToCanon874 : Prop
  baptismalSponsorPreferred : Prop
  confirmationProvedUnderCanon876 : Prop
  recordContainsMinisterParentsSponsors : Prop
  recordContainsPlaceAndDate : Prop
  recordEnteredInCurialOrPrescribedRegister : Prop
  baptismPlaceParishNotifiedForRegisterAnnotation : Prop
  absentPastorNotifiedPromptly : Prop
  confirmationUnctionOnForehead : Prop
  confirmationUsesHandImposition : Prop
  confirmationUsesApprovedLiturgicalWords : Prop

def ConfirmationChrismRule (c : ConfirmationDiscipline) : Prop :=
  c.chrismConsecratedByBishop

def ConfirmationNatureByCanon879 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationImprintsCharacter /\ c.baptizedContinueChristianInitiation /\
    c.confirmationGivesSpiritGift /\ c.confirmationBindsMorePerfectlyToChurch /\
    c.confirmationStrengthensAndObligesWitness /\ c.confirmationSpreadsAndDefendsFaith

def ConfirmationChrismAndFormByCanon880p1 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationUnctionOnForehead /\ c.confirmationUsesHandImposition /\
    c.confirmationUsesApprovedLiturgicalWords

def ConfirmationCelebrationRule (c : ConfirmationDiscipline) : Prop :=
  c.confirmationCelebratedInChurchWithinMass \/
    (c.justAndReasonableCauseForOtherPlaceOrTime /\ c.otherPlaceIsDignified)

def ConfirmationMinisterByCanon882 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationMinisterIsBishop \/ c.presbyterHasFacultyByLawOrCompetentGrant

def ConfirmationProvisionByCanon884p1 (c : ConfirmationDiscipline) : Prop :=
  c.diocesanBishopPersonallyOrThroughOtherBishopProvides \/
    c.necessityAllowsDelegationToPresbyter

def ConfirmationDelegationByCanon884p2 (c : ConfirmationDiscipline) : Prop :=
  c.graveCauseAllowsCaseSpecificDelegation /\ c.delegatedPresbyterIsSuitable

def BishopConfirmationDutyByCanon885p1 (c : ConfirmationDiscipline) : Prop :=
  c.diocesanBishopOwesProvisionForSubjects

def PresbyterConfirmationDutyByCanon885p2 (c : ConfirmationDiscipline) : Prop :=
  c.facultiedPresbyterUsesFacultyForBeneficiaries

def DiocesanEquivalentAuthorityByCanon883maini1 (c : ConfirmationDiscipline) : Prop :=
  c.authorityEquivalentToDiocesanBishopWithinJurisdiction

def AdultInitiationFacultyByCanon883maini2 (c : ConfirmationDiscipline) : Prop :=
  c.presbyterBaptizesAdultByOfficeOrBishopMandate \/
    c.presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate

def DangerConfirmationFacultyByCanon883maini3 (c : ConfirmationDiscipline) : Prop :=
  c.pastorConfirmsPersonInDangerOfDeath \/ c.anyPresbyterConfirmsPersonInDangerOfDeath

def ConfirmationFacultiesByCanon883 (c : ConfirmationDiscipline) : Prop :=
  DiocesanEquivalentAuthorityByCanon883maini1 c \/
  AdultInitiationFacultyByCanon883maini2 c \/
  DangerConfirmationFacultyByCanon883maini3 c

def WithinDioceseConfirmationByCanon886p1 (c : ConfirmationDiscipline) : Prop :=
  c.ownDioceseNonSubjectHasNoExpressOrdinaryProhibition

def OutsideDioceseConfirmationByCanon886p2 (c : ConfirmationDiscipline) : Prop :=
  c.bishopAdministersConfirmationOutsideOwnDiocese ->
    (c.recipientIsBishopsOwnSubject \/ c.outsideDioceseHasPresumedOrExpressLicense)

def PresbyterTerritorialLiceityByCanon887 (c : ConfirmationDiscipline) : Prop :=
  c.designatedTerritory /\ c.nonSubjectInDesignatedTerritoryHasNoProhibition

def ExemptPlaceConfirmationByCanon888 (c : ConfirmationDiscipline) : Prop :=
  c.designatedTerritory /\ c.exemptPlaceWithinTerritory

def ConfirmationRecipientLiceityByCanon889p2 (c : ConfirmationDiscipline) : Prop :=
  (c.candidateOfReason ->
    (c.candidateProperlyInstructed /\ c.candidateProperlyDisposed /\
      c.candidateRenewsBaptismalPromises)) \/ c.dangerOfDeath

def ConfirmationCapacityByCanon889p1 (c : ConfirmationDiscipline) : Prop :=
  c.candidateBaptized /\ c.candidateNotPreviouslyConfirmed

def TimelyConfirmationDutyByCanon890 (c : ConfirmationDiscipline) : Prop :=
  c.candidateReceivesTimelyFormation

def ConfirmationAgeRuleByCanon891 (c : ConfirmationDiscipline) : Prop :=
  (c.conferenceSetsDifferentAge -> c.conferenceAgeRequirementMet) \/
    (Not c.conferenceSetsDifferentAge /\
    (c.candidateAtAgeOfDiscretion \/ c.dangerOfDeath \/ c.ministerJudgesEarlierAgePrudent))

def ConfirmationSponsorByCanon892 (c : ConfirmationDiscipline) : Prop :=
  (c.sponsorPresentWhenPossible -> c.sponsorFulfillsWitnessAndSupportRole)

def ConfirmationSponsorEligibilityByCanon893p1 (c : ConfirmationDiscipline) : Prop :=
  c.sponsorsConformToCanon874

def BaptismalSponsorPreferenceByCanon893p2 (c : ConfirmationDiscipline) : Prop :=
  c.baptismalSponsorPreferred

def ConfirmationProofByCanon894 (c : ConfirmationDiscipline) : Prop :=
  c.confirmationProvedUnderCanon876

def ConfirmationRegisterByCanon895 (c : ConfirmationDiscipline) : Prop :=
  c.recordContainsMinisterParentsSponsors /\ c.recordContainsPlaceAndDate /\
    c.recordEnteredInCurialOrPrescribedRegister /\
    c.baptismPlaceParishNotifiedForRegisterAnnotation

def ConfirmationNoticeByCanon896 (c : ConfirmationDiscipline) : Prop :=
  c.absentPastorNotifiedPromptly

theorem canon880p2_confirmation_uses_bishop_consecrated_chrism
    (c : ConfirmationDiscipline) (h : ConfirmationChrismRule c) :
    c.chrismConsecratedByBishop := h

theorem canon881_confirmation_norm_is_default_or_reasoned_exception
    (c : ConfirmationDiscipline) (h : ConfirmationCelebrationRule c) :
    c.confirmationCelebratedInChurchWithinMass \/
      (c.justAndReasonableCauseForOtherPlaceOrTime /\ c.otherPlaceIsDignified) := h

theorem canon884p1_bishop_provides_or_necessity_delegates
    (c : ConfirmationDiscipline) (h : ConfirmationProvisionByCanon884p1 c) :
    c.diocesanBishopPersonallyOrThroughOtherBishopProvides \/
      c.necessityAllowsDelegationToPresbyter := h

theorem canon884p2_case_delegation_requires_grave_cause_and_suitable_presbyter
    (c : ConfirmationDiscipline) (h : ConfirmationDelegationByCanon884p2 c) :
    c.graveCauseAllowsCaseSpecificDelegation /\ c.delegatedPresbyterIsSuitable := h

theorem canon885p1_diocesan_bishop_provides_for_subjects
    (c : ConfirmationDiscipline) (h : BishopConfirmationDutyByCanon885p1 c) :
    c.diocesanBishopOwesProvisionForSubjects := h

theorem canon885p2_facultied_presbyter_uses_faculty_for_beneficiaries
    (c : ConfirmationDiscipline) (h : PresbyterConfirmationDutyByCanon885p2 c) :
    c.facultiedPresbyterUsesFacultyForBeneficiaries := h

theorem canon886p1_bishop_in_own_diocese_requires_no_express_prohibition
    (c : ConfirmationDiscipline) (h : WithinDioceseConfirmationByCanon886p1 c) :
    c.ownDioceseNonSubjectHasNoExpressOrdinaryProhibition := h

theorem canon886p2_bishop_outside_diocese_obtains_license
    (c : ConfirmationDiscipline) (h : OutsideDioceseConfirmationByCanon886p2 c)
    (outside : c.bishopAdministersConfirmationOutsideOwnDiocese) :
    c.recipientIsBishopsOwnSubject \/ c.outsideDioceseHasPresumedOrExpressLicense := h outside

theorem canon883_faculties_are_distinct_jurisdictional_routes
    (c : ConfirmationDiscipline) (h : ConfirmationFacultiesByCanon883 c) :
    DiocesanEquivalentAuthorityByCanon883maini1 c \/
    AdultInitiationFacultyByCanon883maini2 c \/
    DangerConfirmationFacultyByCanon883maini3 c := h

theorem canon883maini1_equivalent_authority_has_jurisdictional_boundary
    (c : ConfirmationDiscipline) (h : DiocesanEquivalentAuthorityByCanon883maini1 c) :
    c.authorityEquivalentToDiocesanBishopWithinJurisdiction := h

theorem canon883maini2_adult_initiation_office_or_mandate_route
    (c : ConfirmationDiscipline)
    (h : AdultInitiationFacultyByCanon883maini2 c) :
    c.presbyterBaptizesAdultByOfficeOrBishopMandate \/
      c.presbyterAdmitsBaptizedAdultToFullCommunionByOfficeOrMandate := h

theorem canon883maini3_danger_of_death_minister_routes
    (c : ConfirmationDiscipline)
    (h : DangerConfirmationFacultyByCanon883maini3 c) :
    c.pastorConfirmsPersonInDangerOfDeath \/ c.anyPresbyterConfirmsPersonInDangerOfDeath := h

theorem canon887_facultied_presbyter_acts_within_designated_territory
    (c : ConfirmationDiscipline) (h : PresbyterTerritorialLiceityByCanon887 c) :
    c.designatedTerritory /\ c.nonSubjectInDesignatedTerritoryHasNoProhibition := h

theorem canon888_exemption_does_not_remove_within_territory_faculty
    (c : ConfirmationDiscipline) (h : ExemptPlaceConfirmationByCanon888 c) :
    c.designatedTerritory /\ c.exemptPlaceWithinTerritory := h

theorem canon889p2_recipient_formation_or_danger_exception
    (c : ConfirmationDiscipline) (h : ConfirmationRecipientLiceityByCanon889p2 c) :
    (c.candidateOfReason ->
      (c.candidateProperlyInstructed /\ c.candidateProperlyDisposed /\
        c.candidateRenewsBaptismalPromises)) \/ c.dangerOfDeath := h

theorem canon890_faithful_receive_confirmation_timely
    (c : ConfirmationDiscipline) (h : TimelyConfirmationDutyByCanon890 c) :
    c.candidateReceivesTimelyFormation := h

theorem canon891_confirmation_age_tracks_conference_rule_or_default
    (c : ConfirmationDiscipline) (h : ConfirmationAgeRuleByCanon891 c) :
    (c.conferenceSetsDifferentAge -> c.conferenceAgeRequirementMet) \/
      (Not c.conferenceSetsDifferentAge /\
        (c.candidateAtAgeOfDiscretion \/ c.dangerOfDeath \/ c.ministerJudgesEarlierAgePrudent)) := h

theorem canon892_confirmation_sponsor_witnesses_and_supports_when_possible
    (c : ConfirmationDiscipline) (h : ConfirmationSponsorByCanon892 c) :
    c.sponsorPresentWhenPossible -> c.sponsorFulfillsWitnessAndSupportRole := h

theorem canon893p1_confirmation_sponsor_uses_baptismal_qualifications
    (c : ConfirmationDiscipline) (h : ConfirmationSponsorEligibilityByCanon893p1 c) :
    c.sponsorsConformToCanon874 := h

theorem canon893p2_baptismal_sponsor_is_preferred
    (c : ConfirmationDiscipline) (h : BaptismalSponsorPreferenceByCanon893p2 c) :
    c.baptismalSponsorPreferred := h

theorem canon894_confirmation_proof_uses_baptismal_evidence_rule
    (c : ConfirmationDiscipline) (h : ConfirmationProofByCanon894 c) :
    c.confirmationProvedUnderCanon876 := h

theorem canon895_register_and_baptism_parish_notice_cover_all_stated_records
    (c : ConfirmationDiscipline) (h : ConfirmationRegisterByCanon895 c) :
    c.recordContainsMinisterParentsSponsors /\ c.recordContainsPlaceAndDate /\
      c.recordEnteredInCurialOrPrescribedRegister /\
      c.baptismPlaceParishNotifiedForRegisterAnnotation := h

theorem canon896_confirmation_notice_reaches_absent_pastor
    (c : ConfirmationDiscipline) (h : ConfirmationNoticeByCanon896 c) :
    c.absentPastorNotifiedPromptly := h

end CanonLaw.Stage4.BaptismAndConfirmation
