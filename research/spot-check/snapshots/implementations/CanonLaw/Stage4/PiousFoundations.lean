import CanonLaw.Stage4.Alienation

/-! Cc.1299-1310: pious dispositions, fiduciary receipt, foundations,
obligations, and distinct archived/2022 amendment tracks. A model marked
2022 is not thereby certified as governing a particular case. -/
namespace CanonLaw.Stage4.PiousFoundations

open CanonLaw.Ontology
open CanonLaw.Stage4.TemporalGoods

inductive DispositionMoment where
  | interVivos
  | mortisCausa
  deriving DecidableEq, Repr

structure PiousDisposition where
  donor : JuridicPersonId
  asset : Asset
  donorCanFreelyDispose : Prop
  moment : DispositionMoment
  piousCause : Prop
  civilFormalitiesObserved : Prop
  heirsInformedOfDutyIfFormalitiesOmitted : Prop

def PermittedByCanon1299p1 (d : PiousDisposition) : Prop :=
  d.donorCanFreelyDispose /\ d.piousCause

theorem pious_disposition_requires_capacity_and_purpose
    (d : PiousDisposition) (permitted : PermittedByCanon1299p1 d) :
    d.donorCanFreelyDispose /\ d.piousCause := permitted

def HeirNoticeByCanon1299p2 (d : PiousDisposition) : Prop :=
  d.moment = .mortisCausa /\
    (¬ d.civilFormalitiesObserved -> d.heirsInformedOfDutyIfFormalitiesOmitted)

structure AcceptedPiousDisposition where
  disposition : PiousDisposition
  lawfullyAccepted : Prop
  founderIntention : PurposeId
  actualApplication : PurposeId
  requiredAdministrationMethodObserved : Prop

def FulfilledByCanon1300 (d : AcceptedPiousDisposition) : Prop :=
  d.lawfullyAccepted /\ d.actualApplication = d.founderIntention /\
    d.requiredAdministrationMethodObserved

theorem accepted_disposition_must_follow_founder_purpose
    (d : AcceptedPiousDisposition) (fulfilled : FulfilledByCanon1300 d) :
    d.actualApplication = d.founderIntention := fulfilled.2.1

theorem wrong_application_fails_canon1300_model
    (d : AcceptedPiousDisposition)
    (wrong : d.actualApplication ≠ d.founderIntention) :
    ¬ FulfilledByCanon1300 d := by
  intro fulfilled
  exact wrong fulfilled.2.1

structure PiousExecutorCase where
  ordinary : JuridicPersonId
  allOtherExecutorsAccountedAfterService : Prop
  ordinarySupervisesExecution : Prop
  ordinaryCanVisit : Prop
  contraryLastWillClause : Prop
  contraryClauseApplied : Prop

def OversightByCanon1301 (c : PiousExecutorCase) : Prop :=
  c.allOtherExecutorsAccountedAfterService /\
    c.ordinarySupervisesExecution /\ c.ordinaryCanVisit /\
    (c.contraryLastWillClause -> ¬ c.contraryClauseApplied)

theorem contrary_clause_cannot_remove_ordinary_oversight
    (c : PiousExecutorCase) (rule : OversightByCanon1301 c)
    (contrary : c.contraryLastWillClause) : ¬ c.contraryClauseApplied :=
  rule.2.2.2 contrary

structure FiduciaryPiousGoods where
  asset : Asset
  receivedInFiduciaryCapacity : Prop
  ordinaryInformed : Prop
  goodsAndLoadsDisclosed : Prop
  donorExpresslyProhibitedDisclosure : Prop
  fiduciaryAcceptedDespiteProhibition : Prop
  goodsSafelySecured : Prop
  piousIntentionExecuted : Prop

def FiduciaryDutiesByCanon1302 (f : FiduciaryPiousGoods) : Prop :=
  (f.receivedInFiduciaryCapacity ->
    (f.donorExpresslyProhibitedDisclosure -> ¬ f.fiduciaryAcceptedDespiteProhibition) /\
    (¬ f.donorExpresslyProhibitedDisclosure ->
      f.ordinaryInformed /\ f.goodsAndLoadsDisclosed)) /\
  (f.receivedInFiduciaryCapacity -> f.goodsSafelySecured /\ f.piousIntentionExecuted)

structure FiduciaryOrdinarySelection where
  entrustedToReligiousOrApostolicLifeMember : Prop
  goodsAssignedToPlaceResidentsOrPiousCauses : Prop
  goodsAssignmentDecision : Decidable goodsAssignedToPlaceResidentsOrPiousCauses
  localOrdinary : JuridicPersonId
  pontificalClericalInstituteOrSociety : Prop
  pontificalInstituteDecision : Decidable pontificalClericalInstituteOrSociety
  majorSuperior : JuridicPersonId
  memberOwnOrdinary : JuridicPersonId
  selectedOrdinary : JuridicPersonId

def OrdinaryForFiduciaryGoodsByCanon1302p3
    (c : FiduciaryOrdinarySelection) : Prop :=
  by
    letI : Decidable c.goodsAssignedToPlaceResidentsOrPiousCauses := c.goodsAssignmentDecision
    letI : Decidable c.pontificalClericalInstituteOrSociety := c.pontificalInstituteDecision
    exact c.entrustedToReligiousOrApostolicLifeMember ->
      if c.goodsAssignedToPlaceResidentsOrPiousCauses then
        c.selectedOrdinary = c.localOrdinary
      else if c.pontificalClericalInstituteOrSociety then
        c.selectedOrdinary = c.majorSuperior
      else
        c.selectedOrdinary = c.memberOwnOrdinary

inductive FoundationKind where
  | autonomous (goodsDedicated : Prop) (erectedAsJuridicPerson : Prop)
  | nonAutonomous (goodsAssignedToPublicJuridicPerson : Prop)
      (longTermRecurringObligation : Prop)

def FoundationExists (kind : FoundationKind) : Prop :=
  match kind with
  | .autonomous dedicated erected => dedicated /\ erected
  | .nonAutonomous assigned recurring => assigned /\ recurring

structure FoundationAcceptance where
  ordinaryWrittenLicense : Prop
  juridicPersonCanCarryNewBurden : Prop
  juridicPersonCanCarryExistingBurden : Prop
  incomeSufficientForObligations : Prop
  localCustomConsidered : Prop
  particularLawConditionsMet : Prop

def ValidAcceptanceByCanon1304 (f : FoundationAcceptance) : Prop :=
  f.ordinaryWrittenLicense /\ f.juridicPersonCanCarryNewBurden /\
    f.juridicPersonCanCarryExistingBurden /\ f.incomeSufficientForObligations /\
    f.localCustomConsidered /\ f.particularLawConditionsMet

theorem underfunded_foundation_must_not_be_accepted_under_modeled_gate
    (f : FoundationAcceptance) (incomeShortfall : ¬ f.incomeSufficientForObligations) :
    ¬ ValidAcceptanceByCanon1304 f := by
  intro accepted
  exact incomeShortfall accepted.2.2.2.1

structure FoundationDepositAndInvestment where
  assetsPlacedInSafeLocationApprovedByOrdinary : Prop
  investedPrudentlyAndUsefully : Prop
  ordinaryConsultedInterestedPersons : Prop
  financeCouncilConsulted : Prop
  foundationBenefit : Prop
  obligationIndividuallyIdentified : Prop

def CompliesWithCanon1305 (f : FoundationDepositAndInvestment) : Prop :=
  f.assetsPlacedInSafeLocationApprovedByOrdinary /\
    f.investedPrudentlyAndUsefully /\ f.ordinaryConsultedInterestedPersons /\
    f.financeCouncilConsulted /\ f.foundationBenefit /\
    f.obligationIndividuallyIdentified

structure FoundationRecords where
  foundationWritten : Prop
  curialCopySecured : Prop
  juridicPersonCopySecured : Prop
  obligationsPubliclyPosted : Prop
  obligationAndFulfilmentBookKept : Prop

def FoundationRecordDuties (r : FoundationRecords) : Prop :=
  r.foundationWritten /\ r.curialCopySecured /\ r.juridicPersonCopySecured /\
    r.obligationsPubliclyPosted /\ r.obligationAndFulfilmentBookKept

structure NonAutonomousFoundationEnd where
  juridicPersonSubjectToDiocesanBishop : Prop
  longTermHasEnded : Prop
  founderExpresslyDirectedDifferentDisposition : Prop
  assignedToClergySupportInstitution : Prop
  assignedToReceivingJuridicPerson : Prop

def AllocationAtEndByCanon1303p2 (f : NonAutonomousFoundationEnd) : Prop :=
  f.longTermHasEnded ->
    (f.founderExpresslyDirectedDifferentDisposition -> f.assignedToReceivingJuridicPerson) /\
    (¬ f.founderExpresslyDirectedDifferentDisposition ->
      (f.juridicPersonSubjectToDiocesanBishop -> f.assignedToClergySupportInstitution) /\
      (¬ f.juridicPersonSubjectToDiocesanBishop -> f.assignedToReceivingJuridicPerson))

def FurtherFoundationConditionsByCanon1304p2
    (particularLawConditions : Prop) : Prop := particularLawConditions

inductive Canon1310Version where
  | archivedPage
  | competentias2022
  deriving DecidableEq, Repr

structure PiousWillModification where
  version : Canon1310Version
  justAndNecessaryCause : Prop
  expressFounderDelegationToOrdinary : Prop
  ordinaryIsCompetent : Prop
  impossibleWithoutAdministratorFault : Prop
  revenueReducedOrOtherCause : Prop
  interestedPersonsHeard : Prop
  financeCouncilHeard : Prop
  founderIntentPreservedAsFarAsPossible : Prop
  massObligation : Prop
  apostolicSeeRecourse : Prop

def CanOrdinaryModifyCanon1310 (c : PiousWillModification) : Prop :=
  match c.version with
  | .archivedPage =>
      (c.justAndNecessaryCause /\ c.expressFounderDelegationToOrdinary) \/
      (c.impossibleWithoutAdministratorFault /\
        (c.revenueReducedOrOtherCause) /\ c.interestedPersonsHeard /\
        c.financeCouncilHeard /\ c.founderIntentPreservedAsFarAsPossible /\
        ¬ c.massObligation)
  | .competentias2022 =>
      c.justAndNecessaryCause /\ c.ordinaryIsCompetent /\
      c.interestedPersonsHeard /\ c.financeCouncilHeard /\
      c.founderIntentPreservedAsFarAsPossible

def RecourseRequiredByCanon1310 (c : PiousWillModification)
    (otherwiseAuthorized : Prop) : Prop :=
  otherwiseAuthorized -> c.apostolicSeeRecourse

structure MassObligationTransfer where
  authorityHasCanon1308Powers : Prop
  suitableCause : Prop
  destinationDaysChanged : Prop
  destinationChurchChanged : Prop
  destinationAltarChanged : Prop

def TransferMassObligationsByCanon1309 (t : MassObligationTransfer) : Prop :=
  t.authorityHasCanon1308Powers /\ t.suitableCause /\
    (t.destinationDaysChanged \/ t.destinationChurchChanged \/ t.destinationAltarChanged)

theorem canon1309_transfer_needs_suitable_cause
    (t : MassObligationTransfer) (transfer : TransferMassObligationsByCanon1309 t) :
    t.suitableCause := transfer.2.1

theorem archived_first_route_requires_express_founder_delegation
    (c : PiousWillModification)
    (route : c.justAndNecessaryCause /\ c.expressFounderDelegationToOrdinary) :
    c.expressFounderDelegationToOrdinary := route.2

def amendedPiousWillNoDelegation : PiousWillModification where
  version := .competentias2022
  justAndNecessaryCause := True
  expressFounderDelegationToOrdinary := False
  ordinaryIsCompetent := True
  impossibleWithoutAdministratorFault := False
  revenueReducedOrOtherCause := False
  interestedPersonsHeard := True
  financeCouncilHeard := True
  founderIntentPreservedAsFarAsPossible := True
  massObligation := False
  apostolicSeeRecourse := False

theorem amended_rule_can_apply_without_archived_express_delegation :
    CanOrdinaryModifyCanon1310 amendedPiousWillNoDelegation /\
      ¬ amendedPiousWillNoDelegation.expressFounderDelegationToOrdinary := by
  simp [CanOrdinaryModifyCanon1310, amendedPiousWillNoDelegation]

/-! C.1308 changes remain attached to the registered amendment witness. We
encode the version identity in the rule input so archived and replacement
conditions cannot be silently combined. -/
inductive Canon1308Version where
  | archivedPage
  | competentias2022
  deriving DecidableEq, Repr

structure MassObligationReduction where
  version : Canon1308Version
  justAndNecessaryCause : Prop
  apostolicSee : Prop
  expressFounderProvisionForOrdinary : Prop
  ordinary : Prop
  diocesanBishop : Prop
  religiousClericalPontificalInstituteModerator : Prop
  clericalInstituteOrSocietySupremeModerator : Prop
  religiousClericalPontificalInstitute : Prop
  independentMassLegacy : Prop
  selfStandingMassLegacy : Prop
  foundedByAnyMeans : Prop
  independentlyFoundedLegacy : Prop
  revenueDecreased : Prop
  causeContinues : Prop
  reductionLimitedToCurrentDiocesanOffering : Prop
  noEffectivelyCompellablePersonCanIncreaseOffering : Prop
  ecclesiasticalInstituteRevenueInsufficient : Prop
  institutionPurposePursued : Prop
  supremeModerator : Prop

def Canon1308AuthorityAndCause (c : MassObligationReduction) : Prop :=
  match c.version with
  | .archivedPage => c.justAndNecessaryCause /\ c.apostolicSee
  | .competentias2022 => c.justAndNecessaryCause /\
      (c.diocesanBishop \/ c.clericalInstituteOrSocietySupremeModerator)

def bishopMassReductionCase (version : Canon1308Version) : MassObligationReduction where
  version := version
  justAndNecessaryCause := True
  apostolicSee := False
  expressFounderProvisionForOrdinary := False
  ordinary := False
  diocesanBishop := True
  religiousClericalPontificalInstituteModerator := False
  clericalInstituteOrSocietySupremeModerator := False
  religiousClericalPontificalInstitute := False
  independentMassLegacy := False
  selfStandingMassLegacy := False
  foundedByAnyMeans := False
  independentlyFoundedLegacy := False
  revenueDecreased := False
  causeContinues := False
  reductionLimitedToCurrentDiocesanOffering := False
  noEffectivelyCompellablePersonCanIncreaseOffering := False
  ecclesiasticalInstituteRevenueInsufficient := False
  institutionPurposePursued := False
  supremeModerator := False

theorem bishop_route_changes_between_archived_and_2022_witnesses :
    Canon1308AuthorityAndCause (bishopMassReductionCase .competentias2022) /\
      ¬ Canon1308AuthorityAndCause (bishopMassReductionCase .archivedPage) := by
  simp [Canon1308AuthorityAndCause, bishopMassReductionCase]

def ArchivedCanon1308p2Route (c : MassObligationReduction) : Prop :=
  c.version = .archivedPage /\ c.expressFounderProvisionForOrdinary /\
    c.ordinary /\ c.revenueDecreased

def ArchivedCanon1308p3Conditions (c : MassObligationReduction) : Prop :=
  c.revenueDecreased /\ c.causeContinues /\ c.selfStandingMassLegacy /\
    c.foundedByAnyMeans /\ c.reductionLimitedToCurrentDiocesanOffering /\
    c.noEffectivelyCompellablePersonCanIncreaseOffering

def ArchivedCanon1308p3Route (c : MassObligationReduction) : Prop :=
  c.version = .archivedPage /\ c.diocesanBishop /\ ArchivedCanon1308p3Conditions c

def ArchivedCanon1308p4Conditions (c : MassObligationReduction) : Prop :=
  c.ecclesiasticalInstituteRevenueInsufficient /\ c.institutionPurposePursued

def ArchivedCanon1308p4Route (c : MassObligationReduction) : Prop :=
  c.version = .archivedPage /\ c.diocesanBishop /\ ArchivedCanon1308p4Conditions c

def ArchivedCanon1308p5Route (c : MassObligationReduction) : Prop :=
  c.version = .archivedPage /\ c.religiousClericalPontificalInstituteModerator /\
    c.religiousClericalPontificalInstitute /\
    (ArchivedCanon1308p3Conditions c \/ ArchivedCanon1308p4Conditions c)

def AmendedCanon1308p2Conditions (c : MassObligationReduction) : Prop :=
  c.independentlyFoundedLegacy /\ c.revenueDecreased /\ c.causeContinues /\
    c.reductionLimitedToCurrentDiocesanOffering /\
    c.noEffectivelyCompellablePersonCanIncreaseOffering

def AmendedCanon1308p2Route (c : MassObligationReduction) : Prop :=
  c.version = .competentias2022 /\ c.diocesanBishop /\ AmendedCanon1308p2Conditions c

def AmendedCanon1308p3Conditions (c : MassObligationReduction) : Prop :=
  c.ecclesiasticalInstituteRevenueInsufficient /\ c.institutionPurposePursued

def AmendedCanon1308p3Route (c : MassObligationReduction) : Prop :=
  c.version = .competentias2022 /\ c.diocesanBishop /\ AmendedCanon1308p3Conditions c

def AmendedCanon1308p4Route (c : MassObligationReduction) : Prop :=
  c.version = .competentias2022 /\ c.clericalInstituteOrSocietySupremeModerator /\
    (AmendedCanon1308p2Conditions c \/ AmendedCanon1308p3Conditions c)

theorem amended_independent_legacy_route_keeps_revenue_duration_and_compulsion_conditions
    (c : MassObligationReduction) (route : AmendedCanon1308p2Route c) :
    c.revenueDecreased /\ c.causeContinues /\
      c.reductionLimitedToCurrentDiocesanOffering /\
      c.noEffectivelyCompellablePersonCanIncreaseOffering := by
  exact And.intro route.2.2.2.1 (And.intro route.2.2.2.2.1 (And.intro route.2.2.2.2.2.1 route.2.2.2.2.2.2))

end CanonLaw.Stage4.PiousFoundations
