import CanonLaw.Stage4.JuridicPatrimony
import CanonLaw.Stage4.AdministrativeActs

/-! Book V foundations using shared juridic-person and event identities.
These structures model one asset and one legally classified transaction. They
do not supply civil law, regional thresholds, statutory authority, or facts. -/
namespace CanonLaw.Stage4.TemporalGoods

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons
open CanonLaw.Stage4.JuridicPatrimony

structure Asset where
  id : AssetId
  deriving Repr, DecidableEq

structure OwnershipModel where
  ownerAt : AssetId → Instant → Option JuridicPersonId

structure TransferEvent where
  event : EventId
  asset : Asset
  fromPerson : JuridicPersonId
  toPerson : JuridicPersonId
  instant : Instant
  ownership : OwnershipModel
  transferOccurred : Prop
  actualOwner : ownership.ownerAt asset.id instant = some fromPerson
  valueInLocalCurrencyUnits : Nat
  stablePatrimony : Prop
  publicJuridicPerson : Prop
  civilLawRequirements : Prop
  applicableParticularLawRequirements : Prop

/-- c.1291's threshold and competence rules remain explicit input parameters.
The threshold is only meaningful for a stable-patrimony asset of a public
juridic person. -/
structure AlienationAuthority where
  thresholdExceeded : TransferEvent → Prop
  competentAuthorization : TransferEvent → Prop
  c1292Consents : TransferEvent → Prop
  c1292HolySeePermission : TransferEvent → Prop
  c1293CauseAndValuation : TransferEvent → Prop
  c1294PriceAndDisposition : TransferEvent → Prop

def RequiresCanon1291Authorization (t : TransferEvent)
    (a : AlienationAuthority) : Prop :=
  t.publicJuridicPerson ∧ t.stablePatrimony ∧ a.thresholdExceeded t

/-- A transfer's local Book V gates. Satisfaction of gates is not inferred
from an actor's assertion that they had authority. -/
def TransferMeetsSuppliedBookVGates (t : TransferEvent)
    (a : AlienationAuthority) : Prop :=
  t.transferOccurred ∧
  (RequiresCanon1291Authorization t a → a.competentAuthorization t) ∧
  (t.publicJuridicPerson ∧ t.stablePatrimony → a.c1292Consents t) ∧
  (a.c1292HolySeePermission t → a.competentAuthorization t) ∧
  t.civilLawRequirements ∧
  t.applicableParticularLawRequirements ∧
  a.c1293CauseAndValuation t ∧
  a.c1294PriceAndDisposition t

theorem required_authorization_is_a_gate
    (t : TransferEvent) (a : AlienationAuthority)
    (gates : TransferMeetsSuppliedBookVGates t a)
    (required : RequiresCanon1291Authorization t a) :
    a.competentAuthorization t := gates.2.1 required

theorem failed_civil_gate_blocks_supplied_gate_satisfaction
    (t : TransferEvent) (a : AlienationAuthority)
    (notSatisfied : ¬ t.civilLawRequirements) :
    ¬ TransferMeetsSuppliedBookVGates t a := by
  intro gates
  rcases gates with ⟨_, _, _, _, civil, _, _, _⟩
  exact notSatisfied civil

inductive EcclesialPurpose where
  | divineWorship
  | clergySupport
  | apostolate
  | charity
  | otherProperPurpose
  deriving DecidableEq, Repr

structure PurposeId where
  key : String
  deriving DecidableEq, Repr

inductive SubjectKind where
  | universalChurch
  | apostolicSee
  | particularChurch
  | publicJuridicPerson
  | privateJuridicPerson
  deriving DecidableEq, Repr

inductive TemporalGoodsOperation where
  | acquire
  | retain
  | administer
  | alienate
  deriving DecidableEq, Repr

structure EcclesialGoodsCapacity where
  actorKind : SubjectKind
  operation : TemporalGoodsOperation
  properEcclesialPurpose : Prop
  accordingToLaw : Prop
  civilPowerIndependent : Prop

def CapacityByCanons1254And1255 (c : EcclesialGoodsCapacity) : Prop :=
  c.properEcclesialPurpose /\ c.accordingToLaw /\ c.civilPowerIndependent

theorem capacity_does_not_follow_without_proper_purpose
    (c : EcclesialGoodsCapacity) (notProper : ¬ c.properEcclesialPurpose) :
    ¬ CapacityByCanons1254And1255 c := by
  intro capacity
  exact notProper capacity.1

theorem canonical_capacity_preserves_legal_mode_condition
    (c : EcclesialGoodsCapacity) (capacity : CapacityByCanons1254And1255 c) :
    c.accordingToLaw := capacity.2.1

structure NecessaryContribution where
  requestedByChurch : Prop
  neededForProperEcclesialPurpose : Prop

def MayDemandByCanon1260 (c : NecessaryContribution) : Prop :=
  c.requestedByChurch /\ c.neededForProperEcclesialPurpose

theorem canon1260_does_not_establish_demand_beyond_proper_need
    (c : NecessaryContribution) (notNeeded : ¬ c.neededForProperEcclesialPurpose) :
    ¬ MayDemandByCanon1260 c := by
  intro demand
  exact notNeeded demand.2

structure DiocesanTaxCase where
  diocesanNeed : Prop
  publicPersonUnderBishopGovernance : Prop
  physicalOrJuridicOtherPerson : Prop
  graveNecessity : Prop
  financeCouncilHeard : Prop
  presbyteralCouncilHeard : Prop
  taxModerate : Prop
  proportionateToIncome : Prop
  particularLawOrCustomGivesSuperiorRights : Prop
  thoseRightsPreserved : Prop

def TaxPermittedByCanon1263 (c : DiocesanTaxCase) : Prop :=
  (c.publicPersonUnderBishopGovernance ->
    c.diocesanNeed /\ c.financeCouncilHeard /\ c.presbyteralCouncilHeard /\
      c.taxModerate /\ c.proportionateToIncome /\ c.thoseRightsPreserved) /\
  (c.physicalOrJuridicOtherPerson ->
    c.graveNecessity /\ c.diocesanNeed /\ c.financeCouncilHeard /\
      c.presbyteralCouncilHeard /\ c.taxModerate /\ c.proportionateToIncome /\
      c.thoseRightsPreserved)

theorem tax_on_other_person_requires_grave_necessity
    (c : DiocesanTaxCase) (other : c.physicalOrJuridicOtherPerson)
    (tax : TaxPermittedByCanon1263 c) : c.graveNecessity := by
  exact (tax.2 other).1

structure FundraisingPermit where
  privateCollector : Prop
  mendicantInstitutePrivilege : Prop
  ownOrdinaryWrittenLicense : Prop
  localOrdinaryWrittenLicense : Prop
  conferenceFundraisingNormsObserved : Prop

def MaySolicitByCanon1265 (p : FundraisingPermit) : Prop :=
  p.mendicantInstitutePrivilege \/
    (¬ p.privateCollector \/
      (p.ownOrdinaryWrittenLicense /\ p.localOrdinaryWrittenLicense))

theorem private_fundraiser_needs_two_written_licenses
    (p : FundraisingPermit) (isPrivate : p.privateCollector)
    (notMendicant : ¬ p.mendicantInstitutePrivilege)
    (maySolicit : MaySolicitByCanon1265 p) :
    p.ownOrdinaryWrittenLicense /\ p.localOrdinaryWrittenLicense := by
  rcases maySolicit with privilege | notPrivate | licenses
  · exact False.elim (notMendicant privilege)
  · exact False.elim (notPrivate isPrivate)
  · exact licenses

def ConferenceFundraisingNormCompliance (p : FundraisingPermit) : Prop :=
  p.conferenceFundraisingNormsObserved

structure HabituallyOpenChurchCollection where
  churchOrOratoryOpenToFaithfulHabitually : Prop
  localOrdinaryOrdersSpecialCollection : Prop
  designatedInitiative : Prop
  proceedsCarefullySentToDiocesanCuria : Prop

def SpecialCollectionByCanon1266 (c : HabituallyOpenChurchCollection) : Prop :=
  c.localOrdinaryOrdersSpecialCollection ->
    (c.churchOrOratoryOpenToFaithfulHabitually /\ c.designatedInitiative /\
      c.proceedsCarefullySentToDiocesanCuria)

inductive OblationRecipient where
  | juridicPersonAdministrator
  | juridicPersonSuperior
  | otherRecipient
  deriving DecidableEq, Repr

structure OblationReceipt where
  recipientKind : OblationRecipient
  contraryEvidence : Prop

def PresumedRecipientByCanon1267p1 (r : OblationReceipt) : Prop :=
  ¬ r.contraryEvidence ->
    r.recipientKind = .juridicPersonAdministrator \/
      r.recipientKind = .juridicPersonSuperior

def contraryEvidenceRecipientCounterexample : OblationReceipt where
  recipientKind := .otherRecipient
  contraryEvidence := True

theorem contrary_evidence_deactivates_recipient_presumption :
    PresumedRecipientByCanon1267p1 contraryEvidenceRecipientCounterexample /\
      contraryEvidenceRecipientCounterexample.recipientKind = .otherRecipient := by
  simp [PresumedRecipientByCanon1267p1, contraryEvidenceRecipientCounterexample]

inductive SacredThingOwnership where
  | privateOwner
  | publicEcclesiasticalJuridicPerson
  deriving DecidableEq, Repr

structure SacredThingUse where
  ownerKind : SacredThingOwnership
  acquiredByPrescription : Prop
  acquirerIsPrivate : Prop
  acquirerIsPublicEcclesiasticalPerson : Prop
  dedicationOrBlessingLost : Prop
  usedForProfanePurpose : Prop

def SacredThingAcquisitionByCanon1269 (c : SacredThingUse) : Prop :=
  c.acquiredByPrescription ->
    (c.ownerKind = .privateOwner /\ c.acquirerIsPrivate) \/
      (c.ownerKind = .publicEcclesiasticalJuridicPerson /\
        c.acquirerIsPublicEcclesiasticalPerson)

def SacredThingUseByCanon1269 (c : SacredThingUse) : Prop :=
  c.usedForProfanePurpose -> c.dedicationOrBlessingLost

structure PrescriptionPeriodCase where
  belongsToApostolicSee : Prop
  belongsToOtherPublicEcclesiasticalPerson : Prop
  oneHundredYearsElapsed : Prop
  thirtyYearsElapsed : Prop

def LongPrescriptionByCanon1270 (c : PrescriptionPeriodCase) : Prop :=
  (c.belongsToApostolicSee -> c.oneHundredYearsElapsed) /\
    (c.belongsToOtherPublicEcclesiasticalPerson -> c.thirtyYearsElapsed)

theorem apostolic_see_property_uses_hundred_year_period
    (c : PrescriptionPeriodCase) (belongs : c.belongsToApostolicSee)
    (rule : LongPrescriptionByCanon1270 c) : c.oneHundredYearsElapsed :=
  rule.1 belongs

theorem other_public_person_property_uses_thirty_year_period
    (c : PrescriptionPeriodCase) (belongs : c.belongsToOtherPublicEcclesiasticalPerson)
    (rule : LongPrescriptionByCanon1270 c) : c.thirtyYearsElapsed :=
  rule.2 belongs

inductive AcquisitionMode where
  | naturalLaw
  | positiveLaw
  deriving DecidableEq, Repr

structure AcquisitionByCanon1259 where
  mode : AcquisitionMode
  modeJustForOtherLegalPersons : Prop
  modePermittedByApplicableLaw : Prop

def EcclesialAcquisitionModeAvailable (a : AcquisitionByCanon1259) : Prop :=
  a.modeJustForOtherLegalPersons /\ a.modePermittedByApplicableLaw

structure ChurchTermScope where
  publicJuridicPerson : Prop
  contextOrNatureRequiresNarrowerSense : Prop
  termIncludesPublicJuridicPerson : Prop

def ChurchByCanon1258 (c : ChurchTermScope) : Prop :=
  c.contextOrNatureRequiresNarrowerSense \/ c.termIncludesPublicJuridicPerson

structure FaithfulOffering where
  faithful : JuridicPersonId
  freelyContributed : Prop
  supportRequestedByChurch : Prop
  contributionWithinConferenceNorms : Prop
  diocesanBishopAdmonishesDuties : Prop

def ContributionRightsAndDutiesByCanons1261And1262
    (o : FaithfulOffering) : Prop :=
  o.freelyContributed /\
    (o.supportRequestedByChurch -> o.contributionWithinConferenceNorms) /\
    o.diocesanBishopAdmonishesDuties

structure ProvincialOblationRegulation where
  provinceBishopsMeet : Prop
  executiveActFeesDefined : Prop
  holySeeApprovalForExecutiveFees : Prop
  sacramentalOblationsDefined : Prop

def OblationRegulationByCanon1264 (r : ProvincialOblationRegulation) : Prop :=
  r.provinceBishopsMeet /\
    (r.executiveActFeesDefined -> r.holySeeApprovalForExecutiveFees) /\
    r.sacramentalOblationsDefined

structure BenefitRegulation where
  beneficesStillExistInRegion : Prop
  episcopalConferenceRegulates : Prop
  normsAgreedWithHolySee : Prop
  normsApprovedByHolySee : Prop
  incomeGraduallyTransferredToClergySupportInstitution : Prop
  endowmentTransferredWherePossible : Prop

def BenefitsByCanon1272 (b : BenefitRegulation) : Prop :=
  b.beneficesStillExistInRegion ->
    b.episcopalConferenceRegulates /\ b.normsAgreedWithHolySee /\
      b.normsApprovedByHolySee /\
      b.incomeGraduallyTransferredToClergySupportInstitution /\
      b.endowmentTransferredWherePossible

structure ApostolicSeeContribution where
  diocesanMeans : Nat
  contributionWithinMeans : Prop
  supportsUniversalChurchService : Prop

def EpiscopalContributionByCanon1271 (c : ApostolicSeeContribution) : Prop :=
  c.contributionWithinMeans /\ c.supportsUniversalChurchService

/-- The c.1256 attribution rule follows a lawful acquisition; supreme
    authority remains a separate governance relation. -/
structure Acquisition where
  asset : Asset
  acquirer : JuridicPersonId
  lawfulTitle : Prop
  acquisitionOccurred : Prop
  temporalGoodsSupremeAuthority : JuridicPersonId -> Prop

def OwnerByCanon1256 (a : Acquisition) : Prop :=
  a.lawfulTitle /\ a.acquisitionOccurred

theorem lawful_acquirer_is_attributed_ownership
    (a : Acquisition) (lawful : a.lawfulTitle)
    (occurred : a.acquisitionOccurred) : OwnerByCanon1256 a :=
  And.intro lawful occurred

theorem lack_of_lawful_acquisition_does_not_establish_title
    (a : Acquisition) (notLawful : ¬ a.lawfulTitle) :
    ¬ OwnerByCanon1256 a := by
  intro title
  exact notLawful title.1

/-- C.1257's private-person rule set requires an express provision before
    these Book V canons govern private juridic-person goods. -/
def BookVTemporalGoodsRegime (kind : SubjectKind)
    (expressPrivateProvision : Prop) : Prop :=
  kind ≠ .privateJuridicPerson ∨ expressPrivateProvision

theorem private_goods_need_an_express_book_v_provision
    (express : ¬ expressPrivateProvision) :
    ¬ BookVTemporalGoodsRegime .privateJuridicPerson expressPrivateProvision := by
  intro regime
  rcases regime with notPrivate | permitted
  · simp at notPrivate
  · exact express permitted

/-- C.1267p3 binds the use of an offering to its designated purpose. -/
structure PurposeBoundOblation where
  asset : Asset
  recipient : JuridicPersonId
  designatedPurpose : PurposeId
  actualPurpose : PurposeId
  designatedPurposeClass : EcclesialPurpose
  actualPurposeClass : EcclesialPurpose

def RespectsCanon1267p3 (o : PurposeBoundOblation) : Prop :=
  o.actualPurpose = o.designatedPurpose

theorem diverted_purpose_bound_oblation_violates_designation
    (o : PurposeBoundOblation)
    (diverted : o.actualPurpose ≠ o.designatedPurpose) :
    ¬ RespectsCanon1267p3 o := by
  intro respects
  exact diverted respects

def similarButDistinctPurposeOblation : PurposeBoundOblation where
  asset := { id := ⟨"gift-1"⟩ }
  recipient := ⟨"recipient-1"⟩
  designatedPurpose := ⟨"charity-purpose-A"⟩
  actualPurpose := ⟨"charity-purpose-B"⟩
  designatedPurposeClass := .charity
  actualPurposeClass := .charity

theorem same_broad_class_does_not_make_designated_purpose_identical :
    similarButDistinctPurposeOblation.designatedPurposeClass =
        similarButDistinctPurposeOblation.actualPurposeClass /\
      ¬ RespectsCanon1267p3 similarButDistinctPurposeOblation := by
  constructor
  · rfl
  · intro same
    have keyEquality := congrArg PurposeId.key same
    have distinctKeys : "charity-purpose-B" ≠ "charity-purpose-A" := by decide
    exact distinctKeys keyEquality

inductive OblationAcceptance where
  | ordinary (justCause : Prop)
  | importantPublicPerson (justCause : Prop) (ordinaryLicense : Prop)

def MayRejectOblation (case : OblationAcceptance) : Prop :=
  match case with
  | .ordinary justCause => justCause
  | .importantPublicPerson justCause ordinaryLicense => justCause /\ ordinaryLicense

def MayAcceptBurdenedOblation (publicPerson : Prop)
    (ordinaryLicense : Prop) (modalBurden : Prop) : Prop :=
  modalBurden -> (publicPerson -> ordinaryLicense)

theorem important_public_oblation_rejection_needs_cause_and_license
    (cause license : Prop)
    (mayReject : MayRejectOblation (.importantPublicPerson cause license)) :
    cause /\ license := mayReject

/-- C.1285's narrow permission excludes stable patrimony and immovables. -/
structure CharitableGift where
  withinOrdinaryAdministration : Prop
  movable : Prop
  outsideStablePatrimony : Prop
  piousOrChristianCharityPurpose : Prop

def GiftPermittedByCanon1285 (g : CharitableGift) : Prop :=
  g.withinOrdinaryAdministration /\ g.movable /\
  g.outsideStablePatrimony /\ g.piousOrChristianCharityPurpose

theorem stable_patrimony_gift_is_outside_canon1285_permission
    (g : CharitableGift) (stable : ¬ g.outsideStablePatrimony) :
    ¬ GiftPermittedByCanon1285 g := by
  intro permitted
  exact stable permitted.2.2.1

theorem immovable_gift_is_outside_canon1285_permission
    (g : CharitableGift) (immovable : ¬ g.movable) :
    ¬ GiftPermittedByCanon1285 g := by
  intro permitted
  exact immovable permitted.2.1

end CanonLaw.Stage4.TemporalGoods
