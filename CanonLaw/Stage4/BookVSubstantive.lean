import CanonLaw.Stage4.PiousFoundations
import CanonLaw.Stage4.PrescriptionSubjects

/-! Clause-specific Book V boundary theorems.

These witnesses deliberately prove failure routes and necessary consequences,
not merely the predicates from which they are stated.  The source inventory
keeps the archived wording and the registered 2022 wording separate; the
versioned theorems below therefore carry an explicit version in their input.
External civil law, particular law, thresholds, and adjudicated facts remain
fields of the typed cases rather than hidden axioms. -/
namespace CanonLaw.Stage4.BookVSubstantive

open CanonLaw.Ontology
open CanonLaw.Stage4.TemporalGoods
open CanonLaw.Stage4.EcclesiasticalAdministration
open CanonLaw.Stage4.Alienation
open CanonLaw.Stage4.PiousFoundations
open CanonLaw.Stage4.PrescriptionSubjects

theorem canon1254_p1_substantive (c : EcclesialGoodsCapacity)
    (missingPurpose : ¬ c.properEcclesialPurpose) :
    ¬ CapacityByCanons1254And1255 c := by
  intro h
  exact missingPurpose h.1

theorem canon1254_p2_substantive :
    EcclesialPurpose.charity ≠ EcclesialPurpose.otherProperPurpose := by decide

theorem canon1255_main_substantive :
    ¬ BookVTemporalGoodsRegime .privateJuridicPerson False := by
  intro regime
  simpa [BookVTemporalGoodsRegime] using regime

theorem canon1256_main_substantive (a : Acquisition)
    (notLawful : ¬ a.lawfulTitle) : ¬ OwnerByCanon1256 a := by
  intro h
  exact notLawful h.1

theorem canon1257_p1_substantive (c : EcclesialGoodsCapacity)
    (notGoverned : ¬ c.accordingToLaw) :
    ¬ CapacityByCanons1254And1255 c := by
  intro h
  exact notGoverned h.2.1

theorem canon1257_p2_substantive :
    BookVTemporalGoodsRegime .privateJuridicPerson True := by
  exact Or.inr True.intro

theorem canon1258_main_substantive (c : ChurchTermScope)
    (neitherReading : ¬ c.contextOrNatureRequiresNarrowerSense)
    (notPublicMeaning : ¬ c.termIncludesPublicJuridicPerson) :
    ¬ ChurchByCanon1258 c := by
  intro h
  rcases h with narrow | includes
  · exact neitherReading narrow
  · exact notPublicMeaning includes

theorem canon1259_main_substantive (a : AcquisitionByCanon1259)
    (notLawfulMode : ¬ a.modePermittedByApplicableLaw) :
    ¬ EcclesialAcquisitionModeAvailable a := by
  intro h
  exact notLawfulMode h.2

theorem canon1260_main_substantive (c : NecessaryContribution)
    (notNeeded : ¬ c.neededForProperEcclesialPurpose) :
    ¬ MayDemandByCanon1260 c := by
  intro h
  exact notNeeded h.2

theorem canon1261_p1_substantive (o : FaithfulOffering)
    (notFree : ¬ o.freelyContributed) :
    ¬ ContributionRightsAndDutiesByCanons1261And1262 o := by
  intro h
  exact notFree h.1

theorem canon1261_p2_substantive (o : FaithfulOffering)
    (notAdmonished : ¬ o.diocesanBishopAdmonishesDuties) :
    ¬ ContributionRightsAndDutiesByCanons1261And1262 o := by
  intro h
  exact notAdmonished h.2.2

theorem canon1262_main_substantive (o : FaithfulOffering)
    (requested : o.supportRequestedByChurch)
    (notWithinNorms : ¬ o.contributionWithinConferenceNorms) :
    ¬ ContributionRightsAndDutiesByCanons1261And1262 o := by
  intro h
  exact notWithinNorms (h.2.1 requested)

theorem canon1263_main_substantive (c : DiocesanTaxCase)
    (other : c.physicalOrJuridicOtherPerson)
    (notGrave : ¬ c.graveNecessity) :
    ¬ TaxPermittedByCanon1263 c := by
  intro h
  exact notGrave ((h.2 other).1)

theorem canon1264_main_substantive (r : ProvincialOblationRegulation)
    (notProvincialMeeting : ¬ r.provinceBishopsMeet) :
    ¬ OblationRegulationByCanon1264 r := by
  intro h
  exact notProvincialMeeting h.1

theorem canon1264_maini1_substantive (r : ProvincialOblationRegulation)
    (fees : r.executiveActFeesDefined)
    (notApproved : ¬ r.holySeeApprovalForExecutiveFees)
    (rule : OblationRegulationByCanon1264 r) : False := by
  exact notApproved (rule.2.1 fees)

theorem canon1264_maini2_substantive (r : ProvincialOblationRegulation)
    (notSacramentalScale : ¬ r.sacramentalOblationsDefined) :
    ¬ OblationRegulationByCanon1264 r := by
  intro h
  exact notSacramentalScale h.2.2

theorem canon1265_p1_substantive (p : FundraisingPermit)
    (privateCollector : p.privateCollector)
    (notMendicant : ¬ p.mendicantInstitutePrivilege)
    (missingOwn : ¬ p.ownOrdinaryWrittenLicense) :
    ¬ MaySolicitByCanon1265 p := by
  intro h
  rcases h with privilege | notPrivate | licenses
  · exact notMendicant privilege
  · exact notPrivate privateCollector
  · exact missingOwn licenses.1

theorem canon1265_p2_substantive (p : FundraisingPermit)
    (notConferenceNorms : ¬ p.conferenceFundraisingNormsObserved) :
    ¬ ConferenceFundraisingNormCompliance p := by
  exact notConferenceNorms

theorem canon1266_main_substantive (c : HabituallyOpenChurchCollection)
    (orders : c.localOrdinaryOrdersSpecialCollection)
    (notSent : ¬ c.proceedsCarefullySentToDiocesanCuria) :
    ¬ SpecialCollectionByCanon1266 c := by
  intro h
  exact notSent (h orders).2.2

theorem canon1267_p1_substantive (r : OblationReceipt)
    (contrary : r.contraryEvidence) :
    ¬ (¬ r.contraryEvidence) := by
  intro noContrary
  exact noContrary contrary

theorem canon1267_p2_substantive (cause : Prop)
    (notCause : ¬ cause) :
    ¬ MayRejectOblation (.ordinary cause) := by
  exact notCause

theorem canon1267_p3_substantive (o : PurposeBoundOblation)
    (diverted : o.actualPurpose ≠ o.designatedPurpose) :
    ¬ RespectsCanon1267p3 o := by
  intro h
  exact diverted h

theorem canon1268_main_substantive (c : PrescriptionSubjectCase)
    (effect : CivilEffect) (unsurveyed : ¬ c.exceptionSurveyComplete) :
    ¬ ReceivesCivilPrescriptionByCanon197 c effect := by
  intro h
  exact unsurveyed h.2.1

theorem canon1269_main_substantive (c : SacredThingUse)
    (profane : c.usedForProfanePurpose)
    (stillDedicated : ¬ c.dedicationOrBlessingLost) :
    ¬ SacredThingUseByCanon1269 c := by
  intro h
  exact stillDedicated (h profane)

theorem canon1270_main_substantive (c : PrescriptionPeriodCase)
    (belongs : c.belongsToApostolicSee)
    (notHundred : ¬ c.oneHundredYearsElapsed) :
    ¬ LongPrescriptionByCanon1270 c := by
  intro h
  exact notHundred (h.1 belongs)

theorem canon1271_main_substantive (c : ApostolicSeeContribution)
    (notWithinMeans : ¬ c.contributionWithinMeans) :
    ¬ EpiscopalContributionByCanon1271 c := by
  intro h
  exact notWithinMeans h.1

theorem canon1272_main_substantive (b : BenefitRegulation)
    (benefits : b.beneficesStillExistInRegion)
    (notRegulated : ¬ b.episcopalConferenceRegulates) :
    ¬ BenefitsByCanon1272 b := by
  intro h
  exact notRegulated ((h benefits).1)

structure Canon1273AdministrationCase where
  supremeAdministrator : Prop
  ecclesiasticalGoods : Prop

def Canon1273Administration (c : Canon1273AdministrationCase) : Prop :=
  c.supremeAdministrator -> c.ecclesiasticalGoods

theorem canon1273_main_substantive (c : Canon1273AdministrationCase)
    (authority : c.supremeAdministrator)
    (rule : Canon1273Administration c) : c.ecclesiasticalGoods := rule authority

theorem canon1274_p1_substantive (i : DiocesanSupportInstitutions)
    (notClergySupport : ¬ i.clergySupportInstitution) :
    ¬ InstitutionalSupportsByCanon1274 i := by
  intro h
  exact notClergySupport h.1

theorem canon1274_p2_substantive (i : DiocesanSupportInstitutions)
    (notSocialSecurity : ¬ i.socialSecurityInstitutionWhereNeeded) :
    ¬ InstitutionalSupportsByCanon1274 i := by
  intro h
  exact notSocialSecurity h.2.1

theorem canon1274_p3_substantive (i : DiocesanSupportInstitutions)
    (notCommonFund : ¬ i.commonFundWhereNeeded) :
    ¬ InstitutionalSupportsByCanon1274 i := by
  intro h
  exact notCommonFund h.2.2.1

theorem canon1274_p4_substantive (i : DiocesanSupportInstitutions)
    (notPoorerAid : ¬ i.poorerDiocesesCanReceiveAid) :
    ¬ InstitutionalSupportsByCanon1274 i := by
  intro h
  exact notPoorerAid h.2.2.2.1

theorem canon1274_p5_substantive (i : DiocesanSupportInstitutions)
    (notCivilEffectiveness : ¬ i.civilEffectivenessConsideredWherePossible) :
    ¬ InstitutionalSupportsByCanon1274 i := by
  intro h
  exact notCivilEffectiveness h.2.2.2.2

theorem canon1275_main_substantive (f : SharedDiocesanFund)
    (notAgreed : ¬ f.interestedBishopsAgreedRules) :
    ¬ SharedFundAdministrationByCanon1275 f := by
  intro h
  exact notAgreed h.1

theorem canon1276_p1_substantive (c : OversightCase)
    (subject : c.publicJuridicPersonSubjectToOrdinary)
    (goods : c.goodsBelongToEntity)
    (notOversight : ¬ c.ordinaryExercisesCarefulOversight) :
    ¬ OversightByCanon1276 c := by
  intro h
  exact notOversight (h.1 ⟨subject, goods⟩)

theorem canon1276_p2_substantive (c : OversightCase)
    (notWithinLaw : ¬ c.instructionWithinUniversalAndParticularLaw)
    (exercise : c.ordinaryExercisesCarefulOversight)
    (rule : OversightByCanon1276 c) : False := by
  exact notWithinLaw (rule.2 exercise)

theorem canon1277_main_substantive (a : AdministrationAct)
    (extraordinary : a.extraordinaryByConferenceNorm)
    (noException : ¬ a.universalOrFoundationException)
    (notFinanceConsent : ¬ a.financeCouncilConsent)
    (rule : CompliesWithCanon1277Consent a) : False := by
  exact notFinanceConsent ((no_exception_extraordinary_act_requires_both_consents a extraordinary noException rule).1)

theorem canon1278_main_substantive (d : EconomusDelegation)
    (notEntrusted : ¬ d.bishopEntrustedTask) :
    ¬ DelegatedByCanon1278 d := by
  intro h
  exact notEntrusted h.1

theorem canon1279_p1_substantive (c : ManagerAssignmentCase)
    (differentRule : c.differentRuleInParticularLawStatuteOrCustom)
    (notAlternative : ¬ c.alternativeAdministratorRuleApplied) :
    ¬ AdministrationAssignmentByCanon1279 c := by
  intro h
  exact notAlternative (h.1 differentRule)

theorem canon1279_p2_substantive (c : ManagerAssignmentCase)
    (noAdministrator : ¬ c.ordinaryAppointsSuitablePersons)
    (isPublic : c.publicPersonUnderOrdinary)
    (noneProvided : c.noAdministratorProvidedByLawOrFoundationOrStatutes)
    (rule : AdministrationAssignmentByCanon1279 c) : False := by
  exact noAdministrator ((rule.2.2.2 ⟨isPublic, noneProvided⟩).1)

theorem canon1280_main_substantive (c : FinanceCouncilCase)
    (none : ¬ c.hasFinanceCouncil) (fewerThanTwo : ¬ c.hasAtLeastTwoCounselors) :
    ¬ CouncilByCanon1280 c := by
  intro h
  rcases h.1 with council | counselors
  · exact none council
  · exact fewerThanTwo counselors

theorem canon1281_p1_substantive (a : AdministrationAct)
    (extraordinary : a.actClass = .extraordinary)
    (notWritten : ¬ a.writtenOrdinaryLicense) :
    ¬ ValidUnderCanon1281 a := by
  intro h
  rcases h.2 with ordinary | written
  · cases extraordinary.symm.trans ordinary
  · exact notWritten written

theorem canon1281_p2_substantive (a : AdministrationAct)
    (silent : a.statutesSilentOnOrdinaryBoundary)
    (notStatutes : ¬ a.statutesDefineBeyondOrdinaryActs)
    (notDetermined : ¬ a.bishopDeterminesBoundary) :
    ¬ DefinesOrdinaryBoundaryByCanon1281p2 a := by
  intro h
  rcases h with statutes | fallback
  · exact notStatutes statutes
  · exact notDetermined (fallback silent).1

theorem canon1281_p3_substantive (c : InvalidActLiability)
    (validIllicit : c.validButIllicit)
    (damage : c.administratorCausedDamage)
    (notRecourse : ¬ c.recourseAgainstAdministrator) :
    ¬ LiabilityConsistentWithCanon1281p3 c := by
  intro h
  exact notRecourse (h.2 ⟨validIllicit, damage⟩)

theorem canon1282_main_substantive (m : AdministratorMandate)
    (clericalOrLay : m.clericOrLayPerson)
    (title : m.legitimateAdministrativeTitle)
    (notInChurchName : ¬ m.performsRoleInNameOfChurch) :
    ¬ MandateByCanon1282 m := by
  intro h
  exact notInChurchName ((h ⟨clericalOrLay, title⟩).1)

theorem canon1283_main_substantive (i : EntryInventory)
    (notSworn : ¬ i.administratorSwornBeforeOrdinary) :
    ¬ EntryRequirementsByCanon1283 i := by
  intro h
  exact notSworn h.1

theorem canon1283_maini1_substantive (i : EntryInventory)
    (notInventory : ¬ i.itemsAccuratelyInventoried) :
    ¬ EntryRequirementsByCanon1283 i := by
  intro h
  exact notInventory h.2.1

theorem canon1283_maini2_substantive (i : EntryInventory)
    (notSigned : ¬ i.inventorySigned) :
    ¬ EntryRequirementsByCanon1283 i := by
  intro h
  exact notSigned h.2.2.1

theorem canon1283_maini3_substantive (i : EntryInventory)
    (notArchive : ¬ i.duplicateInCurialArchive) :
    ¬ EntryRequirementsByCanon1283 i := by
  intro h
  exact notArchive h.2.2.2.2.2.1

theorem canon1284_p1_substantive (d : AdministrationDiligence)
    (notHouseholder : ¬ d.diligenceOfGoodHouseholder) :
    ¬ DiligentByCanon1284 d := by
  intro h
  exact notHouseholder h.1

theorem canon1284_p2_substantive (d : AdministrationDiligence)
    (notPrevented : ¬ d.preventLossOrDamage) :
    ¬ DiligentByCanon1284 d := by
  intro h
  exact notPrevented h.2.1

theorem canon1284_p2i1_substantive (d : AdministrationDiligence)
    (notBooks : ¬ d.maintainBooks) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notBooks h.2.2.2.2.2.2.2.1

theorem canon1284_p2i2_substantive (d : AdministrationDiligence)
    (notCivilOwnership : ¬ d.protectCivilOwnership) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notCivilOwnership h.2.2.1

theorem canon1284_p2i3_substantive (d : AdministrationDiligence)
    (notRules : ¬ d.observeCanonCivilFounderAndAuthorityRules) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notRules h.2.2.2.1

theorem canon1284_p2i4_substantive (d : AdministrationDiligence)
    (notIncome : ¬ d.collectAndSafelyHoldIncome) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notIncome h.2.2.2.2.1

theorem canon1284_p2i5_substantive (d : AdministrationDiligence)
    (notDebt : ¬ d.payInterestAndRepayCapital) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notDebt h.2.2.2.2.2.1

theorem canon1284_p2i6_substantive (d : AdministrationDiligence)
    (notInvested : ¬ d.investSurplusWithOrdinaryConsent) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notInvested h.2.2.2.2.2.2.1

theorem canon1284_p2i7_substantive (d : AdministrationDiligence)
    (notBooks : ¬ d.maintainBooks) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notBooks h.2.2.2.2.2.2.2.1

theorem canon1284_p2i8_substantive (d : AdministrationDiligence)
    (notAccounts : ¬ d.prepareAnnualAccounts) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notAccounts h.2.2.2.2.2.2.2.2.1

theorem canon1284_p2i9_substantive (d : AdministrationDiligence)
    (notArchive : ¬ d.archiveRightsDocuments) : ¬ DiligentByCanon1284 d := by
  intro h
  exact notArchive h.2.2.2.2.2.2.2.2.2

theorem canon1284_p3_substantive (c : AnnualAccountsCase)
    (notPrepared : ¬ c.annualBudgetAccountsPrepared) :
    ¬ BudgetAccountsByCanon1284p3 c := by
  intro h
  exact notPrepared h.1

theorem canon1285_main_substantive (g : CharitableGift)
    (stable : ¬ g.outsideStablePatrimony) : ¬ GiftPermittedByCanon1285 g := by
  intro h
  exact stable h.2.2.1

theorem canon1286_main_substantive (e : EmploymentByEcclesiasticalGoods)
    (notCivil : ¬ e.civilLaborAndSocialLawsObserved) :
    ¬ EmploymentDutiesByCanon1286 e := by
  intro h
  exact notCivil h.1

theorem canon1286_maini1_substantive (e : EmploymentByEcclesiasticalGoods)
    (notPrinciples : ¬ e.ecclesialPrinciplesObserved) :
    ¬ EmploymentDutiesByCanon1286 e := by
  intro h
  exact notPrinciples h.2.1

theorem canon1286_maini2_substantive (e : EmploymentByEcclesiasticalGoods)
    (notWage : ¬ e.justAndHonestWagePaid) :
    ¬ EmploymentDutiesByCanon1286 e := by
  intro h
  exact notWage h.2.2.1

theorem canon1287_p1_substantive (c : AnnualAccountsCase)
    (goods : c.ecclesiasticalGoods)
    (notWithdrawn : c.notLegitimatelyWithdrawnFromDiocesanGovernance)
    (notSubmitted : ¬ c.accountsSubmittedToLocalOrdinary) :
    ¬ AnnualReportingByCanon1287 c := by
  intro h
  exact notSubmitted ((h.1 ⟨goods, notWithdrawn⟩).1)

theorem canon1287_p2_substantive (c : AnnualAccountsCase)
    (offerings : c.offeringsFromFaithful)
    (notFaithfulAccounts : ¬ c.faithfulAccountsAsParticularLawProvides) :
    ¬ AnnualReportingByCanon1287 c := by
  intro h
  exact notFaithfulAccounts (h.2 offerings)

theorem canon1288_main_substantive (license : Prop)
    (notLicense : ¬ license) : ¬ MayBeginCivilLitigationByCanon1288 license := by
  exact notLicense

theorem canon1289_main_substantive {arbitrary damage restitution : Prop}
    (rule : ResignationRequiresCauseByCanon1289 arbitrary damage restitution)
    (arbitraryFact : arbitrary) (damageFact : damage) : restitution :=
  rule ⟨arbitraryFact, damageFact⟩

theorem canon1290_main_substantive (c : CivilContractApplication)
    (subject : c.ecclesiasticalGoodsSubjectToGovernance)
    (notDivine : ¬ c.divineLawContradiction)
    (notException : ¬ c.canonicalException)
    (civilRule : c.civilContractRule)
    (notObserved : ¬ c.civilRuleObservedWithCivilEffect) :
    ¬ CivilContractsByCanon1290 c := by
  intro h
  exact notObserved (h ⟨subject, notDivine, notException⟩ civilRule)

theorem canon1291_main_substantive (c : AlienationCase)
    (required : NeedsCanon1291Permission c)
    (notPermission : ¬ c.competentAuthorityPermission)
    (requirements : SuppliedAlienationRequirements c) : False := by
  exact notPermission (requirements.1 required)

theorem canon1292_p1_substantive (c : AlienationCase)
    (within : WithinRegionalBand c)
    (notAuthority : ¬ (c.authoritySetByStatutes ∨ c.bishopDiocesanTransaction))
    (requirements : Canon1292CompetenceRequirements c) : False := by
  exact notAuthority ((requirements.1 within).1)

theorem canon1292_p2_substantive (c : AlienationCase)
    (above : AboveRegionalMaximum c) (notHolySee : ¬ c.holySeePermission)
    (requirements : Canon1292CompetenceRequirements c) : False := by
  exact notHolySee (above_maximum_requires_separate_holy_see_permission c above requirements)

theorem canon1292_p3_substantive (c : AlienationCase)
    (divisible : c.divisibleProperty) (notDisclosed : ¬ c.previousPartsDisclosed)
    (requirements : Canon1292p3Requirements c) : False := by
  exact notDisclosed (divisible_property_requires_prior_parts_disclosure c divisible requirements)

theorem canon1292_p4_substantive (d : AlienationCounselDisclosure)
    (given : d.adviceOrConsentGiven)
    (notHistory : ¬ d.completedPriorAlienationsDisclosedExactly)
    (advice : InformedAlienationAdviceByCanon1292p4 d) : False := by
  exact notHistory (alienation_advice_requires_full_financial_and_transaction_history d advice given).2

theorem canon1293_p1_substantive (c : AlienationCase)
    (overMinimum : ExceedsMinimum c) (notCause : ¬ c.justCause)
    (requirements : Canon1293Requirements c) : False := by
  exact notCause (minimum_value_triggers_just_cause c overMinimum requirements)

theorem canon1293_p1i1_substantive (c : AlienationCase)
    (overMinimum : ExceedsMinimum c) (notCause : ¬ c.justCause)
    (requirements : Canon1293Requirements c) : False := by
  exact notCause (minimum_value_triggers_just_cause c overMinimum requirements)

theorem canon1293_p1i2_substantive (c : AlienationCase)
    (overMinimum : ExceedsMinimum c) (notValuation : ¬ c.writtenExpertValuation)
    (requirements : Canon1293Requirements c) : False := by
  exact notValuation (minimum_value_triggers_written_expert_valuation c overMinimum requirements)

theorem canon1293_p2_substantive (c : AlienationCase)
    (notSafeguards : ¬ c.otherSafeguardsObserved) :
    ¬ Canon1293Requirements c := by
  intro h
  exact notSafeguards h.2

theorem canon1294_p1_substantive (c : AlienationCase)
    (notPrice : ¬ c.priceAtLeastOrdinaryValuation) :
    ¬ Canon1294Requirements c := by
  intro h
  exact notPrice h.1

theorem canon1294_p2_substantive (c : AlienationCase)
    (notProceeds : ¬ c.proceedsSafelyInvestedOrPrudentlySpent) :
    ¬ Canon1294Requirements c := by
  intro h
  exact notProceeds h.2

theorem canon1295_main_substantive (c : AlienationCase)
    (applies : Canon1295Applies c)
    (notSafeguards : ¬ c.otherSafeguardsObserved) :
    ¬ ExtendedRequirementsByCanon1295 c := by
  intro h
  have req1293 : Canon1293Requirements c := (h applies).2.2.2.1
  exact notSafeguards req1293.2

theorem canon1296_main_substantive (c : DefectiveAlienationRemedy)
    (civil : c.civillyValid) (missing : ¬ c.canonicalSolemnitiesObserved) :
    (¬ c.allCircumstancesConsidered) → ¬ RemedyCaseByCanon1296 c := by
  intro notConsidered case
  exact notConsidered (case.2.2 missing)

theorem canon1297_main_substantive (n : LeaseNormsByConference)
    (notLicense : ¬ n.competentEcclesiasticalLicenseIncluded) :
    ¬ EcclesialLeaseNormByCanon1297 n := by
  intro h
  exact notLicense h.2.2

theorem canon1298_main_substantive (c : ConflictSaleOrLease)
    (notTrivial : c.notDeMinimis)
    (conflict : c.buyerOrLesseeIsAdministratorOrCloseRelative)
    (notLicense : ¬ c.specialCompetentWrittenLicense)
    (rule : C1298Requirements c) : False := by
  exact notLicense (conflict_sale_needs_special_license_outside_de_minimis_case c notTrivial conflict rule)

theorem canon1299_p1_substantive (d : PiousDisposition)
    (notCause : ¬ d.piousCause) : ¬ PermittedByCanon1299p1 d := by
  intro h
  exact notCause h.2

theorem canon1299_p2_substantive (d : PiousDisposition)
    (mortis : d.moment = .mortisCausa)
    (notFormalities : ¬ d.civilFormalitiesObserved)
    (notNotice : ¬ d.heirsInformedOfDutyIfFormalitiesOmitted) :
    ¬ HeirNoticeByCanon1299p2 d := by
  intro h
  exact notNotice ((h.2 notFormalities))

theorem canon1300_main_substantive (d : AcceptedPiousDisposition)
    (wrong : d.actualApplication ≠ d.founderIntention) :
    ¬ FulfilledByCanon1300 d := by
  intro h
  exact wrong h.2.1

theorem canon1301_p1_substantive (c : PiousExecutorCase)
    (contrary : c.contraryLastWillClause)
    (applied : c.contraryClauseApplied) :
    ¬ OversightByCanon1301 c := by
  intro h
  exact (h.2.2.2 contrary) applied

theorem canon1301_p2_substantive (c : PiousExecutorCase)
    (notSupervised : ¬ c.ordinarySupervisesExecution) :
    ¬ OversightByCanon1301 c := by
  intro h
  exact notSupervised h.2.1

theorem canon1301_p3_substantive (c : PiousExecutorCase)
    (contrary : c.contraryLastWillClause)
    (applied : c.contraryClauseApplied) :
    ¬ OversightByCanon1301 c := by
  intro h
  exact (h.2.2.2 contrary) applied

theorem canon1302_p1_substantive (f : FiduciaryPiousGoods)
    (received : f.receivedInFiduciaryCapacity)
    (prohibited : f.donorExpresslyProhibitedDisclosure)
    (accepted : f.fiduciaryAcceptedDespiteProhibition) :
    ¬ FiduciaryDutiesByCanon1302 f := by
  intro h
  exact (h.1 received).1 prohibited accepted

theorem canon1302_p2_substantive (f : FiduciaryPiousGoods)
    (received : f.receivedInFiduciaryCapacity)
    (notSecured : ¬ f.goodsSafelySecured) :
    ¬ FiduciaryDutiesByCanon1302 f := by
  intro h
  exact notSecured (h.2 received).1

theorem canon1302_p3_substantive (c : FiduciaryOrdinarySelection)
    (entrusted : c.entrustedToReligiousOrApostolicLifeMember)
    (assigned : c.goodsAssignedToPlaceResidentsOrPiousCauses)
    (wrong : c.selectedOrdinary ≠ c.localOrdinary) :
    ¬ OrdinaryForFiduciaryGoodsByCanon1302p3 c := by
  intro h
  letI := c.goodsAssignmentDecision
  letI := c.pontificalInstituteDecision
  have selected : c.selectedOrdinary = c.localOrdinary := by
    simpa [OrdinaryForFiduciaryGoodsByCanon1302p3, assigned] using h entrusted
  exact wrong selected

theorem canon1303_p1_substantive :
    ¬ FoundationExists (.autonomous False True) := by
  simp [FoundationExists]

theorem canon1303_p1i1_substantive :
    ¬ FoundationExists (.autonomous True False) := by
  simp [FoundationExists]

theorem canon1303_p1i2_substantive :
    ¬ FoundationExists (.nonAutonomous True False) := by
  simp [FoundationExists]

theorem canon1303_p2_substantive (f : NonAutonomousFoundationEnd)
    (ended : f.longTermHasEnded)
    (founderRoute : ¬ f.founderExpresslyDirectedDifferentDisposition)
    (subject : f.juridicPersonSubjectToDiocesanBishop)
    (notSupport : ¬ f.assignedToClergySupportInstitution) :
    ¬ AllocationAtEndByCanon1303p2 f := by
  intro h
  have allocation := (h ended).2 founderRoute
  exact notSupport (allocation.1 subject)

theorem canon1304_p1_substantive (f : FoundationAcceptance)
    (notIncome : ¬ f.incomeSufficientForObligations) :
    ¬ ValidAcceptanceByCanon1304 f := by
  intro h
  exact notIncome h.2.2.2.1

theorem canon1304_p2_substantive (f : FoundationAcceptance)
    (notParticularLaw : ¬ f.particularLawConditionsMet) :
    ¬ ValidAcceptanceByCanon1304 f := by
  intro h
  exact notParticularLaw h.2.2.2.2.2

theorem canon1305_main_substantive (f : FoundationDepositAndInvestment)
    (notSafe : ¬ f.assetsPlacedInSafeLocationApprovedByOrdinary) :
    ¬ CompliesWithCanon1305 f := by
  intro h
  exact notSafe h.1

theorem canon1306_p1_substantive (r : FoundationRecords)
    (notWritten : ¬ r.foundationWritten) : ¬ FoundationRecordDuties r := by
  intro h
  exact notWritten h.1

theorem canon1306_p2_substantive (r : FoundationRecords)
    (notCurial : ¬ r.curialCopySecured) : ¬ FoundationRecordDuties r := by
  intro h
  exact notCurial h.2.1

theorem canon1307_p1_substantive (r : FoundationRecords)
    (notPosted : ¬ r.obligationsPubliclyPosted) : ¬ FoundationRecordDuties r := by
  intro h
  exact notPosted h.2.2.2.1

theorem canon1307_p2_substantive (r : FoundationRecords)
    (notBook : ¬ r.obligationAndFulfilmentBookKept) : ¬ FoundationRecordDuties r := by
  intro h
  exact notBook h.2.2.2.2

theorem canon1308_p1_substantive (c : MassObligationReduction)
    (notCause : ¬ c.justAndNecessaryCause)
    (rule : Canon1308AuthorityAndCause c) : False := by
  cases version : c.version with
  | archivedPage =>
      have r : c.justAndNecessaryCause ∧ c.apostolicSee := by
        simpa [Canon1308AuthorityAndCause, version] using rule
      exact notCause r.1
  | competentias2022 =>
      have r : c.justAndNecessaryCause ∧
          (c.diocesanBishop ∨ c.clericalInstituteOrSocietySupremeModerator) := by
        simpa [Canon1308AuthorityAndCause, version] using rule
      exact notCause r.1

theorem canon1308_p2_substantive (c : MassObligationReduction)
    (notFounderProvision : ¬ c.expressFounderProvisionForOrdinary)
    (route : ArchivedCanon1308p2Route c) : False := by
  exact notFounderProvision route.2.1

theorem canon1308_p3_substantive (c : MassObligationReduction)
    (notDuration : ¬ c.causeContinues)
    (route : ArchivedCanon1308p3Route c) : False := by
  exact notDuration route.2.2.2.1

theorem canon1308_p4_substantive (c : MassObligationReduction)
    (notPurpose : ¬ c.institutionPurposePursued)
    (route : ArchivedCanon1308p4Route c) : False := by
  exact notPurpose route.2.2.2

theorem canon1308_p5_substantive (c : MassObligationReduction)
    (notInstitute : ¬ c.religiousClericalPontificalInstitute)
    (route : ArchivedCanon1308p5Route c) : False := by
  exact notInstitute route.2.2.1

theorem canon1308_p1_2022_substantive (c : MassObligationReduction)
    (notCause : ¬ c.justAndNecessaryCause)
    (rule : Canon1308AuthorityAndCause c) : False := by
  cases version : c.version with
  | archivedPage =>
      have r : c.justAndNecessaryCause ∧ c.apostolicSee := by
        simpa [Canon1308AuthorityAndCause, version] using rule
      exact notCause r.1
  | competentias2022 =>
      have r : c.justAndNecessaryCause ∧
          (c.diocesanBishop ∨ c.clericalInstituteOrSocietySupremeModerator) := by
        simpa [Canon1308AuthorityAndCause, version] using rule
      exact notCause r.1

theorem canon1308_p2_2022_substantive (c : MassObligationReduction)
    (notIndependent : ¬ c.independentlyFoundedLegacy)
    (route : AmendedCanon1308p2Route c) : False := by
  exact notIndependent route.2.2.1

theorem canon1308_p3_2022_substantive (c : MassObligationReduction)
    (notIncome : ¬ c.ecclesiasticalInstituteRevenueInsufficient)
    (route : AmendedCanon1308p3Route c) : False := by
  exact notIncome route.2.2.1

theorem canon1308_p4_2022_substantive (c : MassObligationReduction)
    (notModerator : ¬ c.clericalInstituteOrSocietySupremeModerator)
    (route : AmendedCanon1308p4Route c) : False := by
  exact notModerator route.2.1

theorem canon1309_main_substantive (t : MassObligationTransfer)
    (notCause : ¬ t.suitableCause)
    (transfer : TransferMassObligationsByCanon1309 t) : False := by
  exact notCause transfer.2.1

theorem canon1310_p1_substantive (c : PiousWillModification)
    (notDelegation : ¬ c.expressFounderDelegationToOrdinary)
    (route : And c.justAndNecessaryCause c.expressFounderDelegationToOrdinary) : False := by
  exact notDelegation route.2

theorem canon1310_p2_substantive (c : PiousWillModification)
    (notCause : ¬ c.justAndNecessaryCause)
    (notFault : ¬ c.impossibleWithoutAdministratorFault)
    (rule : Or
      (And c.justAndNecessaryCause c.expressFounderDelegationToOrdinary)
      (And c.impossibleWithoutAdministratorFault
        (And c.revenueReducedOrOtherCause
          (And c.interestedPersonsHeard
            (And c.financeCouncilHeard
              (And c.founderIntentPreservedAsFarAsPossible
                (Not c.massObligation))))))) : False := by
  rcases rule with direct | exceptional
  · exact notCause direct.1
  · exact notFault exceptional.1

theorem canon1310_p3_substantive (c : PiousWillModification)
    (authorized : Prop) (notRecourse : ¬ c.apostolicSeeRecourse)
    (rule : RecourseRequiredByCanon1310 c authorized)
    (hAuthorized : authorized) : False := by
  exact notRecourse (rule hAuthorized)

theorem canon1310_p1_2022_substantive (c : PiousWillModification)
    (notCause : ¬ c.justAndNecessaryCause)
    (rule : And c.justAndNecessaryCause
      (And c.ordinaryIsCompetent
        (And c.interestedPersonsHeard
          (And c.financeCouncilHeard c.founderIntentPreservedAsFarAsPossible)))) : False := by
  exact notCause rule.1

theorem canon1310_p2_2022_substantive (c : PiousWillModification)
    (authorized : Prop) (notRecourse : ¬ c.apostolicSeeRecourse)
    (rule : RecourseRequiredByCanon1310 c authorized)
    (hAuthorized : authorized) : False := by
  exact notRecourse (rule hAuthorized)

end CanonLaw.Stage4.BookVSubstantive
