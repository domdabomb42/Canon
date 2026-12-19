import CanonLaw.Stage4.TemporalGoods

/-! Typed administration conditions from cc.1276-1289. Competence,
consultation, consent, and written permission are modeled separately. Local
law, statutes, and case facts remain explicit inputs. -/
namespace CanonLaw.Stage4.EcclesiasticalAdministration

open CanonLaw.Ontology
open CanonLaw.Stage4.TemporalGoods

inductive AdministrationClass where
  | ordinary
  | extraordinary
  deriving DecidableEq, Repr

structure AdministrationAct where
  event : EventId
  actor : JuridicPersonId
  entity : JuridicPersonId
  actClass : AdministrationClass
  authorizedAdministrator : Prop
  writtenOrdinaryLicense : Prop
  bishopMajorAct : Prop
  financeCouncilHeard : Prop
  consultorsHeard : Prop
  extraordinaryByConferenceNorm : Prop
  financeCouncilConsent : Prop
  consultorsConsent : Prop
  universalOrFoundationException : Prop
  statutesDefineBeyondOrdinaryActs : Prop
  statutesSilentOnOrdinaryBoundary : Prop
  bishopDeterminesBoundary : Prop
  financeCouncilHeardForBoundary : Prop

def ValidUnderCanon1281 (a : AdministrationAct) : Prop :=
  a.authorizedAdministrator /\
    (a.actClass = .ordinary \/ a.writtenOrdinaryLicense)

def DefinesOrdinaryBoundaryByCanon1281p2 (a : AdministrationAct) : Prop :=
  a.statutesDefineBeyondOrdinaryActs \/
    (a.statutesSilentOnOrdinaryBoundary ->
      a.bishopDeterminesBoundary /\ a.financeCouncilHeardForBoundary)

def CompliesWithCanon1277Consultation (a : AdministrationAct) : Prop :=
  a.bishopMajorAct -> (a.financeCouncilHeard /\ a.consultorsHeard)

def CompliesWithCanon1277Consent (a : AdministrationAct) : Prop :=
  a.extraordinaryByConferenceNorm -> a.universalOrFoundationException \/
    (a.financeCouncilConsent /\ a.consultorsConsent)

theorem extraordinary_act_needs_prior_written_permission
    (a : AdministrationAct) (extraordinary : a.actClass = .extraordinary)
    (valid : ValidUnderCanon1281 a) : a.writtenOrdinaryLicense := by
  rcases valid with ⟨_, ordinary | license⟩
  · cases extraordinary.symm.trans ordinary
  · exact license

/-- When no special exception applies, both separate consents are required. -/
theorem no_exception_extraordinary_act_requires_both_consents
    (a : AdministrationAct)
    (extraordinary : a.extraordinaryByConferenceNorm)
    (noException : ¬ a.universalOrFoundationException)
    (compliant : CompliesWithCanon1277Consent a) :
    a.financeCouncilConsent /\ a.consultorsConsent := by
  rcases compliant extraordinary with exception | consents
  · exact False.elim (noException exception)
  · exact consents

structure AdministrationDiligence where
  diligenceOfGoodHouseholder : Prop
  preventLossOrDamage : Prop
  protectCivilOwnership : Prop
  observeCanonCivilFounderAndAuthorityRules : Prop
  collectAndSafelyHoldIncome : Prop
  payInterestAndRepayCapital : Prop
  investSurplusWithOrdinaryConsent : Prop
  maintainBooks : Prop
  prepareAnnualAccounts : Prop
  archiveRightsDocuments : Prop

def DiligentByCanon1284 (d : AdministrationDiligence) : Prop :=
  d.diligenceOfGoodHouseholder /\ d.preventLossOrDamage /\ d.protectCivilOwnership /\
  d.observeCanonCivilFounderAndAuthorityRules /\ d.collectAndSafelyHoldIncome /\
  d.payInterestAndRepayCapital /\ d.investSurplusWithOrdinaryConsent /\
  d.maintainBooks /\ d.prepareAnnualAccounts /\ d.archiveRightsDocuments

theorem absent_books_breaks_encoded_diligence
    (d : AdministrationDiligence) (noBooks : ¬ d.maintainBooks) :
    ¬ DiligentByCanon1284 d := by
  intro diligent
  exact noBooks diligent.2.2.2.2.2.2.2.1

structure EntryInventory where
  administratorSwornBeforeOrdinary : Prop
  itemsAccuratelyInventoried : Prop
  inventorySigned : Prop
  propertyDescribedAndValued : Prop
  duplicateInAdministrationArchive : Prop
  duplicateInCurialArchive : Prop
  laterChangesRecordedInBoth : Prop
  administratorTakesOfficeAfterRequiredSteps : Prop

def EntryRequirementsByCanon1283 (i : EntryInventory) : Prop :=
  i.administratorSwornBeforeOrdinary /\ i.itemsAccuratelyInventoried /\
  i.inventorySigned /\ i.propertyDescribedAndValued /\
  i.duplicateInAdministrationArchive /\ i.duplicateInCurialArchive /\
  i.laterChangesRecordedInBoth /\ i.administratorTakesOfficeAfterRequiredSteps

structure InvalidActLiability where
  invalidlyPlaced : Prop
  juridicPersonActedForItsOwnBenefit : Prop
  validButIllicit : Prop
  juridicPersonMustAnswer : Prop
  administratorCausedDamage : Prop
  recourseAgainstAdministrator : Prop

def LiabilityConsistentWithCanon1281p3 (c : InvalidActLiability) : Prop :=
  (c.invalidlyPlaced ->
    (c.juridicPersonActedForItsOwnBenefit -> c.juridicPersonMustAnswer) /\
    (c.validButIllicit -> c.juridicPersonMustAnswer)) /\
  (c.validButIllicit /\ c.administratorCausedDamage -> c.recourseAgainstAdministrator)

def invalidActLiabilityCounterexample : InvalidActLiability where
  invalidlyPlaced := True
  juridicPersonActedForItsOwnBenefit := False
  validButIllicit := False
  juridicPersonMustAnswer := True
  administratorCausedDamage := False
  recourseAgainstAdministrator := False

theorem unprovided_liability_rule_leaves_other_cases_open :
    LiabilityConsistentWithCanon1281p3 invalidActLiabilityCounterexample /\
    invalidActLiabilityCounterexample.invalidlyPlaced /\
    ¬ invalidActLiabilityCounterexample.juridicPersonActedForItsOwnBenefit /\
    ¬ invalidActLiabilityCounterexample.validButIllicit /\
    invalidActLiabilityCounterexample.juridicPersonMustAnswer := by
  simp [LiabilityConsistentWithCanon1281p3, invalidActLiabilityCounterexample]

structure AnnualAccountsCase where
  administrator : JuridicPersonId
  ecclesiasticalGoods : Prop
  notLegitimatelyWithdrawnFromDiocesanGovernance : Prop
  accountsSubmittedToLocalOrdinary : Prop
  financeCouncilExamined : Prop
  offeringsFromFaithful : Prop
  faithfulAccountsAsParticularLawProvides : Prop
  annualBudgetAccountsPrepared : Prop
  particularLawRequiresBudgetAccounts : Prop

def AnnualReportingByCanon1287 (c : AnnualAccountsCase) : Prop :=
  (c.ecclesiasticalGoods /\ c.notLegitimatelyWithdrawnFromDiocesanGovernance ->
    c.accountsSubmittedToLocalOrdinary /\ c.financeCouncilExamined) /\
  (c.offeringsFromFaithful -> c.faithfulAccountsAsParticularLawProvides)

def BudgetAccountsByCanon1284p3 (c : AnnualAccountsCase) : Prop :=
  c.annualBudgetAccountsPrepared /\
    (c.particularLawRequiresBudgetAccounts -> c.annualBudgetAccountsPrepared)

def MayBeginCivilLitigationByCanon1288
    (writtenOrdinaryLicense : Prop) : Prop := writtenOrdinaryLicense

def ResignationRequiresCauseByCanon1289
    (resignationArbitrary : Prop) (churchDamage : Prop)
    (restitutionOwed : Prop) : Prop :=
  (resignationArbitrary /\ churchDamage) -> restitutionOwed

theorem arbitrary_resignation_causing_damage_requires_restitution
    {isArbitrary damage restitutionOwed : Prop}
    (rule : ResignationRequiresCauseByCanon1289 isArbitrary damage restitutionOwed)
    (arbitraryFact : isArbitrary) (damageFact : damage) :
    restitutionOwed := rule ⟨arbitraryFact, damageFact⟩

structure OversightCase where
  publicJuridicPersonSubjectToOrdinary : Prop
  goodsBelongToEntity : Prop
  legitimateTitleGivesOrdinaryGreaterRights : Prop
  ordinaryExercisesCarefulOversight : Prop
  instructionWithinUniversalAndParticularLaw : Prop

def OversightByCanon1276 (c : OversightCase) : Prop :=
  (c.publicJuridicPersonSubjectToOrdinary /\ c.goodsBelongToEntity ->
    c.ordinaryExercisesCarefulOversight) /\
  (c.ordinaryExercisesCarefulOversight -> c.instructionWithinUniversalAndParticularLaw)

structure ManagerAssignmentCase where
  immediateRuler : JuridicPersonId
  differentRuleInParticularLawStatuteOrCustom : Prop
  immediateRulerAdministratesByDefault : Prop
  alternativeAdministratorRuleApplied : Prop
  administratorNegligent : Prop
  ordinaryIntervenesForNegligence : Prop
  publicPersonUnderOrdinary : Prop
  noAdministratorProvidedByLawOrFoundationOrStatutes : Prop
  ordinaryAppointsSuitablePersons : Prop
  appointmentDurationYears : Nat
  reappointment : Prop

def AdministrationAssignmentByCanon1279 (c : ManagerAssignmentCase) : Prop :=
  (c.differentRuleInParticularLawStatuteOrCustom -> c.alternativeAdministratorRuleApplied) /\
  (¬ c.differentRuleInParticularLawStatuteOrCustom -> c.immediateRulerAdministratesByDefault) /\
  (c.administratorNegligent -> c.ordinaryIntervenesForNegligence) /\
  (c.publicPersonUnderOrdinary /\ c.noAdministratorProvidedByLawOrFoundationOrStatutes ->
    c.ordinaryAppointsSuitablePersons /\ c.appointmentDurationYears = 3)

structure FinanceCouncilCase where
  juridicPerson : JuridicPersonId
  hasFinanceCouncil : Prop
  hasAtLeastTwoCounselors : Prop
  assistsAdministratorAccordingToStatutes : Prop

def CouncilByCanon1280 (c : FinanceCouncilCase) : Prop :=
  (c.hasFinanceCouncil \/ c.hasAtLeastTwoCounselors) /\
    c.assistsAdministratorAccordingToStatutes

structure AdministratorMandate where
  clericOrLayPerson : Prop
  legitimateAdministrativeTitle : Prop
  performsRoleInNameOfChurch : Prop
  observesApplicableLaw : Prop

def MandateByCanon1282 (m : AdministratorMandate) : Prop :=
  (m.clericOrLayPerson /\ m.legitimateAdministrativeTitle) ->
    m.performsRoleInNameOfChurch /\ m.observesApplicableLaw

structure EmploymentByEcclesiasticalGoods where
  civilLaborAndSocialLawsObserved : Prop
  ecclesialPrinciplesObserved : Prop
  justAndHonestWagePaid : Prop
  workerNeedsAndHouseholdNeedsCanBeMet : Prop

def EmploymentDutiesByCanon1286 (e : EmploymentByEcclesiasticalGoods) : Prop :=
  e.civilLaborAndSocialLawsObserved /\ e.ecclesialPrinciplesObserved /\
    e.justAndHonestWagePaid /\ e.workerNeedsAndHouseholdNeedsCanBeMet

theorem wage_duty_includes_honest_remuneration_and_sufficiency
    (e : EmploymentByEcclesiasticalGoods)
    (duties : EmploymentDutiesByCanon1286 e) :
    e.justAndHonestWagePaid /\ e.workerNeedsAndHouseholdNeedsCanBeMet :=
  ⟨duties.2.2.1, duties.2.2.2⟩

def RomanPontiffSupremeAdministratorByCanon1273
    (supremeAdministratorAndDispenser : Prop) : Prop :=
  supremeAdministratorAndDispenser

inductive EconomusTaskByCanon1278 where
  | carefulOversightOfSubordinatePublicGoods
  | appointSuitableAdministratorsWhereNoneExist
  deriving DecidableEq, Repr

structure EconomusDelegation where
  diocesanBishop : JuridicPersonId
  economus : JuridicPersonId
  task : EconomusTaskByCanon1278
  bishopEntrustedTask : Prop
  canon494ResponsibilitiesRemain : Prop

def DelegatedByCanon1278 (d : EconomusDelegation) : Prop :=
  d.bishopEntrustedTask /\ d.canon494ResponsibilitiesRemain

structure SharedDiocesanFund where
  dioceses : List JuridicPersonId
  interestedBishopsAgreedRules : Prop
  administeredUnderThoseAgreedRules : Prop

def SharedFundAdministrationByCanon1275 (f : SharedDiocesanFund) : Prop :=
  f.interestedBishopsAgreedRules /\ f.administeredUnderThoseAgreedRules

structure DiocesanSupportInstitutions where
  clergySupportInstitution : Prop
  socialSecurityInstitutionWhereNeeded : Prop
  commonFundWhereNeeded : Prop
  poorerDiocesesCanReceiveAid : Prop
  civilEffectivenessConsideredWherePossible : Prop

def InstitutionalSupportsByCanon1274 (i : DiocesanSupportInstitutions) : Prop :=
  i.clergySupportInstitution /\ i.socialSecurityInstitutionWhereNeeded /\
    i.commonFundWhereNeeded /\ i.poorerDiocesesCanReceiveAid /\
    i.civilEffectivenessConsideredWherePossible

end CanonLaw.Stage4.EcclesiasticalAdministration
