import CanonLaw.Stage4.EcclesiasticalAdministration

/-! Cc.1290-1298: transaction validity gates, advisory and consent roles,
thresholds, valuation, proceeds, and conflict-of-interest restrictions are
separate typed inputs. This module does not calculate regional thresholds. -/
namespace CanonLaw.Stage4.Alienation

open CanonLaw.Ontology

inductive AlienationAction where
  | sale
  | lease
  | exchange
  | otherPatrimonialWorseningTransaction
  deriving DecidableEq, Repr

structure AlienationThresholds where
  minimum : Nat
  maximum : Nat
  ordered : minimum <= maximum

structure AlienationCase where
  event : EventId
  publicJuridicPerson : Prop
  stablePatrimony : Prop
  assetValue : Nat
  thresholds : AlienationThresholds
  competentAuthorityPermission : Prop
  bishopDiocesanTransaction : Prop
  financeCouncilConsent : Prop
  consultorsCollegeConsent : Prop
  interestedPartiesConsent : Prop
  authoritySetByStatutes : Prop
  holySeePermission : Prop
  exVotoGift : Prop
  preciousForArtOrHistory : Prop
  divisibleProperty : Prop
  previousPartsDisclosed : Prop
  justCause : Prop
  writtenExpertValuation : Prop
  otherSafeguardsObserved : Prop
  priceAtLeastOrdinaryValuation : Prop
  proceedsSafelyInvestedOrPrudentlySpent : Prop
  worsensPatrimonialCondition : Prop
  action : AlienationAction

structure AlienationCounselDisclosure where
  counselOrConsentRole : Prop
  currentEconomicConditionDisclosedExactly : Prop
  completedPriorAlienationsDisclosedExactly : Prop
  adviceOrConsentGiven : Prop

def InformedAlienationAdviceByCanon1292p4
    (d : AlienationCounselDisclosure) : Prop :=
  d.adviceOrConsentGiven ->
    d.currentEconomicConditionDisclosedExactly /\
      d.completedPriorAlienationsDisclosedExactly

def ExceedsMinimum (c : AlienationCase) : Prop :=
  c.thresholds.minimum < c.assetValue

def WithinRegionalBand (c : AlienationCase) : Prop :=
  c.thresholds.minimum <= c.assetValue /\ c.assetValue <= c.thresholds.maximum

def AboveRegionalMaximum (c : AlienationCase) : Prop :=
  c.thresholds.maximum < c.assetValue

def NeedsCanon1291Permission (c : AlienationCase) : Prop :=
  c.publicJuridicPerson /\ c.stablePatrimony /\ ExceedsMinimum c

def NeedsCanon1292HolySeePermission (c : AlienationCase) : Prop :=
  AboveRegionalMaximum c \/ c.exVotoGift \/ c.preciousForArtOrHistory

def Canon1292CompetenceRequirements (c : AlienationCase) : Prop :=
  (WithinRegionalBand c ->
    (c.authoritySetByStatutes \/ c.bishopDiocesanTransaction) /\
      (c.bishopDiocesanTransaction ->
        c.financeCouncilConsent /\ c.consultorsCollegeConsent /\
          c.interestedPartiesConsent)) /\
  (NeedsCanon1292HolySeePermission c -> c.holySeePermission)

def Canon1293Requirements (c : AlienationCase) : Prop :=
  (ExceedsMinimum c -> c.justCause /\ c.writtenExpertValuation) /\
  c.otherSafeguardsObserved

def Canon1292p3Requirements (c : AlienationCase) : Prop :=
  c.divisibleProperty -> c.previousPartsDisclosed

def Canon1294Requirements (c : AlienationCase) : Prop :=
  c.priceAtLeastOrdinaryValuation /\ c.proceedsSafelyInvestedOrPrudentlySpent

def Canon1295Applies (c : AlienationCase) : Prop :=
  c.publicJuridicPerson /\ c.worsensPatrimonialCondition

def SuppliedAlienationRequirements (c : AlienationCase) : Prop :=
  (NeedsCanon1291Permission c -> c.competentAuthorityPermission) /\
  Canon1292CompetenceRequirements c /\ Canon1292p3Requirements c /\
  Canon1293Requirements c /\
  Canon1294Requirements c

def ExtendedRequirementsByCanon1295 (c : AlienationCase) : Prop :=
  Canon1295Applies c -> SuppliedAlienationRequirements c

theorem public_stable_threshold_case_requires_permission
    (c : AlienationCase) (required : NeedsCanon1291Permission c)
    (requirements : SuppliedAlienationRequirements c) :
    c.competentAuthorityPermission := requirements.1 required

theorem above_maximum_requires_separate_holy_see_permission
    (c : AlienationCase) (above : AboveRegionalMaximum c)
    (requirements : Canon1292CompetenceRequirements c) : c.holySeePermission := by
  apply requirements.2
  exact Or.inl above

theorem ex_voto_alienation_requires_holy_see_permission
    (c : AlienationCase) (exVoto : c.exVotoGift)
    (requirements : Canon1292CompetenceRequirements c) : c.holySeePermission := by
  apply requirements.2
  exact Or.inr (Or.inl exVoto)

theorem divisible_property_requires_prior_parts_disclosure
    (c : AlienationCase) (divisible : c.divisibleProperty)
    (requirements : Canon1292p3Requirements c) :
    c.previousPartsDisclosed := requirements divisible

theorem alienation_advice_requires_full_financial_and_transaction_history
    (d : AlienationCounselDisclosure)
    (advice : InformedAlienationAdviceByCanon1292p4 d)
    (given : d.adviceOrConsentGiven) :
    d.currentEconomicConditionDisclosedExactly /\
      d.completedPriorAlienationsDisclosedExactly := advice given

theorem minimum_value_triggers_cause_and_written_expert_valuation
    (c : AlienationCase) (overMinimum : ExceedsMinimum c)
    (requirements : Canon1293Requirements c) :
    c.justCause /\ c.writtenExpertValuation := requirements.1 overMinimum

theorem minimum_value_triggers_just_cause
    (c : AlienationCase) (overMinimum : ExceedsMinimum c)
    (requirements : Canon1293Requirements c) : c.justCause :=
  (requirements.1 overMinimum).1

theorem minimum_value_triggers_written_expert_valuation
    (c : AlienationCase) (overMinimum : ExceedsMinimum c)
    (requirements : Canon1293Requirements c) : c.writtenExpertValuation :=
  (requirements.1 overMinimum).2

theorem a_missing_expert_valuation_blocks_required_clause
    (c : AlienationCase) (overMinimum : ExceedsMinimum c)
    (noValuation : ¬ c.writtenExpertValuation)
    (requirements : Canon1293Requirements c) : False := by
  exact noValuation (requirements.1 overMinimum).2

/-! C.1298 conflict cases: the de minimis exception and the special written
license are independent of general alienation value bands. -/
structure ConflictSaleOrLease where
  notDeMinimis : Prop
  buyerOrLesseeIsAdministratorOrCloseRelative : Prop
  specialCompetentWrittenLicense : Prop

def C1298Requirements (c : ConflictSaleOrLease) : Prop :=
  c.notDeMinimis /\ c.buyerOrLesseeIsAdministratorOrCloseRelative ->
    c.specialCompetentWrittenLicense

theorem conflict_sale_needs_special_license_outside_de_minimis_case
    (c : ConflictSaleOrLease)
    (notTrivial : c.notDeMinimis)
    (conflict : c.buyerOrLesseeIsAdministratorOrCloseRelative)
    (rule : C1298Requirements c) : c.specialCompetentWrittenLicense :=
  rule ⟨notTrivial, conflict⟩

/-! C.1296 deliberately leaves remedial action to the competent authority after
consideration; civil validity does not prove canonical solemnities. -/
inductive RemedyDecision where
  | noAction
  | personalAction
  | realAction
  deriving DecidableEq, Repr

structure DefectiveAlienationRemedy where
  ecclesiasticalGoods : Prop
  civillyValid : Prop
  canonicalSolemnitiesObserved : Prop
  competentAuthorityDecision : RemedyDecision
  allCircumstancesConsidered : Prop

def RemedyCaseByCanon1296 (c : DefectiveAlienationRemedy) : Prop :=
  c.ecclesiasticalGoods /\ c.civillyValid /\
    (¬ c.canonicalSolemnitiesObserved -> c.allCircumstancesConsidered)

theorem civil_validity_does_not_imply_canonical_solemnities
    (c : DefectiveAlienationRemedy)
    (civilValid : c.civillyValid)
    (missingSolemnities : ¬ c.canonicalSolemnitiesObserved) :
    c.civillyValid /\ ¬ c.canonicalSolemnitiesObserved :=
  ⟨civilValid, missingSolemnities⟩

structure LeaseNormsByConference where
  conferenceRegulatesEcclesialLeases : Prop
  localConditionsConsidered : Prop
  competentEcclesiasticalLicenseIncluded : Prop

def EcclesialLeaseNormByCanon1297 (n : LeaseNormsByConference) : Prop :=
  n.conferenceRegulatesEcclesialLeases /\ n.localConditionsConsidered /\
    n.competentEcclesiasticalLicenseIncluded

structure CivilContractApplication where
  civilContractRule : Prop
  ecclesiasticalGoodsSubjectToGovernance : Prop
  divineLawContradiction : Prop
  canonicalException : Prop
  civilRuleObservedWithCivilEffect : Prop

def CivilContractsByCanon1290 (c : CivilContractApplication) : Prop :=
  (c.ecclesiasticalGoodsSubjectToGovernance /\
      ¬ c.divineLawContradiction /\ ¬ c.canonicalException) ->
    (c.civilContractRule -> c.civilRuleObservedWithCivilEffect)

end CanonLaw.Stage4.Alienation
