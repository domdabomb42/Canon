import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.Governance

/-! Book II, cc.686-693. Exclaustration, departure, and clerical incardination
are distinct transitions; dismissal and penal procedures remain for qualified
review. -/
namespace CanonLaw.Stage4.ReligiousSeparation

structure ExclaustrationCase where
  supremeModerator : Prop
  graveCause : Prop
  councilConsent : Prop
  indultOfExclaustrationGranted : Prop
  nun : Prop
  apostolicSeeGrantsIndult : Prop
  majorSuperiorAndCouncilImpose : Prop
  graveExternalCause : Prop
  equityAndCharityObserved : Prop
  localOrdinaryRequestsImposedExclaustration : Prop
  apostolicSeeGrantsImposedExclaustration : Prop
  exclaustratedMember : Prop
  obligationsIncompatibleWithExclaustration : Prop
  incompatibleObligationsReleased : Prop
  memberRemainsDependentOnAndUnderCareOfSuperiors : Prop
  cleric : Prop
  clericRemainsSubjectToLocalOrdinary : Prop
  indultProvidesOtherwiseForHabit : Prop
  memberPermittedToWearHabit : Prop

/- The archived and 2022 §1 texts differ at the ordinary grant limit.
   These predicates describe permission and reserved competence, not an
   automatically granted indult or a certified applicable version. -/
structure VoluntaryExclaustrationCase where
  perpetuallyProfessed : Prop
  supremeModeratorActs : Prop
  graveCause : Prop
  councilConsent : Prop
  requestedYears : Nat
  cleric : Prop
  localOrdinaryPriorConsent : Prop
  isExtension : Prop
  instituteOfDiocesanRight : Prop
  holySeeActs : Prop
  diocesanBishopActs : Prop

def CommonOrdinaryExclaustrationConditions
    (c : VoluntaryExclaustrationCase) : Prop :=
  c.perpetuallyProfessed ∧ c.supremeModeratorActs ∧ c.graveCause ∧
    c.councilConsent ∧ (¬ c.cleric ∨ c.localOrdinaryPriorConsent)

def OrdinaryExclaustrationByCanon686p1Archive
    (c : VoluntaryExclaustrationCase) : Prop :=
  CommonOrdinaryExclaustrationConditions c ∧ c.requestedYears ≤ 3 ∧
    ¬ c.isExtension

def OrdinaryExclaustrationByCanon686p1Revised2022
    (c : VoluntaryExclaustrationCase) : Prop :=
  CommonOrdinaryExclaustrationConditions c ∧ c.requestedYears ≤ 5 ∧
    ¬ c.isExtension

def ReservedExclaustrationAuthorityByCanon686p1
    (c : VoluntaryExclaustrationCase) : Prop :=
  c.holySeeActs ∨
    (c.instituteOfDiocesanRight ∧ c.diocesanBishopActs)

def ArchiveExtensionOrOverlimitByCanon686p1
    (c : VoluntaryExclaustrationCase) : Prop :=
  (c.isExtension ∨ 3 < c.requestedYears) ∧
    ReservedExclaustrationAuthorityByCanon686p1 c

def RevisedExtensionOrOverlimitByCanon686p1
    (c : VoluntaryExclaustrationCase) : Prop :=
  (c.isExtension ∨ 5 < c.requestedYears) ∧
    ReservedExclaustrationAuthorityByCanon686p1 c

def NunExclaustrationByCanon686p2 (c : ExclaustrationCase) : Prop :=
  c.nun → c.apostolicSeeGrantsIndult

def ImposedExclaustrationByCanon686p3 (c : ExclaustrationCase) : Prop :=
  (c.majorSuperiorAndCouncilImpose ∧ c.graveExternalCause ∧ c.localOrdinaryRequestsImposedExclaustration) →
    (c.apostolicSeeGrantsImposedExclaustration ∧ c.equityAndCharityObserved)

def ExclaustratedObligationsByCanon687 (c : ExclaustrationCase) : Prop :=
  ((c.exclaustratedMember ∧ c.obligationsIncompatibleWithExclaustration) →
    c.incompatibleObligationsReleased) ∧
    (c.exclaustratedMember → c.memberRemainsDependentOnAndUnderCareOfSuperiors) ∧
    ((c.exclaustratedMember ∧ c.cleric) → c.clericRemainsSubjectToLocalOrdinary) ∧
    ((c.exclaustratedMember ∧ ¬ c.indultProvidesOtherwiseForHabit) →
      c.memberPermittedToWearHabit)

theorem archive_ordinary_exclaustration_has_three_year_limit
    (c : VoluntaryExclaustrationCase)
    (h : OrdinaryExclaustrationByCanon686p1Archive c) :
    c.requestedYears ≤ 3 := h.2.1

theorem revised_four_year_request_is_new_ordinary_window
    (c : VoluntaryExclaustrationCase)
    (conditions : CommonOrdinaryExclaustrationConditions c)
    (fourYears : c.requestedYears = 4)
    (notExtension : ¬ c.isExtension) :
    OrdinaryExclaustrationByCanon686p1Revised2022 c ∧
      ¬ OrdinaryExclaustrationByCanon686p1Archive c := by
  constructor
  · exact ⟨conditions, by omega, notExtension⟩
  · intro old
    have oldLimit := old.2.1
    omega

theorem revised_ordinary_exclaustration_excludes_over_five_years
    (c : VoluntaryExclaustrationCase)
    (overFive : 5 < c.requestedYears) :
    ¬ OrdinaryExclaustrationByCanon686p1Revised2022 c := by
  intro revised
  have limit := revised.2.1
  omega

theorem cleric_without_prior_consent_has_no_ordinary_exclaustration_route
    (c : VoluntaryExclaustrationCase)
    (cleric : c.cleric)
    (noPriorConsent : ¬ c.localOrdinaryPriorConsent) :
    ¬ OrdinaryExclaustrationByCanon686p1Archive c ∧
      ¬ OrdinaryExclaustrationByCanon686p1Revised2022 c := by
  constructor <;> intro route
  · rcases route.1.2.2.2.2 with notCleric | prior
    · exact notCleric cleric
    · exact noPriorConsent prior
  · rcases route.1.2.2.2.2 with notCleric | prior
    · exact notCleric cleric
    · exact noPriorConsent prior

theorem archive_extension_needs_reserved_authority
    (c : VoluntaryExclaustrationCase)
    (h : ArchiveExtensionOrOverlimitByCanon686p1 c) :
    ReservedExclaustrationAuthorityByCanon686p1 c := h.2

theorem revised_extension_needs_reserved_authority
    (c : VoluntaryExclaustrationCase)
    (h : RevisedExtensionOrOverlimitByCanon686p1 c) :
    ReservedExclaustrationAuthorityByCanon686p1 c := h.2

theorem no_holy_see_or_diocesan_bishop_blocks_reserved_route
    (c : VoluntaryExclaustrationCase)
    (noSee : ¬ c.holySeeActs)
    (noBishop : ¬ c.diocesanBishopActs) :
    ¬ ReservedExclaustrationAuthorityByCanon686p1 c := by
  intro route
  rcases route with see | ⟨_, bishop⟩
  · exact noSee see
  · exact noBishop bishop

theorem canon686p2_nun_exclaustration_indult_is_reserved_to_apostolic_see
    (c : ExclaustrationCase) (h : NunExclaustrationByCanon686p2 c)
    (nun : c.nun) : c.apostolicSeeGrantsIndult := h nun

theorem canon686p3_imposed_exclaustration_requires_grave_external_cause_and_see_grant
    (c : ExclaustrationCase) (h : ImposedExclaustrationByCanon686p3 c)
    (superiorAndCouncil : c.majorSuperiorAndCouncilImpose) (cause : c.graveExternalCause)
    (ordinaryRequest : c.localOrdinaryRequestsImposedExclaustration) :
    c.apostolicSeeGrantsImposedExclaustration ∧ c.equityAndCharityObserved :=
  h ⟨superiorAndCouncil, cause, ordinaryRequest⟩

theorem exclaustration_releases_only_incompatible_obligations
    (c : ExclaustrationCase) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) (incompatible : c.obligationsIncompatibleWithExclaustration) :
    c.incompatibleObligationsReleased := h.1 ⟨member, incompatible⟩

theorem canon687_exclaustrated_member_remains_under_superior_care
    (c : ExclaustrationCase) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) :
    c.memberRemainsDependentOnAndUnderCareOfSuperiors := h.2.1 member

theorem canon687_exclaustrated_cleric_remains_subject_to_local_ordinary
    (c : ExclaustrationCase) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) (cleric : c.cleric) :
    c.clericRemainsSubjectToLocalOrdinary := h.2.2.1 ⟨member, cleric⟩

theorem canon687_exclaustrated_member_may_wear_habit_unless_indult_provides_otherwise
    (c : ExclaustrationCase) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) (noIndultException : ¬ c.indultProvidesOtherwiseForHabit) :
    c.memberPermittedToWearHabit := h.2.2.2 ⟨member, noIndultException⟩

structure DepartureCase where
  temporaryProfessionExpired : Prop
  memberPetitionsDeparture : Prop
  graveCauseForTemporaryDeparture : Prop
  competentAuthorityGrantsIndult : Prop
  perpetuallyProfessed : Prop
  supremeModeratorPetitionsWithCouncilConsent : Prop
  apostolicSeeCompetent : Prop
  indultGranted : Prop
  indultNotRejectedAtNotification : Prop
  indultTakesEffectOnNotification : Prop
  cleric : Prop
  acceptingBishopIncardinates : Prop
  clericalIndultGranted : Prop
  memberFreelyLeavesAfterExpiry : Prop
  veryGraveCauseForPerpetualDeparture : Prop
  pontificalInstitute : Prop
  diocesanInstitute : Prop
  apostolicSeeGrantsPerpetualDepartureIndult : Prop
  bishopOfAssignmentDioceseGrantsDepartureIndult : Prop
  bishopReceivesClericAdExperimentum : Prop
  fiveYearsOfExperimentCompleted : Prop
  bishopRefusesIncardination : Prop
  incardinatedByEffluxOfFiveYears : Prop

def TemporaryProfessionDepartureByCanon688p1 (d : DepartureCase) : Prop :=
  (d.temporaryProfessionExpired ∧ d.memberPetitionsDeparture) → d.memberFreelyLeavesAfterExpiry

/- C.688 §2 states a permission and a confirmation condition, not that the
   petition itself causes an indult to be granted. The two textual versions
   give different scopes for the bishop's confirmation. -/
structure TemporaryDepartureIndultCase where
  temporaryProfessionOngoing : Prop
  graveCause : Prop
  petitionsToLeave : Prop
  instituteOfPontificalRight : Prop
  instituteOfDiocesanRight : Prop
  autonomousMonasteryCanon615 : Prop
  supremeModeratorCompetent : Prop
  councilConsent : Prop
  bishopOfHouseAssignmentConfirms : Prop

def CommonTemporaryDepartureConditions
    (d : TemporaryDepartureIndultCase) : Prop :=
  d.temporaryProfessionOngoing ∧ d.graveCause ∧ d.petitionsToLeave

def ArchivePontificalDeparturePermissionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  CommonTemporaryDepartureConditions d ∧
    d.instituteOfPontificalRight ∧ d.supremeModeratorCompetent ∧
    d.councilConsent

def ArchiveConfirmationConditionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  (d.instituteOfDiocesanRight ∨ d.autonomousMonasteryCanon615) →
    d.bishopOfHouseAssignmentConfirms

def RevisedDeparturePermissionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  CommonTemporaryDepartureConditions d ∧
    d.supremeModeratorCompetent ∧ d.councilConsent

def RevisedConfirmationConditionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  d.autonomousMonasteryCanon615 → d.bishopOfHouseAssignmentConfirms

def PerpetualDeparturePetitionByCanon691p1 (d : DepartureCase) : Prop :=
  (d.perpetuallyProfessed ∧ d.veryGraveCauseForPerpetualDeparture ∧
    d.supremeModeratorPetitionsWithCouncilConsent) → d.apostolicSeeCompetent

def PerpetualDepartureAuthorityByCanon691p2 (d : DepartureCase) : Prop :=
  (d.pontificalInstitute → d.apostolicSeeGrantsPerpetualDepartureIndult) ∧
    (d.diocesanInstitute → d.bishopOfAssignmentDioceseGrantsDepartureIndult)

def IndultEffectByCanon692 (d : DepartureCase) : Prop :=
  (d.indultGranted ∧ d.indultNotRejectedAtNotification) → d.indultTakesEffectOnNotification

def ClericDepartureByCanon693 (d : DepartureCase) : Prop :=
  d.cleric → d.clericalIndultGranted →
    (d.acceptingBishopIncardinates ∨ d.bishopReceivesClericAdExperimentum)

def AdExperimentumIncardinationByCanon693 (d : DepartureCase) : Prop :=
  (d.bishopReceivesClericAdExperimentum ∧ d.fiveYearsOfExperimentCompleted ∧
    ¬ d.bishopRefusesIncardination) → d.incardinatedByEffluxOfFiveYears

theorem temporary_profession_expiry_and_petition_allow_departure
    (d : DepartureCase) (h : TemporaryProfessionDepartureByCanon688p1 d)
    (expired : d.temporaryProfessionExpired) (petition : d.memberPetitionsDeparture) :
    d.memberFreelyLeavesAfterExpiry := h ⟨expired, petition⟩

theorem archive_pontifical_departure_requires_moderator_and_council
    (d : TemporaryDepartureIndultCase)
    (h : ArchivePontificalDeparturePermissionByCanon688p2 d) :
    d.supremeModeratorCompetent ∧ d.councilConsent :=
  ⟨h.2.2.1, h.2.2.2⟩

theorem archive_diocesan_or_monastery_indult_needs_confirmation
    (d : TemporaryDepartureIndultCase)
    (h : ArchiveConfirmationConditionByCanon688p2 d)
    (specified : d.instituteOfDiocesanRight ∨
      d.autonomousMonasteryCanon615) :
    d.bishopOfHouseAssignmentConfirms := h specified

theorem revised_temporary_departure_requires_grave_cause_and_council
    (d : TemporaryDepartureIndultCase)
    (h : RevisedDeparturePermissionByCanon688p2 d) :
    d.graveCause ∧ d.supremeModeratorCompetent ∧ d.councilConsent :=
  ⟨h.1.2.1, h.2.1, h.2.2⟩

theorem revised_autonomous_monastery_indult_needs_confirmation
    (d : TemporaryDepartureIndultCase)
    (h : RevisedConfirmationConditionByCanon688p2 d)
    (monastery : d.autonomousMonasteryCanon615) :
    d.bishopOfHouseAssignmentConfirms := h monastery

theorem revised_diocesan_nonmonastery_route_differs_from_archive
    (d : TemporaryDepartureIndultCase)
    (common : CommonTemporaryDepartureConditions d)
    (moderator : d.supremeModeratorCompetent)
    (consent : d.councilConsent)
    (diocesan : d.instituteOfDiocesanRight)
    (notMonastery : ¬ d.autonomousMonasteryCanon615)
    (notConfirmed : ¬ d.bishopOfHouseAssignmentConfirms) :
    RevisedDeparturePermissionByCanon688p2 d ∧
      RevisedConfirmationConditionByCanon688p2 d ∧
      ¬ ArchiveConfirmationConditionByCanon688p2 d := by
  refine ⟨⟨common, moderator, consent⟩, ?_, ?_⟩
  · intro monastery
    exact False.elim (notMonastery monastery)
  · intro archive
    exact notConfirmed (archive (Or.inl diocesan))

theorem perpetual_departure_indult_is_sought_through_supreme_moderator
    (d : DepartureCase) (h : PerpetualDeparturePetitionByCanon691p1 d)
    (perpetual : d.perpetuallyProfessed) (veryGraveCause : d.veryGraveCauseForPerpetualDeparture)
    (petition : d.supremeModeratorPetitionsWithCouncilConsent) :
    d.apostolicSeeCompetent := h ⟨perpetual, veryGraveCause, petition⟩

theorem canon691p2_perpetual_departure_authority_tracks_institute_right
    (d : DepartureCase) (h : PerpetualDepartureAuthorityByCanon691p2 d)
    (pontifical : d.pontificalInstitute) (diocesan : d.diocesanInstitute) :
    d.apostolicSeeGrantsPerpetualDepartureIndult ∧ d.bishopOfAssignmentDioceseGrantsDepartureIndult :=
  ⟨h.1 pontifical, h.2 diocesan⟩

theorem departure_indult_takes_effect_at_notification_if_not_rejected
    (d : DepartureCase) (h : IndultEffectByCanon692 d)
    (granted : d.indultGranted) (notRejected : d.indultNotRejectedAtNotification) :
    d.indultTakesEffectOnNotification := h ⟨granted, notRejected⟩

theorem cleric_departure_indult_requires_incardination_or_ad_experimentum
    (d : DepartureCase) (h : ClericDepartureByCanon693 d)
    (cleric : d.cleric) (indult : d.clericalIndultGranted) :
    d.acceptingBishopIncardinates ∨ d.bishopReceivesClericAdExperimentum := h cleric indult

theorem canon693p2_ad_experimentum_cleric_is_incardinated_after_five_years_absent_refusal
    (d : DepartureCase) (h : AdExperimentumIncardinationByCanon693 d)
    (received : d.bishopReceivesClericAdExperimentum)
    (fiveYears : d.fiveYearsOfExperimentCompleted)
    (notRefused : ¬ d.bishopRefusesIncardination) : d.incardinatedByEffluxOfFiveYears :=
  h ⟨received, fiveYears, notRefused⟩

structure TemporaryProfessionContinuation where
  temporaryProfessionCompleted : Prop
  justCause : Prop
  competentMajorSuperior : Prop
  councilHeard : Prop
  excludedFromRenewal : Prop
  illnessAfterProfession : Prop
  expertJudgmentUnsuitableForInstituteLife : Prop
  instituteNegligenceOrWorkCausedIllness : Prop
  mentalIncapacityDuringTemporaryVows : Prop
  memberDismissedForIncapacity : Prop
  legitimatelyDepartedAfterNovitiateOrProfession : Prop
  supremeModeratorReadmits : Prop
  moderatorCouncilConsents : Prop
  newNovitiateRequired : Prop
  adequatePreProfessionProbationSet : Prop
  temporaryVowPeriodBeforePerpetualSet : Prop
  monasterySuiIuris : Prop
  suiIurisSuperiorReadmits : Prop

def ExclusionByCanon689p1 (c : TemporaryProfessionContinuation) : Prop :=
  (c.temporaryProfessionCompleted ∧ c.justCause ∧ c.competentMajorSuperior ∧ c.councilHeard) →
    c.excludedFromRenewal

def IllnessExclusionByCanon689p2 (c : TemporaryProfessionContinuation) : Prop :=
  (c.illnessAfterProfession ∧ c.expertJudgmentUnsuitableForInstituteLife ∧
    ¬ c.instituteNegligenceOrWorkCausedIllness) → c.excludedFromRenewal

def IncapacityProtectionByCanon689p3 (c : TemporaryProfessionContinuation) : Prop :=
  c.mentalIncapacityDuringTemporaryVows → ¬ c.memberDismissedForIncapacity

def ReadmissionByCanon690p1 (c : TemporaryProfessionContinuation) : Prop :=
  (c.legitimatelyDepartedAfterNovitiateOrProfession ∧ c.supremeModeratorReadmits ∧
    c.moderatorCouncilConsents) →
    (¬ c.newNovitiateRequired ∧ c.adequatePreProfessionProbationSet ∧ c.temporaryVowPeriodBeforePerpetualSet)

def ReadmissionByCanon690p2 (c : TemporaryProfessionContinuation) : Prop :=
  c.monasterySuiIuris → c.suiIurisSuperiorReadmits

theorem canon689p1_just_cause_after_temporary_profession_allows_nonrenewal
    (c : TemporaryProfessionContinuation) (h : ExclusionByCanon689p1 c)
    (completed : c.temporaryProfessionCompleted) (cause : c.justCause)
    (superior : c.competentMajorSuperior) (heard : c.councilHeard) : c.excludedFromRenewal :=
  h ⟨completed, cause, superior, heard⟩

theorem canon689p2_expert_confirmed_illness_can_preclude_renewal_unless_institute_caused
    (c : TemporaryProfessionContinuation) (h : IllnessExclusionByCanon689p2 c)
    (illness : c.illnessAfterProfession) (expert : c.expertJudgmentUnsuitableForInstituteLife)
    (notInstituteCaused : ¬ c.instituteNegligenceOrWorkCausedIllness) : c.excludedFromRenewal :=
  h ⟨illness, expert, notInstituteCaused⟩

theorem canon689p3_temporary_vowed_member_is_not_dismissed_for_incapacity
    (c : TemporaryProfessionContinuation) (h : IncapacityProtectionByCanon689p3 c)
    (incapacity : c.mentalIncapacityDuringTemporaryVows) : ¬ c.memberDismissedForIncapacity := h incapacity

theorem canon690p1_readmission_waives_repeat_novitiate_but_sets_probation
    (c : TemporaryProfessionContinuation) (h : ReadmissionByCanon690p1 c)
    (departed : c.legitimatelyDepartedAfterNovitiateOrProfession)
    (readmitted : c.supremeModeratorReadmits) (consent : c.moderatorCouncilConsents) :
    ¬ c.newNovitiateRequired ∧ c.adequatePreProfessionProbationSet ∧ c.temporaryVowPeriodBeforePerpetualSet :=
  h ⟨departed, readmitted, consent⟩

theorem canon690p2_sui_iuris_monastery_superior_may_readmit
    (c : TemporaryProfessionContinuation) (h : ReadmissionByCanon690p2 c)
    (monastery : c.monasterySuiIuris) : c.suiIurisSuperiorReadmits := h monastery

structure ReligiousSeparationReport where
  memberSeparatedFromInstituteInAnyWay : Prop
  memberIncludedInCanon592p1Report : Prop
  reportSentToApostolicSee : Prop

def SeparationReportByCanon704 (r : ReligiousSeparationReport) : Prop :=
  r.memberSeparatedFromInstituteInAnyWay →
    (r.memberIncludedInCanon592p1Report ∧ r.reportSentToApostolicSee)

structure ReligiousBishopStatusAndGoods where
  religiousRaisedToEpiscopate : Prop
  remainsMemberOfInstitute : Prop
  subjectOnlyToRomanPontiffByObedience : Prop
  obligationJudgedPrudentlyIncompatible : Prop
  boundByIncompatibleObligation : Prop
  lostOwnershipByProfession : Prop
  goodsAccruingToBishop : Prop
  useRevenueAndAdministrationForBishop : Prop
  personOfCanon381p2Category : Prop
  diocesanChurchAcquiresProperty : Prop
  instituteCapableOfPossession : Prop
  instituteAcquiresProperty : Prop
  apostolicSeeAcquiresProperty : Prop
  notLostOwnershipByProfession : Prop
  recoversPriorGoodsUseRevenueAdministration : Prop
  laterGoodsAccrueFullyToBishop : Prop
  goodsDoNotAccruePersonally : Prop
  donorIntentionObserved : Prop
  retiredReligiousBishop : Prop
  apostolicSeeProvidedResidenceOtherwise : Prop
  residencePlaceChosenOutsideInstituteHouse : Prop
  servedDiocese : Prop
  appropriateAndWorthySupportProvided : Prop
  instituteWishesToProvideSupport : Prop
  instituteProvidesSupport : Prop
  apostolicSeeProvidesSupportAnotherWay : Prop

def ReligiousBishopByCanon705 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.religiousRaisedToEpiscopate →
    (b.remainsMemberOfInstitute ∧ b.subjectOnlyToRomanPontiffByObedience ∧
      (b.obligationJudgedPrudentlyIncompatible → ¬ b.boundByIncompatibleObligation))

def GoodsOfReligiousBishopByCanon706p1 (b : ReligiousBishopStatusAndGoods) : Prop :=
  (b.lostOwnershipByProfession ∧ b.goodsAccruingToBishop) →
    (b.useRevenueAndAdministrationForBishop ∧
      (b.personOfCanon381p2Category → b.diocesanChurchAcquiresProperty) ∧
      (¬ b.personOfCanon381p2Category →
        (b.instituteCapableOfPossession → b.instituteAcquiresProperty) ∧
        (¬ b.instituteCapableOfPossession → b.apostolicSeeAcquiresProperty)))

def GoodsOfReligiousBishopByCanon706p2 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.notLostOwnershipByProfession →
    (b.recoversPriorGoodsUseRevenueAdministration ∧ b.laterGoodsAccrueFullyToBishop)

def DonorIntentionByCanon706p3 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.goodsDoNotAccruePersonally → b.donorIntentionObserved

def GoodsOfReligiousBishopByCanon706 (b : ReligiousBishopStatusAndGoods) : Prop :=
  GoodsOfReligiousBishopByCanon706p1 b ∧ GoodsOfReligiousBishopByCanon706p2 b ∧ DonorIntentionByCanon706p3 b

def RetiredReligiousBishopResidenceByCanon707p1 (b : ReligiousBishopStatusAndGoods) : Prop :=
  (b.retiredReligiousBishop ∧ ¬ b.apostolicSeeProvidedResidenceOtherwise) →
    b.residencePlaceChosenOutsideInstituteHouse

def RetiredReligiousBishopSupportByCanon707p2 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.servedDiocese →
    (b.appropriateAndWorthySupportProvided ∧
      (b.instituteWishesToProvideSupport → b.instituteProvidesSupport) ∧
      (¬ b.instituteWishesToProvideSupport → b.apostolicSeeProvidesSupportAnotherWay))

theorem canon704_separated_religious_are_included_in_report_to_apostolic_see
    (r : ReligiousSeparationReport) (h : SeparationReportByCanon704 r)
    (separated : r.memberSeparatedFromInstituteInAnyWay) :
    r.memberIncludedInCanon592p1Report ∧ r.reportSentToApostolicSee := h separated

theorem canon705_raised_religious_bishop_remains_member_and_obeys_only_pontiff
    (b : ReligiousBishopStatusAndGoods) (h : ReligiousBishopByCanon705 b)
    (raised : b.religiousRaisedToEpiscopate) :
    b.remainsMemberOfInstitute ∧ b.subjectOnlyToRomanPontiffByObedience ∧
      (b.obligationJudgedPrudentlyIncompatible → ¬ b.boundByIncompatibleObligation) := h raised

theorem canon706_religious_bishop_goods_respect_profession_status_and_donor_intent
    (b : ReligiousBishopStatusAndGoods) (h : GoodsOfReligiousBishopByCanon706 b) :
    GoodsOfReligiousBishopByCanon706p1 b ∧ GoodsOfReligiousBishopByCanon706p2 b ∧
      DonorIntentionByCanon706p3 b := h

theorem canon706p1_goods_accruing_after_ownership_loss_follow_capacity_and_office
    (b : ReligiousBishopStatusAndGoods) (h : GoodsOfReligiousBishopByCanon706p1 b)
    (lost : b.lostOwnershipByProfession) (accrued : b.goodsAccruingToBishop) :
    b.useRevenueAndAdministrationForBishop ∧
      (b.personOfCanon381p2Category → b.diocesanChurchAcquiresProperty) ∧
      (¬ b.personOfCanon381p2Category →
        (b.instituteCapableOfPossession → b.instituteAcquiresProperty) ∧
        (¬ b.instituteCapableOfPossession → b.apostolicSeeAcquiresProperty)) := h ⟨lost, accrued⟩

theorem canon706p2_retained_ownership_restores_goods_and_assigns_later_accrual
    (b : ReligiousBishopStatusAndGoods) (h : GoodsOfReligiousBishopByCanon706p2 b)
    (notLost : b.notLostOwnershipByProfession) :
    b.recoversPriorGoodsUseRevenueAdministration ∧ b.laterGoodsAccrueFullyToBishop := h notLost

theorem canon706p3_donor_intention_controls_nonpersonal_accruals
    (b : ReligiousBishopStatusAndGoods) (h : DonorIntentionByCanon706p3 b)
    (nonpersonal : b.goodsDoNotAccruePersonally) : b.donorIntentionObserved := h nonpersonal

theorem canon707p1_retired_bishop_may_choose_outside_residence_unless_see_provides_otherwise
    (b : ReligiousBishopStatusAndGoods) (h : RetiredReligiousBishopResidenceByCanon707p1 b)
    (retired : b.retiredReligiousBishop) (noSeeProvision : ¬ b.apostolicSeeProvidedResidenceOtherwise) :
    b.residencePlaceChosenOutsideInstituteHouse := h ⟨retired, noSeeProvision⟩

theorem canon707p2_diocesan_service_support_is_assured_through_institute_or_see
    (b : ReligiousBishopStatusAndGoods) (h : RetiredReligiousBishopSupportByCanon707p2 b)
    (served : b.servedDiocese) :
    b.appropriateAndWorthySupportProvided ∧
      (b.instituteWishesToProvideSupport → b.instituteProvidesSupport) ∧
      (¬ b.instituteWishesToProvideSupport → b.apostolicSeeProvidesSupportAnotherWay) := h served

end CanonLaw.Stage4.ReligiousSeparation
