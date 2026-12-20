import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.Governance

/-! Book II, cc.686-693. Exclaustration, departure, and clerical incardination
are distinct transitions; dismissal and penal procedures remain for qualified
review. -/
namespace CanonLaw.Stage4.ReligiousSeparation

inductive ReligiousInstituteRight
  | pontifical
  | diocesan
  | other
  deriving DecidableEq

inductive ExclaustrationImposingAuthority
  | holySee
  | diocesanBishop
  | other
  deriving DecidableEq

structure ExclaustrationCase where
  supremeModerator : Prop
  graveCause : Prop
  councilConsent : Prop
  indultOfExclaustrationGranted : Prop
  nun : Prop
  exclaustrationIndultGrantorIsApostolicSee : Prop
  subjectIsMemberOfInstitute : Prop
  subjectInstituteRight : ReligiousInstituteRight
  supremeModeratorPetitionsImposedExclaustration : Prop
  supremeModeratorsOwnCouncilConsentsToPetition : Prop
  graveCausesForImposedExclaustration : Prop
  equityObservedInImposition : Prop
  charityObservedInImposition : Prop
  imposedExclaustrationOccurs : Prop
  imposingAuthority : ExclaustrationImposingAuthority

/- The archived and 2022 §1 texts differ at the ordinary grant limit.
   These predicates describe permission and reserved competence, not an
   automatically granted indult or a certified applicable version. -/
structure VoluntaryExclaustrationCase where
  perpetuallyProfessed : Prop
  supremeModeratorActs : Prop
  graveCause : Prop
  supremeModeratorsOwnCouncilConsents : Prop
  requestedYears : Nat
  requestedResidualTimeAfterCompletedYears : Prop
  cleric : Prop
  ordinaryOfIntendedResidencePriorConsent : Prop
  isExtension : Prop
  instituteOfDiocesanRight : Prop
  holySeeActs : Prop
  diocesanBishopActs : Prop

def CommonOrdinaryExclaustrationConditions
    (c : VoluntaryExclaustrationCase) : Prop :=
  c.perpetuallyProfessed ∧ c.supremeModeratorActs ∧ c.graveCause ∧
    c.supremeModeratorsOwnCouncilConsents ∧ (¬ c.cleric ∨ c.ordinaryOfIntendedResidencePriorConsent)

/-- Completed years with an explicit residual-duration flag; calendar reckoning
is supplied separately. -/
def ExclaustrationDurationWithinYearLimit (c : VoluntaryExclaustrationCase) (limit : Nat) : Prop :=
  c.requestedYears ≤ limit ∧
    (c.requestedYears = limit → ¬ c.requestedResidualTimeAfterCompletedYears)

def ExclaustrationDurationExceedsYearLimit (c : VoluntaryExclaustrationCase) (limit : Nat) : Prop :=
  limit < c.requestedYears ∨
    (c.requestedYears = limit ∧ c.requestedResidualTimeAfterCompletedYears)

def OrdinaryExclaustrationByCanon686p1Archive
    (c : VoluntaryExclaustrationCase) : Prop :=
  CommonOrdinaryExclaustrationConditions c ∧ ExclaustrationDurationWithinYearLimit c 3 ∧
    ¬ c.isExtension

def OrdinaryExclaustrationByCanon686p1Revised2022
    (c : VoluntaryExclaustrationCase) : Prop :=
  CommonOrdinaryExclaustrationConditions c ∧ ExclaustrationDurationWithinYearLimit c 5 ∧
    ¬ c.isExtension

def ReservedExclaustrationAuthorityByCanon686p1
    (c : VoluntaryExclaustrationCase) : Prop :=
  c.holySeeActs ∨
    (c.instituteOfDiocesanRight ∧ c.diocesanBishopActs)

def ArchiveExtensionOrOverlimitByCanon686p1
    (c : VoluntaryExclaustrationCase) : Prop :=
  (c.isExtension ∨ ExclaustrationDurationExceedsYearLimit c 3) ∧
    ReservedExclaustrationAuthorityByCanon686p1 c

def RevisedExtensionOrOverlimitByCanon686p1
    (c : VoluntaryExclaustrationCase) : Prop :=
  (c.isExtension ∨ ExclaustrationDurationExceedsYearLimit c 5) ∧
    ReservedExclaustrationAuthorityByCanon686p1 c

def NunExclaustrationByCanon686p2 (c : ExclaustrationCase) : Prop :=
  c.nun ∧ c.indultOfExclaustrationGranted → c.exclaustrationIndultGrantorIsApostolicSee

def ImposedExclaustrationAuthorizedByCanon686p3 (c : ExclaustrationCase)
    (authority : ExclaustrationImposingAuthority) : Prop :=
  c.subjectIsMemberOfInstitute ∧ c.supremeModeratorPetitionsImposedExclaustration ∧
    c.supremeModeratorsOwnCouncilConsentsToPetition ∧ c.graveCausesForImposedExclaustration ∧
    c.equityObservedInImposition ∧ c.charityObservedInImposition ∧
    ((c.subjectInstituteRight = .pontifical ∧ authority = .holySee) ∨
      (c.subjectInstituteRight = .diocesan ∧ authority = .diocesanBishop))

def ImposedExclaustrationByCanon686p3 (c : ExclaustrationCase) : Prop :=
  c.imposedExclaustrationOccurs → ImposedExclaustrationAuthorizedByCanon686p3 c c.imposingAuthority

structure ExclaustratedMemberStatus (Obligation : Type) where
  exclaustratedMember : Prop
  obligationIncompatibleWithNewLife : Obligation → Prop
  memberExoneratedFromObligation : Obligation → Prop
  memberRemainsDependentOnOwnSuperiors : Prop
  memberRemainsUnderCareOfOwnSuperiors : Prop
  memberRemainsDependentOnLocalOrdinary : Prop
  memberRemainsUnderCareOfLocalOrdinary : Prop
  indultProvidesOtherwiseForHabit : Prop
  memberMayWearInstituteHabit : Prop
  memberHasActiveVoice : Prop
  memberHasPassiveVoice : Prop

/-- Local ordinary's dependence and care apply to the exclaustrated member generally,
with the source particularly emphasizing clerics. -/
def ExclaustratedObligationsByCanon687 {Obligation : Type} (c : ExclaustratedMemberStatus Obligation) : Prop :=
  c.exclaustratedMember →
    (∀ obligation, c.obligationIncompatibleWithNewLife obligation →
      c.memberExoneratedFromObligation obligation) ∧
    c.memberRemainsDependentOnOwnSuperiors ∧ c.memberRemainsUnderCareOfOwnSuperiors ∧
    c.memberRemainsDependentOnLocalOrdinary ∧ c.memberRemainsUnderCareOfLocalOrdinary ∧
    (¬ c.indultProvidesOtherwiseForHabit → c.memberMayWearInstituteHabit) ∧
    ¬ c.memberHasActiveVoice ∧ ¬ c.memberHasPassiveVoice

theorem archive_ordinary_exclaustration_has_three_year_limit
    (c : VoluntaryExclaustrationCase)
    (h : OrdinaryExclaustrationByCanon686p1Archive c) :
    c.requestedYears ≤ 3 := h.2.1.1

theorem archive_ordinary_exclaustration_excludes_three_years_with_residual_time
    (c : VoluntaryExclaustrationCase) (three : c.requestedYears = 3)
    (residual : c.requestedResidualTimeAfterCompletedYears) :
    ¬ OrdinaryExclaustrationByCanon686p1Archive c :=
  fun h => h.2.1.2 three residual

theorem revised_four_year_request_is_new_ordinary_window
    (c : VoluntaryExclaustrationCase)
    (conditions : CommonOrdinaryExclaustrationConditions c)
    (fourYears : c.requestedYears = 4)
    (notExtension : ¬ c.isExtension) :
    OrdinaryExclaustrationByCanon686p1Revised2022 c ∧
      ¬ OrdinaryExclaustrationByCanon686p1Archive c := by
  constructor
  · refine ⟨conditions, ⟨by omega, ?_⟩, notExtension⟩
    intro exactlyFive
    omega
  · intro old
    have oldLimit := old.2.1.1
    omega

theorem revised_ordinary_exclaustration_excludes_over_five_years
    (c : VoluntaryExclaustrationCase)
    (overFive : 5 < c.requestedYears) :
    ¬ OrdinaryExclaustrationByCanon686p1Revised2022 c := by
  intro revised
  have limit := revised.2.1.1
  omega

theorem revised_ordinary_exclaustration_excludes_five_years_with_residual_time
    (c : VoluntaryExclaustrationCase) (five : c.requestedYears = 5)
    (residual : c.requestedResidualTimeAfterCompletedYears) :
    ¬ OrdinaryExclaustrationByCanon686p1Revised2022 c :=
  fun h => h.2.1.2 five residual

theorem cleric_without_prior_consent_has_no_ordinary_exclaustration_route
    (c : VoluntaryExclaustrationCase)
    (cleric : c.cleric)
    (noPriorConsent : ¬ c.ordinaryOfIntendedResidencePriorConsent) :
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
    (nun : c.nun) (granted : c.indultOfExclaustrationGranted) :
    c.exclaustrationIndultGrantorIsApostolicSee :=
  h ⟨nun, granted⟩

theorem canon686p3_imposed_exclaustration_requires_petition_council_cause_equity_charity_and_authority
    (c : ExclaustrationCase) (h : ImposedExclaustrationByCanon686p3 c)
    (imposed : c.imposedExclaustrationOccurs) :
    ImposedExclaustrationAuthorizedByCanon686p3 c c.imposingAuthority :=
  h imposed

theorem canon687_exclaustration_releases_incompatible_obligation
    {Obligation : Type} (c : ExclaustratedMemberStatus Obligation) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) (obligation : Obligation)
    (incompatible : c.obligationIncompatibleWithNewLife obligation) :
    c.memberExoneratedFromObligation obligation :=
  (h member).1 obligation incompatible

theorem canon687_exclaustrated_member_remains_under_superior_care
    {Obligation : Type} (c : ExclaustratedMemberStatus Obligation) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) :
    c.memberRemainsDependentOnOwnSuperiors ∧ c.memberRemainsUnderCareOfOwnSuperiors :=
  ⟨(h member).2.1, (h member).2.2.1⟩

theorem canon687_exclaustrated_member_remains_under_local_ordinary_dependence_and_care
    {Obligation : Type} (c : ExclaustratedMemberStatus Obligation) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) :
    c.memberRemainsDependentOnLocalOrdinary ∧ c.memberRemainsUnderCareOfLocalOrdinary :=
  ⟨(h member).2.2.2.1, (h member).2.2.2.2.1⟩

theorem canon687_exclaustrated_member_may_wear_habit_unless_indult_provides_otherwise
    {Obligation : Type} (c : ExclaustratedMemberStatus Obligation) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) (noIndultException : ¬ c.indultProvidesOtherwiseForHabit) :
    c.memberMayWearInstituteHabit :=
  (h member).2.2.2.2.2.1 noIndultException

theorem canon687_exclaustrated_member_lacks_active_and_passive_voice
    {Obligation : Type} (c : ExclaustratedMemberStatus Obligation) (h : ExclaustratedObligationsByCanon687 c)
    (member : c.exclaustratedMember) :
    ¬ c.memberHasActiveVoice ∧ ¬ c.memberHasPassiveVoice :=
  (h member).2.2.2.2.2.2


inductive PerpetualDepartureGrantor
  | apostolicSee
  | bishopOfAssignmentHouseDiocese
  | other
  deriving DecidableEq

structure DepartureCase where
  temporaryProfessionExpired : Prop
  memberWishesToLeaveAfterExpiry : Prop
  graveCauseForTemporaryDeparture : Prop
  competentAuthorityGrantsIndult : Prop
  perpetuallyProfessed : Prop
  perpetuallyProfessedMemberPetitionsDepartureIndult : Prop
  gravestCausesForPerpetualDeparture : Prop
  causesWeighedBeforeLord : Prop
  petitionPresentedToInstituteSupremeModerator : Prop
  sameModeratorTransmitsPetitionToCompetentAuthority : Prop
  moderatorsOwnOpinionAccompaniesPetition : Prop
  moderatorsOwnCouncilOpinionAccompaniesPetition : Prop
  indultGranted : Prop
  memberIsCleric : Prop
  bishopFoundBeforeGrantWhoIncardinatesMemberInHisDiocese : Prop
  bishopFoundBeforeGrantWhoReceivesMemberAdExperimentum : Prop
  memberLeavesUnderCanon688p1 : Prop
  instituteRightForDeparture : ReligiousInstituteRight
  perpetualDepartureGrantor : PerpetualDepartureGrantor
  bishopReceivesMemberAdExperimentum : Prop
  experimentCompletedYears : Nat
  receivingBishopRefusedMemberByEndOfFiveYears : Prop
  incardinatedByOperationOfLawInReceivingBishopsDioceseAtFiveYearMark : Prop

def TemporaryProfessionDepartureAuthorizedByCanon688p1 (d : DepartureCase) : Prop :=
  d.temporaryProfessionExpired ∧ d.memberWishesToLeaveAfterExpiry

def TemporaryProfessionDepartureByCanon688p1 (d : DepartureCase) : Prop :=
  d.memberLeavesUnderCanon688p1 → TemporaryProfessionDepartureAuthorizedByCanon688p1 d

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
  grantorIsCompetentSupremeModerator : Prop
  supremeModeratorsOwnCouncilConsents : Prop
  departureIndultGranted : Prop
  grantedDepartureIndultValid : Prop
  bishopOfHouseAssignmentConfirms : Prop

def CommonTemporaryDepartureConditions
    (d : TemporaryDepartureIndultCase) : Prop :=
  d.temporaryProfessionOngoing ∧ d.graveCause ∧ d.petitionsToLeave

def ArchivePontificalDeparturePermissionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  CommonTemporaryDepartureConditions d ∧
    d.instituteOfPontificalRight ∧ d.grantorIsCompetentSupremeModerator ∧
    d.supremeModeratorsOwnCouncilConsents

def ArchiveDepartureGrantByCanon688p2 (d : TemporaryDepartureIndultCase) : Prop :=
  d.departureIndultGranted →
    CommonTemporaryDepartureConditions d ∧
    (d.instituteOfPontificalRight → ArchivePontificalDeparturePermissionByCanon688p2 d)

def ArchiveConfirmationConditionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  d.departureIndultGranted ∧ d.grantedDepartureIndultValid ∧
    (d.instituteOfDiocesanRight ∨ d.autonomousMonasteryCanon615) →
    d.bishopOfHouseAssignmentConfirms

def RevisedDeparturePermissionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  CommonTemporaryDepartureConditions d ∧
    d.grantorIsCompetentSupremeModerator ∧ d.supremeModeratorsOwnCouncilConsents

def RevisedConfirmationConditionByCanon688p2
    (d : TemporaryDepartureIndultCase) : Prop :=
  d.departureIndultGranted ∧ d.grantedDepartureIndultValid ∧ d.autonomousMonasteryCanon615 →
    d.bishopOfHouseAssignmentConfirms

def RevisedDepartureGrantByCanon688p2 (d : TemporaryDepartureIndultCase) : Prop :=
  d.departureIndultGranted → RevisedDeparturePermissionByCanon688p2 d

def PerpetualDeparturePetitionByCanon691p1 (d : DepartureCase) : Prop :=
  (d.perpetuallyProfessed ∧ d.perpetuallyProfessedMemberPetitionsDepartureIndult →
    d.gravestCausesForPerpetualDeparture ∧ d.causesWeighedBeforeLord ∧
      d.petitionPresentedToInstituteSupremeModerator) ∧
  (d.perpetuallyProfessed ∧ d.petitionPresentedToInstituteSupremeModerator →
    d.sameModeratorTransmitsPetitionToCompetentAuthority ∧
      d.moderatorsOwnOpinionAccompaniesPetition ∧ d.moderatorsOwnCouncilOpinionAccompaniesPetition)

def PerpetualDepartureGrantorAuthorizedByCanon691p2 (d : DepartureCase)
    (grantor : PerpetualDepartureGrantor) : Prop :=
  (d.instituteRightForDeparture = .pontifical ∧ grantor = .apostolicSee) ∨
    (d.instituteRightForDeparture = .diocesan ∧
      (grantor = .apostolicSee ∨ grantor = .bishopOfAssignmentHouseDiocese))

def PerpetualDepartureAuthorityByCanon691p2 (d : DepartureCase) : Prop :=
  d.perpetuallyProfessed ∧ d.indultGranted →
    PerpetualDepartureGrantorAuthorizedByCanon691p2 d d.perpetualDepartureGrantor

structure DepartureIndultNotificationCase (Obligation : Type) where
  departureIndultLegitimatelyGranted : Prop
  memberNotifiedOfIndult : Prop
  memberRejectsIndultInActOfNotification : Prop
  memberDispensedFromVowsByOperationOfLaw : Prop
  obligationArisesFromProfession : Obligation → Prop
  memberDispensedFromObligationByOperationOfLaw : Obligation → Prop

def IndultDispensationConditionsByCanon692 {Obligation : Type}
    (d : DepartureIndultNotificationCase Obligation) : Prop :=
  d.departureIndultLegitimatelyGranted ∧ d.memberNotifiedOfIndult ∧
    ¬ d.memberRejectsIndultInActOfNotification

def IndultEffectByCanon692 {Obligation : Type} (d : DepartureIndultNotificationCase Obligation) : Prop :=
  IndultDispensationConditionsByCanon692 d →
    d.memberDispensedFromVowsByOperationOfLaw ∧
      (∀ obligation, d.obligationArisesFromProfession obligation →
        d.memberDispensedFromObligationByOperationOfLaw obligation)

def ClericDepartureByCanon693 (d : DepartureCase) : Prop :=
  d.memberIsCleric ∧ d.indultGranted →
    d.bishopFoundBeforeGrantWhoIncardinatesMemberInHisDiocese ∨
      d.bishopFoundBeforeGrantWhoReceivesMemberAdExperimentum

def AdExperimentumIncardinationByCanon693 (d : DepartureCase) : Prop :=
  d.memberIsCleric ∧ d.bishopReceivesMemberAdExperimentum ∧ 5 ≤ d.experimentCompletedYears ∧
    ¬ d.receivingBishopRefusedMemberByEndOfFiveYears →
      d.incardinatedByOperationOfLawInReceivingBishopsDioceseAtFiveYearMark

theorem canon688p1_profession_expiry_and_wish_authorize_departure
    (d : DepartureCase) (expired : d.temporaryProfessionExpired) (wishes : d.memberWishesToLeaveAfterExpiry) :
    TemporaryProfessionDepartureAuthorizedByCanon688p1 d :=
  ⟨expired, wishes⟩

theorem canon688p1_actual_departure_under_this_canon_follows_profession_expiry
    (d : DepartureCase) (h : TemporaryProfessionDepartureByCanon688p1 d)
    (leaves : d.memberLeavesUnderCanon688p1) : TemporaryProfessionDepartureAuthorizedByCanon688p1 d :=
  h leaves

theorem archive_pontifical_departure_requires_moderator_and_council
    (d : TemporaryDepartureIndultCase)
    (h : ArchivePontificalDeparturePermissionByCanon688p2 d) :
    d.grantorIsCompetentSupremeModerator ∧ d.supremeModeratorsOwnCouncilConsents :=
  ⟨h.2.2.1, h.2.2.2⟩

theorem archive_temporary_departure_grant_requires_common_and_pontifical_conditions
    (d : TemporaryDepartureIndultCase) (h : ArchiveDepartureGrantByCanon688p2 d)
    (granted : d.departureIndultGranted) :
    CommonTemporaryDepartureConditions d ∧
      (d.instituteOfPontificalRight → ArchivePontificalDeparturePermissionByCanon688p2 d) :=
  h granted

theorem archive_diocesan_or_monastery_indult_needs_confirmation
    (d : TemporaryDepartureIndultCase)
    (h : ArchiveConfirmationConditionByCanon688p2 d)
    (granted : d.departureIndultGranted) (valid : d.grantedDepartureIndultValid)
    (specified : d.instituteOfDiocesanRight ∨ d.autonomousMonasteryCanon615) :
    d.bishopOfHouseAssignmentConfirms :=
  h ⟨granted, valid, specified⟩

theorem revised_temporary_departure_requires_grave_cause_and_council
    (d : TemporaryDepartureIndultCase)
    (h : RevisedDeparturePermissionByCanon688p2 d) :
    d.graveCause ∧ d.grantorIsCompetentSupremeModerator ∧ d.supremeModeratorsOwnCouncilConsents :=
  ⟨h.1.2.1, h.2.1, h.2.2⟩

theorem revised_autonomous_monastery_indult_needs_confirmation
    (d : TemporaryDepartureIndultCase)
    (h : RevisedConfirmationConditionByCanon688p2 d)
    (granted : d.departureIndultGranted) (valid : d.grantedDepartureIndultValid)
    (monastery : d.autonomousMonasteryCanon615) :
    d.bishopOfHouseAssignmentConfirms :=
  h ⟨granted, valid, monastery⟩

theorem revised_temporary_departure_grant_requires_source_permission_conditions
    (d : TemporaryDepartureIndultCase) (h : RevisedDepartureGrantByCanon688p2 d)
    (granted : d.departureIndultGranted) : RevisedDeparturePermissionByCanon688p2 d :=
  h granted

theorem revised_diocesan_nonmonastery_route_differs_from_archive
    (d : TemporaryDepartureIndultCase)
    (common : CommonTemporaryDepartureConditions d)
    (moderator : d.grantorIsCompetentSupremeModerator)
    (consent : d.supremeModeratorsOwnCouncilConsents)
    (diocesan : d.instituteOfDiocesanRight)
    (notMonastery : ¬ d.autonomousMonasteryCanon615)
    (granted : d.departureIndultGranted) (valid : d.grantedDepartureIndultValid)
    (notConfirmed : ¬ d.bishopOfHouseAssignmentConfirms) :
    RevisedDeparturePermissionByCanon688p2 d ∧
      RevisedConfirmationConditionByCanon688p2 d ∧
      ¬ ArchiveConfirmationConditionByCanon688p2 d := by
  refine ⟨⟨common, moderator, consent⟩, ?_, ?_⟩
  · intro monastery
    exact False.elim (notMonastery monastery.2.2)
  · intro archive
    exact notConfirmed (archive ⟨granted, valid, Or.inl diocesan⟩)

theorem canon691p1_perpetual_departure_petition_requires_gravest_causes_considered_before_lord
    (d : DepartureCase) (h : PerpetualDeparturePetitionByCanon691p1 d)
    (perpetual : d.perpetuallyProfessed) (petition : d.perpetuallyProfessedMemberPetitionsDepartureIndult) :
    d.gravestCausesForPerpetualDeparture ∧ d.causesWeighedBeforeLord ∧
      d.petitionPresentedToInstituteSupremeModerator :=
  h.1 ⟨perpetual, petition⟩

theorem canon691p1_supreme_moderator_transmits_petition_with_own_and_council_opinions
    (d : DepartureCase) (h : PerpetualDeparturePetitionByCanon691p1 d)
    (perpetual : d.perpetuallyProfessed) (presented : d.petitionPresentedToInstituteSupremeModerator) :
    d.sameModeratorTransmitsPetitionToCompetentAuthority ∧
      d.moderatorsOwnOpinionAccompaniesPetition ∧ d.moderatorsOwnCouncilOpinionAccompaniesPetition :=
  h.2 ⟨perpetual, presented⟩

theorem canon691p2_perpetual_departure_authority_tracks_institute_right
    (d : DepartureCase) (h : PerpetualDepartureAuthorityByCanon691p2 d)
    (perpetual : d.perpetuallyProfessed) (granted : d.indultGranted) :
    PerpetualDepartureGrantorAuthorizedByCanon691p2 d d.perpetualDepartureGrantor :=
  h ⟨perpetual, granted⟩

theorem canon691p2_diocesan_assignment_house_bishop_also_has_grant_faculty
    (d : DepartureCase) (diocesan : d.instituteRightForDeparture = .diocesan) :
    PerpetualDepartureGrantorAuthorizedByCanon691p2 d .apostolicSee ∧
      PerpetualDepartureGrantorAuthorizedByCanon691p2 d .bishopOfAssignmentHouseDiocese :=
  ⟨Or.inr ⟨diocesan, Or.inl rfl⟩, Or.inr ⟨diocesan, Or.inr rfl⟩⟩

theorem canon692_departure_indult_entails_dispensation_from_vows_and_profession_obligations
    {Obligation : Type} (d : DepartureIndultNotificationCase Obligation) (h : IndultEffectByCanon692 d)
    (granted : d.departureIndultLegitimatelyGranted) (notified : d.memberNotifiedOfIndult)
    (notRejected : ¬ d.memberRejectsIndultInActOfNotification) :
    d.memberDispensedFromVowsByOperationOfLaw ∧
      (∀ obligation, d.obligationArisesFromProfession obligation →
        d.memberDispensedFromObligationByOperationOfLaw obligation) :=
  h ⟨granted, notified, notRejected⟩

theorem cleric_departure_indult_requires_incardination_or_ad_experimentum
    (d : DepartureCase) (h : ClericDepartureByCanon693 d)
    (cleric : d.memberIsCleric) (indult : d.indultGranted) :
    d.bishopFoundBeforeGrantWhoIncardinatesMemberInHisDiocese ∨
      d.bishopFoundBeforeGrantWhoReceivesMemberAdExperimentum :=
  h ⟨cleric, indult⟩

theorem canon693_ad_experimentum_cleric_incardinated_by_law_at_five_years_absent_refusal
    (d : DepartureCase) (h : AdExperimentumIncardinationByCanon693 d) (cleric : d.memberIsCleric)
    (received : d.bishopReceivesMemberAdExperimentum) (fiveYears : 5 ≤ d.experimentCompletedYears)
    (notRefused : ¬ d.receivingBishopRefusedMemberByEndOfFiveYears) :
    d.incardinatedByOperationOfLawInReceivingBishopsDioceseAtFiveYearMark :=
  h ⟨cleric, received, fiveYears, notRefused⟩

structure TemporaryProfessionContinuation where
  temporaryProfessionCompleted : Prop
  justCausesForExclusion : Prop
  exclusionActorIsCompetentMajorSuperior : Prop
  competentMajorSuperiorsOwnCouncilHeard : Prop
  excludedFromSubsequentProfession : Prop
  physicalIllness : Prop
  psychicIllness : Prop
  expertJudgmentUnsuitableForInstituteLife : Prop
  instituteNegligenceCausedIllness : Prop
  workPerformedInInstituteCausedIllness : Prop
  excludedFromSubsequentProfessionOnIllnessGround : Prop
  religiousBecameAmensDuringTemporaryVows : Prop
  memberDismissedFromInstitute : Prop
  legitimatelyDepartedFromInstitute : Prop
  departureAfterCompletedNovitiate : Prop
  departureAfterProfession : Prop
  readmissionActorIsSupremeModerator : Prop
  supremeModeratorsOwnCouncilConsentsToReadmission : Prop
  readmittedUnderCanon690p1 : Prop
  newNovitiateRequiredForThisReadmission : Prop
  sameModeratorSetsAppropriateProbationBeforeTemporaryProfession : Prop
  sameModeratorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657 : Prop
  monasterySuiIuris : Prop
  readmissionActorIsSuperiorOfSuiIurisMonastery : Prop
  monasterySuperiorsOwnCouncilConsentsToReadmission : Prop
  readmittedUnderCanon690p2 : Prop
  sameMonasterySuperiorSetsAppropriateProbationBeforeTemporaryProfession : Prop
  sameMonasterySuperiorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657 : Prop

def ExclusionAuthorizedByCanon689p1 (c : TemporaryProfessionContinuation) : Prop :=
  c.temporaryProfessionCompleted ∧ c.justCausesForExclusion ∧
    c.exclusionActorIsCompetentMajorSuperior ∧ c.competentMajorSuperiorsOwnCouncilHeard

def ExclusionByCanon689p1 (c : TemporaryProfessionContinuation) : Prop :=
  c.excludedFromSubsequentProfession → ExclusionAuthorizedByCanon689p1 c

/-- The illness ground applies regardless of whether illness was contracted
before or after profession; the source preserves both causal exceptions. -/
def IllnessGroundConstitutedByCanon689p2 (c : TemporaryProfessionContinuation) : Prop :=
  c.temporaryProfessionCompleted ∧ (c.physicalIllness ∨ c.psychicIllness) ∧
    c.expertJudgmentUnsuitableForInstituteLife ∧
    ¬ c.instituteNegligenceCausedIllness ∧ ¬ c.workPerformedInInstituteCausedIllness

def IllnessExclusionByCanon689p2 (c : TemporaryProfessionContinuation) : Prop :=
  c.excludedFromSubsequentProfessionOnIllnessGround → IllnessGroundConstitutedByCanon689p2 c

def IncapacityProtectionByCanon689p3 (c : TemporaryProfessionContinuation) : Prop :=
  c.religiousBecameAmensDuringTemporaryVows → ¬ c.memberDismissedFromInstitute

def ReadmissionAuthorizedByCanon690p1 (c : TemporaryProfessionContinuation) : Prop :=
  c.legitimatelyDepartedFromInstitute ∧
    (c.departureAfterCompletedNovitiate ∨ c.departureAfterProfession) ∧
    c.readmissionActorIsSupremeModerator ∧ c.supremeModeratorsOwnCouncilConsentsToReadmission

def ReadmissionByCanon690p1 (c : TemporaryProfessionContinuation) : Prop :=
  c.readmittedUnderCanon690p1 → ReadmissionAuthorizedByCanon690p1 c ∧
    ¬ c.newNovitiateRequiredForThisReadmission ∧
    c.sameModeratorSetsAppropriateProbationBeforeTemporaryProfession ∧
    c.sameModeratorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657

def MonasteryReadmissionAuthorizedByCanon690p2 (c : TemporaryProfessionContinuation) : Prop :=
  c.monasterySuiIuris ∧ c.legitimatelyDepartedFromInstitute ∧
    (c.departureAfterCompletedNovitiate ∨ c.departureAfterProfession) ∧
    c.readmissionActorIsSuperiorOfSuiIurisMonastery ∧ c.monasterySuperiorsOwnCouncilConsentsToReadmission

def ReadmissionByCanon690p2 (c : TemporaryProfessionContinuation) : Prop :=
  c.readmittedUnderCanon690p2 → MonasteryReadmissionAuthorizedByCanon690p2 c ∧
    ¬ c.newNovitiateRequiredForThisReadmission ∧
    c.sameMonasterySuperiorSetsAppropriateProbationBeforeTemporaryProfession ∧
    c.sameMonasterySuperiorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657

theorem canon689p1_just_causes_after_completion_authorize_exclusion_from_subsequent_profession
    (c : TemporaryProfessionContinuation) (completed : c.temporaryProfessionCompleted)
    (cause : c.justCausesForExclusion) (superior : c.exclusionActorIsCompetentMajorSuperior)
    (heard : c.competentMajorSuperiorsOwnCouncilHeard) : ExclusionAuthorizedByCanon689p1 c :=
  ⟨completed, cause, superior, heard⟩

theorem canon689p1_actual_exclusion_requires_authority_just_causes_and_own_council_hearing
    (c : TemporaryProfessionContinuation) (h : ExclusionByCanon689p1 c)
    (excluded : c.excludedFromSubsequentProfession) :
    ExclusionAuthorizedByCanon689p1 c :=
  h excluded

theorem canon689p2_qualifying_illness_constitutes_ground_for_nonadmission
    (c : TemporaryProfessionContinuation) (completed : c.temporaryProfessionCompleted)
    (illness : c.physicalIllness ∨ c.psychicIllness) (expert : c.expertJudgmentUnsuitableForInstituteLife)
    (notNegligence : ¬ c.instituteNegligenceCausedIllness)
    (notWork : ¬ c.workPerformedInInstituteCausedIllness) : IllnessGroundConstitutedByCanon689p2 c :=
  ⟨completed, illness, expert, notNegligence, notWork⟩

theorem canon689p2_actual_illness_ground_exclusion_requires_qualifying_illness_and_exceptions_absent
    (c : TemporaryProfessionContinuation) (h : IllnessExclusionByCanon689p2 c)
    (excluded : c.excludedFromSubsequentProfessionOnIllnessGround) :
    IllnessGroundConstitutedByCanon689p2 c :=
  h excluded

theorem canon689p3_religious_becoming_amens_during_temporary_vows_is_not_dismissed
    (c : TemporaryProfessionContinuation) (h : IncapacityProtectionByCanon689p3 c)
    (incapacity : c.religiousBecameAmensDuringTemporaryVows) :
    ¬ c.memberDismissedFromInstitute :=
  h incapacity

theorem canon690p1_readmission_faculty_after_legitimate_departure
    (c : TemporaryProfessionContinuation) (departed : c.legitimatelyDepartedFromInstitute)
    (stage : c.departureAfterCompletedNovitiate ∨ c.departureAfterProfession)
    (moderator : c.readmissionActorIsSupremeModerator)
    (consent : c.supremeModeratorsOwnCouncilConsentsToReadmission) : ReadmissionAuthorizedByCanon690p1 c :=
  ⟨departed, stage, moderator, consent⟩

theorem canon690p1_readmission_waives_repeat_novitiate_but_sets_probation
    (c : TemporaryProfessionContinuation) (h : ReadmissionByCanon690p1 c)
    (readmitted : c.readmittedUnderCanon690p1) :
    ReadmissionAuthorizedByCanon690p1 c ∧ ¬ c.newNovitiateRequiredForThisReadmission ∧
      c.sameModeratorSetsAppropriateProbationBeforeTemporaryProfession ∧
      c.sameModeratorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657 :=
  h readmitted

theorem canon690p2_sui_iuris_monastery_superior_may_readmit
    (c : TemporaryProfessionContinuation) (monastery : c.monasterySuiIuris)
    (departed : c.legitimatelyDepartedFromInstitute)
    (stage : c.departureAfterCompletedNovitiate ∨ c.departureAfterProfession)
    (superior : c.readmissionActorIsSuperiorOfSuiIurisMonastery)
    (consent : c.monasterySuperiorsOwnCouncilConsentsToReadmission) :
    MonasteryReadmissionAuthorizedByCanon690p2 c :=
  ⟨monastery, departed, stage, superior, consent⟩

theorem canon690p2_same_faculty_retains_novitiate_waiver_and_probation_requirements
    (c : TemporaryProfessionContinuation) (h : ReadmissionByCanon690p2 c)
    (readmitted : c.readmittedUnderCanon690p2) :
    MonasteryReadmissionAuthorizedByCanon690p2 c ∧ ¬ c.newNovitiateRequiredForThisReadmission ∧
      c.sameMonasterySuperiorSetsAppropriateProbationBeforeTemporaryProfession ∧
      c.sameMonasterySuperiorSetsVowPeriodBeforePerpetualProfessionUnderCanons655And657 :=
  h readmitted

structure ReligiousSeparationReport (Member : Type) where
  reportIsCanon592p1ReportToBeSentToApostolicSee : Prop
  memberSeparatedFromInstituteInAnyWay : Member → Prop
  reportMentionsSeparatedMember : Member → Prop

def SeparationReportByCanon704 {Member : Type} (r : ReligiousSeparationReport Member) : Prop :=
  r.reportIsCanon592p1ReportToBeSentToApostolicSee →
    ∀ member, r.memberSeparatedFromInstituteInAnyWay member → r.reportMentionsSeparatedMember member

structure ReligiousBishopStatusAndGoods where
  religiousRaisedToEpiscopate : Prop
  lostOwnershipByProfession : Prop
  goodsAccruingToBishop : Prop
  bishopHasUseOfAccruingGoods : Prop
  bishopHasUsufructOfAccruingGoods : Prop
  bishopHasAdministrationOfAccruingGoods : Prop
  bishopIsDiocesanBishop : Prop
  bishopIsOtherPersonMentionedInCanon381p2 : Prop
  bishopAcquiresPropertyForParticularChurch : Prop
  ownInstituteCapableOfPossessing : Prop
  bishopAcquiresPropertyForOwnInstitute : Prop
  bishopAcquiresPropertyForApostolicSee : Prop
  recoversUseOfPriorGoods : Prop
  recoversUsufructOfPriorGoods : Prop
  recoversAdministrationOfPriorGoods : Prop
  acquiresLaterAccruingGoodsFullyForHimself : Prop
  goodsDoNotAccrueInViewOfBishopsPerson : Prop
  bishopDisposesOfGoodsAccordingToDonorsIntention : Prop
  retiredReligiousBishop : Prop
  apostolicSeeProvidedResidenceOtherwise : Prop
  retiredBishopMayChooseResidenceEvenOutsideInstituteHouses : Prop
  servedDiocese : Prop
  appropriateAndWorthySupportProvided : Prop
  bishopsConferenceTakesCareOfSupport : Prop
  primarySupportObligationOfServedDioceseRespected : Prop
  instituteWishesToProvideSupport : Prop
  instituteProvidesSupport : Prop
  apostolicSeeProvidesSupportAnotherWay : Prop

structure ReligiousBishopStatus (Obligation : Type) where
  religiousRaisedToEpiscopate : Prop
  remainsMemberOfOwnInstitute : Prop
  hasActiveVoiceInOwnInstitute : Prop
  hasPassiveVoiceInOwnInstitute : Prop
  subjectOnlyToRomanPontiffByVirtueOfVowOfObedience : Prop
  bishopHimselfPrudentlyJudgesObligationIncompatibleWithHisCondition : Obligation → Prop
  boundByObligation : Obligation → Prop

def ReligiousBishopByCanon705 {Obligation : Type} (b : ReligiousBishopStatus Obligation) : Prop :=
  b.religiousRaisedToEpiscopate →
    b.remainsMemberOfOwnInstitute ∧ b.subjectOnlyToRomanPontiffByVirtueOfVowOfObedience ∧
    (∀ obligation, b.bishopHimselfPrudentlyJudgesObligationIncompatibleWithHisCondition obligation →
      ¬ b.boundByObligation obligation)

/-- Authentic interpretation of canons 705-707, AAS 78 (1986) 1323-1324.
The source concerns voice in the bishop's own religious institute. -/
def ReligiousBishopVoiceByAuthenticInterpretation1986 {Obligation : Type}
    (b : ReligiousBishopStatus Obligation) : Prop :=
  b.religiousRaisedToEpiscopate →
    ¬ b.hasActiveVoiceInOwnInstitute ∧ ¬ b.hasPassiveVoiceInOwnInstitute

theorem religious_bishop_lacks_active_and_passive_voice_in_own_institute
    {Obligation : Type} (b : ReligiousBishopStatus Obligation)
    (h : ReligiousBishopVoiceByAuthenticInterpretation1986 b) (raised : b.religiousRaisedToEpiscopate) :
    ¬ b.hasActiveVoiceInOwnInstitute ∧ ¬ b.hasPassiveVoiceInOwnInstitute :=
  h raised

structure RotaReligiousAuditorCase (Matter : Type) where
  religiousAppointedPrelateAuditorOfRomanRota : Prop
  pertainsToExerciseOfOwnOffice : Matter → Prop
  isExemptFromReligiousOrdinaryByAnalogyToReligiousBishops : Matter → Prop
  isExemptFromProfessionObligationsByAnalogyToReligiousBishops : Matter → Prop

/-- Authentic interpretation, AAS 80 (1988) 1818-1819: analogous exemption
does not arise from appointment as prelate auditor; reserve matters
pertaining to exercise of the office. Other legal grounds are distinct. -/
def RotaReligiousAuditorExemptionByAuthenticInterpretation1988 {Matter : Type}
    (r : RotaReligiousAuditorCase Matter) : Prop :=
  r.religiousAppointedPrelateAuditorOfRomanRota →
    ∀ matter, ¬ r.pertainsToExerciseOfOwnOffice matter →
      ¬ r.isExemptFromReligiousOrdinaryByAnalogyToReligiousBishops matter ∧
      ¬ r.isExemptFromProfessionObligationsByAnalogyToReligiousBishops matter

theorem rota_religious_auditor_has_no_automatic_analogous_exemption
    {Matter : Type} (r : RotaReligiousAuditorCase Matter)
    (h : RotaReligiousAuditorExemptionByAuthenticInterpretation1988 r)
    (appointed : r.religiousAppointedPrelateAuditorOfRomanRota) (matter : Matter)
    (outsideOffice : ¬ r.pertainsToExerciseOfOwnOffice matter) :
    ¬ r.isExemptFromReligiousOrdinaryByAnalogyToReligiousBishops matter ∧
      ¬ r.isExemptFromProfessionObligationsByAnalogyToReligiousBishops matter :=
  h appointed matter outsideOffice

def GoodsOfReligiousBishopByCanon706p1 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.religiousRaisedToEpiscopate ∧ b.lostOwnershipByProfession ∧ b.goodsAccruingToBishop →
    b.bishopHasUseOfAccruingGoods ∧ b.bishopHasUsufructOfAccruingGoods ∧
    b.bishopHasAdministrationOfAccruingGoods ∧
    ((b.bishopIsDiocesanBishop ∨ b.bishopIsOtherPersonMentionedInCanon381p2) →
      b.bishopAcquiresPropertyForParticularChurch) ∧
    (¬ (b.bishopIsDiocesanBishop ∨ b.bishopIsOtherPersonMentionedInCanon381p2) →
      (b.ownInstituteCapableOfPossessing → b.bishopAcquiresPropertyForOwnInstitute) ∧
      (¬ b.ownInstituteCapableOfPossessing → b.bishopAcquiresPropertyForApostolicSee))

def GoodsOfReligiousBishopByCanon706p2 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.religiousRaisedToEpiscopate ∧ ¬ b.lostOwnershipByProfession →
    b.recoversUseOfPriorGoods ∧ b.recoversUsufructOfPriorGoods ∧
    b.recoversAdministrationOfPriorGoods ∧ b.acquiresLaterAccruingGoodsFullyForHimself

def DonorIntentionByCanon706p3 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.religiousRaisedToEpiscopate ∧ b.goodsAccruingToBishop ∧ b.goodsDoNotAccrueInViewOfBishopsPerson →
    b.bishopDisposesOfGoodsAccordingToDonorsIntention

def GoodsOfReligiousBishopByCanon706 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.religiousRaisedToEpiscopate →
    GoodsOfReligiousBishopByCanon706p1 b ∧ GoodsOfReligiousBishopByCanon706p2 b ∧ DonorIntentionByCanon706p3 b

def RetiredReligiousBishopResidenceByCanon707p1 (b : ReligiousBishopStatusAndGoods) : Prop :=
  (b.retiredReligiousBishop ∧ ¬ b.apostolicSeeProvidedResidenceOtherwise) →
    b.retiredBishopMayChooseResidenceEvenOutsideInstituteHouses

def RetiredReligiousBishopSupportByCanon707p2 (b : ReligiousBishopStatusAndGoods) : Prop :=
  b.retiredReligiousBishop →
    b.appropriateAndWorthySupportProvided ∧
    (b.servedDiocese ∧ ¬ b.instituteWishesToProvideSupport →
      b.bishopsConferenceTakesCareOfSupport ∧ b.primarySupportObligationOfServedDioceseRespected) ∧
    (b.servedDiocese ∧ b.instituteWishesToProvideSupport → b.instituteProvidesSupport) ∧
    (¬ b.servedDiocese → b.apostolicSeeProvidesSupportAnotherWay)

theorem canon704_separated_religious_are_included_in_report_to_apostolic_see
    {Member : Type} (r : ReligiousSeparationReport Member) (h : SeparationReportByCanon704 r)
    (report : r.reportIsCanon592p1ReportToBeSentToApostolicSee) (member : Member)
    (separated : r.memberSeparatedFromInstituteInAnyWay member) :
    r.reportMentionsSeparatedMember member :=
  h report member separated

theorem canon705_raised_religious_bishop_remains_member_and_obeys_only_pontiff
    {Obligation : Type} (b : ReligiousBishopStatus Obligation) (h : ReligiousBishopByCanon705 b)
    (raised : b.religiousRaisedToEpiscopate) :
    b.remainsMemberOfOwnInstitute ∧ b.subjectOnlyToRomanPontiffByVirtueOfVowOfObedience ∧
      (∀ obligation, b.bishopHimselfPrudentlyJudgesObligationIncompatibleWithHisCondition obligation →
        ¬ b.boundByObligation obligation) :=
  h raised

theorem canon706_religious_bishop_goods_respect_profession_status_and_donor_intent
    (b : ReligiousBishopStatusAndGoods) (h : GoodsOfReligiousBishopByCanon706 b)
    (raised : b.religiousRaisedToEpiscopate) :
    GoodsOfReligiousBishopByCanon706p1 b ∧ GoodsOfReligiousBishopByCanon706p2 b ∧
      DonorIntentionByCanon706p3 b :=
  h raised

theorem canon706p1_goods_accruing_after_ownership_loss_follow_capacity_and_office
    (b : ReligiousBishopStatusAndGoods) (h : GoodsOfReligiousBishopByCanon706p1 b)
    (raised : b.religiousRaisedToEpiscopate) (lost : b.lostOwnershipByProfession)
    (accrued : b.goodsAccruingToBishop) :
    b.bishopHasUseOfAccruingGoods ∧ b.bishopHasUsufructOfAccruingGoods ∧
    b.bishopHasAdministrationOfAccruingGoods ∧
    ((b.bishopIsDiocesanBishop ∨ b.bishopIsOtherPersonMentionedInCanon381p2) →
      b.bishopAcquiresPropertyForParticularChurch) ∧
    (¬ (b.bishopIsDiocesanBishop ∨ b.bishopIsOtherPersonMentionedInCanon381p2) →
      (b.ownInstituteCapableOfPossessing → b.bishopAcquiresPropertyForOwnInstitute) ∧
      (¬ b.ownInstituteCapableOfPossessing → b.bishopAcquiresPropertyForApostolicSee)) :=
  h ⟨raised, lost, accrued⟩

theorem canon706p2_retained_ownership_restores_goods_and_assigns_later_accrual
    (b : ReligiousBishopStatusAndGoods) (h : GoodsOfReligiousBishopByCanon706p2 b)
    (raised : b.religiousRaisedToEpiscopate) (notLost : ¬ b.lostOwnershipByProfession) :
    b.recoversUseOfPriorGoods ∧ b.recoversUsufructOfPriorGoods ∧
    b.recoversAdministrationOfPriorGoods ∧ b.acquiresLaterAccruingGoodsFullyForHimself := h ⟨raised, notLost⟩

theorem canon706p3_donor_intention_controls_nonpersonal_accruals
    (b : ReligiousBishopStatusAndGoods) (h : DonorIntentionByCanon706p3 b)
    (raised : b.religiousRaisedToEpiscopate) (accrued : b.goodsAccruingToBishop)
    (nonpersonal : b.goodsDoNotAccrueInViewOfBishopsPerson) :
    b.bishopDisposesOfGoodsAccordingToDonorsIntention := h ⟨raised, accrued, nonpersonal⟩

theorem canon707p1_retired_bishop_may_choose_outside_residence_unless_see_provides_otherwise
    (b : ReligiousBishopStatusAndGoods) (h : RetiredReligiousBishopResidenceByCanon707p1 b)
    (retired : b.retiredReligiousBishop) (noSeeProvision : ¬ b.apostolicSeeProvidedResidenceOtherwise) :
    b.retiredBishopMayChooseResidenceEvenOutsideInstituteHouses := h ⟨retired, noSeeProvision⟩

theorem canon707p2_retired_religious_bishop_has_support_via_diocese_institute_or_see
    (b : ReligiousBishopStatusAndGoods) (h : RetiredReligiousBishopSupportByCanon707p2 b)
    (retired : b.retiredReligiousBishop) :
    b.appropriateAndWorthySupportProvided ∧
    (b.servedDiocese ∧ ¬ b.instituteWishesToProvideSupport →
      b.bishopsConferenceTakesCareOfSupport ∧ b.primarySupportObligationOfServedDioceseRespected) ∧
    (b.servedDiocese ∧ b.instituteWishesToProvideSupport → b.instituteProvidesSupport) ∧
    (¬ b.servedDiocese → b.apostolicSeeProvidesSupportAnotherWay) := h retired

end CanonLaw.Stage4.ReligiousSeparation
