import CanonLaw.Stage4.SacramentalFoundations
import CanonLaw.Stage4.TeachingAuthority
import CanonLaw.Stage4.EducationAndPublication
import CanonLaw.Stage4.Eucharist
import CanonLaw.Stage4.FaithfulRights
import CanonLaw.Stage4.HolyOrders
import CanonLaw.Stage4.ParochialMinistry
import CanonLaw.Stage4.RegionalAndDiocesanCouncils
import CanonLaw.Stage4.Associations
import CanonLaw.Stage4.ClericalIncardination
import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.ReligiousFormationAndProfession
import CanonLaw.Stage4.EpiscopalGovernance
import CanonLaw.Stage4.WorshipAndSacredPlaces
import CanonLaw.Stage4.BaptismAndConfirmation
import CanonLaw.Stage4.BookIVSubstantive
import CanonLaw.Stage4.Matrimony
import CanonLaw.Stage4.PenalLaw
import CanonLaw.BookVII.Parallel.Agent1

open CanonLaw.Stage4.SacramentalFoundations
open CanonLaw.Stage4.TeachingAuthority
open CanonLaw.Stage4.EducationAndPublication
open CanonLaw.Stage4.Eucharist
open CanonLaw.Stage4.FaithfulRights
open CanonLaw.Stage4.HolyOrders
open CanonLaw.Stage4.ParochialMinistry
open CanonLaw.Stage4.RegionalAndDiocesanCouncils
open CanonLaw.Stage4.Associations
open CanonLaw.Stage4.ClericalIncardination
open CanonLaw.Stage4.ConsecratedLife
open CanonLaw.Stage4.ReligiousFormationAndProfession
open CanonLaw.Stage4.EpiscopalGovernance
open CanonLaw.Stage4.WorshipAndSacredPlaces
open CanonLaw.Stage4.BaptismAndConfirmation
open CanonLaw.Stage4.BookIVSubstantive
open CanonLaw.Stage4.Matrimony
open CanonLaw.Stage4.PenalLaw
open CanonLaw.BookVII.Parallel.Agent1

example (b : BaptismalDiscipline) (child : b.childOfUnmarriedMother)
    (publicMaternity : b.motherMaternityPubliclyEstablished)
    (rule : UnmarriedMotherRegisterByCanon877p2 b) : b.motherNameEntered :=
  canon877p2_mother_name_required_when_maternity_is_public_or_exact_request_is_made
    b child (Or.inl publicMaternity) rule

example (b : BaptismalDiscipline)
    (voluntary : b.motherVoluntarilyRequestsNameEntry)
    (twoWitnesses : b.motherRequestBeforeTwoWitnesses) :
    MotherNameEntryConditionByCanon877p2 b :=
  canon877p2_mother_request_requires_written_form_or_two_witnesses b voluntary
    (Or.inr twoWitnesses)

example (b : BaptismalDiscipline) (child : b.childOfUnmarriedMother)
    (publicRecord : b.fatherPaternityProvenByPublicDocument)
    (rule : UnmarriedMotherRegisterByCanon877p2 b) : b.fatherNameEntered :=
  canon877p2_father_name_only_when_paternity_is_proved_by_stated_route b child
    (Or.inl publicRecord) rule

def c847RegularRecentOil : SacredOilUseByCanon847 :=
  { person := Bool
    oil := Bool
    minister := false
    sacrament := .confirmation
    actualSacramentAdministered := True
    sacredOilRequiredForThisSacrament := True
    ministerUsesOil := fun p oil => p = false ∧ oil = true
    oilPressedFromOlivesOrOtherPlants := fun oil => oil = true
    isBishop := fun p => p = true
    isPresbyter := fun p => p = false
    isLegallyEquivalentToDiocesanBishop := fun _ => False
    consecratesOil := fun p oil => p = true ∧ oil = true
    blessesOil := fun _ _ => False
    blessesOilDuringThisSacramentalCelebration := fun _ _ => False
    necessityForPresbyterAnointingOilBlessing := False
    qualifyingConsecrationOrBlessingIsRecent := fun p oil => p = true ∧ oil = true
    oilIsOld := fun _ => False
    necessityForOlderOil := fun _ => False }

example : SacredOilUseByCanon847p1 c847RegularRecentOil := by
  intro _
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  intro oil used
  have eq : oil = true := used.2
  subst oil
  exact ⟨rfl, ⟨true, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl⟩⟩, id⟩

def c847OldOilWithoutNecessity : SacredOilUseByCanon847 :=
  { c847RegularRecentOil with
    qualifyingConsecrationOrBlessingIsRecent := fun _ _ => False
    necessityForOlderOil := fun _ => False
    oilIsOld := fun _ => True }

example : Not (SacredOilUseByCanon847p1 c847OldOilWithoutNecessity) := by
  intro h
  exact ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.2 True.intro

def c847NonOldOilThatIsNotRecent : SacredOilUseByCanon847 :=
  { c847RegularRecentOil with qualifyingConsecrationOrBlessingIsRecent := fun _ _ => False }

example : Not (SacredOilUseByCanon847p1 c847NonOldOilThatIsNotRecent) := by
  intro h
  obtain ⟨_, _, recent⟩ := ((h ⟨True.intro, True.intro⟩).2 true ⟨rfl, rfl⟩).2.1
  exact recent id

def c771AdequateOrdinaryCare : PreachingAudience :=
  { pastorRole := .parishPastor
    christianFaithfulRecipient := True
    faithfulDueToLifeCondition := False
    ordinaryPastoralCareInsufficient := False
    ordinaryPastoralCareAbsent := False
    pastorBoundToTakeCareThatWordIsProclaimedToRecipient := False
    bishopOrParishPastorEspeciallyChargedToReachRecipient := False
    recipientIsNonbeliever := False
    recipientLivesInPastorsTerritory := False
    pastorBoundToProvideThatGospelMessageReachesNonbeliever := False
    careOfSoulsBoundToExtendToNonbelieverNoLessThanFaithful := False
    gospelReached := False }

example : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1
    c771AdequateOrdinaryCare := by
  simp [GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1,
    PastoralCareDeficitScopeByCanon771p1, c771AdequateOrdinaryCare]

def c771UnfulfilledPastoralCareDeficitDuty : PreachingAudience :=
  { c771AdequateOrdinaryCare with
    faithfulDueToLifeCondition := True
    ordinaryPastoralCareInsufficient := True }

example : Not (GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1
    c771UnfulfilledPastoralCareDeficitDuty) := by
  simp [GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1,
    PastoralCareDeficitScopeByCanon771p1, c771UnfulfilledPastoralCareDeficitDuty, c771AdequateOrdinaryCare]

def c771PastoralCareDeficitDutyRecognized : PreachingAudience :=
  { c771UnfulfilledPastoralCareDeficitDuty with
    pastorBoundToTakeCareThatWordIsProclaimedToRecipient := True
    bishopOrParishPastorEspeciallyChargedToReachRecipient := True }

example : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1
    c771PastoralCareDeficitDutyRecognized := by
  simp [GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1,
    PastoralCareDeficitScopeByCanon771p1, c771PastoralCareDeficitDutyRecognized,
    c771UnfulfilledPastoralCareDeficitDuty, c771AdequateOrdinaryCare]

def c819QualifiedCandidate : HigherStudyCandidateByCanon819 :=
  { diocesanBishop := True
    competentInstituteSuperior := False
    goodOfDioceseRequiresStudy := True
    goodOfReligiousInstituteRequiresStudy := False
    goodOfUniversalChurchRequiresStudy := False
    authorityBoundToArrangeSendingQualifiedPersonsForRequiredStudy := True
    candidateChosenForRequiredStudy := True
    candidateIsYoungPerson := True
    candidateIsCleric := False
    candidateIsInstituteMember := False
    candidateOutstandingInCharacter := True
    candidateOutstandingInVirtue := True
    candidateOutstandingInTalent := True
    authorityBoundToSendChosenCandidateToEcclesiasticalUniversityOrFaculty := False }

example : Not (HigherStudyDutyByCanon819 c819QualifiedCandidate) := by
  simp [HigherStudyDutyByCanon819, c819QualifiedCandidate]

def c819NoEcclesialGood : HigherStudyCandidateByCanon819 :=
  { c819QualifiedCandidate with goodOfDioceseRequiresStudy := False }

example : HigherStudyDutyByCanon819 c819NoEcclesialGood := by
  simp [HigherStudyDutyByCanon819, c819NoEcclesialGood, c819QualifiedCandidate]

def c819InsufficientlyQualifiedCandidate : HigherStudyCandidateByCanon819 :=
  { c819QualifiedCandidate with candidateOutstandingInCharacter := False }

example : Not (HigherStudyDutyByCanon819 c819InsufficientlyQualifiedCandidate) := by
  simp [HigherStudyDutyByCanon819, c819InsufficientlyQualifiedCandidate,
    c819QualifiedCandidate]

def c819CandidateNotChosen : HigherStudyCandidateByCanon819 :=
  { c819QualifiedCandidate with candidateChosenForRequiredStudy := False }

example : HigherStudyDutyByCanon819 c819CandidateNotChosen := by
  simp [HigherStudyDutyByCanon819, c819CandidateNotChosen, c819QualifiedCandidate]

example : ReligiousWorkInChurchGateFromFacts True True True := by
  simp [ReligiousWorkInChurchGateFromFacts]

example : Not (ReligiousWorkInChurchGateFromFacts True True False) := by
  simp [ReligiousWorkInChurchGateFromFacts]

example : ReligiousWorkInChurchGateFromFacts False True False := by
  simp [ReligiousWorkInChurchGateFromFacts]

example (c : ConferenceDecree) (h : DecreeValidityByCanon455p2 c)
    (adopted : c.generalDecreeValidlyEnacted) :
    And c.plenaryMeeting c.atLeastTwoThirdsApproval :=
  conference_general_decree_valid_adoption_requires_plenary_two_thirds_vote c h adopted

example (c : ConferenceDecree) (h : DecreeForceByCanon455p2 c)
    (missing : Not c.promulgatedAsStatutesProvide) : Not c.generalDecreeHasForceOfLaw :=
  canon455p2_missing_promulgation_blocks_force c h missing

example (p : ParishChangeCaseByCanon515p2)
    (change : p.parishErectedSuppressedOrNotablyAltered)
    (missing : Not p.presbyteralCouncilHeardBeforeChange) :
    Not (ParishChangeCompetenceAndConsultationByCanon515p2 p) :=
  canon515p2_missing_presbyteral_hearing_blocks_compliant_parish_change p change missing

example (a : ApostolicActionScopeByCanon216)
    (state : a.hasStateAt a.mission.baptismalPerson.person a.faithfulState a.mission.baptismalPerson.assessedAt)
    (scope : a.initiativeAccordingToStateAndCondition a.mission.baptismalPerson.person a.undertaking a.faithfulState
      a.mission.baptismalPerson.condition a.mission.baptismalPerson.assessedAt) :
    ScopedApostolicActionRightByCanon216 a :=
  canon216_faithful_may_promote_or_sustain_scoped_apostolic_action a state scope

example : Not (22 >= 23) := by decide
example : 23 >= 23 := by decide

example (d : ParishPastoralDuties)
    (missing : Not d.pastorWatchesAgainstLiturgicalAbuses) :
    Not (ParishEucharisticPastoralCareByCanon528p2 d) :=
  canon528p2_missing_vigilance_against_abuses_blocks_complete_pastoral_duty d missing

example (d : ParishPastoralDuties)
    (center : d.eucharistCenterOfParishAssembly)
    (nourished : d.faithfulNourishedByDevoutSacramentalCelebration)
    (frequent : d.faithfulFrequentlyApproachEucharistAndPenance)
    (familyPrayer : d.faithfulLedToPrayerInFamilies)
    (activeLiturgy : d.faithfulConsciouslyAndActivelyParticipateInLiturgy)
    (moderation : d.pastorModeratesParishLiturgyUnderBishopAuthority)
    (vigilance : d.pastorWatchesAgainstLiturgicalAbuses) :
    ParishEucharisticPastoralCareByCanon528p2 d :=
  ⟨center, nourished, frequent, familyPrayer, activeLiturgy, moderation, vigilance⟩

example (e : EucharisticDiscipline)
    (applyIntentions : e.priestMayApplyEachMassToItsOfferedIntention)
    (single : e.priestKeepsOnlyOneStipendExceptNativity)
    (destination : e.remainingStipendsEntrustedToOrdinaryPrescribedEnds)
    (extrinsic : e.extrinsicTitleRemunerationMayBeReceived)
    :
    MultipleMassStipendApplicationAndDestinationByCanon951p1 e := by
  intro _multiple
  exact ⟨applyIntentions, Or.inr ⟨single, destination⟩, extrinsic⟩

example (e : EucharisticDiscipline)
    (applyIntentions : e.priestMayApplyEachMassToItsOfferedIntention)
    (nativity : e.nativityExceptionApplies)
    (extrinsic : e.extrinsicTitleRemunerationMayBeReceived) :
    MultipleMassStipendApplicationAndDestinationByCanon951p1 e := by
  intro _multiple
  exact ⟨applyIntentions, Or.inl nativity, extrinsic⟩

example (e : EucharisticDiscipline)
    (multiple : e.priestCelebratesMultipleStipendedMassesToday)
    (notNativity : Not e.nativityExceptionApplies)
    (missingDestination : Not e.remainingStipendsEntrustedToOrdinaryPrescribedEnds) :
    Not (MultipleMassStipendApplicationAndDestinationByCanon951p1 e) :=
  canon951p1_missing_ordinary_destination_blocks_non_nativity_compliance
    e multiple notNativity missingDestination

example (e : EucharisticDiscipline) (h : MultipleStipendMassesByCanon951 e)
    (second : e.secondConcelebratedMassSameDay) :
    Not e.stipendReceivedForSecondConcelebration :=
  canon951p2_second_concelebration_no_stipend_direct e h second

def c312InstituteHouseConsentException : ErectionCompetenceCase :=
  { scope := .diocesan
    holySeeCompetent := False
    conferenceCompetentInOwnTerritory := False
    bishopCompetentInOwnTerritory := True
    diocesanAdministratorActs := False
    apostolicPrivilegeReservesErection := False
    associationLocatedInDiocese := True
    diocesanBishopWrittenConsent := False
    associationProperToReligiousInstitute := True
    sameHouseOrAttachedChurch := True
    bishopConsentForInstituteHouseErection := True
    publicErectionValid := True }

example : DiocesanConsentByCanon312p2 c312InstituteHouseConsentException := by
  intro _validAndInside
  exact Or.inr ⟨True.intro, True.intro, True.intro⟩

example (c : ErectionCompetenceCase) (h : DiocesanConsentByCanon312p2 c)
    (valid : c.publicErectionValid) (inside : c.associationLocatedInDiocese)
    (notDirect : Not c.diocesanBishopWrittenConsent) :
    c.associationProperToReligiousInstitute ∧ c.sameHouseOrAttachedChurch ∧
      c.bishopConsentForInstituteHouseErection := by
  exact (h ⟨valid, inside⟩).resolve_left notDirect

example (a : AdministratorIncardinationLimit) (h : AdministratorLimitByCanon272 a)
    (excardination : a.administratorGrantsExcardination) :
    a.seeVacantForYear ∧ a.collegeOfConsultorsConsents :=
  h (Or.inl excardination)

example (a : AdministratorIncardinationLimit) (h : AdministratorLimitByCanon272 a)
    (incardination : a.administratorGrantsIncardination) :
    a.seeVacantForYear ∧ a.collegeOfConsultorsConsents :=
  h (Or.inr (Or.inl incardination))

example (a : AdministratorIncardinationLimit) (h : AdministratorLimitByCanon272 a)
    (migration : a.administratorGrantsMigrationPermission) :
    a.seeVacantForYear ∧ a.collegeOfConsultorsConsents :=
  h (Or.inr (Or.inr migration))

example (r : ReligiousLife) (h : SoleHouseSuppressionByCanon616p2 r)
    (onlyHouse : r.onlyHouseOfInstitute) : r.apostolicSeeDeterminesOnlyHouseGoods :=
  canon616p2_goods_of_suppressed_only_house_are_determined_by_see r h onlyHouse

example (p : EpiscopalPastoralCare) (h : EpiscopalPastoralOutreachByCanon383p1 p)
    (departed : p.faithfulWhoHaveCeasedReligiousPractice) :
    p.apostolicSpiritExtendedToThoseWhoHaveCeasedPractice :=
  canon383p1_bishop_extends_apostolic_care_to_faithful_who_left_practice p h departed

example (b : BishopDisciplineAndVisitation) (h : AbuseVigilanceByCanon392p2 b)
    (bishop : b.bishop) : b.bishopExercisesVigilanceToPreventAbuses :=
  (h bishop).1

example (c : AssociationFoundation) (h : RecommendedAssociationByCanon298p2 c) :
    c.faithfulJoinRecommendedAssociation ∧
      CompetentlyFavoredAssociationByCanon298p2 c := h

example (c : AssociationFoundation)
    (notErected : Not c.associationErectedByCompetentEcclesiasticalAuthority)
    (notPraised : Not c.associationPraisedByCompetentEcclesiasticalAuthority)
    (notCommended : Not c.associationCommendedByCompetentEcclesiasticalAuthority) :
    Not (RecommendedAssociationByCanon298p2 c) := by
  intro h
  rcases h.2 with erected | praisedOrCommended
  · exact notErected erected
  · rcases praisedOrCommended with praised | commended
    · exact notPraised praised
    · exact notCommended commended

example (w : WorshipDiscipline)
    (noCircumstances : Not w.circumstancesPermitOtherFaithfulToParticipateInHours) :
    HoursParticipationByCanon1174p2 w := by
  intro circumstancesPermit
  exact False.elim (noCircumstances circumstancesPermit)

example (w : WorshipDiscipline)
    (circumstancesPermit : w.circumstancesPermitOtherFaithfulToParticipateInHours)
    (missing : Not w.otherFaithfulInvitedToHours) :
    Not (HoursParticipationByCanon1174p2 w) := by
  intro h
  exact missing (h circumstancesPermit)

example (c : RotaSentenceAppealByCanon1445p1i1)
    (h : signaturaRotaSentenceAppealByCanon1445p1i1 c = true) :
    c = .nullityComplaint ∨
      (c = .restitutionInIntegrum ∨ c = .otherRotaSentenceRecourse) :=
  canon1445p1i1_signatura_route_is_limited_to_rota_sentence_recourses c h

example : signaturaRotaSentenceAppealByCanon1445p1i1 .other = false := by rfl

example (c : PersonStatusRotaRefusalByCanon1445p1i2)
    (h : signaturaPersonStatusRotaRefusalByCanon1445p1i2 c = true) :
    c = .refusedNewExamination :=
  canon1445p1i2_signatura_recognizes_person_status_refusal_of_new_examination c h

example : signaturaPersonStatusRotaRefusalByCanon1445p1i2 .other = false := by rfl

example (c : RotaAuditorCauseByCanon1445p1i3)
    (h : signaturaRotaAuditorCauseByCanon1445p1i3 c = true) :
    c = .suspicionException ∨ c = .otherOfficialActCause :=
  canon1445p1i3_signatura_covers_suspicion_and_other_official_act_causes c h

example : signaturaRotaAuditorCauseByCanon1445p1i3 .other = false := by rfl

example (c : CompetenceConflictByCanon1445p1i4)
    (h : signaturaCompetenceConflictByCanon1445p1i4 c = true) :
    c = .conflictUnderCanon1416 :=
  canon1445p1i4_signatura_route_is_limited_to_canon1416_conflicts c h

example : signaturaCompetenceConflictByCanon1445p1i4 .other = false := by rfl

example (c : NovitiateAdmission) (h : InvalidAdmissionByCanon643p1 c)
    (bondOrIncorporation : c.boundBySacredBondToConsecratedLifeInstitute ∨ c.incorporatedInSocietyOfApostolicLife)
    (notTransfer : ¬ c.transferExceptionUnderCanon684) : ¬ c.validlyAdmitted :=
  canon643p1i3_sacred_bond_or_society_incorporation_respects_canon684 c h
    bondOrIncorporation notTransfer

example (c : NovitiateAdmission) (transfer : c.transferExceptionUnderCanon684) :
    ¬ Canon643BondImpedimentByCanon643p1i3 c := by
  intro h
  exact h.2 transfer

example (c : DiocesanVicar) (h : VicarCessationByCanon481p1 c)
    (vacant : c.episcopalSeeVacant)
    (notException : ¬ c.canon406Or409VacancyExceptionApplies) : c.powerCeased :=
  h (Or.inr (Or.inr (Or.inr ⟨vacant, notException⟩)))

example (c : DiocesanVicar)
    (exception : c.canon406Or409VacancyExceptionApplies) :
    ¬ (c.episcopalSeeVacant ∧ ¬ c.canon406Or409VacancyExceptionApplies) :=
  canon481p1_canon406409_exception_blocks_vacancy_trigger c exception

example (c : ParticularCouncilRules)
    (rule : DeliberativeMemberByCanon443p1i3 c)
    (entrusted : c.specialFunctionEntrustedByApostolicSeeOrConference)
    (inTerritory : c.specialFunctionExercisedInTerritory) :
    c.specialFunctionTitularBishopCalled ∧ c.deliberativeVotesGrantedToListedBishops :=
  canon443p1i3_special_function_titular_bishops_are_deliberative_members
    c rule entrusted inTerritory

example (c : ParticularCouncilRules)
    (outsideTerritory : ¬ c.specialFunctionExercisedInTerritory) :
    DeliberativeMemberByCanon443p1i3 c := by
  intro eligibility
  exact False.elim (outsideTerritory eligibility.2)

example (r : ChurchRectorRules) (h : RectorRemovalByCanon563 r)
    (removed : r.localOrdinaryRemovesRector) :
    r.justCauseForRemoval ∧ r.localOrdinaryUsesPrudentJudgmentForRemoval :=
  canon563_local_ordinary_removes_rector_for_just_cause r h removed

example (r : ChurchRectorRules) (h : RectorRemovalByCanon563 r)
    (applicable : r.canon682p2Applies) : r.canon682p2Preserved :=
  canon563_removal_preserves_canon682p2_when_applicable r h applicable

example (r : ChurchRectorRules) (h : RectorRemovalByCanon563 r)
    (removed : r.localOrdinaryRemovesRector)
    (missingJudgment : ¬ r.localOrdinaryUsesPrudentJudgmentForRemoval) : False := by
  exact missingJudgment (canon563_local_ordinary_removes_rector_for_just_cause r h removed).2

example (f : MarriageFollowupDiscipline)
    (instructed : InstructionByCanon1125maini3 f) :
    f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded := instructed

example (f : MarriageFollowupDiscipline)
    (missing : ¬ f.bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded) :
    ¬ InstructionByCanon1125maini3 f := by
  intro instruction
  exact missing instruction

example (c : OriginalLawRemissionCaseByCanon1355)
    (scope : OriginalLawPenaltyScopeByCanon1355p1 c.base)
    (decreeRoute : DecreeingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation) :
    OriginalMayRemitLawPenaltyByCanon1355 c .decreeImposingOrdinary :=
  canon1355p1i1_1983_decree_imposing_ordinary_has_separate_remission_route c scope decreeRoute

example (c : OriginalLawRemissionCaseByCanon1355)
    (permitted : OriginalMayRemitLawPenaltyByCanon1355 c .promotingOrdinary) :
    PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation :=
  canon1355p1i1_1983_promoting_route_requires_that_ordinary_to_promote c permitted

example (c : RemissionCaseByCanon1355)
    (scope : RevisedLawPenaltyScopeByCanon1355p1 c.base)
    (decreeRoute : DecreeingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation) :
    CanRemitByCanon1355 c .decreeImposingOrdinary :=
  canon1355p1_decree_imposing_ordinary_has_separate_remission_route c scope decreeRoute

example (c : RemissionCaseByCanon1355)
    (permitted : CanRemitByCanon1355 c .promotingOrdinary) :
    PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation :=
  canon1355p1_promoter_route_requires_promoting_ordinary_to_promote c permitted

example (s : DiocesanSynodParticipants)
    (required : SynodRequiredParticipantsByCanon463p1 s) :
    s.allCalledRequiredMembersOweParticipation :=
  canon463p1_required_members_owe_participation s required

example (s : DiocesanSynodParticipants)
    (required : SynodRequiredParticipantsByCanon463p1 s) :
    SynodParticipantSelectionRulesByCanon463p1 s :=
  canon463p1_member_selection_obeys_source_criteria s required

example (s : DiocesanSynodParticipants)
    (selection : SynodLayMemberSelectionByCanon463p1 s)
    (councilExists : s.pastoralCouncilExists) :
    s.pastoralCouncilSelectsLayMembers /\ s.bishopDeterminesChosenMannerAndNumber :=
  selection.2.1 councilExists

example (s : DiocesanSynodParticipants)
    (selection : SynodLayMemberSelectionByCanon463p1 s)
    (noCouncil : ¬ s.pastoralCouncilExists) :
    s.bishopDeterminesLaySelectionMannerWhenNoPastoralCouncil :=
  selection.2.2 noCouncil

example (s : DiocesanSynodParticipants)
    (noCouncil : ¬ s.pastoralCouncilExists)
    (missingManner : ¬ s.bishopDeterminesLaySelectionMannerWhenNoPastoralCouncil) :
    ¬ SynodLayMemberSelectionByCanon463p1 s := by
  intro selection
  exact missingManner (selection.2.2 noCouncil)
