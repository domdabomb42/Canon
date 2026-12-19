import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.PeopleOfGod

/-! Book II, cc.330-367. These typed conditions distinguish the Roman
Pontiff's office, episcopal-college acts, consultative synods, curial service,
and legatine mandates. They formalize only the supplied canonical predicates;
they do not decide disputed ecclesiological interpretations. -/
namespace CanonLaw.Stage4.SupremeAuthority

inductive UniversalChurchOffice where
  | romanPontiff | collegeOfBishops | romanCuria | legate
  deriving DecidableEq, Repr

structure PontificalOffice where
  acceptedLegitimateElection : Prop
  episcopalCharacter : Prop
  episcopalConsecrationReceived : Prop
  fullSupremePowerAcquired : Prop
  freelyManifestedResignation : Prop
  resignationValid : Prop
  resignationAcceptedByAnother : Prop
  particularChurchPrimacy : Prop
  protectsBishopsProperPower : Prop
  modeOfExerciseSelected : Prop
  papalSentenceOrDecree : Prop
  appealPermitted : Prop
  popeSuccessorOfPeter : Prop
  headOfCollegeOfBishops : Prop
  vicarOfChristAndPastorOfUniversalChurch : Prop
  supremeFullImmediateUniversalOrdinaryPower : Prop
  canAlwaysExercisePowerFreely : Prop
  joinedInCommunionWithBishopsAndUniversalChurch : Prop
  needsOfChurch : Prop
  mayChoosePersonalOrCollegialMode : Prop

def PapalPowerAcquisitionByCanon332p1 (c : PontificalOffice) : Prop :=
  (c.acceptedLegitimateElection ∧ c.episcopalConsecrationReceived) →
    c.fullSupremePowerAcquired

def PapalResignationByCanon332p2 (c : PontificalOffice) : Prop :=
  c.freelyManifestedResignation →
    (c.resignationValid ∧ ¬ c.resignationAcceptedByAnother)

def PapalPrimacyByCanon333p1 (c : PontificalOffice) : Prop :=
  c.particularChurchPrimacy → c.protectsBishopsProperPower

def PapalModeByCanon333p2 (c : PontificalOffice) : Prop :=
  (c.joinedInCommunionWithBishopsAndUniversalChurch ∧ c.needsOfChurch) →
    (c.modeOfExerciseSelected ∧ c.mayChoosePersonalOrCollegialMode)

def NoRecourseByCanon333p3 (c : PontificalOffice) : Prop :=
  c.papalSentenceOrDecree → ¬ c.appealPermitted

theorem papal_power_acquisition_requires_election_and_episcopal_consecration
    (c : PontificalOffice) (h : PapalPowerAcquisitionByCanon332p1 c)
    (election : c.acceptedLegitimateElection) (consecration : c.episcopalConsecrationReceived) :
    c.fullSupremePowerAcquired := h ⟨election, consecration⟩

theorem papal_resignation_validity_is_free_manifestation_without_acceptance
    (c : PontificalOffice) (h : PapalResignationByCanon332p2 c)
    (manifested : c.freelyManifestedResignation) :
    c.resignationValid ∧ ¬ c.resignationAcceptedByAnother := h manifested

theorem papal_primacy_protects_proper_episcopal_power
    (c : PontificalOffice) (h : PapalPrimacyByCanon333p1 c)
    (primacy : c.particularChurchPrimacy) : c.protectsBishopsProperPower := h primacy

def PapalUniversalOfficeByCanon331 (c : PontificalOffice) : Prop :=
  c.popeSuccessorOfPeter ∧ c.headOfCollegeOfBishops ∧ c.vicarOfChristAndPastorOfUniversalChurch ∧
    c.supremeFullImmediateUniversalOrdinaryPower ∧ c.canAlwaysExercisePowerFreely

theorem canon331_roman_pontiff_holds_supreme_universal_ordinary_power_freely
    (c : PontificalOffice) (h : PapalUniversalOfficeByCanon331 c) :
    c.popeSuccessorOfPeter ∧ c.headOfCollegeOfBishops ∧ c.vicarOfChristAndPastorOfUniversalChurch ∧
      c.supremeFullImmediateUniversalOrdinaryPower ∧ c.canAlwaysExercisePowerFreely := h

theorem canon333p2_pontiff_chooses_mode_according_to_church_needs_in_communion
    (c : PontificalOffice) (h : PapalModeByCanon333p2 c)
    (communion : c.joinedInCommunionWithBishopsAndUniversalChurch) (need : c.needsOfChurch) :
    c.modeOfExerciseSelected ∧ c.mayChoosePersonalOrCollegialMode := h ⟨communion, need⟩

theorem no_appeal_lies_against_papal_decree
    (c : PontificalOffice) (h : NoRecourseByCanon333p3 c)
    (decree : c.papalSentenceOrDecree) : ¬ c.appealPermitted := h decree

structure VacantSeeContinuity where
  romanSeeVacantOrImpeded : Prop
  governanceAltered : Prop
  specialVacancyLawObserved : Prop
  collegePowerAttributedBySpecialLaw : Prop

def UniversalGovernanceContinuityByCanon335 (c : VacantSeeContinuity) : Prop :=
  c.romanSeeVacantOrImpeded → (¬ c.governanceAltered ∧ c.specialVacancyLawObserved)

def CardinalPowerDuringVacancyByCanon359 (c : VacantSeeContinuity) : Prop :=
  c.romanSeeVacantOrImpeded → c.collegePowerAttributedBySpecialLaw

theorem vacancy_preserves_governance_and_observes_special_law
    (c : VacantSeeContinuity) (h : UniversalGovernanceContinuityByCanon335 c)
    (vacant : c.romanSeeVacantOrImpeded) :
    ¬ c.governanceAltered ∧ c.specialVacancyLawObserved := h vacant

theorem cardinals_have_only_vacancy_power_attributed_by_special_law
    (c : VacantSeeContinuity) (h : CardinalPowerDuringVacancyByCanon359 c)
    (vacant : c.romanSeeVacantOrImpeded) : c.collegePowerAttributedBySpecialLaw := h vacant

structure EpiscopalCollegeAct where
  supremePontiffHead : Prop
  bishopsSacramentallyConsecrated : Prop
  bishopsInHierarchicalCommunion : Prop
  actsWithItsHead : Prop
  actsWithoutHead : Prop
  universalSupremePower : Prop
  solemnEcumenicalCouncil : Prop
  dispersedBishopsUnited : Prop
  papalDeclarationOrFreeAcceptance : Prop
  collegialAct : Prop
  papalConfirmation : Prop
  decreePromulgatedByPapalOrder : Prop
  obligatoryForce : Prop
  apostolicCollegeConstitutedByLord : Prop
  popeSuccessorPeter : Prop
  bishopsSuccessorsApostles : Prop
  unitedAmongThemselves : Prop
  collegeExercisesPowerInCouncil : Prop
  ecumenicalCouncilIsSolemnMode : Prop
  popeSelectsAndPromotesCollegialMeans : Prop
  bishopsHaveRightAndDutyToDeliberativeVote : Prop
  nonBishopHasDeliberativeVote : Prop

def CollegeMembershipByCanon336 (c : EpiscopalCollegeAct) : Prop :=
  c.supremePontiffHead ∧ c.bishopsSacramentallyConsecrated ∧
    c.bishopsInHierarchicalCommunion ∧ c.actsWithItsHead ∧ ¬ c.actsWithoutHead

def DispersedCollegeActByCanon337p2 (c : EpiscopalCollegeAct) : Prop :=
  (c.dispersedBishopsUnited ∧ c.papalDeclarationOrFreeAcceptance) → c.collegialAct

def CouncilDecreeForceByCanon341 (c : EpiscopalCollegeAct) : Prop :=
  (c.papalConfirmation ∧ c.decreePromulgatedByPapalOrder) → c.obligatoryForce

def ApostolicCollegeUnityByCanon330 (c : EpiscopalCollegeAct) : Prop :=
  c.apostolicCollegeConstitutedByLord ∧ c.popeSuccessorPeter ∧ c.bishopsSuccessorsApostles ∧ c.unitedAmongThemselves

def CollegePowerInCouncilByCanon337p1 (c : EpiscopalCollegeAct) : Prop :=
  c.ecumenicalCouncilIsSolemnMode → c.collegeExercisesPowerInCouncil

def PapalCollegialMeansByCanon337p3 (c : EpiscopalCollegeAct) : Prop :=
  c.popeSelectsAndPromotesCollegialMeans

def DeliberativeCouncilMembershipByCanon339p1 (c : EpiscopalCollegeAct) : Prop :=
  ¬ c.nonBishopHasDeliberativeVote ∧ c.bishopsHaveRightAndDutyToDeliberativeVote

theorem college_membership_requires_consecration_communion_and_head
    (c : EpiscopalCollegeAct) (h : CollegeMembershipByCanon336 c) :
    c.supremePontiffHead ∧ c.bishopsSacramentallyConsecrated ∧
      c.bishopsInHierarchicalCommunion ∧ c.actsWithItsHead ∧ ¬ c.actsWithoutHead := h

theorem dispersed_bishops_act_collegially_only_with_papal_declaration_or_acceptance
    (c : EpiscopalCollegeAct) (h : DispersedCollegeActByCanon337p2 c)
    (united : c.dispersedBishopsUnited) (papalAct : c.papalDeclarationOrFreeAcceptance) :
    c.collegialAct := h ⟨united, papalAct⟩

theorem council_decrees_need_confirmation_and_promulgation_for_force
    (c : EpiscopalCollegeAct) (h : CouncilDecreeForceByCanon341 c)
    (confirmed : c.papalConfirmation) (promulgated : c.decreePromulgatedByPapalOrder) :
    c.obligatoryForce := h ⟨confirmed, promulgated⟩

theorem canon330_peter_and_the_bishops_are_united_as_one_apostolic_college
    (c : EpiscopalCollegeAct) (h : ApostolicCollegeUnityByCanon330 c) :
    c.apostolicCollegeConstitutedByLord ∧ c.popeSuccessorPeter ∧ c.bishopsSuccessorsApostles ∧
      c.unitedAmongThemselves := h

theorem canon337p1_ecumenical_council_is_solemn_exercise_of_college_power
    (c : EpiscopalCollegeAct) (h : CollegePowerInCouncilByCanon337p1 c)
    (council : c.ecumenicalCouncilIsSolemnMode) : c.collegeExercisesPowerInCouncil := h council

theorem canon337p3_pontiff_selects_means_for_collegial_episcopal_action
    (c : EpiscopalCollegeAct) (h : PapalCollegialMeansByCanon337p3 c) :
    c.popeSelectsAndPromotesCollegialMeans := h

theorem canon339p1_only_bishop_members_have_deliberative_vote_right_and_duty
    (c : EpiscopalCollegeAct) (h : DeliberativeCouncilMembershipByCanon339p1 c) :
    ¬ c.nonBishopHasDeliberativeVote ∧ c.bishopsHaveRightAndDutyToDeliberativeVote := h

structure EcumenicalCouncil where
  papalConvocation : Prop
  papalPresiding : Prop
  papalApprovalOfDecrees : Prop
  papalDeterminesQuestionsAndOrder : Prop
  councilFatherProposesAdditionalQuestion : Prop
  popeApprovesAdditionalQuestion : Prop
  onlyBishopsInCollegeDeliberativeMembers : Prop
  nonBishopCalledBySupremeAuthority : Prop
  nonBishopRoleDeterminedBySupremeAuthority : Prop
  apostolicSeeVacantDuringCouncil : Prop
  sessionInterruptedByLaw : Prop
  newPopeContinuesOrDissolves : Prop

def ExclusiveCouncilControlByCanon338 (c : EcumenicalCouncil) : Prop :=
  c.papalConvocation ∧ c.papalPresiding ∧ c.papalApprovalOfDecrees ∧
    c.papalDeterminesQuestionsAndOrder

def AdditionalCouncilQuestionByCanon338p2 (c : EcumenicalCouncil) : Prop :=
  c.papalDeterminesQuestionsAndOrder ∧
    (c.councilFatherProposesAdditionalQuestion → c.popeApprovesAdditionalQuestion)

def CouncilVotingByCanon339p1 (c : EcumenicalCouncil) : Prop :=
  c.onlyBishopsInCollegeDeliberativeMembers

def CouncilGuestsByCanon339p2 (c : EcumenicalCouncil) : Prop :=
  c.nonBishopCalledBySupremeAuthority → c.nonBishopRoleDeterminedBySupremeAuthority

def CouncilInterruptionByCanon340 (c : EcumenicalCouncil) : Prop :=
  c.apostolicSeeVacantDuringCouncil → (c.sessionInterruptedByLaw ∧ c.newPopeContinuesOrDissolves)

theorem ecumenical_council_control_reserves_convocation_presidency_and_approval
    (c : EcumenicalCouncil) (h : ExclusiveCouncilControlByCanon338 c) :
    c.papalConvocation ∧ c.papalPresiding ∧ c.papalApprovalOfDecrees :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem canon338p2_pontiff_sets_council_order_and_approves_added_questions
    (c : EcumenicalCouncil) (h : AdditionalCouncilQuestionByCanon338p2 c) :
    c.papalDeterminesQuestionsAndOrder ∧
      (c.councilFatherProposesAdditionalQuestion → c.popeApprovesAdditionalQuestion) := h

theorem nonbishop_council_guest_role_is_set_by_supreme_authority
    (c : EcumenicalCouncil) (h : CouncilGuestsByCanon339p2 c)
    (called : c.nonBishopCalledBySupremeAuthority) :
    c.nonBishopRoleDeterminedBySupremeAuthority := h called

theorem council_interruption_on_vacancy_waits_for_new_pontiff
    (c : EcumenicalCouncil) (h : CouncilInterruptionByCanon340 c)
    (vacant : c.apostolicSeeVacantDuringCouncil) :
    c.sessionInterruptedByLaw ∧ c.newPopeContinuesOrDissolves := h vacant

structure SynodAct where
  synodDiscussesAndExpressesWishes : Prop
  deliberativePowerGrantedByRomanPontiff : Prop
  papalRatification : Prop
  synodDecree : Prop
  directPapalAuthority : Prop
  papalSetsAgenda : Prop
  synodFunctionEndsAtConclusion : Prop
  seeVacantAfterConvocation : Prop
  sessionSuspendedByLaw : Prop
  newPopeContinuesOrDissolves : Prop

def SynodDecisionByCanon343 (c : SynodAct) : Prop :=
  c.synodDecree → (c.deliberativePowerGrantedByRomanPontiff ∧ c.papalRatification)

def SynodAuthorityByCanon344 (c : SynodAct) : Prop :=
  c.directPapalAuthority ∧ c.papalSetsAgenda

def SynodSuspensionByCanon347p2 (c : SynodAct) : Prop :=
  c.seeVacantAfterConvocation → (c.sessionSuspendedByLaw ∧ c.newPopeContinuesOrDissolves)

theorem synod_decrees_require_papal_grant_and_ratification
    (c : SynodAct) (h : SynodDecisionByCanon343 c) (decree : c.synodDecree) :
    c.deliberativePowerGrantedByRomanPontiff ∧ c.papalRatification := h decree

theorem synod_is_directly_subject_to_papal_authority
    (c : SynodAct) (h : SynodAuthorityByCanon344 c) : c.directPapalAuthority := h.1

theorem vacancy_suspends_synod_until_new_pontiff_decides
    (c : SynodAct) (h : SynodSuspensionByCanon347p2 c)
    (vacant : c.seeVacantAfterConvocation) :
    c.sessionSuspendedByLaw ∧ c.newPopeContinuesOrDissolves := h vacant

structure RomanPontiffAssistance where
  bishopsAssistPontiff : Prop
  synodAssistsByCounsel : Prop
  cardinalsAssistPontiff : Prop
  otherPersonsOrInstitutesAssist : Prop
  functionEntrustedByLaw : Prop
  assistanceInPapalName : Prop
  assistanceByPapalAuthority : Prop
  servesGoodOfAllChurches : Prop

def AssistanceToPontiffByCanon334 (a : RomanPontiffAssistance) : Prop :=
  (a.bishopsAssistPontiff ∧ a.synodAssistsByCounsel ∧ a.cardinalsAssistPontiff ∧
    a.otherPersonsOrInstitutesAssist) →
      (a.functionEntrustedByLaw ∧ a.assistanceInPapalName ∧ a.assistanceByPapalAuthority ∧ a.servesGoodOfAllChurches)

theorem canon334_assistants_act_in_papal_name_and_authority_under_law_for_all_churches
    (a : RomanPontiffAssistance) (h : AssistanceToPontiffByCanon334 a)
    (assistance : a.bishopsAssistPontiff ∧ a.synodAssistsByCounsel ∧ a.cardinalsAssistPontiff ∧
      a.otherPersonsOrInstitutesAssist) :
    a.functionEntrustedByLaw ∧ a.assistanceInPapalName ∧ a.assistanceByPapalAuthority ∧ a.servesGoodOfAllChurches :=
  h assistance

structure SynodComposition where
  selectedFromDifferentWorldRegions : Prop
  meetsAtFixedTimes : Prop
  fostersPontiffAndBishopUnity : Prop
  advisesOnFaithMoralsAndDiscipline : Prop
  considersChurchActivityInWorld : Prop
  generalSession : Prop
  ordinaryGeneralSession : Prop
  extraordinaryGeneralSession : Prop
  specialSession : Prop
  universalChurchGoodAtIssue : Prop
  urgentResolutionNeeded : Prop
  regionSpecificAffairsAtIssue : Prop
  ordinaryMajorityAreConferenceElectedBishops : Prop
  specialLawDefinesElections : Prop
  otherOrdinaryMembersDesignatedBySpecialLaw : Prop
  ordinaryMembersAppointedByPontiff : Prop
  clericalReligiousMembersElected : Prop
  extraordinaryMajorityAreBishopsByOfficeUnderSpecialLaw : Prop
  extraordinaryOtherMembersAppointedByPontiff : Prop
  extraordinaryReligiousMembersElected : Prop
  specialMembersSelectedFromCalledRegions : Prop
  synodSessionConcludedByPontiff : Prop
  entrustedMemberFunctionCeases : Prop
  permanentGeneralSecretariat : Prop
  generalSecretaryAppointedByPontiff : Prop
  secretariatCouncilOfBishops : Prop
  councilMembersSomeElectedBySynod : Prop
  councilMembersSomeAppointedByPontiff : Prop
  generalSessionBegins : Prop
  councilFunctionCeases : Prop
  specialSecretaryConstitutedForSession : Prop
  specialSecretaryAppointedByPontiff : Prop
  synodSessionCompleted : Prop
  specialSecretaryFunctionCeases : Prop

def SynodNatureByCanon342 (s : SynodComposition) : Prop :=
  s.selectedFromDifferentWorldRegions ∧ s.meetsAtFixedTimes ∧ s.fostersPontiffAndBishopUnity ∧
    s.advisesOnFaithMoralsAndDiscipline ∧ s.considersChurchActivityInWorld

def SynodSessionsByCanon345 (s : SynodComposition) : Prop :=
  (s.generalSession → (s.ordinaryGeneralSession ∨ s.extraordinaryGeneralSession)) ∧
    (s.specialSession → s.regionSpecificAffairsAtIssue) ∧
    (s.ordinaryGeneralSession → s.universalChurchGoodAtIssue) ∧
    (s.extraordinaryGeneralSession → s.universalChurchGoodAtIssue ∧ s.urgentResolutionNeeded)

def OrdinarySynodCompositionByCanon346p1 (s : SynodComposition) : Prop :=
  s.ordinaryGeneralSession →
    (s.ordinaryMajorityAreConferenceElectedBishops ∧ s.specialLawDefinesElections ∧
      s.otherOrdinaryMembersDesignatedBySpecialLaw ∧ s.ordinaryMembersAppointedByPontiff ∧
      s.clericalReligiousMembersElected)

def ExtraordinarySynodCompositionByCanon346p2 (s : SynodComposition) : Prop :=
  s.extraordinaryGeneralSession →
    (s.extraordinaryMajorityAreBishopsByOfficeUnderSpecialLaw ∧
      s.extraordinaryOtherMembersAppointedByPontiff ∧ s.extraordinaryReligiousMembersElected)

def SpecialSynodCompositionByCanon346p3 (s : SynodComposition) : Prop :=
  s.specialSession → s.specialMembersSelectedFromCalledRegions

def SynodConclusionByCanon347p1 (s : SynodComposition) : Prop :=
  (s.synodSessionConcludedByPontiff) → s.entrustedMemberFunctionCeases

def SynodSecretariatByCanon348p1 (s : SynodComposition) : Prop :=
  s.permanentGeneralSecretariat ∧ s.generalSecretaryAppointedByPontiff ∧
    s.secretariatCouncilOfBishops ∧ s.councilMembersSomeElectedBySynod ∧
    s.councilMembersSomeAppointedByPontiff ∧ (s.generalSessionBegins → s.councilFunctionCeases)

def SessionSecretaryByCanon348p2 (s : SynodComposition) : Prop :=
  s.specialSecretaryConstitutedForSession ∧ s.specialSecretaryAppointedByPontiff ∧
    (s.synodSessionCompleted → s.specialSecretaryFunctionCeases)

theorem canon342_synod_has_regional_membership_and_consultative_universal_mission
    (s : SynodComposition) (h : SynodNatureByCanon342 s) :
    s.selectedFromDifferentWorldRegions ∧ s.meetsAtFixedTimes ∧ s.fostersPontiffAndBishopUnity ∧
      s.advisesOnFaithMoralsAndDiscipline ∧ s.considersChurchActivityInWorld := h

theorem canon345_synod_sessions_distinguish_universal_and_regional_questions
    (s : SynodComposition) (h : SynodSessionsByCanon345 s) :
    (s.generalSession → (s.ordinaryGeneralSession ∨ s.extraordinaryGeneralSession)) ∧
      (s.specialSession → s.regionSpecificAffairsAtIssue) ∧
      (s.ordinaryGeneralSession → s.universalChurchGoodAtIssue) ∧
      (s.extraordinaryGeneralSession → s.universalChurchGoodAtIssue ∧ s.urgentResolutionNeeded) := h

theorem canon346p1_ordinary_session_membership_uses_special_law_and_pontifical_appointments
    (s : SynodComposition) (h : OrdinarySynodCompositionByCanon346p1 s)
    (ordinary : s.ordinaryGeneralSession) :
    s.ordinaryMajorityAreConferenceElectedBishops ∧ s.specialLawDefinesElections ∧
      s.otherOrdinaryMembersDesignatedBySpecialLaw ∧ s.ordinaryMembersAppointedByPontiff ∧
      s.clericalReligiousMembersElected := h ordinary

theorem canon346p2_extraordinary_session_membership_uses_special_law_and_office
    (s : SynodComposition) (h : ExtraordinarySynodCompositionByCanon346p2 s)
    (extraordinary : s.extraordinaryGeneralSession) :
    s.extraordinaryMajorityAreBishopsByOfficeUnderSpecialLaw ∧
      s.extraordinaryOtherMembersAppointedByPontiff ∧ s.extraordinaryReligiousMembersElected := h extraordinary

theorem canon346p3_special_session_members_come_from_called_regions
    (s : SynodComposition) (h : SpecialSynodCompositionByCanon346p3 s)
    (special : s.specialSession) : s.specialMembersSelectedFromCalledRegions := h special

theorem canon347p1_pontifical_conclusion_ends_members_entrusted_function
    (s : SynodComposition) (h : SynodConclusionByCanon347p1 s)
    (concluded : s.synodSessionConcludedByPontiff) : s.entrustedMemberFunctionCeases := h concluded

theorem canon348p1_permanent_secretariat_and_council_have_distinct_appointment_routes
    (s : SynodComposition) (h : SynodSecretariatByCanon348p1 s) :
    s.permanentGeneralSecretariat ∧ s.generalSecretaryAppointedByPontiff ∧
      s.secretariatCouncilOfBishops ∧ s.councilMembersSomeElectedBySynod ∧
      s.councilMembersSomeAppointedByPontiff ∧ (s.generalSessionBegins → s.councilFunctionCeases) := h

theorem canon348p2_special_secretaries_serve_only_until_session_completion
    (s : SynodComposition) (h : SessionSecretaryByCanon348p2 s) :
    s.specialSecretaryConstitutedForSession ∧ s.specialSecretaryAppointedByPontiff ∧
      (s.synodSessionCompleted → s.specialSecretaryFunctionCeases) := h

structure CardinalStatus where
  presbyterallyOrdained : Prop
  createdByPublicRomanPontiffDecree : Prop
  nameReservedInPectore : Prop
  namePubliclyAnnounced : Prop
  cardinalRightsAndDuties : Prop
  cardinalGovernanceOverTitledChurch : Prop
  assistanceDuty : Prop
  curialOfficeholderNonDiocesanBishop : Prop
  residenceInRome : Prop

def CardinalCreationByCanon351p2 (c : CardinalStatus) : Prop :=
  c.createdByPublicRomanPontiffDecree → c.cardinalRightsAndDuties

def InPectoreStatusByCanon351p3 (c : CardinalStatus) : Prop :=
  (c.nameReservedInPectore ∧ ¬ c.namePubliclyAnnounced) → ¬ c.cardinalRightsAndDuties

def CardinalTitledChurchLimitByCanon357p1 (c : CardinalStatus) : Prop :=
  ¬ c.cardinalGovernanceOverTitledChurch

def CardinalResidenceByCanon356 (c : CardinalStatus) : Prop :=
  (c.assistanceDuty ∧ c.curialOfficeholderNonDiocesanBishop) → c.residenceInRome

theorem cardinal_rights_begin_with_public_creation_decree
    (c : CardinalStatus) (h : CardinalCreationByCanon351p2 c)
    (created : c.createdByPublicRomanPontiffDecree) : c.cardinalRightsAndDuties := h created

theorem reserved_in_pectore_name_withholds_cardinal_rights_and_duties
    (c : CardinalStatus) (h : InPectoreStatusByCanon351p3 c)
    (reserved : c.nameReservedInPectore) (unpublished : ¬ c.namePubliclyAnnounced) :
    ¬ c.cardinalRightsAndDuties := h ⟨reserved, unpublished⟩

theorem cardinal_title_does_not_confer_governance_over_local_church
    (c : CardinalStatus) (h : CardinalTitledChurchLimitByCanon357p1 c) :
    ¬ c.cardinalGovernanceOverTitledChurch := h

theorem qualifying_curial_cardinal_resides_in_rome
    (c : CardinalStatus) (h : CardinalResidenceByCanon356 c)
    (assists : c.assistanceDuty) (office : c.curialOfficeholderNonDiocesanBishop) :
    c.residenceInRome := h ⟨assists, office⟩

structure DelegatedLegate where
  entrustedMandate : Prop
  actWithinMandate : Prop
  actBeyondMandate : Prop
  representsRomanPontiffOrSee : Prop
  assistsBishopWithoutDisplacingPower : Prop
  localOrdinariesInformedWhenPossible : Prop
  legationSeatExemptFromLocalGovernance : Prop
  marriageException : Prop
  mandateFulfilled : Prop
  notifiedOfRecall : Prop
  resignationAccepted : Prop
  functionCeased : Prop
  seeVacant : Prop
  letterProvidesOtherwise : Prop
  stableRepresentationToParticularChurchesOrState : Prop
  legateSeatMarriageMatter : Prop
  localOrdinariesNotifiedBeforeLiturgyWhenPossible : Prop
  legateCelebratesInAllLegationChurches : Prop
  pontificalsMayBeUsed : Prop

def LegateCompetenceByCanon358 (c : DelegatedLegate) : Prop :=
  c.entrustedMandate → (c.actWithinMandate ∧ ¬ c.actBeyondMandate)

def LegateRepresentationByCanon363 (c : DelegatedLegate) : Prop :=
  c.stableRepresentationToParticularChurchesOrState

def LegateAssistanceByCanon364 (c : DelegatedLegate) : Prop :=
  c.assistsBishopWithoutDisplacingPower

def LegationExemptionByCanon366i1 (c : DelegatedLegate) : Prop :=
  ¬ c.legateSeatMarriageMatter → c.legationSeatExemptFromLocalGovernance

def LegationLiturgyByCanon366i2 (c : DelegatedLegate) : Prop :=
  (c.localOrdinariesNotifiedBeforeLiturgyWhenPossible ∧ c.legateCelebratesInAllLegationChurches) →
    c.pontificalsMayBeUsed

def LegationPrivilegesByCanon366 (c : DelegatedLegate) : Prop :=
  LegationExemptionByCanon366i1 c ∧ LegationLiturgyByCanon366i2 c

def LegateCessationByCanon367 (c : DelegatedLegate) : Prop :=
  (c.mandateFulfilled ∨ c.notifiedOfRecall ∨ c.resignationAccepted) → c.functionCeased

def VacancyPreservesLegateByCanon367 (c : DelegatedLegate) : Prop :=
  (c.seeVacant ∧ ¬ c.letterProvidesOtherwise) → ¬ c.functionCeased

theorem legate_cannot_exceed_the_mandate_entrusted
    (c : DelegatedLegate) (h : LegateCompetenceByCanon358 c)
    (mandate : c.entrustedMandate) : c.actWithinMandate ∧ ¬ c.actBeyondMandate := h mandate

theorem legate_assists_bishops_without_displacing_legitimate_power
    (c : DelegatedLegate) (h : LegateAssistanceByCanon364 c) :
    c.assistsBishopWithoutDisplacingPower := h

theorem canon363p1_legates_stably_represent_pontiff_to_sent_particular_churches_or_state
    (c : DelegatedLegate) (h : LegateRepresentationByCanon363 c) :
    c.stableRepresentationToParticularChurchesOrState := h

theorem legate_function_ceases_on_completion_recall_or_accepted_resignation
    (c : DelegatedLegate) (h : LegateCessationByCanon367 c)
    (ended : c.mandateFulfilled ∨ c.notifiedOfRecall ∨ c.resignationAccepted) :
    c.functionCeased := h ended

theorem see_vacancy_alone_does_not_end_legates_mandate
    (c : DelegatedLegate) (h : VacancyPreservesLegateByCanon367 c)
    (vacant : c.seeVacant) (noException : ¬ c.letterProvidesOtherwise) : ¬ c.functionCeased :=
  h ⟨vacant, noException⟩

theorem canon366i1_legation_seat_exemption_excludes_marriage_matters
    (c : DelegatedLegate) (h : LegationExemptionByCanon366i1 c)
    (notMarriage : ¬ c.legateSeatMarriageMatter) : c.legationSeatExemptFromLocalGovernance := h notMarriage

theorem canon366i2_legates_may_celebrate_in_legation_churches_after_prior_notification
    (c : DelegatedLegate) (h : LegationLiturgyByCanon366i2 c)
    (notified : c.localOrdinariesNotifiedBeforeLiturgyWhenPossible)
    (celebrates : c.legateCelebratesInAllLegationChurches) : c.pontificalsMayBeUsed := h ⟨notified, celebrates⟩

theorem canon366_legation_privileges_include_limited_exemption_and_liturgical_faculty
    (c : DelegatedLegate) (h : LegationPrivilegesByCanon366 c) :
    LegationExemptionByCanon366i1 c ∧ LegationLiturgyByCanon366i2 c := h

structure RomanCuriaAndLegation where
  popeConductsUniversalChurchAffairsThroughCuria : Prop
  curiaActsInPapalName : Prop
  curiaActsByPapalAuthority : Prop
  curiaServesParticularChurches : Prop
  curiaCompetenceDefinedBySpecialLaw : Prop
  holySeeTermIncludesRomanPontiff : Prop
  holySeeTermIncludesCurialInstitutes : Prop
  contextExcludesCurialMeaning : Prop
  pontiffAppointsSendsTransfersRecallsLegates : Prop
  legateToState : Prop
  internationalLawObserved : Prop
  legateRepresentsApostolicSee : Prop

def CurialServiceByCanon360 (c : RomanCuriaAndLegation) : Prop :=
  c.popeConductsUniversalChurchAffairsThroughCuria →
    (c.curiaActsInPapalName ∧ c.curiaActsByPapalAuthority ∧ c.curiaServesParticularChurches ∧
      c.curiaCompetenceDefinedBySpecialLaw)

def HolySeeUsageByCanon361 (c : RomanCuriaAndLegation) : Prop :=
  c.holySeeTermIncludesRomanPontiff ∧
    (¬ c.contextExcludesCurialMeaning → c.holySeeTermIncludesCurialInstitutes)

def PontificalLegateAppointmentByCanon362 (c : RomanCuriaAndLegation) : Prop :=
  c.pontiffAppointsSendsTransfersRecallsLegates ∧
    (c.legateToState → c.internationalLawObserved)

def LegateRepresentationByCanon363p2 (c : RomanCuriaAndLegation) : Prop :=
  c.legateRepresentsApostolicSee

theorem roman_curia_acts_in_papal_name_and_authority_for_churches
    (c : RomanCuriaAndLegation) (h : CurialServiceByCanon360 c)
    (throughCuria : c.popeConductsUniversalChurchAffairsThroughCuria) :
    c.curiaActsInPapalName ∧ c.curiaActsByPapalAuthority ∧ c.curiaServesParticularChurches ∧
      c.curiaCompetenceDefinedBySpecialLaw := h throughCuria

theorem canon361_holy_see_includes_roman_pontiff_and_contextually_curia
    (c : RomanCuriaAndLegation) (h : HolySeeUsageByCanon361 c) :
    c.holySeeTermIncludesRomanPontiff ∧
      (¬ c.contextExcludesCurialMeaning → c.holySeeTermIncludesCurialInstitutes) := h

theorem papal_legates_are_appointed_transferred_or_recalled_by_pontiff
    (c : RomanCuriaAndLegation) (h : PontificalLegateAppointmentByCanon362 c) :
    c.pontiffAppointsSendsTransfersRecallsLegates := h.1

theorem canon363p2_pontifical_mission_delegates_and_observers_represent_see
    (c : RomanCuriaAndLegation) (h : LegateRepresentationByCanon363p2 c) :
    c.legateRepresentsApostolicSee := h

structure CardinalConsistory where
  popeConvokesAndPresides : Prop
  ordinaryConsistory : Prop
  cardinalsPresentInRomeSummoned : Prop
  graveMatterOrSolemnAct : Prop
  extraordinaryConsistory : Prop
  allCardinalsSummoned : Prop
  ordinarySolemnConsistory : Prop
  invitedNonCardinalsAdmitted : Prop
  consistoryPublic : Prop
  curiaCardinalAgeAtLeastSeventyFive : Prop
  popeRequestsOfficeResignation : Prop

def OrdinaryConsistoryByCanon353p2 (c : CardinalConsistory) : Prop :=
  c.ordinaryConsistory → c.cardinalsPresentInRomeSummoned

def ExtraordinaryConsistoryByCanon353p3 (c : CardinalConsistory) : Prop :=
  c.extraordinaryConsistory → c.allCardinalsSummoned

def PublicConsistoryByCanon353p4 (c : CardinalConsistory) : Prop :=
  c.consistoryPublic →
    (c.ordinarySolemnConsistory ∧ c.invitedNonCardinalsAdmitted)

def CardinalCuriaResignationByCanon354 (c : CardinalConsistory) : Prop :=
  (c.curiaCardinalAgeAtLeastSeventyFive) → c.popeRequestsOfficeResignation

theorem ordinary_consistory_summons_cardinals_present_in_rome
    (c : CardinalConsistory) (h : OrdinaryConsistoryByCanon353p2 c)
    (ordinary : c.ordinaryConsistory) : c.cardinalsPresentInRomeSummoned := h ordinary

theorem extraordinary_consistory_summons_all_cardinals
    (c : CardinalConsistory) (h : ExtraordinaryConsistoryByCanon353p3 c)
    (extraordinary : c.extraordinaryConsistory) : c.allCardinalsSummoned := h extraordinary

theorem public_consistory_is_limited_to_ordinary_solemn_consistory
    (c : CardinalConsistory) (h : PublicConsistoryByCanon353p4 c)
    (isPublic : c.consistoryPublic) : c.ordinarySolemnConsistory ∧ c.invitedNonCardinalsAdmitted := h isPublic

theorem curia_cardinal_at_seventy_five_is_asked_to_resign_office
    (c : CardinalConsistory) (h : CardinalCuriaResignationByCanon354 c)
    (age : c.curiaCardinalAgeAtLeastSeventyFive) : c.popeRequestsOfficeResignation := h age

structure CardinalCollegeSpecifics where
  electionUnderSpecialLaw : Prop
  cardinalsConvokedForMajorQuestion : Prop
  collegialAssistanceToPontiff : Prop
  individualAssistanceThroughOffice : Prop
  dailyCareOfUniversalChurch : Prop
  episcopalOrder : Prop
  presbyteralOrder : Prop
  diaconalOrder : Prop
  pontiffAssignsSuburbicarianOrEasternPatriarchTitle : Prop
  pontiffAssignsRomanPresbyteralTitleOrDiaconia : Prop
  easternPatriarchKeepsPatriarchalSeeAsTitle : Prop
  deanHasOstiaAndPriorTitle : Prop
  consistoryChoice : Prop
  pontiffApprovesTransferChoice : Prop
  orderPriorityObserved : Prop
  presbyteralTitleTransfer : Prop
  diaconalTitleTransfer : Prop
  diaconalServiceTenYears : Prop
  transferFromDiaconalToPresbyteral : Prop
  precedenceOverLaterCreatedPresbyters : Prop
  pontiffSelectsCardinal : Prop
  ordainedAtLeastPresbyter : Prop
  outstandingQualities : Prop
  candidateNotBishop : Prop
  episcopalConsecrationReceived : Prop
  deanPresides : Prop
  assistantSubstitutesIfDeanImpeded : Prop
  deanOrAssistantGovernsOtherCardinals : Prop
  deanElectionVacant : Prop
  onlySuburbicarianCardinalsElect : Prop
  electedFromTheirGroup : Prop
  assistantOrOldestPresidesElection : Prop
  electionResultSubmittedToPontiff : Prop
  pontiffApprovesDean : Prop
  assistantDeanElection : Prop
  deanPresidesAssistantElection : Prop
  pontiffApprovesAssistantDean : Prop
  deanAndAssistantDomiciledInRome : Prop
  cardinalsGatherByPontificalOrder : Prop
  pontiffPresidesConsistory : Prop
  consistoryOrdinaryOrExtraordinary : Prop
  deanCanOrdainElectedPontiffIfNeeded : Prop
  assistantCanOrdainIfDeanImpeded : Prop
  seniorEpiscopalCardinalCanOrdainIfBothImpeded : Prop
  seniorDeaconAnnouncesNewPontiff : Prop
  seniorDeaconPlacesOrDeliversPallium : Prop
  cardinalOutsideRomeAndOwnDiocese : Prop
  matterPersonalToCardinal : Prop
  exemptFromHostBishopGovernance : Prop

def CardinalCollegeByCanon349 (c : CardinalCollegeSpecifics) : Prop :=
  c.electionUnderSpecialLaw ∧ c.cardinalsConvokedForMajorQuestion →
    (c.collegialAssistanceToPontiff ∧ c.individualAssistanceThroughOffice ∧ c.dailyCareOfUniversalChurch)

def CardinalOrdersByCanon350p1 (c : CardinalCollegeSpecifics) : Prop :=
  c.episcopalOrder ∧ c.presbyteralOrder ∧ c.diaconalOrder ∧ c.pontiffAssignsSuburbicarianOrEasternPatriarchTitle

def CardinalTitleByCanon350p2 (c : CardinalCollegeSpecifics) : Prop := c.pontiffAssignsRomanPresbyteralTitleOrDiaconia
def PatriarchTitleByCanon350p3 (c : CardinalCollegeSpecifics) : Prop := c.easternPatriarchKeepsPatriarchalSeeAsTitle
def DeanTitleByCanon350p4 (c : CardinalCollegeSpecifics) : Prop := c.deanHasOstiaAndPriorTitle

def CardinalTitleTransferByCanon350p5 (c : CardinalCollegeSpecifics) : Prop :=
  (c.consistoryChoice ∧ c.pontiffApprovesTransferChoice ∧ c.orderPriorityObserved) →
    (c.presbyteralTitleTransfer ∧ c.diaconalTitleTransfer ∧
      (c.diaconalServiceTenYears → c.transferFromDiaconalToPresbyteral))

def CardinalTransferPrecedenceByCanon350p6 (c : CardinalCollegeSpecifics) : Prop :=
  c.transferFromDiaconalToPresbyteral → c.precedenceOverLaterCreatedPresbyters

def CardinalSelectionByCanon351p1 (c : CardinalCollegeSpecifics) : Prop :=
  (c.pontiffSelectsCardinal ∧ c.ordainedAtLeastPresbyter ∧ c.outstandingQualities) ∧
    (c.candidateNotBishop → c.episcopalConsecrationReceived)

def CardinalDeanPresidencyByCanon352p1 (c : CardinalCollegeSpecifics) : Prop :=
  c.deanPresides ∧ c.assistantSubstitutesIfDeanImpeded ∧ ¬ c.deanOrAssistantGovernsOtherCardinals

def CardinalDeanElectionByCanon352p2 (c : CardinalCollegeSpecifics) : Prop :=
  (c.deanElectionVacant ∧ c.onlySuburbicarianCardinalsElect ∧ c.electedFromTheirGroup) →
    (c.assistantOrOldestPresidesElection ∧ c.electionResultSubmittedToPontiff ∧ c.pontiffApprovesDean)

def CardinalAssistantDeanElectionByCanon352p3 (c : CardinalCollegeSpecifics) : Prop :=
  (c.assistantDeanElection ∧ c.deanPresidesAssistantElection) → c.pontiffApprovesAssistantDean

def CardinalDomicileByCanon352p4 (c : CardinalCollegeSpecifics) : Prop := c.deanAndAssistantDomiciledInRome

def ConsistoryByCanon353p1 (c : CardinalCollegeSpecifics) : Prop :=
  c.cardinalsGatherByPontificalOrder ∧ c.pontiffPresidesConsistory ∧ c.consistoryOrdinaryOrExtraordinary

def ElectedPontiffOrdinationByCanon355p1 (c : CardinalCollegeSpecifics) : Prop :=
  c.deanCanOrdainElectedPontiffIfNeeded ∧ c.assistantCanOrdainIfDeanImpeded ∧
    c.seniorEpiscopalCardinalCanOrdainIfBothImpeded

def SeniorDeaconFunctionByCanon355p2 (c : CardinalCollegeSpecifics) : Prop :=
  c.seniorDeaconAnnouncesNewPontiff ∧ c.seniorDeaconPlacesOrDeliversPallium

def CardinalPersonalExemptionByCanon357p2 (c : CardinalCollegeSpecifics) : Prop :=
  (c.cardinalOutsideRomeAndOwnDiocese ∧ c.matterPersonalToCardinal) → c.exemptFromHostBishopGovernance

theorem canon349_cardinals_assist_pontiff_collegially_and_individually
    (c : CardinalCollegeSpecifics) (h : CardinalCollegeByCanon349 c)
    (basis : c.electionUnderSpecialLaw ∧ c.cardinalsConvokedForMajorQuestion) :
    c.collegialAssistanceToPontiff ∧ c.individualAssistanceThroughOffice ∧ c.dailyCareOfUniversalChurch := h basis

theorem canon350p1_cardinal_college_has_three_orders
    (c : CardinalCollegeSpecifics) (h : CardinalOrdersByCanon350p1 c) :
    c.episcopalOrder ∧ c.presbyteralOrder ∧ c.diaconalOrder ∧ c.pontiffAssignsSuburbicarianOrEasternPatriarchTitle := h

theorem canon350p2_pontiff_assigns_roman_title_or_diaconia
    (c : CardinalCollegeSpecifics) (h : CardinalTitleByCanon350p2 c) : c.pontiffAssignsRomanPresbyteralTitleOrDiaconia := h

theorem canon350p3_eastern_patriarch_retains_patriarchal_see_as_title
    (c : CardinalCollegeSpecifics) (h : PatriarchTitleByCanon350p3 c) : c.easternPatriarchKeepsPatriarchalSeeAsTitle := h

theorem canon350p4_dean_holds_title_of_ostia_alongside_prior_title
    (c : CardinalCollegeSpecifics) (h : DeanTitleByCanon350p4 c) : c.deanHasOstiaAndPriorTitle := h

theorem canon350p5_order_transfer_requires_consistory_choice_and_papal_approval
    (c : CardinalCollegeSpecifics) (h : CardinalTitleTransferByCanon350p5 c)
    (choice : c.consistoryChoice) (approval : c.pontiffApprovesTransferChoice) (priority : c.orderPriorityObserved) :
    c.presbyteralTitleTransfer ∧ c.diaconalTitleTransfer ∧
      (c.diaconalServiceTenYears → c.transferFromDiaconalToPresbyteral) := h ⟨choice, approval, priority⟩

theorem canon350p6_diaconal_transfer_carries_precedence_rule
    (c : CardinalCollegeSpecifics) (h : CardinalTransferPrecedenceByCanon350p6 c)
    (transfer : c.transferFromDiaconalToPresbyteral) : c.precedenceOverLaterCreatedPresbyters := h transfer

theorem canon351p1_pontifical_cardinal_selection_requires_order_and_qualities
    (c : CardinalCollegeSpecifics) (h : CardinalSelectionByCanon351p1 c) :
    (c.pontiffSelectsCardinal ∧ c.ordainedAtLeastPresbyter ∧ c.outstandingQualities) ∧
      (c.candidateNotBishop → c.episcopalConsecrationReceived) := h

theorem canon352p1_dean_presides_without_governance_over_cardinals
    (c : CardinalCollegeSpecifics) (h : CardinalDeanPresidencyByCanon352p1 c) :
    c.deanPresides ∧ c.assistantSubstitutesIfDeanImpeded ∧ ¬ c.deanOrAssistantGovernsOtherCardinals := h

theorem canon352p2_dean_election_is_confined_and_requires_pontifical_approval
    (c : CardinalCollegeSpecifics) (h : CardinalDeanElectionByCanon352p2 c)
    (vacancy : c.deanElectionVacant) (electors : c.onlySuburbicarianCardinalsElect)
    (group : c.electedFromTheirGroup) :
    c.assistantOrOldestPresidesElection ∧ c.electionResultSubmittedToPontiff ∧ c.pontiffApprovesDean :=
  h ⟨vacancy, electors, group⟩

theorem canon352p3_assistant_dean_election_requires_pontifical_approval
    (c : CardinalCollegeSpecifics) (h : CardinalAssistantDeanElectionByCanon352p3 c)
    (election : c.assistantDeanElection) (presided : c.deanPresidesAssistantElection) :
    c.pontiffApprovesAssistantDean := h ⟨election, presided⟩

theorem canon352p4_cardinal_deanership_requires_rome_domicile
    (c : CardinalCollegeSpecifics) (h : CardinalDomicileByCanon352p4 c) : c.deanAndAssistantDomiciledInRome := h

theorem canon353p1_consistory_is_gathered_by_and_presided_by_pontiff
    (c : CardinalCollegeSpecifics) (h : ConsistoryByCanon353p1 c) :
    c.cardinalsGatherByPontificalOrder ∧ c.pontiffPresidesConsistory ∧ c.consistoryOrdinaryOrExtraordinary := h

theorem canon355p1_elected_pontiff_ordination_follows_ordered_substitution
    (c : CardinalCollegeSpecifics) (h : ElectedPontiffOrdinationByCanon355p1 c) :
    c.deanCanOrdainElectedPontiffIfNeeded ∧ c.assistantCanOrdainIfDeanImpeded ∧
      c.seniorEpiscopalCardinalCanOrdainIfBothImpeded := h

theorem canon355p2_senior_deacon_announces_pontiff_and_handles_pallium
    (c : CardinalCollegeSpecifics) (h : SeniorDeaconFunctionByCanon355p2 c) :
    c.seniorDeaconAnnouncesNewPontiff ∧ c.seniorDeaconPlacesOrDeliversPallium := h

theorem canon357p2_personal_cardinal_matters_exempt_from_host_bishop_governance
    (c : CardinalCollegeSpecifics) (h : CardinalPersonalExemptionByCanon357p2 c)
    (outside : c.cardinalOutsideRomeAndOwnDiocese) (personal : c.matterPersonalToCardinal) :
    c.exemptFromHostBishopGovernance := h ⟨outside, personal⟩

structure LegatePastoralFunctions where
  reportsParticularChurchConditionAndGoodOfSouls : Prop
  assistsBishopsWithoutDisplacingLegitimatePower : Prop
  assistsConferenceOfBishops : Prop
  transmitsOrProposesBishopCandidates : Prop
  conductsCandidateInformationProcess : Prop
  followsApostolicSeeNormsForProcess : Prop
  promotesPeaceProgressAndCooperationOfPeoples : Prop
  fostersRelationsWithOtherChurchesAndReligionsWithBishops : Prop
  protectsChurchMissionBeforeStateWithBishops : Prop
  exercisesSeeFacultiesAndOtherEntrustedMandates : Prop
  legateToState : Prop
  followsInternationalLaw : Prop
  promotesRelationsWithStateAuthorities : Prop
  handlesChurchStateQuestionsAndConcordats : Prop
  consultsBishopsAsCircumstancesSuggest : Prop
  informsBishopsOfCourseOfAffairs : Prop

def LegateDutiesByCanon364 (l : LegatePastoralFunctions) : Prop :=
  l.reportsParticularChurchConditionAndGoodOfSouls ∧ l.assistsBishopsWithoutDisplacingLegitimatePower ∧
    l.assistsConferenceOfBishops ∧ l.transmitsOrProposesBishopCandidates ∧
    l.conductsCandidateInformationProcess ∧ l.followsApostolicSeeNormsForProcess ∧
    l.promotesPeaceProgressAndCooperationOfPeoples ∧ l.fostersRelationsWithOtherChurchesAndReligionsWithBishops ∧
    l.protectsChurchMissionBeforeStateWithBishops ∧ l.exercisesSeeFacultiesAndOtherEntrustedMandates

def LegateStateRelationsByCanon365p1 (l : LegatePastoralFunctions) : Prop :=
  (l.legateToState ∧ l.followsInternationalLaw) →
    (l.promotesRelationsWithStateAuthorities ∧ l.handlesChurchStateQuestionsAndConcordats)

def LegateConsultationByCanon365p2 (l : LegatePastoralFunctions) : Prop :=
  l.consultsBishopsAsCircumstancesSuggest ∧ l.informsBishopsOfCourseOfAffairs

theorem canon364_legation_duties_preserve_local_authority_and_serve_mission
    (l : LegatePastoralFunctions) (h : LegateDutiesByCanon364 l) :
    l.reportsParticularChurchConditionAndGoodOfSouls ∧ l.assistsBishopsWithoutDisplacingLegitimatePower ∧
      l.assistsConferenceOfBishops ∧ l.transmitsOrProposesBishopCandidates ∧
      l.conductsCandidateInformationProcess ∧ l.followsApostolicSeeNormsForProcess ∧
      l.promotesPeaceProgressAndCooperationOfPeoples ∧ l.fostersRelationsWithOtherChurchesAndReligionsWithBishops ∧
      l.protectsChurchMissionBeforeStateWithBishops ∧ l.exercisesSeeFacultiesAndOtherEntrustedMandates := h

theorem canon365p1_state_legation_handles_diplomatic_and_concordat_matters
    (l : LegatePastoralFunctions) (h : LegateStateRelationsByCanon365p1 l)
    (stateLegate : l.legateToState) (internationalLaw : l.followsInternationalLaw) :
    l.promotesRelationsWithStateAuthorities ∧ l.handlesChurchStateQuestionsAndConcordats :=
  h ⟨stateLegate, internationalLaw⟩

theorem canon365p2_legation_consults_and_informs_local_bishops
    (l : LegatePastoralFunctions) (h : LegateConsultationByCanon365p2 l) :
    l.consultsBishopsAsCircumstancesSuggest ∧ l.informsBishopsOfCourseOfAffairs := h



/-- Enumerated powers of the Roman Pontiff over the Synod of Bishops (canon 344). -/
structure PapalSynodAdministration where
  convocationJudgedOpportune : Prop
  synodConvoked : Prop
  meetingPlaceDesignated : Prop
  electedMembersChosenBySpecialLaw : Prop
  electedMemberChoiceRatified : Prop
  otherMembersDesignatedByPontiff : Prop
  questionsFixedBeforeSynod : Prop
  questionsFollowSpecialLaw : Prop
  agendaDefined : Prop
  pontiffPresidesPersonallyOrThroughAnother : Prop
  synodConcluded : Prop
  synodTransferred : Prop
  synodSuspended : Prop
  synodDissolved : Prop

def SynodConvocationByCanon344i1 (s : PapalSynodAdministration) : Prop :=
  s.convocationJudgedOpportune -> s.synodConvoked

def SynodMembershipByCanon344i2 (s : PapalSynodAdministration) : Prop :=
  And s.electedMemberChoiceRatified s.otherMembersDesignatedByPontiff

def SynodQuestionSettingByCanon344i3 (s : PapalSynodAdministration) : Prop :=
  And s.questionsFixedBeforeSynod s.questionsFollowSpecialLaw

def SynodAgendaByCanon344i4 (s : PapalSynodAdministration) : Prop :=
  s.agendaDefined

def SynodPresidencyByCanon344i5 (s : PapalSynodAdministration) : Prop :=
  s.pontiffPresidesPersonallyOrThroughAnother

def SynodDispositionByCanon344i6 (s : PapalSynodAdministration) : Prop :=
  And s.synodConcluded (And s.synodTransferred (And s.synodSuspended s.synodDissolved))

theorem canon344i1_pontiff_convenes_synod_and_designates_place
    (s : PapalSynodAdministration) (h : SynodConvocationByCanon344i1 s)
    (opportune : s.convocationJudgedOpportune) (place : s.meetingPlaceDesignated) :
    And s.synodConvoked s.meetingPlaceDesignated := And.intro (h opportune) place

theorem canon344i2_pontiff_ratifies_elected_members_and_appoints_others
    (s : PapalSynodAdministration) (h : SynodMembershipByCanon344i2 s) :
    And s.electedMemberChoiceRatified s.otherMembersDesignatedByPontiff := h

theorem canon344i3_questions_are_fixed_before_synod_under_special_law
    (s : PapalSynodAdministration) (h : SynodQuestionSettingByCanon344i3 s) :
    And s.questionsFixedBeforeSynod s.questionsFollowSpecialLaw := h

theorem canon344i4_pontiff_defines_synod_agenda
    (s : PapalSynodAdministration) (h : SynodAgendaByCanon344i4 s) : s.agendaDefined := h

theorem canon344i5_pontiff_presides_personally_or_by_another
    (s : PapalSynodAdministration) (h : SynodPresidencyByCanon344i5 s) :
    s.pontiffPresidesPersonallyOrThroughAnother := h

theorem canon344i6_pontiff_may_conclude_transfer_suspend_or_dissolve_synod
    (s : PapalSynodAdministration) (h : SynodDispositionByCanon344i6 s) :
    And s.synodConcluded (And s.synodTransferred (And s.synodSuspended s.synodDissolved)) := h

end CanonLaw.Stage4.SupremeAuthority
