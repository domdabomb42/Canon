import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.BaptismalPersonhood

/-! Book II, cc.368-380. Particular churches are modeled as distinct
jurisdictional units. Territorial delimitation, personal delimitation,
erection/personality, and episcopal office provision remain separate facts. -/
namespace CanonLaw.Stage4.ParticularChurches

inductive ParticularChurchKind where
  | diocese | territorialPrelature | territorialAbbacy | apostolicVicariate
  | apostolicPrefecture | apostolicAdministration | personalOrdinariate
  deriving DecidableEq, Repr

inductive JurisdictionBoundary where
  | territory | personalCharacteristics
  deriving DecidableEq, Repr

structure ParticularChurch where
  kind : ParticularChurchKind
  portionOfPeopleOfGod : Prop
  entrustedToPastor : Prop
  pastorIsBishop : Prop
  presbyteriumCooperates : Prop
  faithfulAdhereToPastor : Prop
  churchExistsInUniversalChurch : Prop
  territoryDefined : Prop
  allFaithfulInTerritoryIncluded : Prop
  supremeAuthorityJudgesPersonalBoundaryAdvantageous : Prop
  concernedConferencesHeard : Prop
  distinguishedByRiteOrSimilar : Prop
  supremeAuthorityErected : Prop
  juridicPersonByLaw : Prop
  dividedIntoParishes : Prop
  neighboringParishesMayGroup : Prop
  boundary : JurisdictionBoundary
  universalChurchExistsInAndFromThisChurch : Prop
  otherParticularChurchAkinToDiocese : Prop
  evidentReasonForDifferentTreatment : Prop
  territorialPrelatureOrAbbacy : Prop
  specialCircumstancesForTerritorialPrelature : Prop
  careEntrustedToPrelateOrAbbot : Prop
  prelateOrAbbotGovernsAsProperPastorLikeBishop : Prop
  apostolicVicariateOrPrefecture : Prop
  notYetEstablishedAsDiocese : Prop
  specialCircumstancesForVicariate : Prop
  vicarOrPrefectEntrusted : Prop
  governsInNameOfRomanPontiff : Prop
  apostolicAdministration : Prop
  notErectedByPontiffAsDiocese : Prop
  particularlyGraveReasons : Prop
  administratorEntrusted : Prop
  administratorGovernsInNameOfPontiff : Prop

def DiocesanChurchByCanon369 (c : ParticularChurch) : Prop :=
  c.kind = .diocese →
    (c.portionOfPeopleOfGod ∧ c.entrustedToPastor ∧ c.pastorIsBishop ∧
      c.presbyteriumCooperates ∧ c.faithfulAdhereToPastor)

def TerritorialRuleByCanon372p1 (c : ParticularChurch) : Prop :=
  c.boundary = .territory → (c.territoryDefined ∧ c.allFaithfulInTerritoryIncluded)

def PersonalChurchByCanon372p2 (c : ParticularChurch) : Prop :=
  c.boundary = .personalCharacteristics →
    (c.supremeAuthorityJudgesPersonalBoundaryAdvantageous ∧ c.concernedConferencesHeard ∧
      c.distinguishedByRiteOrSimilar)

def ErectionAndPersonalityByCanon373 (c : ParticularChurch) : Prop :=
  c.supremeAuthorityErected → c.juridicPersonByLaw

def ParishDivisionByCanon374p1 (c : ParticularChurch) : Prop :=
  c.dividedIntoParishes

def ParishGroupingByCanon374p2 (c : ParticularChurch) : Prop :=
  c.neighboringParishesMayGroup

def ParticularChurchUnityByCanon368 (c : ParticularChurch) : Prop :=
  c.universalChurchExistsInAndFromThisChurch ∧
    (c.otherParticularChurchAkinToDiocese → ¬ c.evidentReasonForDifferentTreatment)

def TerritorialPrelatureByCanon370 (c : ParticularChurch) : Prop :=
  (c.territorialPrelatureOrAbbacy ∧ c.portionOfPeopleOfGod ∧ c.territoryDefined ∧
    c.specialCircumstancesForTerritorialPrelature) →
      (c.careEntrustedToPrelateOrAbbot ∧ c.prelateOrAbbotGovernsAsProperPastorLikeBishop)

def ApostolicVicariateByCanon371p1 (c : ParticularChurch) : Prop :=
  (c.apostolicVicariateOrPrefecture ∧ c.notYetEstablishedAsDiocese ∧ c.specialCircumstancesForVicariate) →
    (c.vicarOrPrefectEntrusted ∧ c.governsInNameOfRomanPontiff)

def ApostolicAdministrationByCanon371p2 (c : ParticularChurch) : Prop :=
  (c.apostolicAdministration ∧ c.notErectedByPontiffAsDiocese ∧ c.particularlyGraveReasons) →
    (c.administratorEntrusted ∧ c.administratorGovernsInNameOfPontiff)

theorem canon374p1_particular_church_is_divided_into_parishes
    (c : ParticularChurch) (h : ParishDivisionByCanon374p1 c) : ParishDivisionByCanon374p1 c := h

theorem canon374p2_neighboring_parishes_may_be_joined_for_common_pastoral_action
    (c : ParticularChurch) (h : ParishGroupingByCanon374p2 c) : ParishGroupingByCanon374p2 c := h

theorem diocese_is_portion_pastored_by_bishop_with_presbyteral_cooperation
    (c : ParticularChurch) (h : DiocesanChurchByCanon369 c)
    (diocese : c.kind = .diocese) :
    c.portionOfPeopleOfGod ∧ c.entrustedToPastor ∧ c.pastorIsBishop ∧
      c.presbyteriumCooperates ∧ c.faithfulAdhereToPastor := h diocese

theorem canon368_particular_church_is_in_and_from_one_universal_church
    (c : ParticularChurch) (h : ParticularChurchUnityByCanon368 c) : ParticularChurchUnityByCanon368 c := h

theorem canon370_territorial_prelature_or_abbacy_is_pastored_under_special_circumstances
    (c : ParticularChurch) (h : TerritorialPrelatureByCanon370 c)
    (kind : c.territorialPrelatureOrAbbacy) (portion : c.portionOfPeopleOfGod)
    (territory : c.territoryDefined) (circumstances : c.specialCircumstancesForTerritorialPrelature) :
    c.careEntrustedToPrelateOrAbbot ∧ c.prelateOrAbbotGovernsAsProperPastorLikeBishop :=
  h ⟨kind, portion, territory, circumstances⟩

theorem canon371p1_vicariate_or_prefecture_is_governed_in_pontiffs_name
    (c : ParticularChurch) (h : ApostolicVicariateByCanon371p1 c)
    (kind : c.apostolicVicariateOrPrefecture) (notDiocese : c.notYetEstablishedAsDiocese)
    (circumstances : c.specialCircumstancesForVicariate) :
    c.vicarOrPrefectEntrusted ∧ c.governsInNameOfRomanPontiff :=
  h ⟨kind, notDiocese, circumstances⟩

theorem canon371p2_administration_for_grave_reasons_is_governed_in_pontiffs_name
    (c : ParticularChurch) (h : ApostolicAdministrationByCanon371p2 c)
    (kind : c.apostolicAdministration) (notErected : c.notErectedByPontiffAsDiocese)
    (grave : c.particularlyGraveReasons) :
    c.administratorEntrusted ∧ c.administratorGovernsInNameOfPontiff := h ⟨kind, notErected, grave⟩

theorem territorial_particular_church_includes_faithful_residing_there
    (c : ParticularChurch) (h : TerritorialRuleByCanon372p1 c)
    (territorial : c.boundary = .territory) :
    c.territoryDefined ∧ c.allFaithfulInTerritoryIncluded := h territorial

theorem personal_boundary_requires_supreme_judgment_and_hearing
    (c : ParticularChurch) (h : PersonalChurchByCanon372p2 c)
    (personal : c.boundary = .personalCharacteristics) :
    c.supremeAuthorityJudgesPersonalBoundaryAdvantageous ∧ c.concernedConferencesHeard ∧
      c.distinguishedByRiteOrSimilar := h personal

theorem legitimate_erection_confers_juridic_personality_by_law
    (c : ParticularChurch) (h : ErectionAndPersonalityByCanon373 c)
    (erected : c.supremeAuthorityErected) : c.juridicPersonByLaw := h erected

structure EpiscopalMinistry where
  bishopSuccessorOfApostles : Prop
  sanctifies : Prop
  teaches : Prop
  governs : Prop
  consecrated : Prop
  hierarchicalCommunion : Prop
  careOfDioceseEntrusted : Prop
  diocesanBishop : Prop
  noDioceseEntrusted : Prop
  titularBishop : Prop

def EpiscopalFunctionsByCanon375p1 (c : EpiscopalMinistry) : Prop :=
  c.bishopSuccessorOfApostles → (c.sanctifies ∧ c.teaches ∧ c.governs)

theorem canon375p1_bishop_as_apostolic_successor_sanctifies_teaches_and_governs
    (c : EpiscopalMinistry) (h : EpiscopalFunctionsByCanon375p1 c)
    (successor : c.bishopSuccessorOfApostles) : c.sanctifies ∧ c.teaches ∧ c.governs := h successor

def ExerciseByCanon375p2 (c : EpiscopalMinistry) : Prop :=
  (c.consecrated ∧ c.hierarchicalCommunion) → (c.teaches ∧ c.governs)

def DiocesanOrTitularByCanon376 (c : EpiscopalMinistry) : Prop :=
  (c.careOfDioceseEntrusted → c.diocesanBishop) ∧
    (c.noDioceseEntrusted → c.titularBishop)

theorem episcopal_consecration_and_communion_condition_teaching_and_governance
    (c : EpiscopalMinistry) (h : ExerciseByCanon375p2 c)
    (consecrated : c.consecrated) (communion : c.hierarchicalCommunion) :
    c.teaches ∧ c.governs := h ⟨consecrated, communion⟩

theorem care_of_diocese_distinguishes_diocesan_from_titular_bishop
    (c : EpiscopalMinistry) (h : DiocesanOrTitularByCanon376 c) :
    (c.careOfDioceseEntrusted → c.diocesanBishop) ∧
      (c.noDioceseEntrusted → c.titularBishop) := h

structure BishopProvision where
  apostolicSeeAppointsOrConfirms : Prop
  legitimateElection : Prop
  candidacyAssessmentDefinitiveAtApostolicSee : Prop
  candidateSuitable : Prop
  presbyterOrdinationFiveYears : Prop
  ageAtLeastThirtyFive : Prop
  academicQualificationOrExpertise : Prop
  professionOfFaith : Prop
  fidelityOath : Prop
  canonicalPossessionTaken : Prop
  provincialCommonListAtLeastEveryThreeYears : Prop
  listComposedInCommonAndSecret : Prop
  listIncludesSuitablePresbytersIncludingReligious : Prop
  listSentToApostolicSee : Prop
  individualBishopMayRecommendCandidate : Prop
  appointmentProcessRequiresLegateInquiry : Prop
  legateSeeksMetropolitanAndSuffraganSuggestions : Prop
  legateSeeksConferencePresidentSuggestion : Prop
  legateCommunicatesSuggestionsAndOwnOpinion : Prop
  legateHearsConsultorsAndChapterMembers : Prop
  legateMaySecretlyConsultOtherClergyAndQualifiedLaity : Prop
  diocesanBishopJudgesAuxiliaryNeeded : Prop
  auxiliaryCandidateListAtLeastThreePresbyters : Prop
  civilAuthorityHasEpiscopalAppointmentPrivilege : Prop
  candidateOutstandingFaithVirtuesAndZeal : Prop
  candidateGoodReputation : Prop
  candidatePromotedToEpiscopate : Prop
  legitimateImpedimentToConsecration : Prop
  episcopalConsecrationWithinThreeMonths : Prop
  consecratedBeforeTakingPossession : Prop

def AppointmentByCanon377p1 (c : BishopProvision) : Prop :=
  c.apostolicSeeAppointsOrConfirms

def DefinitiveSuitabilityByCanon378p2 (c : BishopProvision) : Prop :=
  c.candidacyAssessmentDefinitiveAtApostolicSee

def CandidateMinimumsByCanon378 (c : BishopProvision) : Prop :=
  c.candidateSuitable →
    (c.ageAtLeastThirtyFive ∧ c.presbyterOrdinationFiveYears ∧ c.academicQualificationOrExpertise)

def CandidateQualitiesByCanon378p1i1 (c : BishopProvision) : Prop := c.candidateOutstandingFaithVirtuesAndZeal

def CandidateReputationByCanon378p1i2 (c : BishopProvision) : Prop := c.candidateGoodReputation

def EpiscopalCandidateListByCanon377p2 (c : BishopProvision) : Prop :=
  c.provincialCommonListAtLeastEveryThreeYears ∧ c.listComposedInCommonAndSecret ∧
    c.listIncludesSuitablePresbytersIncludingReligious ∧ c.listSentToApostolicSee ∧
    c.individualBishopMayRecommendCandidate

def EpiscopalAppointmentInquiryByCanon377p3 (c : BishopProvision) : Prop :=
  c.appointmentProcessRequiresLegateInquiry ∧ c.legateSeeksMetropolitanAndSuffraganSuggestions ∧
    c.legateSeeksConferencePresidentSuggestion ∧ c.legateCommunicatesSuggestionsAndOwnOpinion ∧
    c.legateHearsConsultorsAndChapterMembers ∧ c.legateMaySecretlyConsultOtherClergyAndQualifiedLaity

def AuxiliaryCandidateListByCanon377p4 (c : BishopProvision) : Prop :=
  c.diocesanBishopJudgesAuxiliaryNeeded → c.auxiliaryCandidateListAtLeastThreePresbyters

def NoCivilEpiscopalPrivilegeByCanon377p5 (c : BishopProvision) : Prop :=
  ¬ c.civilAuthorityHasEpiscopalAppointmentPrivilege

def EpiscopalConsecrationDeadlineByCanon379 (c : BishopProvision) : Prop :=
  (c.candidatePromotedToEpiscopate ∧ ¬ c.legitimateImpedimentToConsecration) →
    (c.episcopalConsecrationWithinThreeMonths ∧ c.consecratedBeforeTakingPossession)

def ProfessionBeforePossessionByCanon380 (c : BishopProvision) : Prop :=
  c.canonicalPossessionTaken → (c.professionOfFaith ∧ c.fidelityOath)

theorem episcopal_appointment_or_confirmation_is_reserved_to_roman_pontiff
    (c : BishopProvision) (h : AppointmentByCanon377p1 c) : c.apostolicSeeAppointsOrConfirms := h

theorem episcopal_suitability_definitive_judgment_belongs_to_apostolic_see
    (c : BishopProvision) (h : DefinitiveSuitabilityByCanon378p2 c) :
    c.candidacyAssessmentDefinitiveAtApostolicSee := h

theorem canon378p1_candidate_suitability_combines_episcopal_virtue_reputation_age_and_learning
    (c : BishopProvision) (minimums : CandidateMinimumsByCanon378 c)
    (virtues : CandidateQualitiesByCanon378p1i1 c)
    (reputation : CandidateReputationByCanon378p1i2 c)
    (suitable : c.candidateSuitable) :
    And c.candidateOutstandingFaithVirtuesAndZeal
      (And c.candidateGoodReputation
        (And c.ageAtLeastThirtyFive (And c.presbyterOrdinationFiveYears c.academicQualificationOrExpertise))) := by
  exact And.intro virtues (And.intro reputation (minimums suitable))

theorem candidate_suitability_includes_age_presbyterate_and_qualification
    (c : BishopProvision) (h : CandidateMinimumsByCanon378 c)
    (suitable : c.candidateSuitable) :
    c.ageAtLeastThirtyFive ∧ c.presbyterOrdinationFiveYears ∧ c.academicQualificationOrExpertise :=
  h suitable

theorem canon377p2_candidates_are_listed_periodically_confidentially_and_sent_to_see
    (c : BishopProvision) (h : EpiscopalCandidateListByCanon377p2 c) :
    c.provincialCommonListAtLeastEveryThreeYears ∧ c.listComposedInCommonAndSecret ∧
      c.listIncludesSuitablePresbytersIncludingReligious ∧ c.listSentToApostolicSee ∧
      c.individualBishopMayRecommendCandidate := h

theorem canon377p3_legatine_inquiry_collects_provincial_suggestions_and_consultation
    (c : BishopProvision) (h : EpiscopalAppointmentInquiryByCanon377p3 c) :
    c.appointmentProcessRequiresLegateInquiry ∧ c.legateSeeksMetropolitanAndSuffraganSuggestions ∧
      c.legateSeeksConferencePresidentSuggestion ∧ c.legateCommunicatesSuggestionsAndOwnOpinion ∧
      c.legateHearsConsultorsAndChapterMembers ∧ c.legateMaySecretlyConsultOtherClergyAndQualifiedLaity := h

theorem canon377p4_auxiliary_request_proposes_at_least_three_presbyters
    (c : BishopProvision) (h : AuxiliaryCandidateListByCanon377p4 c)
    (needed : c.diocesanBishopJudgesAuxiliaryNeeded) : c.auxiliaryCandidateListAtLeastThreePresbyters := h needed

theorem canon377p5_civil_authorities_have_no_episcopal_nomination_privilege
    (c : BishopProvision) (h : NoCivilEpiscopalPrivilegeByCanon377p5 c) :
    ¬ c.civilAuthorityHasEpiscopalAppointmentPrivilege := h

theorem canon378p1i1_candidate_has_solid_faith_and_episcopal_virtues
    (c : BishopProvision) (h : CandidateQualitiesByCanon378p1i1 c) : c.candidateOutstandingFaithVirtuesAndZeal := h

theorem canon378p1i2_candidate_has_good_reputation
    (c : BishopProvision) (h : CandidateReputationByCanon378p1i2 c) : c.candidateGoodReputation := h

theorem canon379_consecration_precedes_possession_within_three_months_absent_impediment
    (c : BishopProvision) (h : EpiscopalConsecrationDeadlineByCanon379 c)
    (promoted : c.candidatePromotedToEpiscopate) (unimpeded : ¬ c.legitimateImpedimentToConsecration) :
    c.episcopalConsecrationWithinThreeMonths ∧ c.consecratedBeforeTakingPossession := h ⟨promoted, unimpeded⟩

theorem profession_and_oath_precede_canonical_possession
    (c : BishopProvision) (h : ProfessionBeforePossessionByCanon380 c)
    (possession : c.canonicalPossessionTaken) : c.professionOfFaith ∧ c.fidelityOath := h possession

end CanonLaw.Stage4.ParticularChurches
