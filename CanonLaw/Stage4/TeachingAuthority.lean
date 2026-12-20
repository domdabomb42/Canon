import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.Offices

/-!
Book III, Part I: the teaching office.  These are rule models over adjudicated
facts.  They do not identify the current law or determine disputed theological
classifications from text alone.
-/
namespace CanonLaw.Stage4.TeachingAuthority

inductive TeachingOffice where
  | romanPontiff | episcopalCollege | diocesanBishop | presbyter | deacon
  | religiousSuperior | consecratedMember | catechist | layFaithful | parents | competentOrdinary
  deriving DecidableEq, Repr

inductive DoctrineClass where
  | revealed | definitiveFaithOrMorals | authenticNondefinitive | other
  deriving DecidableEq, Repr

structure TeachingAct where
  actor : TeachingOffice
  doctrine : DoctrineClass
  inCommunion : Prop
  definitiveAct : Prop
  proposedForUniversalChurch : Prop
  collegeGatheredInCouncil : Prop
  dispersedCollegeAgreementWithPontiff : Prop

def PapalInfallibilityGate (a : TeachingAct) : Prop :=
  a.actor = .romanPontiff ∧ a.inCommunion ∧ a.definitiveAct ∧
  a.proposedForUniversalChurch ∧ a.doctrine = .definitiveFaithOrMorals

def CollegeInfallibilityGate (a : TeachingAct) : Prop :=
  a.actor = .episcopalCollege ∧ a.inCommunion ∧
  (a.collegeGatheredInCouncil ∨ a.dispersedCollegeAgreementWithPontiff) ∧
  a.definitiveAct ∧ a.proposedForUniversalChurch ∧
  a.doctrine = .definitiveFaithOrMorals

def ManifestDefinition (a : TeachingAct) : Prop :=
  PapalInfallibilityGate a ∨ CollegeInfallibilityGate a

theorem papal_gate_requires_definitive_universal_faith_or_morals
    (a : TeachingAct) (h : PapalInfallibilityGate a) :
    a.definitiveAct ∧ a.proposedForUniversalChurch ∧
      a.doctrine = .definitiveFaithOrMorals := ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem college_gate_requires_communion
    (a : TeachingAct) (h : CollegeInfallibilityGate a) : a.inCommunion := h.2.1

theorem infallibility_not_established_without_manifest_definition
    (a : TeachingAct) (h : ¬ ManifestDefinition a) :
    ¬ PapalInfallibilityGate a ∧ ¬ CollegeInfallibilityGate a := by
  constructor
  · intro g
    exact h (Or.inl g)
  · intro g
    exact h (Or.inr g)

inductive Assent where
  | divineAndCatholicFaith | firmDefinitive | religiousSubmission
  deriving DecidableEq, Repr

structure NondefinitiveTeachingResponse where
  authenticMagisterium : Prop
  nondefinitiveTeaching : Prop
  religiousSubmissionOfIntellectAndWill : Prop

def ResponseByCanon752 (r : NondefinitiveTeachingResponse) : Prop :=
  r.authenticMagisterium ∧ r.nondefinitiveTeaching →
    r.religiousSubmissionOfIntellectAndWill

theorem nondefinitive_teaching_requires_religious_submission
    (r : NondefinitiveTeachingResponse) (rule : ResponseByCanon752 r)
    (teaching : r.authenticMagisterium ∧ r.nondefinitiveTeaching) :
    r.religiousSubmissionOfIntellectAndWill := rule teaching

def AssentRequired (doctrine : DoctrineClass) : Assent :=
  match doctrine with
  | .revealed => .divineAndCatholicFaith
  | .definitiveFaithOrMorals => .firmDefinitive
  | .authenticNondefinitive | .other => .religiousSubmission

theorem revealed_teaching_requires_divine_catholic_assent :
    AssentRequired .revealed = .divineAndCatholicFaith := rfl

theorem authentic_nondefinitive_teaching_is_distinguished_from_faith_assent :
    AssentRequired .authenticNondefinitive = .religiousSubmission := rfl

structure RevealedDoctrineCase where
  containedInWrittenOrHandedDownWord : Prop
  entrustedDepositOfFaith : Prop
  proposedAsDivinelyRevealed : Prop
  solemnMagisteriumProposes : Prop
  ordinaryUniversalMagisteriumProposes : Prop
  commonAdherenceUnderMagisterium : Prop
  doctrineContraryToRevealedTruth : Prop
  avoidContraryDoctrine : Prop

def RevealedDoctrineByCanon750p1 (d : RevealedDoctrineCase) : Prop :=
  d.containedInWrittenOrHandedDownWord ∧ d.entrustedDepositOfFaith ∧
  d.proposedAsDivinelyRevealed ∧
  (d.solemnMagisteriumProposes ∨
    (d.ordinaryUniversalMagisteriumProposes ∧ d.commonAdherenceUnderMagisterium))

def AvoidContraryRevealedDoctrine (d : RevealedDoctrineCase) : Prop :=
  d.doctrineContraryToRevealedTruth → d.avoidContraryDoctrine

theorem revealed_doctrine_requires_deposit_and_magisterial_proposal
    (d : RevealedDoctrineCase) (h : RevealedDoctrineByCanon750p1 d) :
    d.entrustedDepositOfFaith ∧ d.proposedAsDivinelyRevealed := ⟨h.2.1, h.2.2.1⟩

theorem ordinary_universal_proposal_is_tied_to_common_adherence
    (d : RevealedDoctrineCase) (h : RevealedDoctrineByCanon750p1 d)
    (notSolemn : ¬ d.solemnMagisteriumProposes) :
    d.ordinaryUniversalMagisteriumProposes ∧ d.commonAdherenceUnderMagisterium := by
  rcases h.2.2.2 with solemn | ordinary
  · exact False.elim (notSolemn solemn)
  · exact ordinary

theorem contrary_revealed_doctrine_must_be_avoided
    (d : RevealedDoctrineCase) (rule : AvoidContraryRevealedDoctrine d)
    (contrary : d.doctrineContraryToRevealedTruth) : d.avoidContraryDoctrine := rule contrary

structure DefinitiveTeachingCase where
  concernsFaithOrMorals : Prop
  definitivelyProposedByMagisterium : Prop
  requiredToSafeguardAndExposeDeposit : Prop
  firmlyAcceptedAndHeld : Prop
  propositionsRejected : Prop
  rejectionOpposesCatholicDoctrine : Prop

def DefinitiveTeachingObligationByCanon750p2 (d : DefinitiveTeachingCase) : Prop :=
  (d.concernsFaithOrMorals ∧ d.definitivelyProposedByMagisterium ∧
    d.requiredToSafeguardAndExposeDeposit) →
    d.firmlyAcceptedAndHeld

def DefinitiveRejectionByCanon750p2 (d : DefinitiveTeachingCase) : Prop :=
  (d.definitivelyProposedByMagisterium ∧ d.propositionsRejected) →
    d.rejectionOpposesCatholicDoctrine

theorem definitive_teaching_requires_firm_assent
    (d : DefinitiveTeachingCase) (rule : DefinitiveTeachingObligationByCanon750p2 d)
    (scope : d.concernsFaithOrMorals ∧ d.definitivelyProposedByMagisterium ∧
      d.requiredToSafeguardAndExposeDeposit) :
    d.firmlyAcceptedAndHeld := rule scope

theorem definitive_rejection_is_classified_as_opposed_to_doctrine
    (d : DefinitiveTeachingCase) (rule : DefinitiveRejectionByCanon750p2 d)
    (definitive : d.definitivelyProposedByMagisterium)
    (rejects : d.propositionsRejected) : d.rejectionOpposesCatholicDoctrine :=
  rule ⟨definitive, rejects⟩

structure TeachingObligation where
  faithful : Prop
  constitutionOrDecree : Prop
  doctrineOrMorals : Prop
  competentAuthority : Prop
  dueReligiousSubmission : Prop

structure EcclesialTeachingRight where
  church : Prop
  independentOfCivilPower : Prop
  revelationDepositEntrusted : Prop
  protectsAndStudiesDeposit : Prop
  proclaimsToAllPeoples : Prop
  socialCommunicationMeans : Prop
  humanAffairJudgment : Prop
  fundamentalRightsOrSalvationRequiresJudgment : Prop
  moralPrinciplesAnnounced : Prop

def ExerciseTeachingRight (x : EcclesialTeachingRight) : Prop :=
  x.church ∧ x.independentOfCivilPower ∧ x.revelationDepositEntrusted ∧
  x.protectsAndStudiesDeposit ∧ x.proclaimsToAllPeoples ∧
  x.socialCommunicationMeans

def HumanAffairsJudgmentWithinCanon747 (x : EcclesialTeachingRight) : Prop :=
  x.humanAffairJudgment → x.fundamentalRightsOrSalvationRequiresJudgment

theorem human_affairs_judgment_has_stated_limiting_condition
    (x : EcclesialTeachingRight) (rule : HumanAffairsJudgmentWithinCanon747 x)
    (judgment : x.humanAffairJudgment) : x.fundamentalRightsOrSalvationRequiresJudgment :=
  rule judgment

theorem canon747_right_is_independent_of_civil_authorization
    (x : EcclesialTeachingRight) (h : ExerciseTeachingRight x) :
    x.independentOfCivilPower := h.2.1

structure ConscienceFaithCase where
  person : Prop
  seeksTruthAboutGodAndChurch : Prop
  rightToSeekThatTruth : Prop
  knownTruth : Prop
  embracesAndObservesKnownTruth : Prop
  coercionAgainstConscience : Prop
  coercionPermitted : Prop

def TruthSeekingDutyAndRight (x : ConscienceFaithCase) : Prop :=
  x.person → (x.seeksTruthAboutGodAndChurch ∧ x.rightToSeekThatTruth)

def KnownTruthObligation (x : ConscienceFaithCase) : Prop :=
  x.knownTruth → x.embracesAndObservesKnownTruth

theorem person_is_bound_and_has_right_to_seek_truth
    (x : ConscienceFaithCase) (rule : TruthSeekingDutyAndRight x)
    (person : x.person) : x.seeksTruthAboutGodAndChurch ∧ x.rightToSeekThatTruth := rule person

theorem known_truth_is_to_be_embraced_and_observed
    (x : ConscienceFaithCase) (rule : KnownTruthObligation x)
    (known : x.knownTruth) : x.embracesAndObservesKnownTruth := rule known

def CoercionProhibitedByCanon748 (x : ConscienceFaithCase) : Prop :=
  x.coercionAgainstConscience → ¬ x.coercionPermitted

theorem no_actor_is_permitted_to_coerce_faith_against_conscience
    (x : ConscienceFaithCase) (rule : CoercionProhibitedByCanon748 x) :
    x.coercionAgainstConscience → ¬ x.coercionPermitted := rule

structure HeresyCase where
  baptized : Prop
  truthDivinelyAndCatholicallyBelieved : Prop
  pertinaciousDenialOrDoubt : Prop

def HeresyElementsByCanon751 (x : HeresyCase) : Prop :=
  x.baptized ∧ x.truthDivinelyAndCatholicallyBelieved ∧ x.pertinaciousDenialOrDoubt

theorem heresy_model_requires_baptism_and_pertinacity
    (x : HeresyCase) (h : HeresyElementsByCanon751 x) :
    x.baptized ∧ x.pertinaciousDenialOrDoubt := ⟨h.1, h.2.2⟩

theorem simple_error_alone_does_not_satisfy_modeled_heresy
    (x : HeresyCase) (notBaptized : ¬ x.baptized) : ¬ HeresyElementsByCanon751 x := by
  intro h
  exact notBaptized h.1

structure EpiscopalTeaching where
  bishop : Prop
  communionWithCollegeHeadAndMembers : Prop
  individuallyOrCollegiallyTeaching : Prop
  authenticTeacherOfFaithAndMorals : Prop
  christFaithfulEntrustedToCare : Prop
  protectsUnity : Prop

def EpiscopalMagisterialOffice (x : EpiscopalTeaching) : Prop :=
  x.bishop ∧ x.communionWithCollegeHeadAndMembers ∧
  x.individuallyOrCollegiallyTeaching ∧ x.authenticTeacherOfFaithAndMorals

theorem episcopal_magisterium_model_requires_communion
    (x : EpiscopalTeaching) (h : EpiscopalMagisterialOffice x) :
    x.communionWithCollegeHeadAndMembers := h.2.1

structure EcumenicalAction where
  churchAuthority : TeachingOffice
  promotesUnity : Prop
  dialogueAndCooperation : Prop
  doctrinalIntegrityPreserved : Prop
  legitimateDifferenceRespected : Prop
  normsObserved : Prop

def EcumenicalActionPermitted (x : EcumenicalAction) : Prop :=
  (x.churchAuthority = .romanPontiff ∨ x.churchAuthority = .episcopalCollege ∨
    x.churchAuthority = .diocesanBishop) ∧ x.promotesUnity ∧
  x.dialogueAndCooperation ∧ x.doctrinalIntegrityPreserved ∧
  x.legitimateDifferenceRespected ∧ x.normsObserved

theorem ecumenical_action_model_preserves_doctrinal_integrity
    (x : EcumenicalAction) (h : EcumenicalActionPermitted x) :
    x.doctrinalIntegrityPreserved := h.2.2.2.1

structure MinisterOfWord where
  role : TeachingOffice
  sentByCompetentAuthority : Prop
  scriptureAndTraditionFoundation : Prop
  liturgyAndMagisteriumFoundation : Prop
  lifeOfChurchFoundation : Prop
  variedMediaUsedAsAvailable : Prop
  preachingFirst : Prop
  specialObligationToAssemblePeopleByWord : Prop

def WordMinistryWithinCanon760 (x : MinisterOfWord) : Prop :=
  x.sentByCompetentAuthority ∧ x.scriptureAndTraditionFoundation ∧
  x.liturgyAndMagisteriumFoundation ∧ x.lifeOfChurchFoundation

def WordMinistryUsesAvailableMeans (x : MinisterOfWord) : Prop :=
  x.variedMediaUsedAsAvailable ∧ x.preachingFirst

def WordAssembleDuty (x : MinisterOfWord) : Prop :=
  x.role = .presbyter ∧ x.specialObligationToAssemblePeopleByWord

theorem word_ministry_uses_available_means_and_prioritizes_preaching
    (x : MinisterOfWord) (h : WordMinistryUsesAvailableMeans x) :
    x.variedMediaUsedAsAvailable ∧ x.preachingFirst := h

theorem word_assembly_obligation_is_explicit
    (x : MinisterOfWord) (h : WordAssembleDuty x) :
    x.role = .presbyter ∧ x.specialObligationToAssemblePeopleByWord := h

theorem word_ministry_model_requires_scripture_tradition_and_church_life
    (x : MinisterOfWord) (h : WordMinistryWithinCanon760 x) :
    x.scriptureAndTraditionFoundation ∧ x.liturgyAndMagisteriumFoundation ∧
      x.lifeOfChurchFoundation := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

structure PreachingAudience where
  entrustedFaithful : Prop
  savingTruthProposed : Prop
  humanDignityAndSocialTeachingProposed : Prop
  faithfulDueToLifeCondition : Prop
  ordinaryPastoralCareInsufficient : Prop
  ordinaryPastoralCareAbsent : Prop
  nonBelieverInTerritory : Prop
  gospelReached : Prop
  adaptedToAudience : Prop
  adaptedToTime : Prop
  humanDignityAndSocialDoctrineTaught : Prop
  parishPreachingOrderedByBishopNorms : Prop
  diocesanNormsObserved : Prop

def PreachingAdaptsToAudienceAndTime (x : PreachingAudience) : Prop :=
  x.adaptedToAudience ∧ x.adaptedToTime

def PreachingContentByCanon768 (x : PreachingAudience) : Prop :=
  x.savingTruthProposed ∧ x.humanDignityAndSocialTeachingProposed

def HumanDignitySocialDoctrineByCanon768 (x : PreachingAudience) : Prop :=
  x.humanDignityAndSocialDoctrineTaught

def GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1
    (x : PreachingAudience) : Prop :=
  (x.faithfulDueToLifeCondition /\
    (x.ordinaryPastoralCareInsufficient \/ x.ordinaryPastoralCareAbsent)) -> x.gospelReached

def MissionToNonbelieversSatisfied (x : PreachingAudience) : Prop :=
  x.nonBelieverInTerritory → x.gospelReached

theorem preaching_addresses_salvation_and_human_dignity
    (x : PreachingAudience) (h : PreachingContentByCanon768 x) :
    x.savingTruthProposed ∧ x.humanDignityAndSocialTeachingProposed := h

theorem preaching_proposes_magisterial_human_dignity_and_social_teaching
    (x : PreachingAudience) (h : HumanDignitySocialDoctrineByCanon768 x) :
    x.humanDignityAndSocialDoctrineTaught := h

theorem canon771p1_gospel_mission_includes_faithful_lacking_ordinary_care
    (x : PreachingAudience)
    (rule : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1 x)
    (careDeficit : x.faithfulDueToLifeCondition /\
      (x.ordinaryPastoralCareInsufficient \/ x.ordinaryPastoralCareAbsent)) :
    x.gospelReached := rule careDeficit

theorem nonbeliever_in_territory_is_within_gospel_reach_duty
    (x : PreachingAudience) (h : MissionToNonbelieversSatisfied x)
    (present : x.nonBelieverInTerritory) : x.gospelReached := h present

theorem unavailable_audience_adaptation_blocks_adaptation_model
    (x : PreachingAudience) (notAdapted : ¬ x.adaptedToAudience) :
    ¬ PreachingAdaptsToAudienceAndTime x := by
  intro h
  exact notAdapted h.1

structure BroadcastPreachingCase where
  medium : Prop
  diocesanPreachingNorms : Prop
  conferenceBroadcastNorms : Prop
  radioOrTelevisionDoctrineOrMorals : Prop

def BroadcastPreachingByCanon772 (b : BroadcastPreachingCase) : Prop :=
  b.medium ∧ b.diocesanPreachingNorms ∧
  (b.radioOrTelevisionDoctrineOrMorals → b.conferenceBroadcastNorms)

theorem broadcast_doctrine_preaching_is_subject_to_conference_norms
    (b : BroadcastPreachingCase) (h : BroadcastPreachingByCanon772 b)
    (doctrine : b.radioOrTelevisionDoctrineOrMorals) : b.conferenceBroadcastNorms :=
  (h.2.2) doctrine

theorem broadcast_preaching_requires_diocesan_norms
    (b : BroadcastPreachingCase) (h : BroadcastPreachingByCanon772 b) :
    b.diocesanPreachingNorms := h.2.1

structure BroadcastDoctrinalParticipationCase where
  clericOrReligiousParticipant : Prop
  radioOrTelevisionProgram : Prop
  treatsCatholicDoctrineOrMorals : Prop
  conferenceHasEstablishedRequirements : Prop
  participantMeetsConferenceRequirements : Prop

def BroadcastDoctrinalParticipation (b : BroadcastDoctrinalParticipationCase) : Prop :=
  (b.clericOrReligiousParticipant ∧ b.radioOrTelevisionProgram ∧
    b.treatsCatholicDoctrineOrMorals) →
      (b.conferenceHasEstablishedRequirements ∧ b.participantMeetsConferenceRequirements)

theorem broadcast_doctrinal_participation_requires_conference_norm
    (b : BroadcastDoctrinalParticipationCase)
    (h : BroadcastDoctrinalParticipation b)
    (participant : b.clericOrReligiousParticipant)
    (program : b.radioOrTelevisionProgram)
    (subject : b.treatsCatholicDoctrineOrMorals) :
    b.conferenceHasEstablishedRequirements ∧ b.participantMeetsConferenceRequirements :=
  h ⟨participant, program, subject⟩

structure MissionGovernance where
  churchMissionaryByNature : Prop
  evangelizationFundamentalDuty : Prop
  supremeDirectionByApostolicSee : Prop
  supremeCoordinationOfMissionaryInitiatives : Prop
  particularChurchParticipates : Prop
  diocesanBishopCoordinates : Prop
  missionaryInstituteAgreements : Prop
  dedicatedToChurchServiceByConsecration : Prop
  consecratedMembers : Prop
  missionaryActionUndertakenInInstituteSpecificManner : Prop
  missionVocationsPromoted : Prop
  diocesanPriestForMissionWorks : Prop
  trainedLayCatechists : Prop
  catechistSchoolOrMissionaryFormation : Prop
  annualMissionDay : Prop
  missionOfferingTransferredToApostolicSee : Prop
  bishopsSupportMissionChurches : Prop
  bishopSponsorshipOfMissionaryWork : Prop
  allMissionariesBoundByDiocesanMissionNorms : Prop
  conferenceMissionInstitute : Prop
  missionaryFromMissionTerritory : Prop
  instituteProvidesMissionPreparation : Prop

def UniversalMissionDirection (x : MissionGovernance) : Prop :=
  x.churchMissionaryByNature ∧ x.evangelizationFundamentalDuty ∧
  x.supremeDirectionByApostolicSee ∧ x.supremeCoordinationOfMissionaryInitiatives ∧
  x.particularChurchParticipates

def DiocesanMissionGovernance (x : MissionGovernance) : Prop :=
  x.diocesanBishopCoordinates ∧ x.missionaryInstituteAgreements

def MissionCatechistFormation (x : MissionGovernance) : Prop :=
  x.trainedLayCatechists ∧ x.catechistSchoolOrMissionaryFormation

def ConsecratedMissionService (x : MissionGovernance) : Prop :=
  x.consecratedMembers →
    (x.dedicatedToChurchServiceByConsecration ∧
      x.missionaryActionUndertakenInInstituteSpecificManner)

def MissionPromotionInEachDiocese (x : MissionGovernance) : Prop :=
  x.missionVocationsPromoted ∧ x.diocesanPriestForMissionWorks ∧
  x.annualMissionDay ∧ x.missionOfferingTransferredToApostolicSee

def BishopsSponsorMissionaryWork (x : MissionGovernance) : Prop :=
  x.bishopsSupportMissionChurches ∧ x.bishopSponsorshipOfMissionaryWork

theorem bishops_sponsor_and_support_missionary_work
    (x : MissionGovernance) (h : BishopsSponsorMissionaryWork x) :
    x.bishopsSupportMissionChurches ∧ x.bishopSponsorshipOfMissionaryWork := h

def MissionariesObserveDiocesanNorms (x : MissionGovernance) : Prop :=
  x.allMissionariesBoundByDiocesanMissionNorms

theorem mission_norms_bind_all_missionaries_in_scope
    (x : MissionGovernance) (h : MissionariesObserveDiocesanNorms x) :
    x.allMissionariesBoundByDiocesanMissionNorms := h

def ConferenceMissionInstitute (x : MissionGovernance) : Prop := x.conferenceMissionInstitute

def ConferenceMissionInstituteProvision (x : MissionGovernance) : Prop :=
  x.conferenceMissionInstitute ∧ x.missionaryFromMissionTerritory ∧
  x.instituteProvidesMissionPreparation

def DiocesanMissionCooperation (x : MissionGovernance) : Prop :=
  x.annualMissionDay ∧ x.missionOfferingTransferredToApostolicSee

theorem mission_direction_and_participation_are_distinct_gates
    (x : MissionGovernance) (h : UniversalMissionDirection x) :
    x.supremeDirectionByApostolicSee ∧ x.particularChurchParticipates :=
  ⟨h.2.2.1, h.2.2.2.2⟩

theorem church_mission_is_natural_and_fundamental
    (x : MissionGovernance) (h : UniversalMissionDirection x) :
    x.churchMissionaryByNature ∧ x.evangelizationFundamentalDuty := ⟨h.1, h.2.1⟩

theorem apostolic_see_has_direction_and_coordination_scope
    (x : MissionGovernance) (h : UniversalMissionDirection x) :
    x.supremeDirectionByApostolicSee ∧ x.supremeCoordinationOfMissionaryInitiatives :=
  ⟨h.2.2.1, h.2.2.2.1⟩

theorem diocesan_mission_authority_coordinates_and_agrees_with_institutes
    (x : MissionGovernance) (h : DiocesanMissionGovernance x) :
    x.diocesanBishopCoordinates ∧ x.missionaryInstituteAgreements := h

theorem mission_catechist_requires_formation
    (x : MissionGovernance) (h : MissionCatechistFormation x) :
    x.trainedLayCatechists ∧ x.catechistSchoolOrMissionaryFormation := h

theorem canon783_consecrated_members_serve_church_and_mission_in_institute_specific_manner
    (x : MissionGovernance) (h : ConsecratedMissionService x) :
    x.consecratedMembers →
      (x.dedicatedToChurchServiceByConsecration ∧
        x.missionaryActionUndertakenInInstituteSpecificManner) := h

theorem diocesan_mission_promotion_includes_annual_day_and_offering
    (x : MissionGovernance) (h : MissionPromotionInEachDiocese x) :
    x.annualMissionDay ∧ x.missionOfferingTransferredToApostolicSee := ⟨h.2.2.1, h.2.2.2⟩

theorem diocesan_mission_promotion_includes_vocations_and_assigned_priest
    (x : MissionGovernance) (h : MissionPromotionInEachDiocese x) :
    x.missionVocationsPromoted ∧ x.diocesanPriestForMissionWorks := ⟨h.1, h.2.1⟩

theorem conference_mission_institute_serves_mission_territory_personnel
    (x : MissionGovernance) (h : ConferenceMissionInstituteProvision x) :
    x.missionaryFromMissionTerritory ∧ x.instituteProvidesMissionPreparation := ⟨h.2.1, h.2.2⟩

theorem mission_offering_is_not_satisfied_by_annual_day_alone
    (x : MissionGovernance) (_day : x.annualMissionDay)
    (noTransfer : ¬ x.missionOfferingTransferredToApostolicSee) :
    ¬ DiocesanMissionCooperation x := by
  intro h
  exact noTransfer h.2

structure CatechumenateCase where
  voluntaryDesireForChristianInitiation : Prop
  precatechumenateCompleted : Prop
  instructionInSalvationMystery : Prop
  apprenticeshipInChristianLife : Prop
  ritesAndStagesFollowConferenceStatutes : Prop
  postBaptismNeophyteFormation : Prop
  neophyteDeeperKnowledgeOfGospel : Prop
  baptismalDutiesPracticed : Prop

def CatechumenateFormation (x : CatechumenateCase) : Prop :=
  x.voluntaryDesireForChristianInitiation ∧ x.precatechumenateCompleted ∧
  x.instructionInSalvationMystery ∧ x.apprenticeshipInChristianLife ∧
  x.ritesAndStagesFollowConferenceStatutes

def NeophyteFormation (x : CatechumenateCase) : Prop :=
  x.postBaptismNeophyteFormation ∧ x.neophyteDeeperKnowledgeOfGospel ∧
  x.baptismalDutiesPracticed

theorem neophyte_formation_includes_deeper_knowledge_and_baptismal_duties
    (x : CatechumenateCase) (h : NeophyteFormation x) :
    x.neophyteDeeperKnowledgeOfGospel ∧ x.baptismalDutiesPracticed := ⟨h.2.1, h.2.2⟩

theorem catechumenate_model_requires_voluntary_intent_and_prior_stage
    (x : CatechumenateCase) (h : CatechumenateFormation x) :
    x.voluntaryDesireForChristianInitiation ∧ x.precatechumenateCompleted :=
  ⟨h.1, h.2.1⟩

theorem catechumenate_stages_are_ordered_by_conference_statutes
    (x : CatechumenateCase) (h : CatechumenateFormation x) :
    x.ritesAndStagesFollowConferenceStatutes := h.2.2.2.2

structure ReligiousPreachingCase where
  superior : TeachingOffice
  instituteOrSociety : Prop
  houseOrSchoolOrApostolicWork : Prop
  pastoralCare : Prop
  localOrdinaryDirectionsObserved : Prop

def ReligiousCatechesisWithinPastoralCare (x : ReligiousPreachingCase) : Prop :=
  x.superior = .religiousSuperior ∧ x.instituteOrSociety ∧
  x.houseOrSchoolOrApostolicWork ∧ x.pastoralCare ∧ x.localOrdinaryDirectionsObserved

theorem religious_catechesis_model_retains_local_ordinary_directions
    (x : ReligiousPreachingCase) (h : ReligiousCatechesisWithinPastoralCare x) :
    x.localOrdinaryDirectionsObserved := h.2.2.2.2

structure MissionDialogue where
  missionary : Prop
  sincereDialogueWithNonbelievers : Prop
  recipientReadyForGospel : Prop
  faithTruthsExplained : Prop
  explanationAdaptedToPersonAndCulture : Prop

def MissionDialogueAndInstruction (m : MissionDialogue) : Prop :=
  m.missionary ∧ m.sincereDialogueWithNonbelievers ∧
  (m.recipientReadyForGospel →
    (m.faithTruthsExplained ∧ m.explanationAdaptedToPersonAndCulture))

theorem mission_instruction_is_conditioned_on_readiness_and_adaptation
    (m : MissionDialogue) (h : MissionDialogueAndInstruction m)
    (ready : m.recipientReadyForGospel) :
    m.faithTruthsExplained ∧ m.explanationAdaptedToPersonAndCulture := h.2.2 ready

theorem missioner_initiates_sincere_dialogue
    (m : MissionDialogue) (h : MissionDialogueAndInstruction m) :
    m.missionary ∧ m.sincereDialogueWithNonbelievers := ⟨h.1, h.2.1⟩

def ObservesCanon754 (x : TeachingObligation) : Prop :=
  x.faithful ∧ x.constitutionOrDecree ∧ x.doctrineOrMorals ∧
  x.competentAuthority → x.dueReligiousSubmission

theorem faithful_must_observe_competent_doctrinal_decrees
    (x : TeachingObligation) (rule : ObservesCanon754 x)
    (scope : x.faithful ∧ x.constitutionOrDecree ∧ x.doctrineOrMorals ∧ x.competentAuthority) :
    x.dueReligiousSubmission := rule scope

theorem canon754_scope_does_not_extend_to_unidentified_acts
    (x : TeachingObligation) (notDoctrine : ¬ x.doctrineOrMorals) :
    ¬ (x.faithful ∧ x.constitutionOrDecree ∧ x.doctrineOrMorals ∧
      x.competentAuthority) := by
  rintro ⟨_, _, hd, _⟩
  exact notDoctrine hd

inductive PreacherRole where
  | bishop | presbyter | deacon | religious | layFaithful
  deriving DecidableEq, Repr

structure PreachingCase where
  role : PreacherRole
  churchService : Prop
  authorizedMission : Prop
  bishop : Prop
  churchOrOratory : Prop
  rectorConsent : Prop
  presumedConsent : Prop
  religiousChurchOrOratory : Prop
  religiousSuperiorLicense : Prop
  layNecessity : Prop
  layUsefulness : Prop
  diocesanNormAllows : Prop

def BishopPreachingRight (x : PreachingCase) : Prop := x.role = .bishop ∧ x.bishop

theorem bishop_preaching_right_is_not_limited_by_religious_exemption
    (x : PreachingCase) (h : BishopPreachingRight x) : x.role = .bishop ∧ x.bishop := h

def GeneralPreachingFaculty (x : PreachingCase) : Prop :=
  (x.role = .bishop ∨ x.role = .presbyter ∨ x.role = .deacon) ∧
  x.churchService ∧ x.authorizedMission

def MayPreachInChurch (x : PreachingCase) : Prop :=
  x.bishop ∨
  (GeneralPreachingFaculty x ∧ x.churchOrOratory ∧
    (x.rectorConsent ∨ x.presumedConsent))

theorem bishop_preaching_right_establishes_local_church_preaching_route
    (x : PreachingCase) (h : BishopPreachingRight x) : MayPreachInChurch x := Or.inl h.2

def MayPreachInReligiousChurch (x : PreachingCase) : Prop :=
  x.role = .religious ∧ x.churchService ∧ x.authorizedMission ∧
  x.religiousChurchOrOratory ∧ x.religiousSuperiorLicense

def LayPreachingException (x : PreachingCase) : Prop :=
  x.role = .layFaithful ∧ (x.layNecessity ∨ x.layUsefulness) ∧ x.diocesanNormAllows

theorem lay_preaching_exception_is_not_general_clerical_faculty
    (x : PreachingCase) (h : LayPreachingException x) :
    x.role = .layFaithful ∧ (x.layNecessity ∨ x.layUsefulness) := ⟨h.1, h.2.1⟩

theorem religious_preaching_requires_superior_license
    (x : PreachingCase) (h : MayPreachInReligiousChurch x) :
    x.religiousSuperiorLicense := h.2.2.2.2

theorem no_church_faculty_from_unlicensed_nonbishop
    (x : PreachingCase) (nonBishop : ¬ x.bishop)
    (noGeneral : ¬ GeneralPreachingFaculty x) : ¬ MayPreachInChurch x := by
  rintro (bishop | ⟨general, _, _⟩)
  · exact nonBishop bishop
  · exact noGeneral general

structure HomilyCase where
  mass : Prop
  sundayOrHolyDay : Prop
  peoplePresent : Prop
  priestOrDeacon : Prop
  pastorEnsuresCompliance : Prop
  sufficientCongregationOnOtherDay : Prop

def RequiredHomily (x : HomilyCase) : Prop :=
  x.mass ∧ x.sundayOrHolyDay ∧ x.peoplePresent → x.priestOrDeacon

theorem canon767_required_day_homily_has_qualified_minister
    (x : HomilyCase) (required : x.mass ∧ x.sundayOrHolyDay ∧ x.peoplePresent)
    (rule : RequiredHomily x) : x.priestOrDeacon := rule required

structure CatechesisCase where
  subject : TeachingOffice
  entrustedChildren : Prop
  parishOffice : Prop
  diocesanNormsKnown : Prop
  ageAndConditionConsidered : Prop
  sacramentalPreparation : Prop
  firstCommunionPreparation : Prop
  postCommunionFormation : Prop
  disabilityAccommodationAsConditionAllows : Prop
  youthAndAdultFormation : Prop
  parentsTeachByWordAndExample : Prop

def ParishCatechesisDuty (x : CatechesisCase) : Prop :=
  x.subject = .presbyter ∧ x.parishOffice ∧ x.diocesanNormsKnown ∧
  x.ageAndConditionConsidered ∧ x.sacramentalPreparation ∧
  x.firstCommunionPreparation ∧ x.postCommunionFormation ∧
  x.disabilityAccommodationAsConditionAllows ∧ x.youthAndAdultFormation

def ParentFaithFormationDuty (x : CatechesisCase) : Prop :=
  x.subject = .parents ∧ x.entrustedChildren ∧ x.parentsTeachByWordAndExample

theorem parish_catechesis_model_requires_all_five_named_provisions
    (x : CatechesisCase) (h : ParishCatechesisDuty x) :
    x.sacramentalPreparation ∧ x.firstCommunionPreparation ∧
      x.postCommunionFormation ∧ x.disabilityAccommodationAsConditionAllows ∧
      x.youthAndAdultFormation := ⟨h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

structure MissionCase where
  actor : TeachingOffice
  commissionedMissionary : Prop
  competentMissionAuthority : Prop
  sent : Prop
  territoryNotYetEvangelizedOrChurchNotRooted : Prop
  churchImplantedAmongPeopleOrGroup : Prop
  dialogueRespectful : Prop
  candidateFreelyReceivesGospel : Prop
  precatechumenateCompleted : Prop
  catechumenateNormsSetByConference : Prop
  neophyteContinuedFormation : Prop
  bishopCoordinates : Prop
  annualMissionSupport : Prop

def ProperlySentMissionary (x : MissionCase) : Prop :=
  x.commissionedMissionary ∧ x.competentMissionAuthority ∧ x.sent ∧
  x.territoryNotYetEvangelizedOrChurchNotRooted

def MissionaryActionImplantsChurch (x : MissionCase) : Prop :=
  x.commissionedMissionary ∧ x.territoryNotYetEvangelizedOrChurchNotRooted ∧
  x.churchImplantedAmongPeopleOrGroup

def AdmissionToCatechumenate (x : MissionCase) : Prop :=
  x.candidateFreelyReceivesGospel ∧ x.precatechumenateCompleted

theorem missionary_status_requires_competent_sending
    (x : MissionCase) (h : ProperlySentMissionary x) :
    x.competentMissionAuthority ∧ x.sent := ⟨h.2.1, h.2.2.1⟩

theorem catechumenate_entry_preserves_free_reception
    (x : MissionCase) (h : AdmissionToCatechumenate x) : x.candidateFreelyReceivesGospel := h.1

theorem no_admission_before_precatechumenate
    (x : MissionCase) (incomplete : ¬ x.precatechumenateCompleted) :
    ¬ AdmissionToCatechumenate x := by
  intro h
  exact incomplete h.2

theorem mission_action_requires_unrooted_context_and_planting
    (x : MissionCase) (h : MissionaryActionImplantsChurch x) :
    x.territoryNotYetEvangelizedOrChurchNotRooted ∧ x.churchImplantedAmongPeopleOrGroup :=
  ⟨h.2.1, h.2.2⟩

structure EvangelizationAssignment where
  actor : TeachingOffice
  universalChurchMission : Prop
  particularChurchMission : Prop
  bishopEntrustedWithParticularChurch : Prop
  presbyterCooperatesWithBishop : Prop
  ordainedMinisterPreaches : Prop
  consecratedWitness : Prop
  layBaptizedAndConfirmed : Prop
  layWordAndLifeWitness : Prop
  entrustedFaithful : Prop

def UniversalEvangelizationOffice (x : EvangelizationAssignment) : Prop :=
  (x.actor = .romanPontiff ∨ x.actor = .episcopalCollege) ∧ x.universalChurchMission

def ParticularEvangelizationOffice (x : EvangelizationAssignment) : Prop :=
  x.actor = .diocesanBishop ∧ x.bishopEntrustedWithParticularChurch ∧
  x.particularChurchMission

def PresbyterEvangelizationOffice (x : EvangelizationAssignment) : Prop :=
  x.actor = .presbyter ∧ x.presbyterCooperatesWithBishop ∧ x.ordainedMinisterPreaches

def ConsecratedEvangelicalWitness (x : EvangelizationAssignment) : Prop :=
  x.actor = .consecratedMember ∧ x.consecratedWitness

def LayEvangelicalWitness (x : EvangelizationAssignment) : Prop :=
  x.actor = .layFaithful ∧ x.layBaptizedAndConfirmed ∧ x.layWordAndLifeWitness

theorem particular_evangelization_requires_entrusted_pastoral_care
    (x : EvangelizationAssignment) (h : ParticularEvangelizationOffice x) :
    x.bishopEntrustedWithParticularChurch := h.2.1

theorem universal_mission_belongs_to_pontiff_or_episcopal_college
    (x : EvangelizationAssignment) (h : UniversalEvangelizationOffice x) :
    x.actor = .romanPontiff ∨ x.actor = .episcopalCollege := h.1

theorem lay_witness_model_requires_baptismal_and_confirmational_basis
    (x : EvangelizationAssignment) (h : LayEvangelicalWitness x) :
    x.layBaptizedAndConfirmed := h.2.1

theorem presbyter_announces_gospel_in_cooperation_with_bishop
    (x : EvangelizationAssignment) (h : PresbyterEvangelizationOffice x) :
    x.presbyterCooperatesWithBishop ∧ x.ordainedMinisterPreaches := ⟨h.2.1, h.2.2⟩

theorem consecrated_state_is_a_distinct_evangelical_witness_basis
    (x : EvangelizationAssignment) (h : ConsecratedEvangelicalWitness x) :
    x.consecratedWitness := h.2

structure CatechesisGovernance where
  actor : TeachingOffice
  allEcclesialMembersShareResponsibility : Prop
  underLegitimateAuthority : Prop
  parentsDutyByWordAndExample : Prop
  parentsOfChildrenInCare : Prop
  diocesanBishopIssuesNorms : Prop
  apostolicCatechesisNormsObserved : Prop
  conferenceMayProvideCatechism : Prop
  conferenceCatechismApprovedByApostolicSee : Prop
  conferenceCatechismConfirmedByApostolicSee : Prop
  conferenceCatecheticalOffice : Prop
  parishPastorFormsAllAges : Prop
  religiousSuperiorsProvideCatechesis : Prop
  suitableTeachingAidsUsed : Prop
  catechistsAdequatelyPrepared : Prop
  pastorsEnsureCatechesisOfPeople : Prop

def SharedCatechesisResponsibility (x : CatechesisGovernance) : Prop :=
  x.allEcclesialMembersShareResponsibility ∧ x.underLegitimateAuthority

def ParentCatechesisResponsibility (x : CatechesisGovernance) : Prop :=
  x.parentsOfChildrenInCare ∧ x.parentsDutyByWordAndExample

def EpiscopalCatechesisProvision (x : CatechesisGovernance) : Prop :=
  x.diocesanBishopIssuesNorms ∧
    (x.conferenceMayProvideCatechism ∧ x.conferenceCatecheticalOffice)

def DiocesanCatecheticalNorms (x : CatechesisGovernance) : Prop :=
  x.diocesanBishopIssuesNorms ∧ x.apostolicCatechesisNormsObserved

def ConferenceCatechismProvisionArchive (x : CatechesisGovernance) : Prop :=
  x.conferenceMayProvideCatechism ∧ x.conferenceCatechismApprovedByApostolicSee

def ConferenceCatechismProvisionRevised2022 (x : CatechesisGovernance) : Prop :=
  x.conferenceMayProvideCatechism ∧ x.conferenceCatechismConfirmedByApostolicSee

def ConferenceCatecheticalOfficeProvision (x : CatechesisGovernance) : Prop :=
  x.conferenceCatecheticalOffice

def ParishCatechesisProvision (x : CatechesisGovernance) : Prop :=
  x.parishPastorFormsAllAges ∧ x.suitableTeachingAidsUsed ∧ x.catechistsAdequatelyPrepared

def PastoralCatechesisDuty (x : CatechesisGovernance) : Prop :=
  (x.actor = .diocesanBishop ∨ x.actor = .presbyter) ∧
  x.pastorsEnsureCatechesisOfPeople ∧ x.underLegitimateAuthority

theorem pastoral_catechesis_is_assigned_to_bishops_and_parish_pastors
    (x : CatechesisGovernance) (h : PastoralCatechesisDuty x) :
    x.pastorsEnsureCatechesisOfPeople ∧ x.underLegitimateAuthority := ⟨h.2.1, h.2.2⟩

theorem catechesis_is_shared_but_remains_under_legitimate_authority
    (x : CatechesisGovernance) (h : SharedCatechesisResponsibility x) :
    x.allEcclesialMembersShareResponsibility ∧ x.underLegitimateAuthority := h

theorem parents_are_primary_catechesis_agents_for_children_in_care
    (x : CatechesisGovernance) (h : ParentCatechesisResponsibility x) :
    x.parentsOfChildrenInCare ∧ x.parentsDutyByWordAndExample := h

theorem diocesan_bishop_issues_catechesis_norms
    (x : CatechesisGovernance) (h : DiocesanCatecheticalNorms x) :
    x.diocesanBishopIssuesNorms ∧ x.apostolicCatechesisNormsObserved := h

theorem archived_conference_catechism_requires_prior_approval
    (x : CatechesisGovernance) (h : ConferenceCatechismProvisionArchive x) :
    x.conferenceCatechismApprovedByApostolicSee := h.2

theorem revised_conference_catechism_requires_prior_confirmation
    (x : CatechesisGovernance) (h : ConferenceCatechismProvisionRevised2022 x) :
    x.conferenceCatechismConfirmedByApostolicSee := h.2

theorem conference_catechetical_office_is_a_distinct_provision
    (x : CatechesisGovernance) (h : ConferenceCatecheticalOfficeProvision x) :
    x.conferenceCatecheticalOffice := h

theorem parish_catechesis_provision_includes_prepared_catechists
    (x : CatechesisGovernance) (h : ParishCatechesisProvision x) :
    x.catechistsAdequatelyPrepared := h.2.2

theorem parish_catechesis_uses_suitable_teaching_aids
    (x : CatechesisGovernance) (h : ParishCatechesisProvision x) :
    x.suitableTeachingAidsUsed := h.2.1

structure HomilyPerformance where
  liturgicalHomily : Prop
  ministerRole : TeachingOffice
  sundayOrHolyDayMassWithPeople : Prop
  otherMassWithSufficientPeople : Prop
  pastorEnsuresRequiredHomily : Prop

def HomilyMinisterQualified (h : HomilyPerformance) : Prop :=
  h.ministerRole = .presbyter ∨ h.ministerRole = .deacon

def SundayHomilyObligation (h : HomilyPerformance) : Prop :=
  h.sundayOrHolyDayMassWithPeople → (h.liturgicalHomily ∧ HomilyMinisterQualified h)

def OtherDayHomilyRecommendation (h : HomilyPerformance) : Prop :=
  h.otherMassWithSufficientPeople → h.liturgicalHomily

theorem required_sunday_homily_is_liturgical_and_minister_is_qualified
    (h : HomilyPerformance) (rule : SundayHomilyObligation h)
    (mass : h.sundayOrHolyDayMassWithPeople) :
    h.liturgicalHomily ∧ HomilyMinisterQualified h := rule mass

theorem recommended_other_day_homily_depends_on_sufficient_assembly
    (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (assembly : h.otherMassWithSufficientPeople) : h.liturgicalHomily := rule assembly

def PastorEnsuresHomilyCompliance (h : HomilyPerformance) : Prop := h.pastorEnsuresRequiredHomily

theorem pastor_homily_compliance_duty_is_explicit
    (h : HomilyPerformance) (rule : PastorEnsuresHomilyCompliance h) :
    h.pastorEnsuresRequiredHomily := rule

theorem ordinary_not_priest_or_deacon_does_not_satisfy_homily_ministry
    (h : HomilyPerformance) (notPriest : h.ministerRole ≠ .presbyter)
    (notDeacon : h.ministerRole ≠ .deacon) : ¬ HomilyMinisterQualified h := by
  rintro (priest | deacon)
  · exact notPriest priest
  · exact notDeacon deacon

structure CatechesisProgram where
  contentRootedInScriptureTraditionLiturgyMagisterium : Prop
  adaptedToAgeConditionAndCulture : Prop
  adaptedToContemporaryNeeds : Prop
  scheduledByPastorUnderBishopNorms : Prop
  sacramentalPreparation : Prop
  firstCommunion : Prop
  continuedFormationAfterFirstCommunion : Prop
  accommodatesDisabilityAsPossible : Prop
  youthAndAdultFaithFormation : Prop
  formationMethodsAndMediaUsed : Prop
  parishPastor : Prop
  diocesanBishopOrdersSpecialPreaching : Prop

def AdaptedCatechesisProgram (c : CatechesisProgram) : Prop :=
  c.contentRootedInScriptureTraditionLiturgyMagisterium ∧
  c.adaptedToAgeConditionAndCulture ∧ c.adaptedToContemporaryNeeds

def ParishCatechesisProgram (c : CatechesisProgram) : Prop :=
  c.scheduledByPastorUnderBishopNorms ∧ c.sacramentalPreparation ∧
  c.firstCommunion ∧ c.continuedFormationAfterFirstCommunion ∧
  c.accommodatesDisabilityAsPossible ∧ c.youthAndAdultFaithFormation

def SacramentalCatechesisPreparation (c : CatechesisProgram) : Prop := c.sacramentalPreparation

def FirstCommunionCatechesisPreparation (c : CatechesisProgram) : Prop := c.firstCommunion

def PostCommunionCatechesis (c : CatechesisProgram) : Prop :=
  c.continuedFormationAfterFirstCommunion

def AccessibleCatechesis (c : CatechesisProgram) : Prop := c.accommodatesDisabilityAsPossible

def YouthAndAdultCatechesis (c : CatechesisProgram) : Prop := c.youthAndAdultFaithFormation

structure ParishCatecheticalFormation where
  parishPastor : Prop
  pastorFormsAdultsYouthAndChildren : Prop
  parishClergyCooperate : Prop
  consecratedInstituteMembersCooperate : Prop
  apostolicSocietyMembersCooperate : Prop
  cooperationConsidersInstituteNature : Prop
  layFaithfulCooperate : Prop
  catechistsCooperate : Prop
  unimpededNamedCollaboratorsDoNotRefuse : Prop
  pastorPromotesFamilyCatechesis : Prop
  pastorFostersFamilyCatechesis : Prop

def ParishCatechesisDutyByCanon776 (c : ParishCatecheticalFormation) : Prop :=
  (c.parishPastor →
    (c.pastorFormsAdultsYouthAndChildren ∧ c.parishClergyCooperate ∧
      c.consecratedInstituteMembersCooperate ∧ c.apostolicSocietyMembersCooperate ∧
      c.cooperationConsidersInstituteNature ∧ c.layFaithfulCooperate ∧
      c.catechistsCooperate ∧ c.pastorPromotesFamilyCatechesis ∧
      c.pastorFostersFamilyCatechesis)) ∧
    c.unimpededNamedCollaboratorsDoNotRefuse

theorem canon776_pastor_duties_include_all_named_cooperators_and_family_catechesis
    (c : ParishCatecheticalFormation) (h : ParishCatechesisDutyByCanon776 c)
    (pastor : c.parishPastor) :
    c.pastorFormsAdultsYouthAndChildren ∧ c.parishClergyCooperate ∧
      c.consecratedInstituteMembersCooperate ∧ c.apostolicSocietyMembersCooperate ∧
      c.cooperationConsidersInstituteNature ∧ c.layFaithfulCooperate ∧
      c.catechistsCooperate ∧ c.pastorPromotesFamilyCatechesis ∧
      c.pastorFostersFamilyCatechesis := h.1 pastor

theorem canon776_unimpeded_collaborators_do_not_refuse_cooperation
    (c : ParishCatecheticalFormation) (h : ParishCatechesisDutyByCanon776 c) :
    c.unimpededNamedCollaboratorsDoNotRefuse := h.2

def ParishSpecialPreachingSchedule (c : CatechesisProgram) : Prop :=
  c.parishPastor ∧ c.diocesanBishopOrdersSpecialPreaching ∧ c.scheduledByPastorUnderBishopNorms

theorem parish_special_preaching_follows_diocesan_prescription
    (c : CatechesisProgram) (h : ParishSpecialPreachingSchedule c) :
    c.diocesanBishopOrdersSpecialPreaching ∧ c.scheduledByPastorUnderBishopNorms :=
  ⟨h.2.1, h.2.2⟩

theorem parish_program_covers_postcommunion_and_accessible_formation
    (c : CatechesisProgram) (h : ParishCatechesisProgram c) :
    c.continuedFormationAfterFirstCommunion ∧ c.accommodatesDisabilityAsPossible :=
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem parish_program_contains_each_named_sacramental_and_age_stage
    (c : CatechesisProgram) (h : ParishCatechesisProgram c) :
    c.sacramentalPreparation ∧ c.firstCommunion ∧
      c.continuedFormationAfterFirstCommunion ∧
      c.accommodatesDisabilityAsPossible ∧ c.youthAndAdultFaithFormation :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem catechesis_adaptation_requires_age_and_current_needs
    (c : CatechesisProgram) (h : AdaptedCatechesisProgram c) :
    c.adaptedToAgeConditionAndCulture ∧ c.adaptedToContemporaryNeeds := ⟨h.2.1, h.2.2⟩

end CanonLaw.Stage4.TeachingAuthority
