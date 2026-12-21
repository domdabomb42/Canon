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
  definitiveAct : Prop
  proposedForUniversalChurch : Prop
  bishopsGatheredInEcumenicalCouncil : Prop
  bishopsExerciseMagisteriumInCouncil : Prop
  bishopsActAsTeachersAndJudgesOfFaithAndMorals : Prop
  bishopsDeclareDoctrineDefinitivelyToBeHeld : Prop
  collegeCouncilActInUnionWithSuccessorOfPeter : Prop
  bishopsDispersedThroughoutWorld : Prop
  bishopsPreserveCommunionAmongThemselves : Prop
  bishopsPreserveCommunionWithSuccessorOfPeter : Prop
  bishopsTeachAuthenticallyTogetherWithRomanPontiff : Prop
  bishopsAgreeOnSamePropositionAsDefinitivelyToBeHeld : Prop
  teachingInfallibilityExercisedByEpiscopalCollege : Prop
  pontiffActsAsSupremePastorAndTeacherOfAllFaithful : Prop
  doctrineConcernsFaithOrMorals : Prop
  proclaimsDoctrineAsToBeHeld : Prop
  teachingInfallibilityExercisedByVirtueOfPapalOffice : Prop
  infallibleDefinitionManifestlyEstablishedForThisDoctrine : Prop
  doctrineUnderstoodAsInfalliblyDefined : Prop

def PapalInfallibilityGate (a : TeachingAct) : Prop :=
  a.actor = .romanPontiff ∧ a.pontiffActsAsSupremePastorAndTeacherOfAllFaithful ∧
  a.definitiveAct ∧ a.proposedForUniversalChurch ∧
  a.doctrineConcernsFaithOrMorals ∧ a.proclaimsDoctrineAsToBeHeld

def PapalTeachingInfallibilityByCanon749p1 (a : TeachingAct) : Prop :=
  PapalInfallibilityGate a → a.teachingInfallibilityExercisedByVirtueOfPapalOffice

/-- Qualified conciliar status includes union with its head (canon 336
and Lumen gentium 25). The ecumenical council and dispersed magisterium
are separate factual routes, with distinct definitive teaching acts. -/
def CouncilInfallibilityGateByCanon749p2 (a : TeachingAct) : Prop :=
  a.bishopsGatheredInEcumenicalCouncil ∧ a.bishopsExerciseMagisteriumInCouncil ∧
    a.bishopsActAsTeachersAndJudgesOfFaithAndMorals ∧ a.proposedForUniversalChurch ∧
    a.bishopsDeclareDoctrineDefinitivelyToBeHeld ∧ a.collegeCouncilActInUnionWithSuccessorOfPeter

def DispersedCollegeInfallibilityGateByCanon749p2 (a : TeachingAct) : Prop :=
  a.bishopsDispersedThroughoutWorld ∧
    a.bishopsPreserveCommunionAmongThemselves ∧ a.bishopsPreserveCommunionWithSuccessorOfPeter ∧
    a.bishopsTeachAuthenticallyTogetherWithRomanPontiff ∧ a.bishopsAgreeOnSamePropositionAsDefinitivelyToBeHeld

def CollegeInfallibilityGate (a : TeachingAct) : Prop :=
  a.actor = .episcopalCollege ∧ a.doctrineConcernsFaithOrMorals ∧
    (CouncilInfallibilityGateByCanon749p2 a ∨ DispersedCollegeInfallibilityGateByCanon749p2 a)

def CollegeTeachingInfallibilityByCanon749p2 (a : TeachingAct) : Prop :=
  CollegeInfallibilityGate a → a.teachingInfallibilityExercisedByEpiscopalCollege

/-- The evidentiary requirement of canon 749 paragraph 3 is distinct
from the underlying conditions of infallible teaching in paragraphs 1-2. -/
def ManifestDefinition (a : TeachingAct) : Prop :=
  a.infallibleDefinitionManifestlyEstablishedForThisDoctrine

def InfallibleDefinitionRecognitionByCanon749p3 (a : TeachingAct) : Prop :=
  a.doctrineUnderstoodAsInfalliblyDefined → ManifestDefinition a

theorem papal_gate_requires_definitive_universal_faith_or_morals
    (a : TeachingAct) (h : PapalInfallibilityGate a) :
    a.definitiveAct ∧ a.proposedForUniversalChurch ∧
      a.doctrineConcernsFaithOrMorals ∧ a.proclaimsDoctrineAsToBeHeld :=
  h.2.2

theorem canon749p1_papal_definitive_act_in_scope_exercises_magisterial_infallibility
    (a : TeachingAct) (rule : PapalTeachingInfallibilityByCanon749p1 a)
    (gate : PapalInfallibilityGate a) : a.teachingInfallibilityExercisedByVirtueOfPapalOffice := rule gate

theorem canon749p2_dispersed_college_requires_communion_and_authentic_joint_teaching
    (a : TeachingAct) (h : DispersedCollegeInfallibilityGateByCanon749p2 a) :
    a.bishopsPreserveCommunionAmongThemselves ∧ a.bishopsPreserveCommunionWithSuccessorOfPeter ∧
      a.bishopsTeachAuthenticallyTogetherWithRomanPontiff := ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem canon749p2_college_teaching_in_either_route_exercises_infallibility
    (a : TeachingAct) (rule : CollegeTeachingInfallibilityByCanon749p2 a)
    (scope : CollegeInfallibilityGate a) : a.teachingInfallibilityExercisedByEpiscopalCollege :=
  rule scope

theorem infallibility_not_established_without_manifest_definition
    (a : TeachingAct) (rule : InfallibleDefinitionRecognitionByCanon749p3 a)
    (notManifest : ¬ ManifestDefinition a) : ¬ a.doctrineUnderstoodAsInfalliblyDefined :=
  fun understood => notManifest (rule understood)

inductive Assent where
  | divineAndCatholicFaith | firmDefinitive | religiousSubmission
  deriving DecidableEq, Repr

structure NondefinitiveTeachingResponse where
  teacher : TeachingOffice
  authenticMagisteriumExercisedInThisTeaching : Prop
  doctrineConcernsFaithOrMorals : Prop
  intendsDefinitiveProclamation : Prop
  faithful : Type
  faithfulOwesReligiousSubmissionOfIntellect : faithful → Prop
  faithfulOwesReligiousSubmissionOfWill : faithful → Prop
  proposition : Type
  propositionDisagreesWithThisDoctrine : proposition → Prop
  faithfulBoundToTakeCareToAvoid : faithful → proposition → Prop

/-- The nondefinitive route concerns authentic doctrine on faith or morals
from either authority specified in canon 752, independently of actual compliance. -/
def NondefinitiveTeachingScopeByCanon752 (r : NondefinitiveTeachingResponse) : Prop :=
  (r.teacher = .romanPontiff ∨ r.teacher = .episcopalCollege) ∧
    r.authenticMagisteriumExercisedInThisTeaching ∧ r.doctrineConcernsFaithOrMorals ∧
    ¬ r.intendsDefinitiveProclamation

def ResponseByCanon752 (r : NondefinitiveTeachingResponse) : Prop :=
  NondefinitiveTeachingScopeByCanon752 r → ∀ person,
    r.faithfulOwesReligiousSubmissionOfIntellect person ∧ r.faithfulOwesReligiousSubmissionOfWill person

def AvoidDisagreeingPropositionsByCanon752 (r : NondefinitiveTeachingResponse) : Prop :=
  NondefinitiveTeachingScopeByCanon752 r → ∀ person proposition,
    r.propositionDisagreesWithThisDoctrine proposition → r.faithfulBoundToTakeCareToAvoid person proposition

theorem nondefinitive_teaching_requires_religious_submission
    (r : NondefinitiveTeachingResponse) (rule : ResponseByCanon752 r)
    (scope : NondefinitiveTeachingScopeByCanon752 r) (person : r.faithful) :
    r.faithfulOwesReligiousSubmissionOfIntellect person ∧ r.faithfulOwesReligiousSubmissionOfWill person :=
  rule scope person

theorem canon752_faithful_bound_to_take_care_to_avoid_disagreement
    (r : NondefinitiveTeachingResponse) (rule : AvoidDisagreeingPropositionsByCanon752 r)
    (scope : NondefinitiveTeachingScopeByCanon752 r) (person : r.faithful)
    (proposition : r.proposition) (disagrees : r.propositionDisagreesWithThisDoctrine proposition) :
    r.faithfulBoundToTakeCareToAvoid person proposition := rule scope person proposition disagrees

def AssentRequired (doctrine : DoctrineClass) : Option Assent :=
  match doctrine with
  | .revealed => some .divineAndCatholicFaith
  | .definitiveFaithOrMorals => some .firmDefinitive
  | .authenticNondefinitive => some .religiousSubmission
  | .other => none

theorem revealed_teaching_requires_divine_catholic_assent :
    AssentRequired .revealed = some .divineAndCatholicFaith := rfl

theorem authentic_nondefinitive_teaching_is_distinguished_from_faith_assent :
    AssentRequired .authenticNondefinitive = some .religiousSubmission := rfl

structure RevealedDoctrineCase where
  containedInWrittenWordOfGod : Prop
  containedInHandedDownWordOfGod : Prop
  containedInSingleDepositOfFaithEntrustedToChurch : Prop
  solemnMagisteriumProposesAsDivinelyRevealed : Prop
  ordinaryUniversalMagisteriumProposesAsDivinelyRevealed : Prop
  commonAdherenceOfFaithfulUnderSacredMagisteriumManifestsOrdinaryUniversalProposal : Prop
  faithObligationSubject : Type
  personBoundToBelieveDoctrineByDivineAndCatholicFaith : faithObligationSubject → Prop
  otherDoctrine : Type
  otherDoctrineContraryToThisDoctrine : otherDoctrine → Prop
  personBoundToAvoidOtherDoctrine : faithObligationSubject → otherDoctrine → Prop

def RevealedDoctrineByCanon750p1 (d : RevealedDoctrineCase) : Prop :=
  (d.containedInWrittenWordOfGod ∨ d.containedInHandedDownWordOfGod) ∧
    d.containedInSingleDepositOfFaithEntrustedToChurch ∧
    (d.solemnMagisteriumProposesAsDivinelyRevealed ∨ d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed)

def OrdinaryUniversalProposalManifestationByCanon750p1 (d : RevealedDoctrineCase) : Prop :=
  d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed →
    d.commonAdherenceOfFaithfulUnderSacredMagisteriumManifestsOrdinaryUniversalProposal

def RevealedDoctrineBeliefObligationByCanon750p1 (d : RevealedDoctrineCase) : Prop :=
  RevealedDoctrineByCanon750p1 d → ∀ person, d.personBoundToBelieveDoctrineByDivineAndCatholicFaith person

def AvoidContraryRevealedDoctrine (d : RevealedDoctrineCase) : Prop :=
  RevealedDoctrineByCanon750p1 d →
    ∀ person other, d.otherDoctrineContraryToThisDoctrine other → d.personBoundToAvoidOtherDoctrine person other

theorem revealed_doctrine_requires_deposit_and_magisterial_proposal
    (d : RevealedDoctrineCase) (h : RevealedDoctrineByCanon750p1 d) :
    d.containedInSingleDepositOfFaithEntrustedToChurch ∧
      (d.solemnMagisteriumProposesAsDivinelyRevealed ∨ d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed) := h.2

theorem ordinary_universal_proposal_is_tied_to_common_adherence
    (d : RevealedDoctrineCase) (rule : OrdinaryUniversalProposalManifestationByCanon750p1 d)
    (ordinary : d.ordinaryUniversalMagisteriumProposesAsDivinelyRevealed) :
    d.commonAdherenceOfFaithfulUnderSacredMagisteriumManifestsOrdinaryUniversalProposal := rule ordinary

theorem canon750p1_revealed_doctrine_is_to_be_believed_with_divine_and_catholic_faith
    (d : RevealedDoctrineCase) (rule : RevealedDoctrineBeliefObligationByCanon750p1 d)
    (revealed : RevealedDoctrineByCanon750p1 d) (person : d.faithObligationSubject) :
    d.personBoundToBelieveDoctrineByDivineAndCatholicFaith person := rule revealed person

theorem contrary_revealed_doctrine_must_be_avoided
    (d : RevealedDoctrineCase) (rule : AvoidContraryRevealedDoctrine d)
    (revealed : RevealedDoctrineByCanon750p1 d) (person : d.faithObligationSubject)
    (other : d.otherDoctrine) (contrary : d.otherDoctrineContraryToThisDoctrine other) :
    d.personBoundToAvoidOtherDoctrine person other := rule revealed person other contrary

structure DefinitiveTeachingCase where
  concernsFaithOrMorals : Prop
  churchMagisteriumProposesDoctrineAsDefinitivelyToBeHeld : Prop
  requiredToSafeguardDepositReverently : Prop
  requiredToExpoundDepositFaithfully : Prop
  assentSubject : Type
  personBoundToFirmlyAcceptDoctrine : assentSubject → Prop
  personBoundToFirmlyHoldDoctrine : assentSubject → Prop
  personRejectsThisDefinitivelyHeldProposition : assentSubject → Prop
  personOpposesTeachingOfCatholicChurch : assentSubject → Prop

def DefinitiveTeachingScopeByCanon750p2 (d : DefinitiveTeachingCase) : Prop :=
  d.concernsFaithOrMorals ∧ d.churchMagisteriumProposesDoctrineAsDefinitivelyToBeHeld ∧
    d.requiredToSafeguardDepositReverently ∧ d.requiredToExpoundDepositFaithfully

def DefinitiveTeachingObligationByCanon750p2 (d : DefinitiveTeachingCase) : Prop :=
  DefinitiveTeachingScopeByCanon750p2 d → ∀ person,
    d.personBoundToFirmlyAcceptDoctrine person ∧ d.personBoundToFirmlyHoldDoctrine person

def DefinitiveRejectionByCanon750p2 (d : DefinitiveTeachingCase) : Prop :=
  DefinitiveTeachingScopeByCanon750p2 d → ∀ person,
    d.personRejectsThisDefinitivelyHeldProposition person → d.personOpposesTeachingOfCatholicChurch person

theorem definitive_teaching_requires_firm_assent
    (d : DefinitiveTeachingCase) (rule : DefinitiveTeachingObligationByCanon750p2 d)
    (scope : DefinitiveTeachingScopeByCanon750p2 d) (person : d.assentSubject) :
    d.personBoundToFirmlyAcceptDoctrine person ∧ d.personBoundToFirmlyHoldDoctrine person :=
  rule scope person

theorem definitive_rejection_is_classified_as_opposed_to_doctrine
    (d : DefinitiveTeachingCase) (rule : DefinitiveRejectionByCanon750p2 d)
    (scope : DefinitiveTeachingScopeByCanon750p2 d) (person : d.assentSubject)
    (rejects : d.personRejectsThisDefinitivelyHeldProposition person) :
    d.personOpposesTeachingOfCatholicChurch person := rule scope person rejects

structure TeachingObligation where
  faithful : Type
  instrumentIsConstitution : Prop
  instrumentIsDecree : Prop
  instrumentProposesDoctrine : Prop
  instrumentProscribesErroneousOpinions : Prop
  instrumentIssuedByLegitimateChurchAuthority : Prop
  issuer : TeachingOffice
  faithfulBoundToObserveThisInstrument : faithful → Prop
  faithfulBoundBySpecialReasonToObserveThisInstrument : faithful → Prop

structure EcclesialTeachingRight where
  church : Prop
  preachingRightIndependentOfAnyHumanPower : Prop
  depositOfFaithEntrustedByChristLord : Prop
  holySpiritAssistsChurchInDepositMission : Prop
  churchMissionToSafeguardRevealedTruthReverently : Prop
  churchMissionToExamineRevealedTruthMoreClosely : Prop
  churchMissionToProclaimRevealedTruthFaithfully : Prop
  churchMissionToExpoundRevealedTruthFaithfully : Prop
  people : Type
  churchHasDutyToPreachGospelTo : people → Prop
  churchHasInnateRightToPreachGospelTo : people → Prop
  rightIncludesUsingChurchsOwnSocialCommunicationMeans : Prop
  preachingTime : Type
  preachingPlace : Type
  churchCompetentToAnnounceMoralPrinciplesAt : preachingTime → preachingPlace → Prop
  churchCompetentToAnnounceSocialOrderMoralPrinciplesAt : preachingTime → preachingPlace → Prop
  humanAffair : Type
  fundamentalHumanPersonRightsRequireJudgment : humanAffair → Prop
  salvationOfSoulsRequiresJudgment : humanAffair → Prop
  actualJudgmentRenderedUnderCanon747p2 : humanAffair → Prop

def ExerciseTeachingRight (x : EcclesialTeachingRight) : Prop :=
  x.church →
    x.depositOfFaithEntrustedByChristLord ∧ x.holySpiritAssistsChurchInDepositMission ∧
    x.churchMissionToSafeguardRevealedTruthReverently ∧ x.churchMissionToExamineRevealedTruthMoreClosely ∧
    x.churchMissionToProclaimRevealedTruthFaithfully ∧ x.churchMissionToExpoundRevealedTruthFaithfully ∧
    x.preachingRightIndependentOfAnyHumanPower ∧
    (∀ peoples, x.churchHasDutyToPreachGospelTo peoples ∧ x.churchHasInnateRightToPreachGospelTo peoples) ∧
    x.rightIncludesUsingChurchsOwnSocialCommunicationMeans

def HumanAffairsJudgmentAuthorizedByCanon747p2 (x : EcclesialTeachingRight)
    (affair : x.humanAffair) : Prop :=
  x.church ∧ (x.fundamentalHumanPersonRightsRequireJudgment affair ∨ x.salvationOfSoulsRequiresJudgment affair)

def HumanAffairsJudgmentWithinCanon747 (x : EcclesialTeachingRight) : Prop :=
  (x.church → ∀ time place, x.churchCompetentToAnnounceMoralPrinciplesAt time place ∧
    x.churchCompetentToAnnounceSocialOrderMoralPrinciplesAt time place) ∧
  (∀ affair, x.actualJudgmentRenderedUnderCanon747p2 affair → HumanAffairsJudgmentAuthorizedByCanon747p2 x affair)

theorem human_affairs_judgment_has_stated_limiting_condition
    (x : EcclesialTeachingRight) (rule : HumanAffairsJudgmentWithinCanon747 x)
    (affair : x.humanAffair) (judgment : x.actualJudgmentRenderedUnderCanon747p2 affair) :
    HumanAffairsJudgmentAuthorizedByCanon747p2 x affair := rule.2 affair judgment

theorem canon747p2_moral_teaching_competence_extends_to_every_time_and_place
    (x : EcclesialTeachingRight) (rule : HumanAffairsJudgmentWithinCanon747 x)
    (church : x.church) (time : x.preachingTime) (place : x.preachingPlace) :
    x.churchCompetentToAnnounceMoralPrinciplesAt time place ∧
    x.churchCompetentToAnnounceSocialOrderMoralPrinciplesAt time place := rule.1 church time place

theorem canon747_right_is_independent_of_civil_authorization
    (x : EcclesialTeachingRight) (h : ExerciseTeachingRight x) (church : x.church) :
    x.preachingRightIndependentOfAnyHumanPower := (h church).2.2.2.2.2.2.1

theorem canon747p1_church_has_duty_and_innate_right_to_preach_to_every_people
    (x : EcclesialTeachingRight) (h : ExerciseTeachingRight x) (church : x.church)
    (peoples : x.people) :
    x.churchHasDutyToPreachGospelTo peoples ∧ x.churchHasInnateRightToPreachGospelTo peoples :=
  (h church).2.2.2.2.2.2.2.1 peoples

structure ConscienceFaithCase where
  person : Prop
  personBoundToSeekTruthAboutGodAndChurch : Prop
  truth : Type
  personKnowsTruthConcerningGodAndChurch : truth → Prop
  divineLawObligesPersonToEmbraceKnownTruth : truth → Prop
  divineLawObligesPersonToObserveKnownTruth : truth → Prop
  personHasRightByDivineLawToEmbraceKnownTruth : truth → Prop
  personHasRightByDivineLawToObserveKnownTruth : truth → Prop
  coercingActor : Type
  coercionTime : Type
  actUsesCoercionToInduceEmbracingCatholicFaith : coercingActor → coercionTime → Prop
  embracingCatholicFaithWouldBeAgainstPersonsConscience : Prop
  coerciveActPermitted : coercingActor → coercionTime → Prop

def TruthSeekingDutyByCanon748p1 (x : ConscienceFaithCase) : Prop :=
  x.person → x.personBoundToSeekTruthAboutGodAndChurch

def KnownTruthObligationAndRightByCanon748p1 (x : ConscienceFaithCase) : Prop :=
  x.person → ∀ truth, x.personKnowsTruthConcerningGodAndChurch truth →
    x.divineLawObligesPersonToEmbraceKnownTruth truth ∧
    x.divineLawObligesPersonToObserveKnownTruth truth ∧
    x.personHasRightByDivineLawToEmbraceKnownTruth truth ∧
    x.personHasRightByDivineLawToObserveKnownTruth truth

theorem canon748p1_person_is_bound_to_seek_truth_about_god_and_church
    (x : ConscienceFaithCase) (rule : TruthSeekingDutyByCanon748p1 x)
    (person : x.person) : x.personBoundToSeekTruthAboutGodAndChurch := rule person

theorem canon748p1_known_truth_entails_divine_law_obligation_and_right
    (x : ConscienceFaithCase) (rule : KnownTruthObligationAndRightByCanon748p1 x)
    (person : x.person) (truth : x.truth) (known : x.personKnowsTruthConcerningGodAndChurch truth) :
    x.divineLawObligesPersonToEmbraceKnownTruth truth ∧ x.divineLawObligesPersonToObserveKnownTruth truth ∧
    x.personHasRightByDivineLawToEmbraceKnownTruth truth ∧ x.personHasRightByDivineLawToObserveKnownTruth truth :=
  rule person truth known

def CoercionProhibitedByCanon748 (x : ConscienceFaithCase) : Prop :=
  x.person → x.embracingCatholicFaithWouldBeAgainstPersonsConscience →
    ∀ actor time, x.actUsesCoercionToInduceEmbracingCatholicFaith actor time →
      ¬ x.coerciveActPermitted actor time

theorem no_actor_is_permitted_to_coerce_faith_against_conscience
    (x : ConscienceFaithCase) (rule : CoercionProhibitedByCanon748 x)
    (person : x.person) (against : x.embracingCatholicFaithWouldBeAgainstPersonsConscience)
    (actor : x.coercingActor) (time : x.coercionTime)
    (coercive : x.actUsesCoercionToInduceEmbracingCatholicFaith actor time) :
    ¬ x.coerciveActPermitted actor time := rule person against actor time coercive

structure HeresyCase where
  baptized : Prop
  truthToBeBelievedByDivineAndCatholicFaith : Prop
  obstinatelyDeniesThisTruthAfterBaptism : Prop
  obstinatelyDoubtsThisTruthAfterBaptism : Prop

def HeresyElementsByCanon751 (x : HeresyCase) : Prop :=
  x.baptized ∧ x.truthToBeBelievedByDivineAndCatholicFaith ∧
    (x.obstinatelyDeniesThisTruthAfterBaptism ∨ x.obstinatelyDoubtsThisTruthAfterBaptism)

theorem heresy_model_requires_baptism_and_pertinacity
    (x : HeresyCase) (h : HeresyElementsByCanon751 x) :
    x.baptized ∧ (x.obstinatelyDeniesThisTruthAfterBaptism ∨ x.obstinatelyDoubtsThisTruthAfterBaptism) :=
  ⟨h.1, h.2.2⟩

theorem simple_error_alone_does_not_satisfy_modeled_heresy
    (x : HeresyCase) (noDenial : ¬ x.obstinatelyDeniesThisTruthAfterBaptism)
    (noDoubt : ¬ x.obstinatelyDoubtsThisTruthAfterBaptism) : ¬ HeresyElementsByCanon751 x :=
  fun h => h.2.2.elim noDenial noDoubt

/-- The definitions take adjudicated acts and objects as inputs. Separate
penal responsibility, communion status, and canonical effects require their own rules. -/
structure ApostasyCase where
  repudiatesChristianFaithInItsEntirety : Prop

def ApostasyElementsByCanon751 (x : ApostasyCase) : Prop :=
  x.repudiatesChristianFaithInItsEntirety

structure SchismCase where
  refusesSubmissionToSupremePontiff : Prop
  refusesCommunionWithChurchMembersSubjectToSupremePontiff : Prop

def SchismElementsByCanon751 (x : SchismCase) : Prop :=
  x.refusesSubmissionToSupremePontiff ∨ x.refusesCommunionWithChurchMembersSubjectToSupremePontiff

theorem canon751_schism_has_either_refusal_route
    (x : SchismCase) (h : SchismElementsByCanon751 x) :
    x.refusesSubmissionToSupremePontiff ∨ x.refusesCommunionWithChurchMembersSubjectToSupremePontiff := h

inductive EpiscopalTeachingMode where
  | individual | bishopsConference | particularCouncil
  deriving DecidableEq, Repr

structure EpiscopalTeaching where
  bishopOrBishops : Prop
  communionWithCollegeHead : Prop
  communionWithCollegeMembers : Prop
  mode : EpiscopalTeachingMode
  exercisesTeachingOfFaith : Prop
  faithful : Type
  faithfulEntrustedToTheseBishops : faithful → Prop
  bishopsAreAuthenticTeachersOfFaithFor : faithful → Prop
  subjectOwesReligiousSubmissionOfMindToTheirAuthenticTeaching : faithful → Prop

def EpiscopalMagisterialOffice (x : EpiscopalTeaching) : Prop :=
  x.bishopOrBishops ∧ x.communionWithCollegeHead ∧ x.communionWithCollegeMembers ∧
    x.exercisesTeachingOfFaith

def EpiscopalAuthenticTeachingByCanon753 (x : EpiscopalTeaching) : Prop :=
  EpiscopalMagisterialOffice x → ∀ person, x.faithfulEntrustedToTheseBishops person →
    x.bishopsAreAuthenticTeachersOfFaithFor person

def EpiscopalSubmissionByCanon753 (x : EpiscopalTeaching) : Prop :=
  EpiscopalMagisterialOffice x → ∀ person, x.faithfulEntrustedToTheseBishops person →
    x.bishopsAreAuthenticTeachersOfFaithFor person →
      x.subjectOwesReligiousSubmissionOfMindToTheirAuthenticTeaching person

theorem episcopal_magisterium_model_requires_communion
    (x : EpiscopalTeaching) (h : EpiscopalMagisterialOffice x) :
    x.communionWithCollegeHead ∧ x.communionWithCollegeMembers := ⟨h.2.1,h.2.2.1⟩

theorem canon753_authentic_magisterium_entails_religious_submission
    (x : EpiscopalTeaching) (office : EpiscopalMagisterialOffice x)
    (teaching : EpiscopalAuthenticTeachingByCanon753 x) (rule : EpiscopalSubmissionByCanon753 x)
    (person : x.faithful) (entrusted : x.faithfulEntrustedToTheseBishops person) :
    x.bishopsAreAuthenticTeachersOfFaithFor person ∧
      x.subjectOwesReligiousSubmissionOfMindToTheirAuthenticTeaching person :=
  ⟨teaching office person entrusted, rule office person entrusted (teaching office person entrusted)⟩

/-- Apostolos suos (21 May 1998), complementary norms arts. 1-2.
Instrument applicability is separately adjudicated; the historical canon
753 text does not itself specify this conference publication procedure. -/
structure ConferenceDoctrinalDeclarationByApostolosSuos where
  applicableToThisDeclaration : Prop
  doctrinalDeclarationInScopeOfParagraph22 : Prop
  adoptedByConferencePlenaryAssembly : Prop
  approvedUnanimouslyByBishopMembers : Prop
  approvedByAtLeastTwoThirdsOfDeliberativeMembers : Prop
  apostolicSeeRecognitioGrantedForThisDeclaration : Prop
  exercisesAuthenticMagisteriumAsConference : Prop
  publishedInNameOfConference : Prop
  conferencePurportsToDelegateAuthenticMagisteriumToCommissionOrOtherBody : Prop
  suchDelegationPermitted : Prop

def ConferenceAuthenticMagisteriumByApostolosSuos (x : ConferenceDoctrinalDeclarationByApostolosSuos) : Prop :=
  x.applicableToThisDeclaration →
    ((x.doctrinalDeclarationInScopeOfParagraph22 ∧
        (x.exercisesAuthenticMagisteriumAsConference ∨ x.publishedInNameOfConference)) →
      x.adoptedByConferencePlenaryAssembly ∧
       (x.approvedUnanimouslyByBishopMembers ∨
        (x.approvedByAtLeastTwoThirdsOfDeliberativeMembers ∧ x.apostolicSeeRecognitioGrantedForThisDeclaration))) ∧
    (x.exercisesAuthenticMagisteriumAsConference → x.adoptedByConferencePlenaryAssembly) ∧
    (x.conferencePurportsToDelegateAuthenticMagisteriumToCommissionOrOtherBody → ¬ x.suchDelegationPermitted)

theorem canon753_conference_authentic_declaration_requires_plenary_and_approval
    (x : ConferenceDoctrinalDeclarationByApostolosSuos) (rule : ConferenceAuthenticMagisteriumByApostolosSuos x)
    (applicable : x.applicableToThisDeclaration) (inScope : x.doctrinalDeclarationInScopeOfParagraph22)
    (authentic : x.exercisesAuthenticMagisteriumAsConference) :
    x.adoptedByConferencePlenaryAssembly ∧
       (x.approvedUnanimouslyByBishopMembers ∨
        (x.approvedByAtLeastTwoThirdsOfDeliberativeMembers ∧ x.apostolicSeeRecognitioGrantedForThisDeclaration)) :=
  (rule applicable).1 ⟨inScope, Or.inl authentic⟩

structure EcumenicalMovementCase where
  ecumenicalMovementAmongCatholics : Prop
  movementAimsToRestoreUnityAmongAllChristians : Prop
  wholeEpiscopalCollegePrimarilyChargedToFosterMovement : Prop
  wholeEpiscopalCollegePrimarilyChargedToDirectMovement : Prop
  apostolicSeePrimarilyChargedToFosterMovement : Prop
  apostolicSeePrimarilyChargedToDirectMovement : Prop
  churchBoundByWillOfChristToPromoteUnityAmongAllChristians : Prop

def EcumenicalDirectionByCanon755p1 (x : EcumenicalMovementCase) : Prop :=
  x.ecumenicalMovementAmongCatholics →
    x.wholeEpiscopalCollegePrimarilyChargedToFosterMovement ∧
    x.wholeEpiscopalCollegePrimarilyChargedToDirectMovement ∧
    x.apostolicSeePrimarilyChargedToFosterMovement ∧
    x.apostolicSeePrimarilyChargedToDirectMovement

def EcumenicalPurposeByCanon755p1 (x : EcumenicalMovementCase) : Prop :=
  (x.ecumenicalMovementAmongCatholics → x.movementAimsToRestoreUnityAmongAllChristians) ∧
    x.churchBoundByWillOfChristToPromoteUnityAmongAllChristians

theorem canon755p1_primary_direction_is_charged_to_college_and_apostolic_see
    (x : EcumenicalMovementCase) (rule : EcumenicalDirectionByCanon755p1 x)
    (movement : x.ecumenicalMovementAmongCatholics) :
    x.wholeEpiscopalCollegePrimarilyChargedToFosterMovement ∧
    x.wholeEpiscopalCollegePrimarilyChargedToDirectMovement ∧
    x.apostolicSeePrimarilyChargedToFosterMovement ∧
    x.apostolicSeePrimarilyChargedToDirectMovement := rule movement

theorem canon755p1_church_bound_by_will_of_christ_to_promote_christian_unity
    (x : EcumenicalMovementCase) (rule : EcumenicalPurposeByCanon755p1 x) :
    x.churchBoundByWillOfChristToPromoteUnityAmongAllChristians := rule.2

inductive EcumenicalLocalAuthority where
  | bishop | episcopalConference
  deriving DecidableEq, Repr

structure EcumenicalLocalCase where
  authority : EcumenicalLocalAuthority
  conferenceActsAccordingToNormOfLaw : Prop
  authorityChargedToPromoteUnityAmongAllChristians : Prop
  circumstance : Type
  practicalNormNeededInCircumstance : circumstance → Prop
  practicalNormOpportuneInCircumstance : circumstance → Prop
  authorityChargedToImpartPracticalNormSuitedToCircumstance : circumstance → Prop
  actuallyIssuesPracticalNormInCircumstance : circumstance → Prop
  issuedNormTakesAccountOfApplicableSupremeChurchAuthorityPrescripts : circumstance → Prop

def EcumenicalLocalAuthorityByCanon755p2 (x : EcumenicalLocalCase) : Prop :=
  x.authority = .bishop ∨
    (x.authority = .episcopalConference ∧ x.conferenceActsAccordingToNormOfLaw)

def EcumenicalPromotionAndPracticalNormsByCanon755p2 (x : EcumenicalLocalCase) : Prop :=
  EcumenicalLocalAuthorityByCanon755p2 x →
    x.authorityChargedToPromoteUnityAmongAllChristians ∧
    (∀ circumstance,
      (x.practicalNormNeededInCircumstance circumstance ∨ x.practicalNormOpportuneInCircumstance circumstance) →
        x.authorityChargedToImpartPracticalNormSuitedToCircumstance circumstance) ∧
    (∀ circumstance, x.actuallyIssuesPracticalNormInCircumstance circumstance →
      x.issuedNormTakesAccountOfApplicableSupremeChurchAuthorityPrescripts circumstance)

theorem canon755p2_authority_charged_to_promote_christian_unity
    (x : EcumenicalLocalCase) (rule : EcumenicalPromotionAndPracticalNormsByCanon755p2 x)
    (authority : EcumenicalLocalAuthorityByCanon755p2 x) :
    x.authorityChargedToPromoteUnityAmongAllChristians := (rule authority).1

theorem canon755p2_practical_norms_address_need_or_opportunity
    (x : EcumenicalLocalCase) (rule : EcumenicalPromotionAndPracticalNormsByCanon755p2 x)
    (authority : EcumenicalLocalAuthorityByCanon755p2 x) (circumstance : x.circumstance)
    (occasion : x.practicalNormNeededInCircumstance circumstance ∨ x.practicalNormOpportuneInCircumstance circumstance) :
    x.authorityChargedToImpartPracticalNormSuitedToCircumstance circumstance :=
  (rule authority).2.1 circumstance occasion

theorem canon755p2_actual_norm_takes_account_of_supreme_authority_prescripts
    (x : EcumenicalLocalCase) (rule : EcumenicalPromotionAndPracticalNormsByCanon755p2 x)
    (authority : EcumenicalLocalAuthorityByCanon755p2 x) (circumstance : x.circumstance)
    (issued : x.actuallyIssuesPracticalNormInCircumstance circumstance) :
    x.issuedNormTakesAccountOfApplicableSupremeChurchAuthorityPrescripts circumstance :=
  (rule authority).2.2 circumstance issued

structure WordMinistryContentCase where
  ministryOfWordExercised : Prop
  ministryGroundedInSacredScripture : Prop
  ministryGroundedInTradition : Prop
  ministryGroundedInLiturgy : Prop
  ministryGroundedInMagisterium : Prop
  ministryGroundedInLifeOfChurch : Prop
  mysteryOfChristProposedIntegrally : Prop
  mysteryOfChristProposedFaithfully : Prop

def WordMinistryWithinCanon760 (x : WordMinistryContentCase) : Prop :=
  x.ministryOfWordExercised →
    x.ministryGroundedInSacredScripture ∧ x.ministryGroundedInTradition ∧
    x.ministryGroundedInLiturgy ∧ x.ministryGroundedInMagisterium ∧
    x.ministryGroundedInLifeOfChurch ∧
    x.mysteryOfChristProposedIntegrally ∧ x.mysteryOfChristProposedFaithfully

inductive ChristianDoctrineMedium where
  | preaching | catecheticalInstruction | school | academy | conference | otherMeeting
  | publicDeclarationInPress | publicDeclarationInOtherSocialMedia
  deriving DecidableEq

structure WordMinistryMediaCase where
  mediumAvailableForChristianDoctrineProclamation : ChristianDoctrineMedium → Prop
  mediumToBeUsedForChristianDoctrineProclamation : ChristianDoctrineMedium → Prop
  preachingAlwaysHoldsPrincipalPlace : Prop
  catecheticalInstructionAlwaysHoldsPrincipalPlace : Prop
  publicDeclaration : Type
  declarationDiffusesChristianDoctrineThroughPress : publicDeclaration → Prop
  declarationDiffusesChristianDoctrineThroughOtherSocialCommunication : publicDeclaration → Prop
  declarationMadeByLegitimateAuthority : publicDeclaration → Prop
  declarationMadeOnOccasionOfSpecificEvent : publicDeclaration → Prop

def WordMinistryUsesAvailableMeans (x : WordMinistryMediaCase) : Prop :=
  (∀ medium, x.mediumAvailableForChristianDoctrineProclamation medium →
    x.mediumToBeUsedForChristianDoctrineProclamation medium) ∧
  x.preachingAlwaysHoldsPrincipalPlace ∧ x.catecheticalInstructionAlwaysHoldsPrincipalPlace

def WordMinistryPublicDeclarationsByCanon761 (x : WordMinistryMediaCase) : Prop :=
  ∀ declaration,
    (x.declarationDiffusesChristianDoctrineThroughPress declaration ∨
      x.declarationDiffusesChristianDoctrineThroughOtherSocialCommunication declaration) →
    x.declarationMadeByLegitimateAuthority declaration ∧ x.declarationMadeOnOccasionOfSpecificEvent declaration

structure SacredMinisterPreachingCase where
  peopleOfGodFirstGatheredByWordOfLivingGod : Prop
  person : Type
  personBelongsToPeopleOfGod : person → Prop
  priest : Type
  permittedToRequestWordOfLivingGodFromPriest : person → priest → Prop
  sacredMinister : Type
  sacredMinisterBoundToEsteemPreachingOfficeHighly : sacredMinister → Prop
  audience : Type
  sacredMinisterHasPrincipalDutyOfProclaimingGospelOfGodTo : sacredMinister → audience → Prop

def WordAssembleDuty (x : SacredMinisterPreachingCase) : Prop :=
  x.peopleOfGodFirstGatheredByWordOfLivingGod ∧
    (∀ person priest, x.personBelongsToPeopleOfGod person →
      x.permittedToRequestWordOfLivingGodFromPriest person priest) ∧
    (∀ minister, x.sacredMinisterBoundToEsteemPreachingOfficeHighly minister) ∧
    (∀ minister audience, x.sacredMinisterHasPrincipalDutyOfProclaimingGospelOfGodTo minister audience)

theorem word_ministry_uses_available_means_and_prioritizes_preaching
    (x : WordMinistryMediaCase) (rule : WordMinistryUsesAvailableMeans x) :
    x.preachingAlwaysHoldsPrincipalPlace ∧ x.catecheticalInstructionAlwaysHoldsPrincipalPlace := rule.2

theorem canon761_available_doctrine_medium_is_to_be_used
    (x : WordMinistryMediaCase) (rule : WordMinistryUsesAvailableMeans x)
    (medium : ChristianDoctrineMedium) (available : x.mediumAvailableForChristianDoctrineProclamation medium) :
    x.mediumToBeUsedForChristianDoctrineProclamation medium := rule.1 medium available

theorem canon761_public_doctrine_declaration_requires_legitimate_authority_and_event
    (x : WordMinistryMediaCase) (rule : WordMinistryPublicDeclarationsByCanon761 x)
    (declaration : x.publicDeclaration)
    (publicDiffusion : x.declarationDiffusesChristianDoctrineThroughPress declaration ∨
      x.declarationDiffusesChristianDoctrineThroughOtherSocialCommunication declaration) :
    x.declarationMadeByLegitimateAuthority declaration ∧ x.declarationMadeOnOccasionOfSpecificEvent declaration :=
  rule declaration publicDiffusion

theorem word_assembly_obligation_is_explicit
    (x : SacredMinisterPreachingCase) (rule : WordAssembleDuty x) (minister : x.sacredMinister)
    (audience : x.audience) :
    x.sacredMinisterBoundToEsteemPreachingOfficeHighly minister ∧
      x.sacredMinisterHasPrincipalDutyOfProclaimingGospelOfGodTo minister audience :=
  ⟨rule.2.2.1 minister, rule.2.2.2 minister audience⟩

theorem canon762_people_of_god_may_request_word_of_living_god_from_priests
    (x : SacredMinisterPreachingCase) (rule : WordAssembleDuty x)
    (person : x.person) (priest : x.priest) (faithful : x.personBelongsToPeopleOfGod person) :
    x.permittedToRequestWordOfLivingGodFromPriest person priest := rule.2.1 person priest faithful

theorem word_ministry_model_requires_scripture_tradition_and_church_life
    (x : WordMinistryContentCase) (rule : WordMinistryWithinCanon760 x)
    (exercise : x.ministryOfWordExercised) :
    x.ministryGroundedInSacredScripture ∧ x.ministryGroundedInTradition ∧
    x.ministryGroundedInLiturgy ∧ x.ministryGroundedInMagisterium ∧ x.ministryGroundedInLifeOfChurch :=
  let h := rule exercise
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem canon760_word_ministry_proposes_christs_mystery_integrally_and_faithfully
    (x : WordMinistryContentCase) (rule : WordMinistryWithinCanon760 x)
    (exercise : x.ministryOfWordExercised) :
    x.mysteryOfChristProposedIntegrally ∧ x.mysteryOfChristProposedFaithfully :=
  (rule exercise).2.2.2.2.2

inductive PastorOfSoulsRole where
  | bishop | parishPastor | otherPastorOfSouls | other
  deriving DecidableEq

structure PreachingAudience where
  pastorRole : PastorOfSoulsRole
  christianFaithfulRecipient : Prop
  faithfulDueToLifeCondition : Prop
  ordinaryPastoralCareInsufficient : Prop
  ordinaryPastoralCareAbsent : Prop
  pastorBoundToTakeCareThatWordIsProclaimedToRecipient : Prop
  bishopOrParishPastorEspeciallyChargedToReachRecipient : Prop
  recipientIsNonbeliever : Prop
  recipientLivesInPastorsTerritory : Prop
  pastorBoundToProvideThatGospelMessageReachesNonbeliever : Prop
  careOfSoulsBoundToExtendToNonbelieverNoLessThanFaithful : Prop
  gospelReached : Prop

structure ChristianDoctrinePresentationCase where
  christianDoctrineIsPresented : Prop
  mannerAccommodatedToConditionOfListeners : Prop
  methodAdaptedToNeedsOfTheTimes : Prop

def PreachingAdaptsToAudienceAndTime (x : ChristianDoctrinePresentationCase) : Prop :=
  x.christianDoctrineIsPresented →
    x.mannerAccommodatedToConditionOfListeners ∧ x.methodAdaptedToNeedsOfTheTimes

structure PreachingPrioritiesCase where
  preacherOfDivineWord : Prop
  person : Type
  personAmongChristianFaithful : person → Prop
  proposition : Type
  propositionRequiredToBeBelievedForGodsGloryAndHumanSalvation : proposition → Prop
  action : Type
  actionRequiredToBeDoneForGodsGloryAndHumanSalvation : action → Prop
  preacherBoundToProposeBeliefPrincipallyTo : person → proposition → Prop
  preacherBoundToProposeActionPrincipallyTo : person → action → Prop

def PreachingContentByCanon768 (x : PreachingPrioritiesCase) : Prop :=
  x.preacherOfDivineWord → ∀ person, x.personAmongChristianFaithful person →
    (∀ proposition, x.propositionRequiredToBeBelievedForGodsGloryAndHumanSalvation proposition →
      x.preacherBoundToProposeBeliefPrincipallyTo person proposition) ∧
    (∀ action, x.actionRequiredToBeDoneForGodsGloryAndHumanSalvation action →
      x.preacherBoundToProposeActionPrincipallyTo person action)

inductive MagisterialSocialDoctrineTopic where
  | humanDignity | humanFreedom | familyUnity | familyStability | familyDuties
  | dutiesOfPersonsJoinedInSociety | orderingTemporalAffairsAccordingToDivineOrder
  deriving DecidableEq

structure MagisterialSocialDoctrineCase where
  preacherOfDivineWord : Prop
  person : Type
  personAmongFaithful : person → Prop
  doctrine : Type
  churchMagisteriumProposesDoctrineOn : doctrine → MagisterialSocialDoctrineTopic → Prop
  preacherBoundToImpartDoctrineToFaithful : person → doctrine → Prop

def HumanDignitySocialDoctrineByCanon768 (x : MagisterialSocialDoctrineCase) : Prop :=
  x.preacherOfDivineWord → ∀ person, x.personAmongFaithful person →
    ∀ doctrine topic, x.churchMagisteriumProposesDoctrineOn doctrine topic →
      x.preacherBoundToImpartDoctrineToFaithful person doctrine

def PastoralCareDeficitScopeByCanon771p1 (x : PreachingAudience) : Prop :=
  (x.pastorRole = .bishop ∨ x.pastorRole = .parishPastor ∨ x.pastorRole = .otherPastorOfSouls) ∧
  x.christianFaithfulRecipient ∧ x.faithfulDueToLifeCondition ∧
  (x.ordinaryPastoralCareInsufficient ∨ x.ordinaryPastoralCareAbsent)

def GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1 (x : PreachingAudience) : Prop :=
  PastoralCareDeficitScopeByCanon771p1 x →
    x.pastorBoundToTakeCareThatWordIsProclaimedToRecipient ∧
    ((x.pastorRole = .bishop ∨ x.pastorRole = .parishPastor) →
      x.bishopOrParishPastorEspeciallyChargedToReachRecipient)

def NonbelieverPastoralMissionScopeByCanon771p2 (x : PreachingAudience) : Prop :=
  (x.pastorRole = .bishop ∨ x.pastorRole = .parishPastor ∨ x.pastorRole = .otherPastorOfSouls) ∧
    x.recipientIsNonbeliever ∧ x.recipientLivesInPastorsTerritory

def MissionToNonbelieversSatisfied (x : PreachingAudience) : Prop :=
  NonbelieverPastoralMissionScopeByCanon771p2 x →
    x.pastorBoundToProvideThatGospelMessageReachesNonbeliever ∧
    x.careOfSoulsBoundToExtendToNonbelieverNoLessThanFaithful

theorem canon768p1_preaching_principally_proposes_required_belief_and_action
    (x : PreachingPrioritiesCase) (rule : PreachingContentByCanon768 x)
    (preacher : x.preacherOfDivineWord) (person : x.person)
    (faithful : x.personAmongChristianFaithful person)
    (proposition : x.proposition) (belief : x.propositionRequiredToBeBelievedForGodsGloryAndHumanSalvation proposition)
    (action : x.action) (conduct : x.actionRequiredToBeDoneForGodsGloryAndHumanSalvation action) :
    x.preacherBoundToProposeBeliefPrincipallyTo person proposition ∧
      x.preacherBoundToProposeActionPrincipallyTo person action :=
  ⟨(rule preacher person faithful).1 proposition belief, (rule preacher person faithful).2 action conduct⟩

theorem preaching_proposes_magisterial_human_dignity_and_social_teaching
    (x : MagisterialSocialDoctrineCase) (rule : HumanDignitySocialDoctrineByCanon768 x)
    (preacher : x.preacherOfDivineWord) (person : x.person) (faithful : x.personAmongFaithful person)
    (doctrine : x.doctrine) (topic : MagisterialSocialDoctrineTopic)
    (magisterium : x.churchMagisteriumProposesDoctrineOn doctrine topic) :
    x.preacherBoundToImpartDoctrineToFaithful person doctrine := rule preacher person faithful doctrine topic magisterium

theorem canon771p1_gospel_mission_includes_faithful_lacking_ordinary_care
    (x : PreachingAudience)
    (rule : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1 x)
    (careDeficit : PastoralCareDeficitScopeByCanon771p1 x) :
    x.pastorBoundToTakeCareThatWordIsProclaimedToRecipient := (rule careDeficit).1

theorem canon771p1_bishop_and_parish_pastor_have_particular_solicitude
    (x : PreachingAudience) (rule : GospelMissionToFaithfulWithPastoralCareDeficitByCanon771p1 x)
    (scope : PastoralCareDeficitScopeByCanon771p1 x) (primary : x.pastorRole = .bishop ∨ x.pastorRole = .parishPastor) :
    x.bishopOrParishPastorEspeciallyChargedToReachRecipient := (rule scope).2 primary

theorem nonbeliever_in_territory_is_within_gospel_reach_duty
    (x : PreachingAudience) (rule : MissionToNonbelieversSatisfied x)
    (present : NonbelieverPastoralMissionScopeByCanon771p2 x) :
    x.pastorBoundToProvideThatGospelMessageReachesNonbeliever ∧
    x.careOfSoulsBoundToExtendToNonbelieverNoLessThanFaithful := rule present

theorem unavailable_audience_adaptation_blocks_adaptation_model
    (x : ChristianDoctrinePresentationCase) (presented : x.christianDoctrineIsPresented)
    (notAdapted : ¬ x.mannerAccommodatedToConditionOfListeners) :
    ¬ PreachingAdaptsToAudienceAndTime x := fun rule => notAdapted (rule presented).1

theorem canon769_doctrine_presentation_adapts_to_listener_condition_and_time_needs
    (x : ChristianDoctrinePresentationCase) (rule : PreachingAdaptsToAudienceAndTime x)
    (presented : x.christianDoctrineIsPresented) :
    x.mannerAccommodatedToConditionOfListeners ∧ x.methodAdaptedToNeedsOfTheTimes := rule presented

inductive ChristianDoctrineTalkMedium where
  | radio | television | other
  deriving DecidableEq

structure BroadcastPreachingCase where
  talkActuallyGivenOnChristianDoctrine : Prop
  medium : ChristianDoctrineTalkMedium
  prescript : Type
  prescriptEstablishedByBishopsConferenceApplicableToTalk : prescript → Prop
  speakerBoundToObservePrescript : prescript → Prop

def BroadcastDoctrineScopeByCanon772p2 (b : BroadcastPreachingCase) : Prop :=
  b.talkActuallyGivenOnChristianDoctrine ∧ (b.medium = .radio ∨ b.medium = .television)

def BroadcastPreachingByCanon772 (b : BroadcastPreachingCase) : Prop :=
  BroadcastDoctrineScopeByCanon772p2 b → ∀ prescript,
    b.prescriptEstablishedByBishopsConferenceApplicableToTalk prescript → b.speakerBoundToObservePrescript prescript

theorem broadcast_doctrine_preaching_is_subject_to_conference_norms
    (b : BroadcastPreachingCase) (rule : BroadcastPreachingByCanon772 b)
    (scope : BroadcastDoctrineScopeByCanon772p2 b) (prescript : b.prescript)
    (applicable : b.prescriptEstablishedByBishopsConferenceApplicableToTalk prescript) :
    b.speakerBoundToObservePrescript prescript := rule scope prescript applicable

structure DiocesanPreachingNormCase where
  preacher : Type
  norm : Type
  preacherExercisesPreaching : preacher → Prop
  normIssuedByDiocesanBishopAndApplicableToExercise : norm → preacher → Prop
  preacherBoundToObserveNorm : preacher → norm → Prop

def AllPreachersObserveDiocesanNormsByCanon772p1 (x : DiocesanPreachingNormCase) : Prop :=
  ∀ preacher norm, x.preacherExercisesPreaching preacher →
    x.normIssuedByDiocesanBishopAndApplicableToExercise norm preacher →
      x.preacherBoundToObserveNorm preacher norm

theorem canon772p1_all_exercising_preaching_bound_to_observe_diocesan_prescripts
    (x : DiocesanPreachingNormCase) (rule : AllPreachersObserveDiocesanNormsByCanon772p1 x)
    (preacher : x.preacher) (norm : x.norm) (exercise : x.preacherExercisesPreaching preacher)
    (applicable : x.normIssuedByDiocesanBishopAndApplicableToExercise norm preacher) :
    x.preacherBoundToObserveNorm preacher norm := rule preacher norm exercise applicable

structure BroadcastDoctrinalParticipationCase where
  conferenceOfBishops : Prop
  conferenceChargedToEstablishRequirements : Prop
  clericOrMemberOfReligiousInstitute : Prop
  radioOrTelevisionProgram : Prop
  treatsCatholicDoctrineOrMorals : Prop
  actuallyParticipates : Prop
  requirement : Type
  conferenceNormAppliesToParticipation : requirement → Prop
  participantMeetsRequirement : requirement → Prop

def BroadcastDoctrinalParticipation (b : BroadcastDoctrinalParticipationCase) : Prop :=
  (b.conferenceOfBishops → b.conferenceChargedToEstablishRequirements) ∧
  (b.clericOrMemberOfReligiousInstitute ∧ b.radioOrTelevisionProgram ∧
    b.treatsCatholicDoctrineOrMorals ∧ b.actuallyParticipates →
      ∀ r, b.conferenceNormAppliesToParticipation r → b.participantMeetsRequirement r)

theorem canon831p2_conference_charged_to_establish_broadcast_requirements
    (b : BroadcastDoctrinalParticipationCase) (rule : BroadcastDoctrinalParticipation b)
    (conference : b.conferenceOfBishops) : b.conferenceChargedToEstablishRequirements :=
  rule.1 conference

theorem broadcast_doctrinal_participation_requires_conference_norm
    (b : BroadcastDoctrinalParticipationCase) (rule : BroadcastDoctrinalParticipation b)
    (scope : b.clericOrMemberOfReligiousInstitute ∧ b.radioOrTelevisionProgram ∧
      b.treatsCatholicDoctrineOrMorals ∧ b.actuallyParticipates)
    (r : b.requirement) (applies : b.conferenceNormAppliesToParticipation r) :
    b.participantMeetsRequirement r :=
  rule.2 scope r applies

structure DiocesanMissionJurisdictionCase where
  diocesanBishop : Prop
  territoryOfMission : Prop

def MissionTerritoryDiocesanBishopScope (x : DiocesanMissionJurisdictionCase) : Prop :=
  x.diocesanBishop ∧ x.territoryOfMission

theorem canon790p1_applies_to_diocesan_bishop_of_mission_territory
    (x : DiocesanMissionJurisdictionCase) :
    MissionTerritoryDiocesanBishopScope x ↔ x.diocesanBishop ∧ x.territoryOfMission := Iff.rfl

structure DiocesanMissionWorkCase where
  jurisdiction : DiocesanMissionJurisdictionCase
  undertaking : Type
  missionaryInitiativeInTerritory : undertaking → Prop
  missionaryWorkInTerritory : undertaking → Prop
  bishopChargedToPromote : undertaking → Prop
  bishopChargedToDirect : undertaking → Prop
  bishopChargedToCoordinate : undertaking → Prop

def DiocesanMissionWorkByCanon790p1i1 (x : DiocesanMissionWorkCase) : Prop :=
  MissionTerritoryDiocesanBishopScope x.jurisdiction →
    ∀ undertaking, (x.missionaryInitiativeInTerritory undertaking ∨ x.missionaryWorkInTerritory undertaking) →
      x.bishopChargedToPromote undertaking ∧ x.bishopChargedToDirect undertaking ∧
      x.bishopChargedToCoordinate undertaking

theorem canon790p1i1_bishop_promotes_directs_coordinates_each_mission_undertaking
    (x : DiocesanMissionWorkCase) (rule : DiocesanMissionWorkByCanon790p1i1 x)
    (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (undertaking : x.undertaking)
    (mission : x.missionaryInitiativeInTerritory undertaking ∨ x.missionaryWorkInTerritory undertaking) :
    x.bishopChargedToPromote undertaking ∧ x.bishopChargedToDirect undertaking ∧
      x.bishopChargedToCoordinate undertaking :=
  rule scope undertaking mission

structure DiocesanMissionAgreementCase where
  jurisdiction : DiocesanMissionJurisdictionCase
  institute : Type
  instituteDedicatedToMissionaryWorkInScope : institute → Prop
  bishopChargedToEnsureDueAgreementsWithModerators : institute → Prop
  bishopChargedToEnsureRelationsWithModeratorsServeGoodOfMission : institute → Prop

def DiocesanMissionGovernance (x : DiocesanMissionAgreementCase) : Prop :=
  MissionTerritoryDiocesanBishopScope x.jurisdiction →
    ∀ institute, x.instituteDedicatedToMissionaryWorkInScope institute →
      x.bishopChargedToEnsureDueAgreementsWithModerators institute ∧
      x.bishopChargedToEnsureRelationsWithModeratorsServeGoodOfMission institute

structure MissionCatechistFormationCase where
  missionCatechistInScope : Prop
  schoolsDesignatedForCatechistFormationExistInScope : Prop
  catechistToBeFormedInDesignatedSchool : Prop
  catechistToBeFormedUnderMissionaryDirection : Prop

def MissionCatechistFormation (x : MissionCatechistFormationCase) : Prop :=
  x.missionCatechistInScope →
    (x.schoolsDesignatedForCatechistFormationExistInScope →
      x.catechistToBeFormedInDesignatedSchool) ∧
    (¬ x.schoolsDesignatedForCatechistFormationExistInScope →
      x.catechistToBeFormedUnderMissionaryDirection)

structure MissionCatechistWorkCase where
  missionaryWorkInScope : Prop
  boundToEmployCatechistsInMissionaryWork : Prop
  catechist : Type
  actuallyEmployedAsMissionCatechist : catechist → Prop
  layChristianFaithful : catechist → Prop
  dulyInstructed : catechist → Prop
  outstandingInChristianLife : catechist → Prop
  subjectToDirectionOfMissionary : catechist → Prop
  devotedToPresentingGospelDoctrine : catechist → Prop
  devotedToOrganizingLiturgicalExercises : catechist → Prop
  devotedToOrganizingWorksOfCharity : catechist → Prop

def MissionCatechistServiceByCanon785p1 (x : MissionCatechistWorkCase) : Prop :=
  x.missionaryWorkInScope →
    x.boundToEmployCatechistsInMissionaryWork ∧
    (∀ catechist, x.actuallyEmployedAsMissionCatechist catechist →
      x.layChristianFaithful catechist ∧ x.dulyInstructed catechist ∧
      x.outstandingInChristianLife catechist ∧ x.subjectToDirectionOfMissionary catechist ∧
      x.devotedToPresentingGospelDoctrine catechist ∧
      x.devotedToOrganizingLiturgicalExercises catechist ∧ x.devotedToOrganizingWorksOfCharity catechist)

theorem canon785p1_mission_work_requires_catechists_with_qualifications_and_service
    (x : MissionCatechistWorkCase) (rule : MissionCatechistServiceByCanon785p1 x)
    (scope : x.missionaryWorkInScope) (catechist : x.catechist)
    (employed : x.actuallyEmployedAsMissionCatechist catechist) :
    x.layChristianFaithful catechist ∧ x.dulyInstructed catechist ∧
    x.outstandingInChristianLife catechist ∧ x.subjectToDirectionOfMissionary catechist ∧
    x.devotedToPresentingGospelDoctrine catechist ∧
    x.devotedToOrganizingLiturgicalExercises catechist ∧ x.devotedToOrganizingWorksOfCharity catechist :=
  (rule scope).2 catechist employed

structure ConsecratedMissionCase where
  memberOfInstituteOfConsecratedLife : Prop
  dedicatedToServiceOfChurchByConsecration : Prop
  obligatedToPerformMissionaryActionInSpecialManner : Prop
  obligatedToPerformMissionaryActionInMannerProperToInstitute : Prop

def ConsecratedMissionService (x : ConsecratedMissionCase) : Prop :=
  x.memberOfInstituteOfConsecratedLife →
    x.dedicatedToServiceOfChurchByConsecration ∧
    x.obligatedToPerformMissionaryActionInSpecialManner ∧
    x.obligatedToPerformMissionaryActionInMannerProperToInstitute

structure DiocesanMissionCooperationContext where
  diocese : Type
  isDiocese : diocese → Prop
  missionaryCooperationIsToBeFostered : diocese → Prop

def MissionaryCooperationPurposeByCanon791 (x : DiocesanMissionCooperationContext) : Prop :=
  ∀ diocese, x.isDiocese diocese → x.missionaryCooperationIsToBeFostered diocese

theorem canon791_every_diocese_has_missionary_cooperation_purpose
    (x : DiocesanMissionCooperationContext) (rule : MissionaryCooperationPurposeByCanon791 x)
    (diocese : x.diocese) (scope : x.isDiocese diocese) :
    x.missionaryCooperationIsToBeFostered diocese := rule diocese scope

structure DiocesanMissionVocationCase where
  context : DiocesanMissionCooperationContext
  missionaryVocationsToBePromoted : context.diocese → Prop

def MissionVocationsByCanon791i1 (x : DiocesanMissionVocationCase) : Prop :=
  ∀ d, x.context.isDiocese d → x.missionaryVocationsToBePromoted d

theorem canon791i1_each_diocese_promotes_mission_vocations
    (x : DiocesanMissionVocationCase) (rule : MissionVocationsByCanon791i1 x)
    (d : x.context.diocese) (scope : x.context.isDiocese d) :
    x.missionaryVocationsToBePromoted d := rule d scope

structure DiocesanMissionPriestCase where
  context : DiocesanMissionCooperationContext
  person : Type
  dioceseChargedToDesignatePriestForMissionPromotion : context.diocese → Prop
  actuallyDesignatedForMissionPromotion : context.diocese → person → Prop
  priest : person → Prop
  designatedToPromoteMissionEndeavorsEffectively : context.diocese → person → Prop
  especiallyDesignatedToPromotePontificalMissionaryWorks : context.diocese → person → Prop

def MissionPromotionPriestByCanon791i2 (x : DiocesanMissionPriestCase) : Prop :=
  ∀ d, x.context.isDiocese d →
    x.dioceseChargedToDesignatePriestForMissionPromotion d ∧
    (∀ p, x.actuallyDesignatedForMissionPromotion d p →
      x.priest p ∧ x.designatedToPromoteMissionEndeavorsEffectively d p ∧
      x.especiallyDesignatedToPromotePontificalMissionaryWorks d p)

theorem canon791i2_designated_priest_promotes_missions_effectively_with_special_priority
    (x : DiocesanMissionPriestCase) (rule : MissionPromotionPriestByCanon791i2 x)
    (d : x.context.diocese) (scope : x.context.isDiocese d)
    (p : x.person) (designated : x.actuallyDesignatedForMissionPromotion d p) :
    x.priest p ∧ x.designatedToPromoteMissionEndeavorsEffectively d p ∧
      x.especiallyDesignatedToPromotePontificalMissionaryWorks d p := (rule d scope).2 p designated

structure DiocesanMissionDayCase where
  context : DiocesanMissionCooperationContext
  year : Type
  annualPeriodInScope : context.diocese → year → Prop
  missionDayToBeCelebrated : context.diocese → year → Prop

def AnnualMissionDayByCanon791i3 (x : DiocesanMissionDayCase) : Prop :=
  ∀ d, x.context.isDiocese d → ∀ y, x.annualPeriodInScope d y → x.missionDayToBeCelebrated d y

theorem canon791i3_each_diocese_each_year_has_mission_day_duty
    (x : DiocesanMissionDayCase) (rule : AnnualMissionDayByCanon791i3 x)
    (d : x.context.diocese) (scope : x.context.isDiocese d)
    (y : x.year) (period : x.annualPeriodInScope d y) : x.missionDayToBeCelebrated d y :=
  rule d scope y period

structure AnnualMissionOfferingCase where
  dayContext : DiocesanMissionDayCase
  offering : Type
  suitableAnnualMissionOfferingToBePaid : dayContext.context.diocese → dayContext.year → Prop
  annualMissionOfferingToBeSentToHolySee : dayContext.context.diocese → dayContext.year → Prop
  actuallyPaidAsAnnualMissionOffering : dayContext.context.diocese → dayContext.year → offering → Prop
  amountSuitableForMissionOffering : offering → Prop
  actualOfferingRequiredToBeTransmittedToHolySee : offering → Prop

def AnnualMissionOfferingByCanon791i4 (x : AnnualMissionOfferingCase) : Prop :=
  ∀ d, x.dayContext.context.isDiocese d → ∀ y, x.dayContext.annualPeriodInScope d y →
    x.suitableAnnualMissionOfferingToBePaid d y ∧ x.annualMissionOfferingToBeSentToHolySee d y ∧
    (∀ o, x.actuallyPaidAsAnnualMissionOffering d y o →
      x.amountSuitableForMissionOffering o ∧ x.actualOfferingRequiredToBeTransmittedToHolySee o)

theorem canon791i4_each_diocese_pays_annual_suitable_offering_and_sends_to_holy_see
    (x : AnnualMissionOfferingCase) (rule : AnnualMissionOfferingByCanon791i4 x)
    (d : x.dayContext.context.diocese) (scope : x.dayContext.context.isDiocese d)
    (y : x.dayContext.year) (period : x.dayContext.annualPeriodInScope d y) :
    x.suitableAnnualMissionOfferingToBePaid d y ∧ x.annualMissionOfferingToBeSentToHolySee d y :=
  ⟨(rule d scope y period).1, (rule d scope y period).2.1⟩

structure BishopMissionSolicitudeCase where
  individualBishop : Prop
  sponsorOfUniversalChurch : Prop
  particularChurch : Type
  sponsorOfChurch : particularChurch → Prop
  ownParticularChurch : particularChurch → Prop
  boundToHaveSpecialMissionSolicitude : Prop
  boundToInitiateMissionaryEndeavorsIn : particularChurch → Prop
  boundToFosterMissionaryEndeavorsIn : particularChurch → Prop
  boundToSustainMissionaryEndeavorsIn : particularChurch → Prop

def BishopsSponsorMissionaryWork (x : BishopMissionSolicitudeCase) : Prop :=
  x.individualBishop →
    x.sponsorOfUniversalChurch ∧ (∀ church, x.sponsorOfChurch church) ∧
    x.boundToHaveSpecialMissionSolicitude ∧
    (∀ church, x.ownParticularChurch church →
      x.boundToInitiateMissionaryEndeavorsIn church ∧ x.boundToFosterMissionaryEndeavorsIn church ∧
      x.boundToSustainMissionaryEndeavorsIn church)

theorem bishops_sponsor_and_support_missionary_work
    (x : BishopMissionSolicitudeCase) (rule : BishopsSponsorMissionaryWork x)
    (bishop : x.individualBishop) :
    x.sponsorOfUniversalChurch ∧ (∀ church, x.sponsorOfChurch church) ∧
      x.boundToHaveSpecialMissionSolicitude :=
  ⟨(rule bishop).1, (rule bishop).2.1, (rule bishop).2.2.1⟩

theorem canon782p2_bishop_initiates_fosters_sustains_mission_in_own_church
    (x : BishopMissionSolicitudeCase) (rule : BishopsSponsorMissionaryWork x)
    (bishop : x.individualBishop) (church : x.particularChurch) (own : x.ownParticularChurch church) :
    x.boundToInitiateMissionaryEndeavorsIn church ∧ x.boundToFosterMissionaryEndeavorsIn church ∧
      x.boundToSustainMissionaryEndeavorsIn church :=
  (rule bishop).2.2.2 church own

structure DiocesanMissionPrescriptCase where
  jurisdiction : DiocesanMissionJurisdictionCase
  person : Type
  prescript : Type
  livesInBishopJurisdiction : person → Prop
  missionary : person → Prop
  religiousMissionary : person → Prop
  assistantOfMissionary : person → Prop
  prescriptIssuedByThisDiocesanBishopUnderCanon790p1i1 : prescript → Prop
  subjectToPrescript : person → prescript → Prop

def MissionariesObserveDiocesanNorms (x : DiocesanMissionPrescriptCase) : Prop :=
  MissionTerritoryDiocesanBishopScope x.jurisdiction →
    ∀ person, x.livesInBishopJurisdiction person →
      (x.missionary person ∨ x.religiousMissionary person ∨ x.assistantOfMissionary person) →
      ∀ prescript, x.prescriptIssuedByThisDiocesanBishopUnderCanon790p1i1 prescript →
        x.subjectToPrescript person prescript

theorem mission_norms_bind_all_missionaries_in_scope
    (x : DiocesanMissionPrescriptCase) (rule : MissionariesObserveDiocesanNorms x)
    (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (person : x.person) (resident : x.livesInBishopJurisdiction person)
    (missionary : x.missionary person ∨ x.religiousMissionary person ∨ x.assistantOfMissionary person)
    (prescript : x.prescript) (issued : x.prescriptIssuedByThisDiocesanBishopUnderCanon790p1i1 prescript) :
    x.subjectToPrescript person prescript :=
  rule scope person resident missionary prescript issued

structure ConferenceMissionReceptionCase where
  conferenceOfBishops : Prop
  chargedToEstablishWorksForMissionLandArrivals : Prop
  chargedToPromoteWorksForMissionLandArrivals : Prop
  person : Type
  arrivesFromMissionLandsIntoConferenceTerritory : person → Prop
  comesForWork : person → Prop
  comesForStudy : person → Prop
  worksAimedAtFraternalReception : person → Prop
  worksAimedAtAdequatePastoralCare : person → Prop

def ConferenceMissionReceptionByCanon792 (x : ConferenceMissionReceptionCase) : Prop :=
  x.conferenceOfBishops →
    x.chargedToEstablishWorksForMissionLandArrivals ∧ x.chargedToPromoteWorksForMissionLandArrivals ∧
    (∀ p, x.arrivesFromMissionLandsIntoConferenceTerritory p → (x.comesForWork p ∨ x.comesForStudy p) →
      x.worksAimedAtFraternalReception p ∧ x.worksAimedAtAdequatePastoralCare p)

theorem canon792_works_receive_workers_or_students_from_mission_lands
    (x : ConferenceMissionReceptionCase) (rule : ConferenceMissionReceptionByCanon792 x)
    (conference : x.conferenceOfBishops) (p : x.person)
    (arrival : x.arrivesFromMissionLandsIntoConferenceTerritory p) (purpose : x.comesForWork p ∨ x.comesForStudy p) :
    x.worksAimedAtFraternalReception p ∧ x.worksAimedAtAdequatePastoralCare p :=
  (rule conference).2.2 p arrival purpose

structure MissionResponsibilityCase where
  wholeChurchMissionaryByNature : Prop
  evangelizationToBeHeldAsFundamentalDutyOfPeopleOfGod : Prop
  person : Type
  christianFaithful : person → Prop
  calledToBeConsciousOfOwnMissionResponsibility : person → Prop
  obligatedToAssumeOwnPartInMissionaryWork : person → Prop

def UniversalMissionResponsibilityByCanon781 (x : MissionResponsibilityCase) : Prop :=
  x.wholeChurchMissionaryByNature ∧ x.evangelizationToBeHeldAsFundamentalDutyOfPeopleOfGod ∧
    ∀ person, x.christianFaithful person →
      x.calledToBeConsciousOfOwnMissionResponsibility person ∧ x.obligatedToAssumeOwnPartInMissionaryWork person

theorem church_mission_is_natural_and_fundamental
    (x : MissionResponsibilityCase) (rule : UniversalMissionResponsibilityByCanon781 x) :
    x.wholeChurchMissionaryByNature ∧ x.evangelizationToBeHeldAsFundamentalDutyOfPeopleOfGod :=
  ⟨rule.1, rule.2.1⟩

theorem canon781_each_faithful_assumes_own_part_in_mission
    (x : MissionResponsibilityCase) (rule : UniversalMissionResponsibilityByCanon781 x)
    (person : x.person) (faithful : x.christianFaithful person) :
    x.calledToBeConsciousOfOwnMissionResponsibility person ∧ x.obligatedToAssumeOwnPartInMissionaryWork person :=
  rule.2.2 person faithful

structure SupremeMissionDirectionCase where
  undertaking : Type
  missionaryWorkInitiative : undertaking → Prop
  missionaryWorkAction : undertaking → Prop
  missionaryCooperationInitiative : undertaking → Prop
  missionaryCooperationAction : undertaking → Prop
  romanPontiffHasSupremeDirection : undertaking → Prop
  romanPontiffHasSupremeCoordination : undertaking → Prop
  collegeOfBishopsHasSupremeDirection : undertaking → Prop
  collegeOfBishopsHasSupremeCoordination : undertaking → Prop

def UniversalMissionDirection (x : SupremeMissionDirectionCase) : Prop :=
  ∀ undertaking,
    (x.missionaryWorkInitiative undertaking ∨ x.missionaryWorkAction undertaking ∨
      x.missionaryCooperationInitiative undertaking ∨ x.missionaryCooperationAction undertaking) →
    x.romanPontiffHasSupremeDirection undertaking ∧ x.romanPontiffHasSupremeCoordination undertaking ∧
    x.collegeOfBishopsHasSupremeDirection undertaking ∧ x.collegeOfBishopsHasSupremeCoordination undertaking

theorem canon782p1_pope_and_college_have_supreme_mission_direction_and_coordination
    (x : SupremeMissionDirectionCase) (rule : UniversalMissionDirection x) (undertaking : x.undertaking)
    (scope : x.missionaryWorkInitiative undertaking ∨ x.missionaryWorkAction undertaking ∨
      x.missionaryCooperationInitiative undertaking ∨ x.missionaryCooperationAction undertaking) :
    x.romanPontiffHasSupremeDirection undertaking ∧ x.romanPontiffHasSupremeCoordination undertaking ∧
    x.collegeOfBishopsHasSupremeDirection undertaking ∧ x.collegeOfBishopsHasSupremeCoordination undertaking :=
  rule undertaking scope

theorem canon790p1i2_bishop_ensures_due_agreements_and_mission_serving_relations
    (x : DiocesanMissionAgreementCase) (rule : DiocesanMissionGovernance x)
    (scope : MissionTerritoryDiocesanBishopScope x.jurisdiction)
    (institute : x.institute) (mission : x.instituteDedicatedToMissionaryWorkInScope institute) :
    x.bishopChargedToEnsureDueAgreementsWithModerators institute ∧
      x.bishopChargedToEnsureRelationsWithModeratorsServeGoodOfMission institute :=
  rule scope institute mission

theorem mission_catechist_requires_formation
    (x : MissionCatechistFormationCase) (rule : MissionCatechistFormation x)
    (catechist : x.missionCatechistInScope) :
    (x.schoolsDesignatedForCatechistFormationExistInScope →
      x.catechistToBeFormedInDesignatedSchool) ∧
    (¬ x.schoolsDesignatedForCatechistFormationExistInScope →
      x.catechistToBeFormedUnderMissionaryDirection) :=
  rule catechist

theorem canon783_consecrated_members_serve_church_and_mission_in_institute_specific_manner
    (x : ConsecratedMissionCase) (rule : ConsecratedMissionService x)
    (member : x.memberOfInstituteOfConsecratedLife) :
    x.dedicatedToServiceOfChurchByConsecration ∧
    x.obligatedToPerformMissionaryActionInSpecialManner ∧
    x.obligatedToPerformMissionaryActionInMannerProperToInstitute :=
  rule member

theorem mission_offering_is_not_satisfied_by_annual_day_alone
    (x : AnnualMissionOfferingCase) (d : x.dayContext.context.diocese) (scope : x.dayContext.context.isDiocese d)
    (y : x.dayContext.year) (period : x.dayContext.annualPeriodInScope d y)
    (_day : x.dayContext.missionDayToBeCelebrated d y)
    (noTransmissionDuty : ¬ x.annualMissionOfferingToBeSentToHolySee d y) :
    ¬ AnnualMissionOfferingByCanon791i4 x :=
  fun rule => noTransmissionDuty (rule d scope y period).2.1

structure NeophyteFormationCase where
  neophyte : Prop
  toReceiveAppropriateFormation : Prop
  formationAimsAtDeeperKnowledgeOfGospelTruth : Prop
  formationAimsAtFulfillmentOfBaptismalDuties : Prop
  toBeImbuedWithSincereLoveForChrist : Prop
  toBeImbuedWithSincereLoveForHisChurch : Prop

def NeophyteFormation (x : NeophyteFormationCase) : Prop :=
  x.neophyte →
    x.toReceiveAppropriateFormation ∧ x.formationAimsAtDeeperKnowledgeOfGospelTruth ∧
    x.formationAimsAtFulfillmentOfBaptismalDuties ∧ x.toBeImbuedWithSincereLoveForChrist ∧
    x.toBeImbuedWithSincereLoveForHisChurch

theorem neophyte_formation_includes_deeper_knowledge_and_baptismal_duties
    (x : NeophyteFormationCase) (rule : NeophyteFormation x) (neophyte : x.neophyte) :
    x.formationAimsAtDeeperKnowledgeOfGospelTruth ∧ x.formationAimsAtFulfillmentOfBaptismalDuties ∧
      x.toBeImbuedWithSincereLoveForChrist ∧ x.toBeImbuedWithSincereLoveForHisChurch :=
  (rule neophyte).2

structure CatechumenInstructionCase where
  catechumen : Prop
  toReceiveInstructionInChristianLife : Prop
  toReceiveApprenticeshipInChristianLife : Prop
  toBeSuitablyInitiatedIntoMysteryOfSalvation : Prop
  toBeIntroducedToLifeOfFaith : Prop
  toBeIntroducedToLifeOfLiturgy : Prop
  toBeIntroducedToLifeOfCharityOfPeopleOfGod : Prop
  toBeIntroducedToLifeOfApostolate : Prop

def CatechumenFormationByCanon788p2 (x : CatechumenInstructionCase) : Prop :=
  x.catechumen →
    x.toReceiveInstructionInChristianLife ∧ x.toReceiveApprenticeshipInChristianLife ∧
    x.toBeSuitablyInitiatedIntoMysteryOfSalvation ∧ x.toBeIntroducedToLifeOfFaith ∧
    x.toBeIntroducedToLifeOfLiturgy ∧ x.toBeIntroducedToLifeOfCharityOfPeopleOfGod ∧
    x.toBeIntroducedToLifeOfApostolate

theorem canon788p2_catechumen_formation_means_and_five_goals
    (x : CatechumenInstructionCase) (rule : CatechumenFormationByCanon788p2 x)
    (catechumen : x.catechumen) :
    x.toReceiveInstructionInChristianLife ∧ x.toReceiveApprenticeshipInChristianLife ∧
    x.toBeSuitablyInitiatedIntoMysteryOfSalvation ∧ x.toBeIntroducedToLifeOfFaith ∧
    x.toBeIntroducedToLifeOfLiturgy ∧ x.toBeIntroducedToLifeOfCharityOfPeopleOfGod ∧
    x.toBeIntroducedToLifeOfApostolate :=
  rule catechumen

structure CatechumenateStatuteCase where
  conferenceOfBishops : Prop
  conferenceCompetentAndChargedToIssueCatechumenateStatutes : Prop
  statutesActuallyIssuedByConference : Prop
  issuedStatutesOrderCatechumenate : Prop
  issuedStatutesDetermineRequirementsOfCatechumens : Prop
  issuedStatutesDefinePrerogativesRecognizedForCatechumens : Prop

def CatechumenateStatutesByCanon788p3 (x : CatechumenateStatuteCase) : Prop :=
  (x.conferenceOfBishops → x.conferenceCompetentAndChargedToIssueCatechumenateStatutes) ∧
  (x.statutesActuallyIssuedByConference →
    x.conferenceOfBishops ∧ x.issuedStatutesOrderCatechumenate ∧
    x.issuedStatutesDetermineRequirementsOfCatechumens ∧ x.issuedStatutesDefinePrerogativesRecognizedForCatechumens)

theorem catechumenate_stages_are_ordered_by_conference_statutes
    (x : CatechumenateStatuteCase) (rule : CatechumenateStatutesByCanon788p3 x)
    (issued : x.statutesActuallyIssuedByConference) :
    x.issuedStatutesOrderCatechumenate ∧ x.issuedStatutesDetermineRequirementsOfCatechumens ∧
      x.issuedStatutesDefinePrerogativesRecognizedForCatechumens :=
  (rule.2 issued).2

structure ReligiousPreachingCase where
  religiousSuperior : Prop
  superiorOfSocietyOfApostolicLife : Prop
  work : Type
  ownChurchOfInstituteOrSociety : work → Prop
  ownSchoolOfInstituteOrSociety : work → Prop
  otherWorkEntrustedToSuperiorInAnyManner : work → Prop
  superiorBoundToEnsureCatecheticalInstructionImpartedDiligently : work → Prop

def ReligiousCatechesisWithinPastoralCare (x : ReligiousPreachingCase) : Prop :=
  (x.religiousSuperior ∨ x.superiorOfSocietyOfApostolicLife) → ∀ work,
    (x.ownChurchOfInstituteOrSociety work ∨ x.ownSchoolOfInstituteOrSociety work ∨
      x.otherWorkEntrustedToSuperiorInAnyManner work) →
    x.superiorBoundToEnsureCatecheticalInstructionImpartedDiligently work

theorem canon778_superiors_ensure_diligent_catechesis_in_each_entrusted_work
    (x : ReligiousPreachingCase) (rule : ReligiousCatechesisWithinPastoralCare x)
    (superior : x.religiousSuperior ∨ x.superiorOfSocietyOfApostolicLife)
    (work : x.work) (scope : x.ownChurchOfInstituteOrSociety work ∨ x.ownSchoolOfInstituteOrSociety work ∨
      x.otherWorkEntrustedToSuperiorInAnyManner work) :
    x.superiorBoundToEnsureCatecheticalInstructionImpartedDiligently work := rule superior work scope

structure MissionFaithInstructionCase where
  missionary : Prop
  recipient : Type
  missionaryJudgesPreparedToReceiveGospel : recipient → Prop
  missionaryBoundToTeachTruthsOfFaith : recipient → Prop
  instructionAimsAtCapacityForBaptismAdmissionUponFreeRequest : recipient → Prop
  freelyRequestsReceptionOfBaptism : recipient → Prop
  actuallyAdmittedUnderMissionaryInstructionPath : recipient → Prop

def MissionDialogueAndInstruction (m : MissionFaithInstructionCase) : Prop :=
  m.missionary → ∀ recipient,
    (m.missionaryJudgesPreparedToReceiveGospel recipient →
      m.missionaryBoundToTeachTruthsOfFaith recipient ∧
      m.instructionAimsAtCapacityForBaptismAdmissionUponFreeRequest recipient) ∧
    (m.actuallyAdmittedUnderMissionaryInstructionPath recipient → m.freelyRequestsReceptionOfBaptism recipient)

theorem canon787p2_mission_instruction_conditioned_on_judged_readiness_with_free_baptism_request_goal
    (m : MissionFaithInstructionCase) (rule : MissionDialogueAndInstruction m)
    (missionary : m.missionary) (recipient : m.recipient)
    (ready : m.missionaryJudgesPreparedToReceiveGospel recipient) :
    m.missionaryBoundToTeachTruthsOfFaith recipient ∧
      m.instructionAimsAtCapacityForBaptismAdmissionUponFreeRequest recipient :=
  (rule missionary recipient).1 ready

theorem canon787p2_actual_admission_under_path_requires_free_request
    (m : MissionFaithInstructionCase) (rule : MissionDialogueAndInstruction m)
    (missionary : m.missionary) (recipient : m.recipient)
    (admitted : m.actuallyAdmittedUnderMissionaryInstructionPath recipient) :
    m.freelyRequestsReceptionOfBaptism recipient := (rule missionary recipient).2 admitted

structure MissionDialogueCase where
  missionary : Prop
  recipient : Type
  doesNotBelieveInChrist : recipient → Prop
  boundToInitiateSincereDialogue : recipient → Prop
  dialogueThroughWitnessOfLife : recipient → Prop
  dialogueThroughWitnessOfWord : recipient → Prop
  dialogueAdaptedToTemperament : recipient → Prop
  dialogueAdaptedToCulture : recipient → Prop
  dialogueAimsToOpenPathsToKnowledgeOfGospel : recipient → Prop

def MissionDialogueByCanon787p1 (m : MissionDialogueCase) : Prop :=
  m.missionary → ∀ recipient, m.doesNotBelieveInChrist recipient →
    m.boundToInitiateSincereDialogue recipient ∧ m.dialogueThroughWitnessOfLife recipient ∧
    m.dialogueThroughWitnessOfWord recipient ∧ m.dialogueAdaptedToTemperament recipient ∧
    m.dialogueAdaptedToCulture recipient ∧ m.dialogueAimsToOpenPathsToKnowledgeOfGospel recipient

theorem missioner_initiates_sincere_dialogue
    (m : MissionDialogueCase) (rule : MissionDialogueByCanon787p1 m)
    (missionary : m.missionary) (recipient : m.recipient) (nonbeliever : m.doesNotBelieveInChrist recipient) :
    m.boundToInitiateSincereDialogue recipient ∧ m.dialogueThroughWitnessOfLife recipient ∧
      m.dialogueThroughWitnessOfWord recipient ∧ m.dialogueAdaptedToTemperament recipient ∧
      m.dialogueAdaptedToCulture recipient ∧ m.dialogueAimsToOpenPathsToKnowledgeOfGospel recipient :=
  rule missionary recipient nonbeliever

def DoctrinalInstrumentScopeByCanon754 (x : TeachingObligation) : Prop :=
  (x.instrumentIsConstitution ∨ x.instrumentIsDecree) ∧
  (x.instrumentProposesDoctrine ∨ x.instrumentProscribesErroneousOpinions) ∧
  x.instrumentIssuedByLegitimateChurchAuthority

def ObservesCanon754 (x : TeachingObligation) : Prop :=
  DoctrinalInstrumentScopeByCanon754 x → ∀ person, x.faithfulBoundToObserveThisInstrument person

def SpecialObservationDutyByCanon754 (x : TeachingObligation) : Prop :=
  DoctrinalInstrumentScopeByCanon754 x →
  (x.issuer = .romanPontiff ∨ x.issuer = .episcopalCollege) → ∀ person,
    x.faithfulBoundBySpecialReasonToObserveThisInstrument person

theorem faithful_must_observe_competent_doctrinal_decrees
    (x : TeachingObligation) (rule : ObservesCanon754 x)
    (scope : DoctrinalInstrumentScopeByCanon754 x) (person : x.faithful) :
    x.faithfulBoundToObserveThisInstrument person := rule scope person

theorem canon754_scope_does_not_extend_to_unidentified_acts
    (x : TeachingObligation) (notConstitution : ¬ x.instrumentIsConstitution)
    (notDecree : ¬ x.instrumentIsDecree) : ¬ DoctrinalInstrumentScopeByCanon754 x :=
  fun h => h.1.elim notConstitution notDecree

theorem canon754_special_observation_duty_for_pontiff_or_college
    (x : TeachingObligation) (rule : SpecialObservationDutyByCanon754 x)
    (scope : DoctrinalInstrumentScopeByCanon754 x)
    (issuer : x.issuer = .romanPontiff ∨ x.issuer = .episcopalCollege) (person : x.faithful) :
    x.faithfulBoundBySpecialReasonToObserveThisInstrument person := rule scope issuer person

inductive PreacherRole where
  | bishop | presbyter | deacon | religious | layFaithful
  deriving DecidableEq, Repr

inductive PreachingVenue where
  | church | oratory | other
  deriving DecidableEq, Repr

structure PreachingCase where
  role : PreacherRole
  churchService : Prop
  authorizedMission : Prop
  bishop : Prop
  refusalIssuedByLocalBishopForThisPlace : Prop
  refusalExpress : Prop
  refusalConcernsThisParticularPreachingCase : Prop
  venue : PreachingVenue
  rectorConsent : Prop
  presumedConsent : Prop
  churchRectorConsentApplicableToThisExercise : Prop
  competentOrdinaryWithdrewGeneralPreachingFaculty : Prop
  competentOrdinaryRestrictedFacultyForThisCase : Prop
  particularLawRequiresExpressPreachingPermissionInThisCase : Prop
  expressPreachingPermissionUnderParticularLaw : Prop
  religiousChurchOrOratory : Prop
  preachingToReligiousWhoBelongToInstituteOfThisVenue : Prop
  religiousSuperiorLicense : Prop
  licensingSuperiorCompetentUnderInstituteConstitutions : Prop
  preacherIsChaplainOfThisReligiousHouse : Prop
  religiousAudienceEntrustedToChaplainPastoralCare : Prop
  chaplainOfficeSufficesForThisPreachingByQualifiedInterpretation : Prop
  necessityRequiresLayPreachingInTheseCircumstances : Prop
  usefulnessRecommendsLayPreachingInThisParticularCase : Prop
  applicableConferencePreachingPrescriptsObserved : Prop
  proposedPreachingIsHomily : Prop
  actualLayPreachingAdmissionGrantedByCompetentAuthority : Prop
  ecclesiaeDeMysterioAppliesToThisLayAdmission : Prop
  relevantConferencePreachingPrescriptsReceivedApostolicSeeRecognitio : Prop
  admissionSuppliesForSacredMinisters : Prop
  admissionForParticularReasonForeseenByUniversalOrConferenceLaw : Prop
  admissionTreatedAsOrdinaryPractice : Prop
  redemptionisSacramentumAppliesToThisLayAdmission : Prop
  proposedLayPreachingWithinMass : Prop
  shortageOfSacredMinistersInThisPlaceRequiresSupply : Prop
  localOrdinaryGrantsLayAdmissionForThisAct : Prop

def PreachingCase.churchOrOratory (x : PreachingCase) : Prop :=
  x.venue = .church ∨ x.venue = .oratory

def RectorConsentAppliesByCanon764 (x : PreachingCase) : Prop :=
  x.venue = .church ∨ x.churchRectorConsentApplicableToThisExercise

def BishopPreachingRefusalByCanon763 (x : PreachingCase) : Prop :=
  x.refusalIssuedByLocalBishopForThisPlace ∧ x.refusalExpress ∧
    x.refusalConcernsThisParticularPreachingCase

/-- The right is not venue-dependent, but the expressly refused particular
case under the local bishop's authority is excluded. -/
def BishopPreachingRight (x : PreachingCase) : Prop :=
  x.role = .bishop ∧ x.bishop ∧ ¬ BishopPreachingRefusalByCanon763 x

theorem bishop_preaching_right_is_not_limited_by_religious_exemption
    (x : PreachingCase) (bishopRole : x.role = .bishop) (bishop : x.bishop)
    (noRefusal : ¬ BishopPreachingRefusalByCanon763 x) : BishopPreachingRight x :=
  ⟨bishopRole, bishop, noRefusal⟩

def GeneralPreachingFaculty (x : PreachingCase) : Prop :=
  (x.role = .presbyter ∨ x.role = .deacon) ∧
    ¬ x.competentOrdinaryWithdrewGeneralPreachingFaculty

def ReligiousPreachingLicenseScopeByCanon765 (x : PreachingCase) : Prop :=
  x.role ≠ .bishop ∧ x.churchOrOratory ∧ x.religiousChurchOrOratory ∧
    x.preachingToReligiousWhoBelongToInstituteOfThisVenue

def ValidReligiousPreachingLicenseByCanon765 (x : PreachingCase) : Prop :=
  x.religiousSuperiorLicense ∧ x.licensingSuperiorCompetentUnderInstituteConstitutions

/-- Canon 566 paragraph 1 grants an office faculty; whether that is
sufficient without separate canon 765 license for the entrusted religious
chaplain requires qualified interpretation. The exception is unavailable
without an affirmative scoped qualification. -/
def ChaplainOfficePreachingExceptionByCanon765 (x : PreachingCase) : Prop :=
  x.role = .presbyter ∧ x.preacherIsChaplainOfThisReligiousHouse ∧
    x.religiousAudienceEntrustedToChaplainPastoralCare ∧
    x.chaplainOfficeSufficesForThisPreachingByQualifiedInterpretation

def EffectiveReligiousPreachingLicenseByCanon765 (x : PreachingCase) : Prop :=
  ValidReligiousPreachingLicenseByCanon765 x ∨ ChaplainOfficePreachingExceptionByCanon765 x

def ReligiousPreachingStrictLicenseReadingByCanon765 (x : PreachingCase) : Prop :=
  ReligiousPreachingLicenseScopeByCanon765 x → ValidReligiousPreachingLicenseByCanon765 x

def ReligiousPreachingChaplainReadingByCanon765 (x : PreachingCase) : Prop :=
  ReligiousPreachingLicenseScopeByCanon765 x → EffectiveReligiousPreachingLicenseByCanon765 x

/-- The general faculty is distinct from lawful exercise in a specific
case, including particular-law permission and the reservation of canon 765. -/
def ExerciseGeneralPreachingFacultyByCanon764 (x : PreachingCase) : Prop :=
  GeneralPreachingFaculty x ∧ ¬ x.competentOrdinaryRestrictedFacultyForThisCase ∧
    (RectorConsentAppliesByCanon764 x → x.rectorConsent ∨ x.presumedConsent) ∧
    (x.particularLawRequiresExpressPreachingPermissionInThisCase → x.expressPreachingPermissionUnderParticularLaw) ∧
    (ReligiousPreachingLicenseScopeByCanon765 x → EffectiveReligiousPreachingLicenseByCanon765 x)

def LayPreachingException (x : PreachingCase) : Prop :=
  x.role = .layFaithful ∧ x.churchOrOratory ∧
    (x.necessityRequiresLayPreachingInTheseCircumstances ∨
      x.usefulnessRecommendsLayPreachingInThisParticularCase) ∧
    x.applicableConferencePreachingPrescriptsObserved ∧
    ¬ x.proposedPreachingIsHomily

/-- Ecclesiae de mysterio (1997), art. 2 nn.3-4, supplementary
requirements on exceptional admission; instrument applicability supplied. -/
def LayAdmissionConditionsByEcclesiaeDeMysterio (x : PreachingCase) : Prop :=
  x.ecclesiaeDeMysterioAppliesToThisLayAdmission →
    x.relevantConferencePreachingPrescriptsReceivedApostolicSeeRecognitio ∧
    (x.admissionSuppliesForSacredMinisters ∨
      x.admissionForParticularReasonForeseenByUniversalOrConferenceLaw) ∧
    ¬ x.admissionTreatedAsOrdinaryPractice

def LayAdmissionConditionsByRedemptionisSacramentum (x : PreachingCase) : Prop :=
  x.redemptionisSacramentumAppliesToThisLayAdmission →
    ¬ x.proposedLayPreachingWithinMass ∧ x.shortageOfSacredMinistersInThisPlaceRequiresSupply ∧
    ¬ x.admissionTreatedAsOrdinaryPractice ∧ x.localOrdinaryGrantsLayAdmissionForThisAct

def LayPreachingAdmissionByCanon766 (x : PreachingCase) : Prop :=
  LayPreachingException x ∧ x.actualLayPreachingAdmissionGrantedByCompetentAuthority ∧
    (ReligiousPreachingLicenseScopeByCanon765 x → EffectiveReligiousPreachingLicenseByCanon765 x) ∧
    LayAdmissionConditionsByEcclesiaeDeMysterio x ∧ LayAdmissionConditionsByRedemptionisSacramentum x

theorem canon766_lay_admission_does_not_include_reserved_homily
    (x : PreachingCase) (admission : LayPreachingAdmissionByCanon766 x) :
    ¬ x.proposedPreachingIsHomily := admission.1.2.2.2.2

theorem canon766_ecclesiae_de_mysterio_admission_requirements
    (x : PreachingCase) (admission : LayPreachingAdmissionByCanon766 x)
    (applicable : x.ecclesiaeDeMysterioAppliesToThisLayAdmission) :
    x.relevantConferencePreachingPrescriptsReceivedApostolicSeeRecognitio ∧
    (x.admissionSuppliesForSacredMinisters ∨
      x.admissionForParticularReasonForeseenByUniversalOrConferenceLaw) ∧
    ¬ x.admissionTreatedAsOrdinaryPractice := admission.2.2.2.1 applicable

theorem canon766_redemptionis_sacramentum_admission_requirements
    (x : PreachingCase) (admission : LayPreachingAdmissionByCanon766 x)
    (applicable : x.redemptionisSacramentumAppliesToThisLayAdmission) :
    ¬ x.proposedLayPreachingWithinMass ∧ x.shortageOfSacredMinistersInThisPlaceRequiresSupply ∧
    ¬ x.admissionTreatedAsOrdinaryPractice ∧ x.localOrdinaryGrantsLayAdmissionForThisAct :=
  admission.2.2.2.2 applicable

def MayPreachInChurch (x : PreachingCase) : Prop :=
  BishopPreachingRight x ∨
    (x.churchOrOratory ∧ ExerciseGeneralPreachingFacultyByCanon764 x) ∨ LayPreachingAdmissionByCanon766 x

theorem canon764_general_faculty_lawful_exercise_preserves_ordinary_and_particular_law
    (x : PreachingCase) (h : ExerciseGeneralPreachingFacultyByCanon764 x) :
    ¬ x.competentOrdinaryWithdrewGeneralPreachingFaculty ∧
    ¬ x.competentOrdinaryRestrictedFacultyForThisCase ∧
    (x.particularLawRequiresExpressPreachingPermissionInThisCase → x.expressPreachingPermissionUnderParticularLaw) :=
  ⟨h.1.2, h.2.1, h.2.2.2.1⟩

theorem canon764_exercise_requires_at_least_presumed_rector_consent_when_applicable
    (x : PreachingCase) (h : ExerciseGeneralPreachingFacultyByCanon764 x)
    (applicable : RectorConsentAppliesByCanon764 x) : x.rectorConsent ∨ x.presumedConsent :=
  h.2.2.1 applicable

theorem canon764_preserves_canon765_religious_superior_license
    (x : PreachingCase) (h : ExerciseGeneralPreachingFacultyByCanon764 x)
    (scope : ReligiousPreachingLicenseScopeByCanon765 x) : EffectiveReligiousPreachingLicenseByCanon765 x :=
  h.2.2.2.2 scope

theorem bishop_preaching_right_establishes_local_church_preaching_route
    (x : PreachingCase) (h : BishopPreachingRight x) : MayPreachInChurch x := Or.inl h

theorem canon763_express_local_bishop_refusal_blocks_bishops_preaching_route
    (x : PreachingCase) (role : x.role = .bishop) (refusal : BishopPreachingRefusalByCanon763 x) :
    ¬ MayPreachInChurch x := by
  intro h
  rcases h with bishop | general | lay
  · exact bishop.2.2 refusal
  · rcases general.2.1.1 with presbyter | deacon
    · rw [role] at presbyter; contradiction
    · rw [role] at deacon; contradiction
  · have layRole := lay.1.1
    rw [role] at layRole
    contradiction

def MayPreachInReligiousChurch (x : PreachingCase) : Prop :=
  ReligiousPreachingLicenseScopeByCanon765 x ∧ EffectiveReligiousPreachingLicenseByCanon765 x

theorem lay_preaching_exception_is_not_general_clerical_faculty
    (x : PreachingCase) (h : LayPreachingException x) :
    x.role = .layFaithful ∧
      (x.necessityRequiresLayPreachingInTheseCircumstances ∨
       x.usefulnessRecommendsLayPreachingInThisParticularCase) := ⟨h.1,h.2.2.1⟩

theorem religious_preaching_requires_superior_license
    (x : PreachingCase) (h : MayPreachInReligiousChurch x)
    (noChaplainException : ¬ ChaplainOfficePreachingExceptionByCanon765 x) :
    ValidReligiousPreachingLicenseByCanon765 x :=
  h.2.elim id (fun exception => False.elim (noChaplainException exception))

theorem canon765_strict_reading_requires_competent_superior_license
    (x : PreachingCase) (rule : ReligiousPreachingStrictLicenseReadingByCanon765 x)
    (scope : ReligiousPreachingLicenseScopeByCanon765 x) :
    x.religiousSuperiorLicense ∧ x.licensingSuperiorCompetentUnderInstituteConstitutions := rule scope

theorem no_church_faculty_from_unlicensed_nonbishop
    (x : PreachingCase) (nonBishop : ¬ x.bishop)
    (noGeneral : ¬ GeneralPreachingFaculty x) (noLayAdmission : ¬ LayPreachingAdmissionByCanon766 x) :
    ¬ MayPreachInChurch x := by
  rintro (bishop | ⟨_, exercise⟩ | lay)
  · exact nonBishop bishop.2.1
  · exact noGeneral exercise.1
  · exact noLayAdmission lay

structure MissionarySendingCase where
  nativeToMissionTerritory : Bool
  secularCleric : Prop
  memberOfInstituteOfConsecratedLife : Prop
  memberOfSocietyOfApostolicLife : Prop
  otherLayChristianFaithful : Prop
  sentByCompetentEcclesiasticalAuthority : Prop
  sentToCarryOutMissionaryWork : Prop

def MissionaryCandidateClassByCanon784 (x : MissionarySendingCase) : Prop :=
  x.secularCleric ∨ x.memberOfInstituteOfConsecratedLife ∨
    x.memberOfSocietyOfApostolicLife ∨ x.otherLayChristianFaithful

def ProperlySentMissionary (x : MissionarySendingCase) : Prop :=
  x.sentByCompetentEcclesiasticalAuthority ∧ x.sentToCarryOutMissionaryWork

theorem canon784_candidate_class_independent_of_native_origin
    (x : MissionarySendingCase) (origin : Bool) :
    MissionaryCandidateClassByCanon784 { x with nativeToMissionTerritory := origin } ↔
      MissionaryCandidateClassByCanon784 x := Iff.rfl

structure MissionImplantationCase where
  peopleOrGroup : Type
  churchNotInitiallyRootedAmong : peopleOrGroup → Prop
  implantationByChurchIsMissionaryAim : peopleOrGroup → Prop
  youngChurchEquippedWithOwnResources : peopleOrGroup → Prop
  youngChurchEquippedWithSufficientMeans : peopleOrGroup → Prop
  youngChurchAbleToEvangelizeByItself : peopleOrGroup → Prop
  churchUsesSendingGospelHeraldsAsPrincipalMeansUntilEstablished : peopleOrGroup → Prop

def YoungChurchEstablishmentEndpoint (x : MissionImplantationCase) (group : x.peopleOrGroup) : Prop :=
  x.youngChurchEquippedWithOwnResources group ∧ x.youngChurchEquippedWithSufficientMeans group ∧
    x.youngChurchAbleToEvangelizeByItself group

def MissionaryActionImplantsChurch (x : MissionImplantationCase) : Prop :=
  ∀ group, x.churchNotInitiallyRootedAmong group →
    x.implantationByChurchIsMissionaryAim group ∧
    (¬ YoungChurchEstablishmentEndpoint x group →
      x.churchUsesSendingGospelHeraldsAsPrincipalMeansUntilEstablished group)

structure CatechumenateAdmissionCase where
  manifestedWillToEmbraceFaithInChrist : Prop
  precatechumenatePeriodCompleted : Prop
  boundToAdmitThroughLiturgicalCeremony : Prop
  actuallyAdmittedToCatechumenate : Prop
  admissionThroughLiturgicalCeremony : Prop
  nameToBeWrittenInDesignatedBook : Prop

def AdmissionToCatechumenate (x : CatechumenateAdmissionCase) : Prop :=
  x.manifestedWillToEmbraceFaithInChrist ∧ x.precatechumenatePeriodCompleted

def CatechumenateAdmissionProcedureByCanon788p1 (x : CatechumenateAdmissionCase) : Prop :=
  (AdmissionToCatechumenate x → x.boundToAdmitThroughLiturgicalCeremony) ∧
  (x.actuallyAdmittedToCatechumenate →
    AdmissionToCatechumenate x ∧ x.admissionThroughLiturgicalCeremony ∧ x.nameToBeWrittenInDesignatedBook)

theorem canon788p1_manifested_intent_and_completed_stage_trigger_admission_duty
    (x : CatechumenateAdmissionCase) (rule : CatechumenateAdmissionProcedureByCanon788p1 x)
    (intent : x.manifestedWillToEmbraceFaithInChrist) (completed : x.precatechumenatePeriodCompleted) :
    x.boundToAdmitThroughLiturgicalCeremony := rule.1 ⟨intent, completed⟩

theorem canon788p1_actual_admission_entails_ceremony_and_register_duty
    (x : CatechumenateAdmissionCase) (rule : CatechumenateAdmissionProcedureByCanon788p1 x)
    (admitted : x.actuallyAdmittedToCatechumenate) :
    AdmissionToCatechumenate x ∧ x.admissionThroughLiturgicalCeremony ∧ x.nameToBeWrittenInDesignatedBook :=
  rule.2 admitted

theorem missionary_status_requires_competent_sending
    (x : MissionarySendingCase) (h : ProperlySentMissionary x) :
    x.sentByCompetentEcclesiasticalAuthority ∧ x.sentToCarryOutMissionaryWork := h

theorem catechumenate_entry_requires_manifested_intent
    (x : CatechumenateAdmissionCase) (h : AdmissionToCatechumenate x) :
    x.manifestedWillToEmbraceFaithInChrist := h.1

theorem no_admission_before_precatechumenate
    (x : CatechumenateAdmissionCase) (incomplete : ¬ x.precatechumenatePeriodCompleted) :
    ¬ AdmissionToCatechumenate x := fun h => incomplete h.2

theorem mission_action_requires_unrooted_context_and_planting
    (x : MissionImplantationCase) (rule : MissionaryActionImplantsChurch x) (group : x.peopleOrGroup)
    (unrooted : x.churchNotInitiallyRootedAmong group) :
    x.implantationByChurchIsMissionaryAim group := (rule group unrooted).1

theorem canon786_gospel_heralds_principal_until_young_church_self_evangelizes
    (x : MissionImplantationCase) (rule : MissionaryActionImplantsChurch x) (group : x.peopleOrGroup)
    (unrooted : x.churchNotInitiallyRootedAmong group) (incomplete : ¬ YoungChurchEstablishmentEndpoint x group) :
    x.churchUsesSendingGospelHeraldsAsPrincipalMeansUntilEstablished group :=
  (rule group unrooted).2 incomplete


structure UniversalEvangelizationAssignment where
  romanPontiffPrincipallyEntrustedWithProclaimingGospelForUniversalChurch : Prop
  episcopalCollegePrincipallyEntrustedWithProclaimingGospelForUniversalChurch : Prop

def UniversalEvangelizationOffice (x : UniversalEvangelizationAssignment) : Prop :=
  x.romanPontiffPrincipallyEntrustedWithProclaimingGospelForUniversalChurch ∧
    x.episcopalCollegePrincipallyEntrustedWithProclaimingGospelForUniversalChurch

structure ParticularEvangelizationCase where
  bishop : Type
  particularChurch : Type
  churchEntrustedToBishop : bishop → particularChurch → Prop
  bishopChargedWithGospelOfficeForChurch : bishop → particularChurch → Prop
  bishopModeratorOfEntireWordMinistryForChurch : bishop → particularChurch → Prop
  jointlyExercisingGospelOfficeForChurches : List bishop → List particularChurch → Prop
  jointExerciseAccordingToNormOfLaw : List bishop → List particularChurch → Prop

def ParticularEvangelizationOffice (x : ParticularEvangelizationCase) : Prop :=
  ∀ bishop church, x.churchEntrustedToBishop bishop church →
    x.bishopChargedWithGospelOfficeForChurch bishop church ∧
    x.bishopModeratorOfEntireWordMinistryForChurch bishop church

def JointEvangelizationScopeByCanon756p2 (x : ParticularEvangelizationCase)
    (bishops : List x.bishop) (churches : List x.particularChurch) : Prop :=
  2 ≤ bishops.length ∧ bishops.Nodup ∧ 2 ≤ churches.length ∧ churches.Nodup ∧
    x.jointExerciseAccordingToNormOfLaw bishops churches

def JointEvangelizationByCanon756p2 (x : ParticularEvangelizationCase) : Prop :=
  ∀ bishops churches, x.jointlyExercisingGospelOfficeForChurches bishops churches →
    JointEvangelizationScopeByCanon756p2 x bishops churches

structure OrdainedWordMinistryCase where
  role : TeachingOffice
  presbyterCoworkerOfBishops : Prop
  presbyterChargedToAnnounceGospelOfGod : Prop
  parishPastor : Prop
  otherPersonEntrustedWithCareOfSouls : Prop
  people : Type
  peopleEntrustedToThisPresbyter : people → Prop
  presbyterEspeciallyBoundToAnnounceGospelTo : people → Prop
  deaconChargedToServePeopleOfGodInMinistryOfWord : Prop
  deaconActuallyServesUnderThisMinistry : Prop
  deaconServingInCommunionWithBishop : Prop
  deaconServingInCommunionWithBishopsPresbyterium : Prop

def PresbyterEvangelizationOffice (x : OrdainedWordMinistryCase) : Prop :=
  x.role = .presbyter → x.presbyterCoworkerOfBishops ∧ x.presbyterChargedToAnnounceGospelOfGod

def SpecialPresbyterEvangelizationDutyByCanon757 (x : OrdainedWordMinistryCase) : Prop :=
  x.role = .presbyter → (x.parishPastor ∨ x.otherPersonEntrustedWithCareOfSouls) →
    ∀ people, x.peopleEntrustedToThisPresbyter people → x.presbyterEspeciallyBoundToAnnounceGospelTo people

def DeaconWordMinistryByCanon757 (x : OrdainedWordMinistryCase) : Prop :=
  x.role = .deacon → x.deaconChargedToServePeopleOfGodInMinistryOfWord ∧
    (x.deaconActuallyServesUnderThisMinistry →
      x.deaconServingInCommunionWithBishop ∧ x.deaconServingInCommunionWithBishopsPresbyterium)

structure ConsecratedEvangelizationCase where
  memberOfInstituteOfConsecratedLife : Prop
  personallyConsecratedToGod : Prop
  specialGospelWitnessByVirtueOfOwnConsecration : Prop
  bishop : Type
  bishopAppropriatelyCallsOnThisMemberToHelpProclaimGospel : bishop → Prop
  actuallyEnlistsThisMemberToHelpProclaimGospel : bishop → Prop
  thisEnlistmentAppropriateToMemberAndMinistry : bishop → Prop
  bishopChargedToCallOnMembersOfInstitutesAsAppropriate : bishop → Prop

def ConsecratedEvangelicalWitness (x : ConsecratedEvangelizationCase) : Prop :=
  x.memberOfInstituteOfConsecratedLife →
    x.personallyConsecratedToGod → x.specialGospelWitnessByVirtueOfOwnConsecration

def ConsecratedAssistanceByCanon758 (x : ConsecratedEvangelizationCase) : Prop :=
  (∀ bishop, x.bishopChargedToCallOnMembersOfInstitutesAsAppropriate bishop) ∧
    (∀ bishop, x.actuallyEnlistsThisMemberToHelpProclaimGospel bishop →
      x.memberOfInstituteOfConsecratedLife ∧ x.thisEnlistmentAppropriateToMemberAndMinistry bishop ∧
      x.bishopAppropriatelyCallsOnThisMemberToHelpProclaimGospel bishop)

structure LayEvangelizationCase where
  layMemberOfChristianFaithful : Prop
  receivedBaptism : Prop
  receivedConfirmation : Prop
  isWitnessOfGospelMessageByWord : Prop
  isWitnessOfGospelMessageByExampleOfChristianLife : Prop
  mayBeCalledToCooperateWithBishopAndPresbytersInMinistryOfWord : Prop
  actuallyCalledUnderCanon759 : Prop
  callForCooperationInMinistryOfWordWithBishop : Prop
  callForCooperationInMinistryOfWordWithPresbyters : Prop

def LayEvangelicalWitness (x : LayEvangelizationCase) : Prop :=
  x.layMemberOfChristianFaithful ∧ x.receivedBaptism ∧ x.receivedConfirmation →
    x.isWitnessOfGospelMessageByWord ∧ x.isWitnessOfGospelMessageByExampleOfChristianLife

def LayWordMinistryCallByCanon759 (x : LayEvangelizationCase) : Prop :=
  (x.layMemberOfChristianFaithful → x.mayBeCalledToCooperateWithBishopAndPresbytersInMinistryOfWord) ∧
    (x.actuallyCalledUnderCanon759 →
      x.layMemberOfChristianFaithful ∧ x.callForCooperationInMinistryOfWordWithBishop ∧
      x.callForCooperationInMinistryOfWordWithPresbyters)

theorem canon756p2_entrusted_bishop_exercises_office_and_moderates_word_ministry
    (x : ParticularEvangelizationCase) (rule : ParticularEvangelizationOffice x)
    (bishop : x.bishop) (church : x.particularChurch) (entrusted : x.churchEntrustedToBishop bishop church) :
    x.bishopChargedWithGospelOfficeForChurch bishop church ∧
    x.bishopModeratorOfEntireWordMinistryForChurch bishop church := rule bishop church entrusted

theorem canon756p2_joint_exercise_requires_several_bishops_churches_and_law
    (x : ParticularEvangelizationCase) (rule : JointEvangelizationByCanon756p2 x)
    (bishops : List x.bishop) (churches : List x.particularChurch)
    (actual : x.jointlyExercisingGospelOfficeForChurches bishops churches) :
    JointEvangelizationScopeByCanon756p2 x bishops churches := rule bishops churches actual

theorem canon756p1_universal_gospel_mission_principally_entrusted_to_both_authorities
    (x : UniversalEvangelizationAssignment) (h : UniversalEvangelizationOffice x) :
    x.romanPontiffPrincipallyEntrustedWithProclaimingGospelForUniversalChurch ∧
      x.episcopalCollegePrincipallyEntrustedWithProclaimingGospelForUniversalChurch := h

theorem canon759_baptism_and_confirmation_ground_lay_word_and_life_witness
    (x : LayEvangelizationCase) (rule : LayEvangelicalWitness x) (lay : x.layMemberOfChristianFaithful)
    (baptism : x.receivedBaptism) (confirmation : x.receivedConfirmation) :
    x.isWitnessOfGospelMessageByWord ∧ x.isWitnessOfGospelMessageByExampleOfChristianLife :=
  rule ⟨lay, baptism, confirmation⟩

theorem canon759_lay_faithful_may_be_called_without_actual_call
    (x : LayEvangelizationCase) (rule : LayWordMinistryCallByCanon759 x) (lay : x.layMemberOfChristianFaithful) :
    x.mayBeCalledToCooperateWithBishopAndPresbytersInMinistryOfWord := rule.1 lay

theorem canon759_actual_call_has_bishop_and_presbyter_cooperation
    (x : LayEvangelizationCase) (rule : LayWordMinistryCallByCanon759 x) (called : x.actuallyCalledUnderCanon759) :
    x.callForCooperationInMinistryOfWordWithBishop ∧ x.callForCooperationInMinistryOfWordWithPresbyters :=
  (rule.2 called).2

theorem presbyter_announces_gospel_in_cooperation_with_bishop
    (x : OrdainedWordMinistryCase) (rule : PresbyterEvangelizationOffice x) (presbyter : x.role = .presbyter) :
    x.presbyterCoworkerOfBishops ∧ x.presbyterChargedToAnnounceGospelOfGod := rule presbyter

theorem canon757_pastor_or_other_care_of_souls_has_special_gospel_duty
    (x : OrdainedWordMinistryCase) (rule : SpecialPresbyterEvangelizationDutyByCanon757 x)
    (presbyter : x.role = .presbyter) (care : x.parishPastor ∨ x.otherPersonEntrustedWithCareOfSouls)
    (people : x.people) (entrusted : x.peopleEntrustedToThisPresbyter people) :
    x.presbyterEspeciallyBoundToAnnounceGospelTo people := rule presbyter care people entrusted

theorem canon757_deacon_word_ministry_in_communion_with_bishop_and_presbyterium
    (x : OrdainedWordMinistryCase) (rule : DeaconWordMinistryByCanon757 x)
    (deacon : x.role = .deacon) (service : x.deaconActuallyServesUnderThisMinistry) :
    x.deaconServingInCommunionWithBishop ∧ x.deaconServingInCommunionWithBishopsPresbyterium :=
  (rule deacon).2 service

theorem consecrated_state_is_a_distinct_evangelical_witness_basis
    (x : ConsecratedEvangelizationCase) (rule : ConsecratedEvangelicalWitness x)
    (member : x.memberOfInstituteOfConsecratedLife) (consecrated : x.personallyConsecratedToGod) :
    x.specialGospelWitnessByVirtueOfOwnConsecration := rule member consecrated

theorem canon758_bishop_enlistment_of_consecrated_member_is_appropriate
    (x : ConsecratedEvangelizationCase) (rule : ConsecratedAssistanceByCanon758 x)
    (bishop : x.bishop) (actual : x.actuallyEnlistsThisMemberToHelpProclaimGospel bishop) :
    x.memberOfInstituteOfConsecratedLife ∧ x.thisEnlistmentAppropriateToMemberAndMinistry bishop ∧
      x.bishopAppropriatelyCallsOnThisMemberToHelpProclaimGospel bishop := rule.2 bishop actual

structure SharedCatechesisCase where
  person : Type
  memberOfChurch : person → Prop
  solicitudeForCatechesisBelongsToMemberAccordingToOwnShare : person → Prop
  membersCatecheticalResponsibilityUnderDirectionOfLegitimateChurchAuthority : person → Prop

def SharedCatechesisResponsibility (x : SharedCatechesisCase) : Prop :=
  ∀ person, x.memberOfChurch person →
    x.solicitudeForCatechesisBelongsToMemberAccordingToOwnShare person ∧
      x.membersCatecheticalResponsibilityUnderDirectionOfLegitimateChurchAuthority person

structure FamilyCatechesisCase where
  person : Type
  child : Type
  parentOfChild : person → child → Prop
  takesPlaceOfParentsForChild : person → child → Prop
  sponsorOfChild : person → child → Prop
  parentHasPrimaryFormationResponsibility : person → child → Prop
  boundToFormInFaithByWord : person → child → Prop
  boundToFormInFaithByExample : person → child → Prop
  boundToFormInChristianLifePracticeByWord : person → child → Prop
  boundToFormInChristianLifePracticeByExample : person → child → Prop

def FamilyCatechesisObligationsByCanon774p2 (x : FamilyCatechesisCase)
    (person : x.person) (child : x.child) : Prop :=
  x.boundToFormInFaithByWord person child ∧ x.boundToFormInFaithByExample person child ∧
    x.boundToFormInChristianLifePracticeByWord person child ∧
    x.boundToFormInChristianLifePracticeByExample person child

def ParentCatechesisResponsibility (x : FamilyCatechesisCase) : Prop :=
  (∀ person child, x.parentOfChild person child →
    x.parentHasPrimaryFormationResponsibility person child) ∧
  (∀ person child, (x.parentOfChild person child ∨ x.takesPlaceOfParentsForChild person child ∨
    x.sponsorOfChild person child) → FamilyCatechesisObligationsByCanon774p2 x person child)

structure DiocesanCatechesisCase where
  diocesanBishop : Prop
  bishopChargedToIssueCatecheticalNorms : Prop
  bishopChargedToProvideSuitableCatechesisInstruments : Prop
  bishopJudgesPreparationOfCatechismOpportune : Prop
  bishopMayPrepareCatechismAsMeansOfProvidingInstruments : Prop
  bishopActuallyPreparesCatechismUnderCanon775p1 : Prop
  bishopChargedToFosterCatecheticalUndertakings : Prop
  bishopChargedToCoordinateCatecheticalUndertakings : Prop
  apostolicPrescript : Type
  prescriptIssuedByApostolicSeeAndAppliesToCatechesis : apostolicPrescript → Prop
  bishopBoundToObservePrescript : apostolicPrescript → Prop

def DiocesanCatecheticalNorms (x : DiocesanCatechesisCase) : Prop :=
  x.diocesanBishop → x.bishopChargedToIssueCatecheticalNorms ∧
    x.bishopChargedToProvideSuitableCatechesisInstruments ∧
    x.bishopChargedToFosterCatecheticalUndertakings ∧
    x.bishopChargedToCoordinateCatecheticalUndertakings ∧
    (∀ prescript, x.prescriptIssuedByApostolicSeeAndAppliesToCatechesis prescript → x.bishopBoundToObservePrescript prescript)

def DiocesanCatechismPreparationByCanon775p1 (x : DiocesanCatechesisCase) : Prop :=
  (x.diocesanBishop ∧ x.bishopJudgesPreparationOfCatechismOpportune →
    x.bishopMayPrepareCatechismAsMeansOfProvidingInstruments) ∧
  (x.bishopActuallyPreparesCatechismUnderCanon775p1 →
    x.diocesanBishop ∧ x.bishopJudgesPreparationOfCatechismOpportune)

structure ConferenceCatechismCaseArchive where
  conferenceOfBishopsForTerritory : Prop
  catechismJudgedUseful : Prop
  catechismPreparedForTerritoryOfConference : Prop
  conferenceChargedToCareForIssuanceOfTerritorialCatechism : Prop
  catechismActuallyIssuedUnderArchiveRoute : Prop
  apostolicSeeApprovalObtainedBeforeThisIssuance : Prop

def ConferenceCatechismProvisionArchive (x : ConferenceCatechismCaseArchive) : Prop :=
  (x.conferenceOfBishopsForTerritory ∧ x.catechismJudgedUseful →
    x.conferenceChargedToCareForIssuanceOfTerritorialCatechism) ∧
  (x.catechismActuallyIssuedUnderArchiveRoute →
    x.conferenceOfBishopsForTerritory ∧ x.catechismJudgedUseful ∧
    x.catechismPreparedForTerritoryOfConference ∧ x.apostolicSeeApprovalObtainedBeforeThisIssuance)

structure ConferenceCatechismCaseRevised2022 where
  conferenceOfBishopsForTerritory : Prop
  catechismJudgedUseful : Prop
  catechismPreparedForTerritoryOfConference : Prop
  conferenceChargedToCareForIssuanceOfTerritorialCatechism : Prop
  catechismActuallyIssuedUnder2022Route : Prop
  apostolicSeeConfirmationObtainedBeforeThisIssuance : Prop

def ConferenceCatechismProvisionRevised2022 (x : ConferenceCatechismCaseRevised2022) : Prop :=
  (x.conferenceOfBishopsForTerritory ∧ x.catechismJudgedUseful →
    x.conferenceChargedToCareForIssuanceOfTerritorialCatechism) ∧
  (x.catechismActuallyIssuedUnder2022Route →
    x.conferenceOfBishopsForTerritory ∧ x.catechismJudgedUseful ∧
    x.catechismPreparedForTerritoryOfConference ∧ x.apostolicSeeConfirmationObtainedBeforeThisIssuance)

structure ConferenceCatecheticalOfficeCase where
  conferenceOfBishops : Prop
  conferenceMayEstablishCatecheticalOffice : Prop
  catecheticalOfficeActuallyEstablishedAtConference : Prop
  diocese : Type
  dioceseWithinConferenceTerritory : diocese → Prop
  establishedOfficeHasPrimaryFunctionToAssistDioceseInCatechesis : diocese → Prop

def ConferenceCatecheticalOfficeProvision (x : ConferenceCatecheticalOfficeCase) : Prop :=
  (x.conferenceOfBishops → x.conferenceMayEstablishCatecheticalOffice) ∧
  (x.catecheticalOfficeActuallyEstablishedAtConference →
    x.conferenceOfBishops ∧ (∀ diocese, x.dioceseWithinConferenceTerritory diocese →
      x.establishedOfficeHasPrimaryFunctionToAssistDioceseInCatechesis diocese))

structure PastoralCatechesisCase where
  isPastorOfChurch : Prop
  isPastorOfSouls : Prop
  hasProperAndGraveDutyToCareForCatechesisOfChristianPeople : Prop
  especiallyChargedAsPastorOfSouls : Prop
  catechesisOfChristianPeopleInScope : Prop
  catechesisUsesDoctrinalInstruction : Prop
  catechesisUsesExperienceOfChristianLife : Prop
  catechesisAimsForFaithOfFaithfulToBecomeLiving : Prop
  catechesisAimsForFaithOfFaithfulToBecomeExplicit : Prop
  catechesisAimsForFaithOfFaithfulToBecomeActive : Prop

def PastoralCatechesisDuty (x : PastoralCatechesisCase) : Prop :=
  (x.isPastorOfChurch ∨ x.isPastorOfSouls) →
    x.hasProperAndGraveDutyToCareForCatechesisOfChristianPeople ∧
    (x.isPastorOfSouls → x.especiallyChargedAsPastorOfSouls)

def CatechesisMethodsAndGoalByCanon773 (x : PastoralCatechesisCase) : Prop :=
  x.catechesisOfChristianPeopleInScope →
    x.catechesisUsesDoctrinalInstruction ∧ x.catechesisUsesExperienceOfChristianLife ∧
    x.catechesisAimsForFaithOfFaithfulToBecomeLiving ∧
    x.catechesisAimsForFaithOfFaithfulToBecomeExplicit ∧
    x.catechesisAimsForFaithOfFaithfulToBecomeActive

theorem canon773_catechesis_is_proper_grave_duty_of_pastors
    (x : PastoralCatechesisCase) (rule : PastoralCatechesisDuty x)
    (pastor : x.isPastorOfChurch ∨ x.isPastorOfSouls) :
    x.hasProperAndGraveDutyToCareForCatechesisOfChristianPeople := (rule pastor).1

theorem canon773_catechesis_uses_both_methods_for_living_explicit_active_faith
    (x : PastoralCatechesisCase) (rule : CatechesisMethodsAndGoalByCanon773 x)
    (scope : x.catechesisOfChristianPeopleInScope) :
    x.catechesisUsesDoctrinalInstruction ∧ x.catechesisUsesExperienceOfChristianLife ∧
    x.catechesisAimsForFaithOfFaithfulToBecomeLiving ∧ x.catechesisAimsForFaithOfFaithfulToBecomeExplicit ∧
    x.catechesisAimsForFaithOfFaithfulToBecomeActive := rule scope

theorem catechesis_is_shared_but_remains_under_legitimate_authority
    (x : SharedCatechesisCase) (rule : SharedCatechesisResponsibility x)
    (person : x.person) (member : x.memberOfChurch person) :
    x.solicitudeForCatechesisBelongsToMemberAccordingToOwnShare person ∧
      x.membersCatecheticalResponsibilityUnderDirectionOfLegitimateChurchAuthority person := rule person member

theorem parents_are_primary_catechesis_agents_for_children_in_care
    (x : FamilyCatechesisCase) (rule : ParentCatechesisResponsibility x)
    (person : x.person) (child : x.child) (parent : x.parentOfChild person child) :
    x.parentHasPrimaryFormationResponsibility person child ∧ FamilyCatechesisObligationsByCanon774p2 x person child :=
  ⟨rule.1 person child parent, rule.2 person child (Or.inl parent)⟩

theorem canon774p2_substitutes_and_sponsors_have_equal_formation_duties
    (x : FamilyCatechesisCase) (rule : ParentCatechesisResponsibility x)
    (person : x.person) (child : x.child)
    (other : x.takesPlaceOfParentsForChild person child ∨ x.sponsorOfChild person child) :
    FamilyCatechesisObligationsByCanon774p2 x person child := rule.2 person child (Or.inr other)

theorem diocesan_bishop_issues_catechesis_norms
    (x : DiocesanCatechesisCase) (rule : DiocesanCatecheticalNorms x) (bishop : x.diocesanBishop) :
    x.bishopChargedToIssueCatecheticalNorms ∧ x.bishopChargedToProvideSuitableCatechesisInstruments ∧
      x.bishopChargedToFosterCatecheticalUndertakings ∧ x.bishopChargedToCoordinateCatecheticalUndertakings :=
  let h := rule bishop
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem canon775p1_diocesan_bishop_observes_applicable_apostolic_prescripts
    (x : DiocesanCatechesisCase) (rule : DiocesanCatecheticalNorms x) (bishop : x.diocesanBishop)
    (prescript : x.apostolicPrescript) (applicable : x.prescriptIssuedByApostolicSeeAndAppliesToCatechesis prescript) :
    x.bishopBoundToObservePrescript prescript := (rule bishop).2.2.2.2 prescript applicable

theorem canon775p1_catechism_preparation_is_opportune_option
    (x : DiocesanCatechesisCase) (rule : DiocesanCatechismPreparationByCanon775p1 x)
    (bishop : x.diocesanBishop) (opportune : x.bishopJudgesPreparationOfCatechismOpportune) :
    x.bishopMayPrepareCatechismAsMeansOfProvidingInstruments := rule.1 ⟨bishop, opportune⟩

theorem archived_conference_catechism_requires_prior_approval
    (x : ConferenceCatechismCaseArchive) (rule : ConferenceCatechismProvisionArchive x)
    (issued : x.catechismActuallyIssuedUnderArchiveRoute) :
    x.catechismPreparedForTerritoryOfConference ∧ x.apostolicSeeApprovalObtainedBeforeThisIssuance :=
  (rule.2 issued).2.2

theorem canon775p2_archive_conference_cares_for_territorial_catechism_when_useful
    (x : ConferenceCatechismCaseArchive) (rule : ConferenceCatechismProvisionArchive x)
    (conference : x.conferenceOfBishopsForTerritory) (useful : x.catechismJudgedUseful) :
    x.conferenceChargedToCareForIssuanceOfTerritorialCatechism := rule.1 ⟨conference,useful⟩

theorem revised_conference_catechism_requires_prior_confirmation
    (x : ConferenceCatechismCaseRevised2022) (rule : ConferenceCatechismProvisionRevised2022 x)
    (issued : x.catechismActuallyIssuedUnder2022Route) :
    x.catechismPreparedForTerritoryOfConference ∧ x.apostolicSeeConfirmationObtainedBeforeThisIssuance :=
  (rule.2 issued).2.2

theorem canon775p2_2022_conference_cares_for_territorial_catechism_when_useful
    (x : ConferenceCatechismCaseRevised2022) (rule : ConferenceCatechismProvisionRevised2022 x)
    (conference : x.conferenceOfBishopsForTerritory) (useful : x.catechismJudgedUseful) :
    x.conferenceChargedToCareForIssuanceOfTerritorialCatechism := rule.1 ⟨conference,useful⟩

theorem conference_catechetical_office_is_a_distinct_provision
    (x : ConferenceCatecheticalOfficeCase) (rule : ConferenceCatecheticalOfficeProvision x)
    (conference : x.conferenceOfBishops) : x.conferenceMayEstablishCatecheticalOffice := rule.1 conference

theorem canon775p3_established_office_primarily_assists_individual_dioceses
    (x : ConferenceCatecheticalOfficeCase) (rule : ConferenceCatecheticalOfficeProvision x)
    (established : x.catecheticalOfficeActuallyEstablishedAtConference)
    (diocese : x.diocese) (withinTerritory : x.dioceseWithinConferenceTerritory diocese) :
    x.establishedOfficeHasPrimaryFunctionToAssistDioceseInCatechesis diocese :=
  (rule.2 established).2 diocese withinTerritory

structure CatechistPreparationCase where
  localOrdinary : Prop
  catechist : Type
  catechistUnderOrdinaryCare : catechist → Prop
  ordinaryChargedToEnsureDuePreparationForFunction : catechist → Prop
  ordinaryChargedToEnsureContinuingFormationProvided : catechist → Prop
  ordinaryChargedToEnsureAppropriateKnowledgeOfChurchDoctrine : catechist → Prop
  ordinaryChargedToEnsureTheoreticalLearningOfPedagogicalMethods : catechist → Prop
  ordinaryChargedToEnsurePracticalLearningOfPedagogicalMethods : catechist → Prop

def CatechistPreparationByCanon780 (x : CatechistPreparationCase) : Prop :=
  x.localOrdinary → ∀ catechist, x.catechistUnderOrdinaryCare catechist →
    x.ordinaryChargedToEnsureDuePreparationForFunction catechist ∧
    x.ordinaryChargedToEnsureContinuingFormationProvided catechist ∧
    x.ordinaryChargedToEnsureAppropriateKnowledgeOfChurchDoctrine catechist ∧
    x.ordinaryChargedToEnsureTheoreticalLearningOfPedagogicalMethods catechist ∧
    x.ordinaryChargedToEnsurePracticalLearningOfPedagogicalMethods catechist

theorem canon780_local_ordinary_ensures_continuing_doctrinal_and_pedagogical_formation
    (x : CatechistPreparationCase) (rule : CatechistPreparationByCanon780 x)
    (ordinary : x.localOrdinary) (catechist : x.catechist) (scope : x.catechistUnderOrdinaryCare catechist) :
    x.ordinaryChargedToEnsureDuePreparationForFunction catechist ∧
    x.ordinaryChargedToEnsureContinuingFormationProvided catechist ∧
    x.ordinaryChargedToEnsureAppropriateKnowledgeOfChurchDoctrine catechist ∧
    x.ordinaryChargedToEnsureTheoreticalLearningOfPedagogicalMethods catechist ∧
    x.ordinaryChargedToEnsurePracticalLearningOfPedagogicalMethods catechist :=
  rule ordinary catechist scope

structure CatecheticalMethodCase where
  catecheticalInstructionInScope : Prop
  aid : Type
  helpForCatechesis : aid → Prop
  didacticAid : aid → Prop
  socialCommunicationInstrument : aid → Prop
  seemsMoreEffectiveForInstruction : aid → Prop
  boundToUseAid : aid → Prop
  faithful : Type
  receivesInstruction : faithful → Prop
  boundToAdaptToCharacter : faithful → Prop
  boundToAdaptToCapabilities : faithful → Prop
  boundToAdaptToAge : faithful → Prop
  boundToAdaptToLifeConditions : faithful → Prop
  instructionAimsToEnableFullerLearningOfCatholicDoctrine : faithful → Prop
  instructionAimsToEnableMoreSuitablePracticeOfDoctrine : faithful → Prop

def CatecheticalInstructionMethodsByCanon779 (x : CatecheticalMethodCase) : Prop :=
  x.catecheticalInstructionInScope →
    (∀ aid, (x.helpForCatechesis aid ∨ x.didacticAid aid ∨ x.socialCommunicationInstrument aid) →
      x.seemsMoreEffectiveForInstruction aid → x.boundToUseAid aid) ∧
    (∀ faithful, x.receivesInstruction faithful →
      x.boundToAdaptToCharacter faithful ∧ x.boundToAdaptToCapabilities faithful ∧
      x.boundToAdaptToAge faithful ∧ x.boundToAdaptToLifeConditions faithful ∧
      x.instructionAimsToEnableFullerLearningOfCatholicDoctrine faithful ∧
      x.instructionAimsToEnableMoreSuitablePracticeOfDoctrine faithful)

theorem canon779_each_apparently_more_effective_aid_is_to_be_used
    (x : CatecheticalMethodCase) (rule : CatecheticalInstructionMethodsByCanon779 x)
    (scope : x.catecheticalInstructionInScope) (aid : x.aid)
    (kind : x.helpForCatechesis aid ∨ x.didacticAid aid ∨ x.socialCommunicationInstrument aid)
    (effective : x.seemsMoreEffectiveForInstruction aid) : x.boundToUseAid aid :=
  (rule scope).1 aid kind effective

theorem canon779_instruction_adapts_to_each_faithful_and_aims_at_learning_and_practice
    (x : CatecheticalMethodCase) (rule : CatecheticalInstructionMethodsByCanon779 x)
    (scope : x.catecheticalInstructionInScope) (faithful : x.faithful)
    (receives : x.receivesInstruction faithful) :
    x.boundToAdaptToCharacter faithful ∧ x.boundToAdaptToCapabilities faithful ∧
      x.boundToAdaptToAge faithful ∧ x.boundToAdaptToLifeConditions faithful ∧
      x.instructionAimsToEnableFullerLearningOfCatholicDoctrine faithful ∧
      x.instructionAimsToEnableMoreSuitablePracticeOfDoctrine faithful :=
  (rule scope).2 faithful receives

inductive HomilyMinisterOrder where
  | bishop | presbyter | deacon | nonOrdained
  deriving DecidableEq

inductive MassHomilyMinisterRoute where
  | celebrant | entrustedConcelebrant | entrustedDeacon | attendingBishopOrPresbyter
  deriving DecidableEq

structure HomilyPerformance where
  liturgicalHomily : Prop
  homilyPartOfLiturgy : Prop
  homilyPreeminentAmongPreachingForms : Prop
  homiliesThroughLiturgicalYearGroundedInSacredText : Prop
  mysteriesOfFaithExplainedThroughLiturgicalYearInHomilies : Prop
  normsOfChristianLifeExplainedThroughLiturgicalYearInHomilies : Prop
  ministerOrder : HomilyMinisterOrder
  withinEucharisticCelebration : Prop
  celebratedOnSunday : Prop
  celebratedOnHolyDayOfObligation : Prop
  massCelebratedWithCongregation : Prop
  graveCauseForOmittingHomily : Prop
  homilyRequiredToBeGiven : Prop
  massCelebratedDuringWeek : Prop
  sufficientCongregation : Prop
  duringAdvent : Prop
  duringLent : Prop
  occasionOfFeastDay : Prop
  occasionOfSorrowfulEvent : Prop
  homilyStronglyRecommended : Prop
  homilyEspeciallyRecommendedForOccasion : Prop
  authentic1987InterpretationAppliesToThisDispensation : Prop
  diocesanBishopCompetentToDispenseFromHomilyReservation : Prop
  ecclesiaeDeMysterioAppliesToThisHomily : Prop
  applicableLawOrLiturgicalNormPermitsNonOrdainedHomilyOutsideEucharist : Prop
  conditionsOfSuchNonEucharisticLawOrNormObserved : Prop
  ministerDismissedFromClericalStateOrLeftSacredMinistry : Prop
  redemptionisSacramentumAppliesToThisHomily : Prop
  massDeliveryRoute : MassHomilyMinisterRoute
  ministerIsPriestCelebratingMass : Prop
  ministerIsConcelebratingPriestEntrustedByCelebrant : Prop
  deaconEntrustedByCelebrantOnOccasionAccordingToCircumstances : Prop
  particularCaseAndJustCauseForAttendingMinisterToGiveHomily : Prop
  attendingMinisterCannotConcelebrate : Prop
  priorNormOrCustomAllowsLayMassHomily : Prop

def HomilyPriestlyOrDiaconalOrder (h : HomilyPerformance) : Prop :=
  h.ministerOrder = .bishop ∨ h.ministerOrder = .presbyter ∨ h.ministerOrder = .deacon

/-- Ecclesiae de mysterio art. 3 n. 4 allows a distinct route outside
Eucharistic celebration under applicable law/liturgical norms, when their
conditions are observed. This is not a diocesan dispensation. -/
def NonEucharisticNonOrdainedHomilyByEcclesiaeDeMysterio (h : HomilyPerformance) : Prop :=
  h.ecclesiaeDeMysterioAppliesToThisHomily ∧ ¬ h.withinEucharisticCelebration ∧
    h.ministerOrder = .nonOrdained ∧
    h.applicableLawOrLiturgicalNormPermitsNonOrdainedHomilyOutsideEucharist ∧
    h.conditionsOfSuchNonEucharisticLawOrNormObserved

def HomilyMinisterQualified (h : HomilyPerformance) : Prop :=
  HomilyPriestlyOrDiaconalOrder h ∧
    (h.ecclesiaeDeMysterioAppliesToThisHomily → ¬ h.ministerDismissedFromClericalStateOrLeftSacredMinistry)

def HomilyReservationByCanon767p1 (h : HomilyPerformance) : Prop :=
  h.liturgicalHomily → h.homilyPartOfLiturgy ∧
    (HomilyMinisterQualified h ∨ NonEucharisticNonOrdainedHomilyByEcclesiaeDeMysterio h)

def HomilyContentByCanon767p1 (h : HomilyPerformance) : Prop :=
  h.homilyPreeminentAmongPreachingForms ∧ h.homiliesThroughLiturgicalYearGroundedInSacredText ∧
    h.mysteriesOfFaithExplainedThroughLiturgicalYearInHomilies ∧
    h.normsOfChristianLifeExplainedThroughLiturgicalYearInHomilies

def HomilyDispensationBy1987Interpretation (h : HomilyPerformance) : Prop :=
  h.authentic1987InterpretationAppliesToThisDispensation →
    ¬ h.diocesanBishopCompetentToDispenseFromHomilyReservation

theorem canon767p1_diocesan_bishop_cannot_dispense_homily_reservation
    (h : HomilyPerformance) (rule : HomilyDispensationBy1987Interpretation h)
    (applies : h.authentic1987InterpretationAppliesToThisDispensation) :
    ¬ h.diocesanBishopCompetentToDispenseFromHomilyReservation := rule applies

/-- Redemptionis Sacramentum nn.64-66: ordinary celebrant; delegated
concelebrant or occasional entrusted deacon; exceptional attending
bishop/priest unable to concelebrate, in a particular case for just cause.
No lay Mass homily by prior norm or custom. -/
def MassHomilyMinisterRouteByRedemptionisSacramentum (h : HomilyPerformance) : Prop :=
  match h.massDeliveryRoute with
  | .celebrant =>
    (h.ministerOrder = .bishop ∨ h.ministerOrder = .presbyter) ∧ h.ministerIsPriestCelebratingMass
  | .entrustedConcelebrant =>
    (h.ministerOrder = .bishop ∨ h.ministerOrder = .presbyter) ∧ h.ministerIsConcelebratingPriestEntrustedByCelebrant
  | .entrustedDeacon =>
    h.ministerOrder = .deacon ∧ h.deaconEntrustedByCelebrantOnOccasionAccordingToCircumstances
  | .attendingBishopOrPresbyter =>
    (h.ministerOrder = .bishop ∨ h.ministerOrder = .presbyter) ∧
    h.particularCaseAndJustCauseForAttendingMinisterToGiveHomily ∧ h.attendingMinisterCannotConcelebrate

def MassHomilyByRedemptionisSacramentum (h : HomilyPerformance) : Prop :=
  h.redemptionisSacramentumAppliesToThisHomily →
    h.liturgicalHomily → h.withinEucharisticCelebration →
      MassHomilyMinisterRouteByRedemptionisSacramentum h ∧ h.ministerOrder ≠ .nonOrdained

theorem canon767p1_eucharistic_homily_requires_qualified_ordained_minister
    (h : HomilyPerformance) (rule : HomilyReservationByCanon767p1 h)
    (actual : h.liturgicalHomily) (mass : h.withinEucharisticCelebration) :
    HomilyMinisterQualified h := by
  rcases (rule actual).2 with qualified | external
  · exact qualified
  · exact False.elim (external.2.1 mass)

theorem canon767p1_homily_contents_cover_faith_and_life_from_sacred_text_over_year
    (h : HomilyPerformance) (rule : HomilyContentByCanon767p1 h) :
    h.homiliesThroughLiturgicalYearGroundedInSacredText ∧
    h.mysteriesOfFaithExplainedThroughLiturgicalYearInHomilies ∧
    h.normsOfChristianLifeExplainedThroughLiturgicalYearInHomilies := rule.2

theorem canon767p1_redemptionis_sacramentum_mass_homily_excludes_lay_custom
    (h : HomilyPerformance) (rule : MassHomilyByRedemptionisSacramentum h)
    (applicable : h.redemptionisSacramentumAppliesToThisHomily)
    (actual : h.liturgicalHomily) (mass : h.withinEucharisticCelebration) :
    h.ministerOrder ≠ .nonOrdained := (rule applicable actual mass).2

def HomilyRequiredDayScopeByCanon767p2 (h : HomilyPerformance) : Prop :=
  h.withinEucharisticCelebration ∧ (h.celebratedOnSunday ∨ h.celebratedOnHolyDayOfObligation) ∧
    h.massCelebratedWithCongregation

def RequiredHomily (h : HomilyPerformance) : Prop :=
  HomilyRequiredDayScopeByCanon767p2 h →
    (¬ h.graveCauseForOmittingHomily → h.homilyRequiredToBeGiven) ∧
    (¬ h.liturgicalHomily → h.graveCauseForOmittingHomily)

def AllRequiredDaysHomilyByCanon767p2 (Mass : Type) (homilies : Mass → HomilyPerformance) : Prop :=
  ∀ mass, RequiredHomily (homilies mass)

theorem canon767p2_sunday_or_obligation_day_mass_requires_homily
    (h : HomilyPerformance) (rule : RequiredHomily h)
    (scope : HomilyRequiredDayScopeByCanon767p2 h) (noGraveCause : ¬ h.graveCauseForOmittingHomily) :
    h.homilyRequiredToBeGiven := (rule scope).1 noGraveCause

theorem canon767p2_omission_of_required_day_homily_requires_grave_cause
    (h : HomilyPerformance) (rule : RequiredHomily h)
    (scope : HomilyRequiredDayScopeByCanon767p2 h) (omitted : ¬ h.liturgicalHomily) :
    h.graveCauseForOmittingHomily := (rule scope).2 omitted

theorem canon767p2_every_mass_observes_required_day_homily_rule
    {Mass : Type} (homilies : Mass → HomilyPerformance)
    (rule : AllRequiredDaysHomilyByCanon767p2 Mass homilies) (mass : Mass) :
    RequiredHomily (homilies mass) := rule mass

def WeekdayHomilyRecommendationScopeByCanon767p3 (h : HomilyPerformance) : Prop :=
  h.withinEucharisticCelebration ∧ h.massCelebratedDuringWeek ∧ h.sufficientCongregation

def SpecialWeekdayHomilyOccasionByCanon767p3 (h : HomilyPerformance) : Prop :=
  h.duringAdvent ∨ h.duringLent ∨ h.occasionOfFeastDay ∨ h.occasionOfSorrowfulEvent

def OtherDayHomilyRecommendation (h : HomilyPerformance) : Prop :=
  WeekdayHomilyRecommendationScopeByCanon767p3 h →
    h.homilyStronglyRecommended ∧
    (SpecialWeekdayHomilyOccasionByCanon767p3 h → h.homilyEspeciallyRecommendedForOccasion)

theorem canon767_required_day_homily_has_qualified_minister
    (h : HomilyPerformance) (reservation : HomilyReservationByCanon767p1 h)
    (scope : HomilyRequiredDayScopeByCanon767p2 h) (actual : h.liturgicalHomily) :
    HomilyMinisterQualified h := canon767p1_eucharistic_homily_requires_qualified_ordained_minister
      h reservation actual scope.1

theorem recommended_other_day_homily_depends_on_sufficient_assembly
    (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h) :
    h.homilyStronglyRecommended := (rule scope).1

theorem canon767p3_advent_lent_feast_or_sorrow_particularly_recommend_homily
    (h : HomilyPerformance) (rule : OtherDayHomilyRecommendation h)
    (scope : WeekdayHomilyRecommendationScopeByCanon767p3 h)
    (occasion : SpecialWeekdayHomilyOccasionByCanon767p3 h) :
    h.homilyEspeciallyRecommendedForOccasion := (rule scope).2 occasion

inductive HomilyPrescript where
  | liturgicalNatureAndMinisterReservation | sacredTextAndDoctrineThroughLiturgicalYear
  | requiredDaysAndGraveCauseException | weekdayRecommendationAndSpecialOccasions
  deriving DecidableEq

structure HomilyOversightCase where
  church : Type
  officeholder : Type
  parishPastorOfChurch : officeholder → church → Prop
  rectorOfChurch : officeholder → church → Prop
  chargedToEnsureConscientiousObservance : officeholder → church → HomilyPrescript → Prop

def PastorEnsuresHomilyCompliance (h : HomilyOversightCase) : Prop :=
  ∀ officer church, (h.parishPastorOfChurch officer church ∨ h.rectorOfChurch officer church) →
    ∀ prescript, h.chargedToEnsureConscientiousObservance officer church prescript

theorem pastor_homily_compliance_duty_is_explicit
    (h : HomilyOversightCase) (rule : PastorEnsuresHomilyCompliance h)
    (officer : h.officeholder) (church : h.church)
    (assigned : h.parishPastorOfChurch officer church ∨ h.rectorOfChurch officer church)
    (prescript : HomilyPrescript) : h.chargedToEnsureConscientiousObservance officer church prescript :=
  rule officer church assigned prescript

theorem ordinary_not_priest_or_deacon_does_not_satisfy_homily_ministry
    (h : HomilyPerformance) (notBishop : h.ministerOrder ≠ .bishop)
    (notPriest : h.ministerOrder ≠ .presbyter) (notDeacon : h.ministerOrder ≠ .deacon) :
    ¬ HomilyMinisterQualified h :=
  fun qualified => qualified.1.elim notBishop (fun other => other.elim notPriest notDeacon)

structure CatechesisProgram where
  contentRootedInScriptureTraditionLiturgyMagisterium : Prop
  adaptedToAgeConditionAndCulture : Prop
  adaptedToContemporaryNeeds : Prop
  formationMethodsAndMediaUsed : Prop
  parishPastor : Prop

def AdaptedCatechesisProgram (c : CatechesisProgram) : Prop :=
  c.contentRootedInScriptureTraditionLiturgyMagisterium ∧
  c.adaptedToAgeConditionAndCulture ∧ c.adaptedToContemporaryNeeds

inductive ParishCatecheticalPriority where
  | sacramentalPreparation | childrensFirstSacraments | formationAfterFirstCommunion
  | catechesisForPersonsWithDisabilities | youthAndAdultFaithFormation
  deriving DecidableEq

structure ParishCatecheticalPriorityCase where
  parishPastor : Prop
  diocesanPrescript : Type
  prescriptEstablishedByDiocesanBishopAndApplicable : diocesanPrescript → Prop
  pastorChargedToTakeParticularCareOf : ParishCatecheticalPriority → Prop
  pastorChargedToTakeAccountOfPrescriptFor : diocesanPrescript → ParishCatecheticalPriority → Prop

def ParishCatechesisPriorityDutyByCanon777 (x : ParishCatecheticalPriorityCase) : Prop :=
  x.parishPastor → ∀ priority, x.pastorChargedToTakeParticularCareOf priority ∧
    (∀ prescript, x.prescriptEstablishedByDiocesanBishopAndApplicable prescript →
      x.pastorChargedToTakeAccountOfPrescriptFor prescript priority)

theorem canon777_pastor_has_special_care_of_each_named_priority_under_bishop_norms
    (x : ParishCatecheticalPriorityCase) (rule : ParishCatechesisPriorityDutyByCanon777 x)
    (pastor : x.parishPastor) (priority : ParishCatecheticalPriority) :
    x.pastorChargedToTakeParticularCareOf priority ∧
    (∀ prescript, x.prescriptEstablishedByDiocesanBishopAndApplicable prescript →
      x.pastorChargedToTakeAccountOfPrescriptFor prescript priority) := rule pastor priority

structure SacramentalCatechesisPreparationCase where
  pastorContext : ParishCatecheticalPriorityCase
  celebration : Type
  sacramentCelebrationUnderPastorsCatecheticalCare : celebration → Prop
  pastorChargedToEnsureSuitableCatechesisForCelebration : celebration → Prop

def SacramentalCatechesisPreparation (c : SacramentalCatechesisPreparationCase) : Prop :=
  c.pastorContext.parishPastor → ∀ celebration,
    c.sacramentCelebrationUnderPastorsCatecheticalCare celebration →
      c.pastorChargedToEnsureSuitableCatechesisForCelebration celebration

theorem canon777i1_suitable_catechesis_for_each_sacramental_celebration
    (c : SacramentalCatechesisPreparationCase) (rule : SacramentalCatechesisPreparation c)
    (pastor : c.pastorContext.parishPastor) (celebration : c.celebration)
    (underCare : c.sacramentCelebrationUnderPastorsCatecheticalCare celebration) :
    c.pastorChargedToEnsureSuitableCatechesisForCelebration celebration := rule pastor celebration underCare

structure ChildrenFirstSacramentsCatechesisCase where
  pastorContext : ParishCatecheticalPriorityCase
  child : Type
  childUnderPastoralCatecheticalCare : child → Prop
  pastorChargedToProvideCatecheticalInstructionForAppropriatePeriod : child → Prop
  pastorChargedToEnsureProperPreparationForFirstPenance : child → Prop
  pastorChargedToEnsureProperPreparationForFirstEucharist : child → Prop
  pastorChargedToEnsureProperPreparationForConfirmation : child → Prop

def FirstCommunionCatechesisPreparation (c : ChildrenFirstSacramentsCatechesisCase) : Prop :=
  c.pastorContext.parishPastor → ∀ child, c.childUnderPastoralCatecheticalCare child →
    c.pastorChargedToProvideCatecheticalInstructionForAppropriatePeriod child ∧
    c.pastorChargedToEnsureProperPreparationForFirstPenance child ∧
    c.pastorChargedToEnsureProperPreparationForFirstEucharist child ∧
    c.pastorChargedToEnsureProperPreparationForConfirmation child

theorem canon777i2_child_preparation_covers_penance_eucharist_and_confirmation_for_proper_time
    (c : ChildrenFirstSacramentsCatechesisCase) (rule : FirstCommunionCatechesisPreparation c)
    (pastor : c.pastorContext.parishPastor) (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child) :
    c.pastorChargedToProvideCatecheticalInstructionForAppropriatePeriod child ∧
    c.pastorChargedToEnsureProperPreparationForFirstPenance child ∧
    c.pastorChargedToEnsureProperPreparationForFirstEucharist child ∧
    c.pastorChargedToEnsureProperPreparationForConfirmation child := rule pastor child underCare

structure PostCommunionCatechesisCase where
  pastorContext : ParishCatecheticalPriorityCase
  child : Type
  childUnderPastoralCatecheticalCare : child → Prop
  childHasReceivedFirstCommunion : child → Prop
  pastorChargedToEnrichChildMoreFullyThroughCatechesis : child → Prop
  pastorChargedToEnrichChildMoreDeeplyThroughCatechesis : child → Prop

def PostCommunionCatechesis (c : PostCommunionCatechesisCase) : Prop :=
  c.pastorContext.parishPastor → ∀ child, c.childUnderPastoralCatecheticalCare child →
    c.childHasReceivedFirstCommunion child →
    c.pastorChargedToEnrichChildMoreFullyThroughCatechesis child ∧
    c.pastorChargedToEnrichChildMoreDeeplyThroughCatechesis child

theorem canon777i3_postcommunion_formation_enriches_child_more_fully_and_deeply
    (c : PostCommunionCatechesisCase) (rule : PostCommunionCatechesis c)
    (pastor : c.pastorContext.parishPastor) (child : c.child) (underCare : c.childUnderPastoralCatecheticalCare child)
    (received : c.childHasReceivedFirstCommunion child) :
    c.pastorChargedToEnrichChildMoreFullyThroughCatechesis child ∧
    c.pastorChargedToEnrichChildMoreDeeplyThroughCatechesis child := rule pastor child underCare received

structure AccessibleCatechesisCase where
  pastorContext : ParishCatecheticalPriorityCase
  recipient : Type
  recipientUnderPastoralCatecheticalCare : recipient → Prop
  recipientHasPhysicalImpediment : recipient → Prop
  recipientHasMentalImpediment : recipient → Prop
  portionOfCatecheticalInstruction : Type
  recipientsConditionPermitsInstructionPortion : recipient → portionOfCatecheticalInstruction → Prop
  pastorChargedToEnsureInstructionPortion : recipient → portionOfCatecheticalInstruction → Prop

def AccessibleCatechesis (c : AccessibleCatechesisCase) : Prop :=
  c.pastorContext.parishPastor → ∀ recipient, c.recipientUnderPastoralCatecheticalCare recipient →
    (c.recipientHasPhysicalImpediment recipient ∨ c.recipientHasMentalImpediment recipient) →
    ∀ portion, c.recipientsConditionPermitsInstructionPortion recipient portion →
      c.pastorChargedToEnsureInstructionPortion recipient portion

theorem canon777i4_catechesis_to_extent_permitted_by_individual_condition
    (c : AccessibleCatechesisCase) (rule : AccessibleCatechesis c)
    (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient)
    (impeded : c.recipientHasPhysicalImpediment recipient ∨ c.recipientHasMentalImpediment recipient)
    (portion : c.portionOfCatecheticalInstruction) (permits : c.recipientsConditionPermitsInstructionPortion recipient portion) :
    c.pastorChargedToEnsureInstructionPortion recipient portion := rule pastor recipient underCare impeded portion permits

structure YouthAdultCatechesisCase where
  pastorContext : ParishCatecheticalPriorityCase
  recipient : Type
  recipientUnderPastoralCatecheticalCare : recipient → Prop
  recipientIsYouth : recipient → Prop
  recipientIsAdult : recipient → Prop
  pastorChargedToUseVariousCatecheticalForms : recipient → Prop
  pastorChargedToUseVariousCatecheticalUndertakings : recipient → Prop
  pastorChargedToStrengthenFaithThroughCatechesis : recipient → Prop
  pastorChargedToEnlightenFaithThroughCatechesis : recipient → Prop
  pastorChargedToDevelopFaithThroughCatechesis : recipient → Prop

def YouthAndAdultCatechesis (c : YouthAdultCatechesisCase) : Prop :=
  c.pastorContext.parishPastor → ∀ recipient, c.recipientUnderPastoralCatecheticalCare recipient →
    (c.recipientIsYouth recipient ∨ c.recipientIsAdult recipient) →
    c.pastorChargedToUseVariousCatecheticalForms recipient ∧
    c.pastorChargedToUseVariousCatecheticalUndertakings recipient ∧
    c.pastorChargedToStrengthenFaithThroughCatechesis recipient ∧
    c.pastorChargedToEnlightenFaithThroughCatechesis recipient ∧
    c.pastorChargedToDevelopFaithThroughCatechesis recipient

theorem canon777i5_youth_and_adult_faith_formation_uses_various_forms_and_initiatives
    (c : YouthAdultCatechesisCase) (rule : YouthAndAdultCatechesis c)
    (pastor : c.pastorContext.parishPastor) (recipient : c.recipient)
    (underCare : c.recipientUnderPastoralCatecheticalCare recipient)
    (age : c.recipientIsYouth recipient ∨ c.recipientIsAdult recipient) :
    c.pastorChargedToUseVariousCatecheticalForms recipient ∧
    c.pastorChargedToUseVariousCatecheticalUndertakings recipient ∧
    c.pastorChargedToStrengthenFaithThroughCatechesis recipient ∧
    c.pastorChargedToEnlightenFaithThroughCatechesis recipient ∧
    c.pastorChargedToDevelopFaithThroughCatechesis recipient := rule pastor recipient underCare age

structure ParishCatecheticalFormation where
  parishPastor : Prop
  pastorBoundByOfficeToCareForAdultCatechesis : Prop
  pastorBoundByOfficeToCareForYouthCatechesis : Prop
  pastorBoundByOfficeToCareForChildCatechesis : Prop
  pastorChargedToUseCooperationOfParishAttachedClergy : Prop
  pastorChargedToUseCooperationOfConsecratedInstituteMembers : Prop
  pastorChargedToUseCooperationOfApostolicSocietyMembers : Prop
  pastorChargedToRespectNatureOfEachInstituteInCooperation : Prop
  pastorChargedToUseCooperationOfLayFaithful : Prop
  pastorChargedEspeciallyToUseCatechistCooperation : Prop
  collaborator : Type
  collaboratorIsClericAttachedToParish : collaborator → Prop
  collaboratorIsMemberOfConsecratedLifeInstitute : collaborator → Prop
  collaboratorIsMemberOfSocietyOfApostolicLife : collaborator → Prop
  collaboratorIsLayFaithful : collaborator → Prop
  collaboratorIsCatechist : collaborator → Prop
  collaboratorAskedForParishCatechesisHelp : collaborator → Prop
  collaboratorLegitimatelyImpededFromHelping : collaborator → Prop
  collaboratorBoundNotToRefuseOfferingHelpWillingly : collaborator → Prop
  pastorChargedToPromoteParentalRoleInFamilyCatechesisByCanon774p2 : Prop
  pastorChargedToFosterParentalRoleInFamilyCatechesisByCanon774p2 : Prop

def ParishCatecheticalCollaboratorScopeByCanon776 (c : ParishCatecheticalFormation)
    (person : c.collaborator) : Prop :=
  c.collaboratorIsClericAttachedToParish person ∨ c.collaboratorIsMemberOfConsecratedLifeInstitute person ∨
  c.collaboratorIsMemberOfSocietyOfApostolicLife person ∨ c.collaboratorIsLayFaithful person ∨
  c.collaboratorIsCatechist person

def ParishCatechesisDutyByCanon776 (c : ParishCatecheticalFormation) : Prop :=
  (c.parishPastor →
    c.pastorBoundByOfficeToCareForAdultCatechesis ∧ c.pastorBoundByOfficeToCareForYouthCatechesis ∧
    c.pastorBoundByOfficeToCareForChildCatechesis ∧
    c.pastorChargedToUseCooperationOfParishAttachedClergy ∧
    c.pastorChargedToUseCooperationOfConsecratedInstituteMembers ∧
    c.pastorChargedToUseCooperationOfApostolicSocietyMembers ∧
    c.pastorChargedToRespectNatureOfEachInstituteInCooperation ∧
    c.pastorChargedToUseCooperationOfLayFaithful ∧
    c.pastorChargedEspeciallyToUseCatechistCooperation ∧
    c.pastorChargedToPromoteParentalRoleInFamilyCatechesisByCanon774p2 ∧
    c.pastorChargedToFosterParentalRoleInFamilyCatechesisByCanon774p2) ∧
  (∀ person, ParishCatecheticalCollaboratorScopeByCanon776 c person →
    c.collaboratorAskedForParishCatechesisHelp person →
    ¬ c.collaboratorLegitimatelyImpededFromHelping person →
    c.collaboratorBoundNotToRefuseOfferingHelpWillingly person)

theorem canon776_pastor_duties_include_all_named_cooperators_and_family_catechesis
    (c : ParishCatecheticalFormation) (h : ParishCatechesisDutyByCanon776 c)
    (pastor : c.parishPastor) :
    c.pastorBoundByOfficeToCareForAdultCatechesis ∧ c.pastorBoundByOfficeToCareForYouthCatechesis ∧
    c.pastorBoundByOfficeToCareForChildCatechesis ∧
    c.pastorChargedToUseCooperationOfParishAttachedClergy ∧
    c.pastorChargedToUseCooperationOfConsecratedInstituteMembers ∧
    c.pastorChargedToUseCooperationOfApostolicSocietyMembers ∧
    c.pastorChargedToRespectNatureOfEachInstituteInCooperation ∧
    c.pastorChargedToUseCooperationOfLayFaithful ∧
    c.pastorChargedEspeciallyToUseCatechistCooperation ∧
    c.pastorChargedToPromoteParentalRoleInFamilyCatechesisByCanon774p2 ∧
    c.pastorChargedToFosterParentalRoleInFamilyCatechesisByCanon774p2 := h.1 pastor

theorem canon776_unimpeded_collaborators_do_not_refuse_cooperation
    (c : ParishCatecheticalFormation) (h : ParishCatechesisDutyByCanon776 c)
    (person : c.collaborator) (scope : ParishCatecheticalCollaboratorScopeByCanon776 c person)
    (asked : c.collaboratorAskedForParishCatechesisHelp person)
    (unimpeded : ¬ c.collaboratorLegitimatelyImpededFromHelping person) :
    c.collaboratorBoundNotToRefuseOfferingHelpWillingly person := h.2 person scope asked unimpeded

structure ParishSpecialPreachingCase where
  parishPastor : Prop
  time : Type
  timeForPeriodicSpecialPreaching : time → Prop
  pastorChargedToArrangeSpecialPreaching : time → Prop
  spiritualExercisesArranged : time → Prop
  sacredMissionsArranged : time → Prop
  otherFormsOfPreachingAdaptedToNeedsArranged : time → Prop
  arrangementConformsToDiocesanBishopPrescripts : time → Prop

def ParishSpecialPreachingDutyByCanon770 (x : ParishSpecialPreachingCase) : Prop :=
  x.parishPastor → ∀ time, x.timeForPeriodicSpecialPreaching time →
    x.pastorChargedToArrangeSpecialPreaching time

def ParishSpecialPreachingSchedule (x : ParishSpecialPreachingCase) : Prop :=
  x.parishPastor → ∀ time, x.timeForPeriodicSpecialPreaching time →
    ((x.spiritualExercisesArranged time ∧ x.sacredMissionsArranged time) ∨
      x.otherFormsOfPreachingAdaptedToNeedsArranged time) ∧
    x.arrangementConformsToDiocesanBishopPrescripts time

theorem parish_special_preaching_follows_diocesan_prescription
    (x : ParishSpecialPreachingCase) (rule : ParishSpecialPreachingSchedule x)
    (pastor : x.parishPastor) (time : x.time) (due : x.timeForPeriodicSpecialPreaching time) :
    ((x.spiritualExercisesArranged time ∧ x.sacredMissionsArranged time) ∨
      x.otherFormsOfPreachingAdaptedToNeedsArranged time) ∧
    x.arrangementConformsToDiocesanBishopPrescripts time := rule pastor time due

theorem catechesis_adaptation_requires_age_and_current_needs
    (c : CatechesisProgram) (h : AdaptedCatechesisProgram c) :
    c.adaptedToAgeConditionAndCulture ∧ c.adaptedToContemporaryNeeds := ⟨h.2.1, h.2.2⟩

end CanonLaw.Stage4.TeachingAuthority
