import CanonLaw.Stage4.PeopleOfGod
import CanonLaw.Stage4.Adoption

/-! Book II, cc.212-231. Rights, duties, permissions, safeguards, and
competence are represented separately. Each proposition is a conditional
legal route; factual and interpretive predicates remain inputs. -/
namespace CanonLaw.Stage4.FaithfulRights

open CanonLaw.Stage4.PeopleOfGod
open CanonLaw.Stage4.BaptismalPersonhood
open CanonLaw.Ontology

inductive NeedOrDesire where
  | spiritualNeed | otherNeed | desire
  deriving DecidableEq, Repr

inductive OpinionAudience where
  | sacredPastor | otherFaithful
  deriving DecidableEq, Repr

structure PastoralResponseCase where
  baptismalPerson : BaptismalPersonCase
  pastor : PhysicalPersonId
  pastoralAct : EventId
  pastoralActAt : Instant
  sacredPastorRepresentsChristAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  declaresAsFaithTeacher : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  establishesAsChurchRuler : EventId -> PhysicalPersonId -> InstitutionId -> Prop
  concernsFaithful : EventId -> PhysicalPersonId -> Instant -> Prop
  christianObedienceWithOwnResponsibility : EventId -> PhysicalPersonId -> Instant -> Prop
  needsRecipient : PhysicalPersonId
  needOrDesire : NeedOrDesire
  needsContent : String
  churchPastorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  ownNeedOrDesire : PhysicalPersonId -> NeedOrDesire -> String -> Instant -> Prop
  communicatedNeedOrDesire : EventId -> PhysicalPersonId -> PhysicalPersonId -> NeedOrDesire -> String -> Prop
  opinionContent : String
  opinionRecipient : PhysicalPersonId
  opinionAudience : OpinionAudience
  recipientInAudience : PhysicalPersonId -> InstitutionId -> OpinionAudience -> Instant -> Prop
  knowledgeCompetencePrestigeFor : PhysicalPersonId -> String -> Instant -> Prop
  ownOpinionConcernsChurchGood : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  faithAndMoralsIntegrityPreserved : PhysicalPersonId -> String -> OpinionAudience -> Instant -> Prop
  reverenceForPastors : PhysicalPersonId -> String -> OpinionAudience -> Instant -> Prop
  commonGoodRespected : PhysicalPersonId -> String -> OpinionAudience -> Instant -> Prop
  personsDignityRespected : PhysicalPersonId -> String -> OpinionAudience -> Instant -> Prop
  circumstancesMakeExpressionADuty : PhysicalPersonId -> String -> OpinionAudience -> Instant -> Prop
  expressedOpinionTo : EventId -> PhysicalPersonId -> PhysicalPersonId -> String -> Prop

def PastoralObedienceByCanon212p1 (c : PastoralResponseCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.baptismalPerson.facts.facts.eventOccurred c.pastoralAct c.pastoralActAt ∧
  c.pastoralActAt.tick <= c.baptismalPerson.assessedAt.tick ∧
  c.sacredPastorRepresentsChristAt c.pastor c.baptismalPerson.church c.pastoralActAt ∧
  (c.declaresAsFaithTeacher c.pastoralAct c.pastor c.baptismalPerson.church ∨
    c.establishesAsChurchRuler c.pastoralAct c.pastor c.baptismalPerson.church) ∧
  c.concernsFaithful c.pastoralAct c.baptismalPerson.person c.baptismalPerson.assessedAt

def PastoralObedienceFulfilledByCanon212p1 (c : PastoralResponseCase) : Prop :=
  PastoralObedienceByCanon212p1 c ∧
  c.christianObedienceWithOwnResponsibility c.pastoralAct c.baptismalPerson.person c.baptismalPerson.assessedAt

def NeedsCommunicationByCanon212p2 (c : PastoralResponseCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.churchPastorAt c.needsRecipient c.baptismalPerson.church c.baptismalPerson.assessedAt ∧
  c.ownNeedOrDesire c.baptismalPerson.person c.needOrDesire c.needsContent c.baptismalPerson.assessedAt

def ActualNeedsCommunicationByCanon212p2 (c : PastoralResponseCase) : Prop :=
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.communicatedNeedOrDesire event c.baptismalPerson.person c.needsRecipient c.needOrDesire c.needsContent

theorem faithful_may_communicate_needs_to_pastors
    (c : PastoralResponseCase)
    (pastor : c.churchPastorAt c.needsRecipient c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (own : c.ownNeedOrDesire c.baptismalPerson.person c.needOrDesire c.needsContent c.baptismalPerson.assessedAt) :
    NeedsCommunicationByCanon212p2 c :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson, pastor, own⟩

def OpinionRightByCanon212p3 (c : PastoralResponseCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.recipientInAudience c.opinionRecipient c.baptismalPerson.church c.opinionAudience c.baptismalPerson.assessedAt ∧
  c.knowledgeCompetencePrestigeFor c.baptismalPerson.person c.opinionContent c.baptismalPerson.assessedAt ∧
  c.ownOpinionConcernsChurchGood c.baptismalPerson.person c.baptismalPerson.church c.opinionContent c.baptismalPerson.assessedAt ∧
  c.faithAndMoralsIntegrityPreserved c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt ∧
  c.reverenceForPastors c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt ∧
  c.commonGoodRespected c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt ∧
  c.personsDignityRespected c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt

def OpinionDutyByCanon212p3 (c : PastoralResponseCase) : Prop :=
  OpinionRightByCanon212p3 c ∧
  c.circumstancesMakeExpressionADuty c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt

def ActualOpinionExpressionByCanon212p3 (c : PastoralResponseCase) : Prop :=
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.expressedOpinionTo event c.baptismalPerson.person c.opinionRecipient c.opinionContent

theorem opinion_right_preserves_faith_morals_reverence_and_dignity
    (c : PastoralResponseCase) (h : OpinionRightByCanon212p3 c) :
    c.faithAndMoralsIntegrityPreserved c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt ∧
    c.reverenceForPastors c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt ∧
    c.commonGoodRespected c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt ∧
    c.personsDignityRespected c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt :=
  h.2.2.2.2

theorem opinion_expression_is_a_duty_only_when_circumstances_require_it
    (c : PastoralResponseCase) (h : OpinionDutyByCanon212p3 c) :
    c.circumstancesMakeExpressionADuty c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt :=
  h.2

theorem pastoral_obedience_is_limited_to_qualified_pastoral_acts
    (c : PastoralResponseCase) (h : PastoralObedienceByCanon212p1 c) :
    Or (c.declaresAsFaithTeacher c.pastoralAct c.pastor c.baptismalPerson.church)
      (c.establishesAsChurchRuler c.pastoralAct c.pastor c.baptismalPerson.church) :=
  h.2.2.2.2.1

theorem opinion_right_is_not_an_unqualified_permission
    (c : PastoralResponseCase)
    (noCompetence : Not (c.knowledgeCompetencePrestigeFor c.baptismalPerson.person c.opinionContent c.baptismalPerson.assessedAt)) :
    Not (OpinionRightByCanon212p3 c) :=
  fun h => noCompetence h.2.2.1

inductive SpiritualGoodKind where
  | wordOfGod | sacrament | otherSpiritualGood
  deriving DecidableEq, Repr

structure SpiritualGoodsRight where
  baptismalPerson : BaptismalPersonCase
  pastor : PhysicalPersonId
  good : String
  kind : SpiritualGoodKind
  sacredPastorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  spiritualGoodOfChurch : InstitutionId -> String -> SpiritualGoodKind -> Prop
  providesAssistanceFromGood : EventId -> PhysicalPersonId -> PhysicalPersonId -> String -> Prop

def SpiritualGoodsByCanon213 (c : SpiritualGoodsRight) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.sacredPastorAt c.pastor c.baptismalPerson.church c.baptismalPerson.assessedAt ∧
  c.spiritualGoodOfChurch c.baptismalPerson.church c.good c.kind

def ActualSpiritualAssistanceByCanon213 (c : SpiritualGoodsRight) : Prop :=
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.providesAssistanceFromGood event c.pastor c.baptismalPerson.person c.good

theorem canon213_right_specifies_pastoral_assistance
    (c : SpiritualGoodsRight)
    (pastor : c.sacredPastorAt c.pastor c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (good : c.spiritualGoodOfChurch c.baptismalPerson.church c.good c.kind) :
    SpiritualGoodsByCanon213 c :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson, pastor, good⟩

structure WorshipAndSpiritualLife where
  baptismalPerson : BaptismalPersonCase
  rite : String
  spiritualForm : String
  ownRiteAt : PhysicalPersonId -> String -> Instant -> Prop
  riteApprovedByLegitimatePastors : InstitutionId -> String -> Instant -> Prop
  formProperTo : PhysicalPersonId -> String -> Instant -> Prop
  spiritualFormConsonantWithChurchDoctrine : InstitutionId -> String -> Instant -> Prop
  worshipAccordingToRite : PhysicalPersonId -> String -> Instant -> Prop
  followsSpiritualForm : PhysicalPersonId -> String -> Instant -> Prop

def WorshipRightByCanon214 (c : WorshipAndSpiritualLife) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.ownRiteAt c.baptismalPerson.person c.rite c.baptismalPerson.assessedAt ∧
  c.riteApprovedByLegitimatePastors c.baptismalPerson.church c.rite c.baptismalPerson.assessedAt

def SpiritualLifeRightByCanon214 (c : WorshipAndSpiritualLife) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.formProperTo c.baptismalPerson.person c.spiritualForm c.baptismalPerson.assessedAt ∧
  c.spiritualFormConsonantWithChurchDoctrine c.baptismalPerson.church c.spiritualForm c.baptismalPerson.assessedAt

def WorshipExerciseByCanon214 (c : WorshipAndSpiritualLife) : Prop :=
  WorshipRightByCanon214 c ∧
  c.worshipAccordingToRite c.baptismalPerson.person c.rite c.baptismalPerson.assessedAt

def SpiritualLifeExerciseByCanon214 (c : WorshipAndSpiritualLife) : Prop :=
  SpiritualLifeRightByCanon214 c ∧
  c.followsSpiritualForm c.baptismalPerson.person c.spiritualForm c.baptismalPerson.assessedAt

theorem spiritual_form_must_remain_consonant_with_doctrine
    (c : WorshipAndSpiritualLife) (h : SpiritualLifeRightByCanon214 c) :
    c.spiritualFormConsonantWithChurchDoctrine c.baptismalPerson.church c.spiritualForm c.baptismalPerson.assessedAt :=
  h.2.2

inductive AssociationPurpose where
  | charity | piety | promoteChristianVocation
  deriving DecidableEq, Repr

inductive AssociationActivity where
  | found | direct | meet
  deriving DecidableEq, Repr

structure AssociationFreedomCase where
  baptismalPerson : BaptismalPersonCase
  initiative : String
  purpose : AssociationPurpose
  initiativePursues : String -> AssociationPurpose -> Prop
  actualActivity : EventId -> PhysicalPersonId -> String -> AssociationActivity -> AssociationPurpose -> Prop

def AssociationFreedomByCanon215 (c : AssociationFreedomCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.initiativePursues c.initiative c.purpose

def ActualAssociationActivityByCanon215 (c : AssociationFreedomCase) (activity : AssociationActivity) : Prop :=
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.actualActivity event c.baptismalPerson.person c.initiative activity c.purpose

theorem faithful_association_right_is_purpose_limited
    (c : AssociationFreedomCase) (purpose : c.initiativePursues c.initiative c.purpose) :
    AssociationFreedomByCanon215 c :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson, purpose⟩

structure CatholicDesignationCase where
  facts : CoherentFacts
  undertaking : String
  church : InstitutionId
  claimAt : Instant
  isUndertaking : String -> Prop
  competentAuthorityAt : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  consentsToCatholicName : EventId -> PhysicalPersonId -> String -> InstitutionId -> Prop
  consentOperativeAt : EventId -> String -> Instant -> Prop
  actualCatholicNameClaim : String -> Instant -> Prop
  consentSurveyComplete : Prop

def CatholicNameGateByCanon216 (c : CatholicDesignationCase) : Prop :=
  c.isUndertaking c.undertaking ∧
  Exists fun authority => Exists fun event => Exists fun time =>
    c.facts.facts.eventOccurred event time ∧ time.tick <= c.claimAt.tick ∧
    c.competentAuthorityAt authority c.church c.undertaking time ∧
    c.consentsToCatholicName event authority c.undertaking c.church ∧
    c.consentOperativeAt event c.undertaking c.claimAt

def UnauthorizedCatholicClaimByCanon216 (c : CatholicDesignationCase) : Prop :=
  c.isUndertaking c.undertaking ∧
  c.actualCatholicNameClaim c.undertaking c.claimAt ∧ c.consentSurveyComplete ∧
  Not (CatholicNameGateByCanon216 c)

inductive ApostolicActivityKind where
  | promote | sustain
  deriving DecidableEq, Repr

structure ApostolicActionScopeByCanon216 where
  mission : MissionOfFaithful
  undertaking : String
  faithfulState : FaithfulState
  hasStateAt : PhysicalPersonId -> FaithfulState -> Instant -> Prop
  initiativeAccordingToStateAndCondition : PhysicalPersonId -> String -> FaithfulState -> StatusKind -> Instant -> Prop
  apostolicActivity : EventId -> PhysicalPersonId -> String -> ApostolicActivityKind -> Prop

def ScopedApostolicActionRightByCanon216 (a : ApostolicActionScopeByCanon216) : Prop :=
  FaithfulMissionByCanon204 a.mission ∧
  a.hasStateAt a.mission.baptismalPerson.person a.faithfulState a.mission.baptismalPerson.assessedAt ∧
  a.initiativeAccordingToStateAndCondition a.mission.baptismalPerson.person a.undertaking a.faithfulState
    a.mission.baptismalPerson.condition a.mission.baptismalPerson.assessedAt

def ActualApostolicActivityByCanon216 (a : ApostolicActionScopeByCanon216) (kind : ApostolicActivityKind) : Prop :=
  Exists fun event => Exists fun time =>
    a.mission.baptismalPerson.facts.facts.eventOccurred event time ∧
    a.mission.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= a.mission.baptismalPerson.assessedAt.tick ∧
    a.apostolicActivity event a.mission.baptismalPerson.person a.undertaking kind

theorem canon216_faithful_may_promote_or_sustain_scoped_apostolic_action
    (a : ApostolicActionScopeByCanon216)
    (state : a.hasStateAt a.mission.baptismalPerson.person a.faithfulState a.mission.baptismalPerson.assessedAt)
    (scope : a.initiativeAccordingToStateAndCondition a.mission.baptismalPerson.person a.undertaking a.faithfulState
      a.mission.baptismalPerson.condition a.mission.baptismalPerson.assessedAt) :
    ScopedApostolicActionRightByCanon216 a :=
  ⟨baptismal_faithful_have_source_mission_call a.mission, state, scope⟩

theorem apostolic_initiative_does_not_authorize_catholic_name
    (c : CatholicDesignationCase) (h : CatholicNameGateByCanon216 c) :
    Exists fun authority => Exists fun event => Exists fun time =>
      c.facts.facts.eventOccurred event time ∧ time.tick <= c.claimAt.tick ∧
      c.competentAuthorityAt authority c.church c.undertaking time ∧
      c.consentsToCatholicName event authority c.undertaking c.church ∧
      c.consentOperativeAt event c.undertaking c.claimAt :=
  h.2

theorem canon216_missing_consent_blocks_catholic_name_claim
    (c : CatholicDesignationCase)
    (undertaking : c.isUndertaking c.undertaking)
    (claim : c.actualCatholicNameClaim c.undertaking c.claimAt)
    (survey : c.consentSurveyComplete) (missing : Not (CatholicNameGateByCanon216 c)) :
    UnauthorizedCatholicClaimByCanon216 c :=
  ⟨undertaking, claim, survey, missing⟩

inductive ChristianEducationAim where
  | humanMaturity | knowSalvationMystery | liveSalvationMystery
  deriving DecidableEq, Repr

structure ChristianEducationRight where
  baptismalPerson : BaptismalPersonCase
  education : String
  christianInstructionFor : String -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  properlyInstructsToward : String -> PhysicalPersonId -> ChristianEducationAim -> Instant -> Prop
  actuallyReceivesEducation : EventId -> PhysicalPersonId -> String -> Prop

def ChristianEducationByCanon217 (c : ChristianEducationRight) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def QualifyingChristianEducationByCanon217 (c : ChristianEducationRight) : Prop :=
  c.christianInstructionFor c.education c.baptismalPerson.person c.baptismalPerson.church
    c.baptismalPerson.assessedAt ∧
  forall aim, c.properlyInstructsToward c.education c.baptismalPerson.person aim c.baptismalPerson.assessedAt

def ActualChristianEducationByCanon217 (c : ChristianEducationRight) : Prop :=
  QualifyingChristianEducationByCanon217 c ∧
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.actuallyReceivesEducation event c.baptismalPerson.person c.education

theorem canon217_education_has_human_and_salvific_ends
    (c : ChristianEducationRight) (h : QualifyingChristianEducationByCanon217 c) :
    c.properlyInstructsToward c.education c.baptismalPerson.person .humanMaturity c.baptismalPerson.assessedAt ∧
    c.properlyInstructsToward c.education c.baptismalPerson.person .knowSalvationMystery c.baptismalPerson.assessedAt ∧
    c.properlyInstructsToward c.education c.baptismalPerson.person .liveSalvationMystery c.baptismalPerson.assessedAt :=
  ⟨h.2 .humanMaturity, h.2 .knowSalvationMystery, h.2 .liveSalvationMystery⟩

inductive SacredInquiryActivity where
  | inquiry | prudentExpression
  deriving DecidableEq, Repr

structure SacredInquiryCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  church : InstitutionId
  matter : String
  assessedAt : Instant
  engagedInSacredDiscipline : PhysicalPersonId -> String -> Instant -> Prop
  expertiseInMatter : PhysicalPersonId -> String -> Instant -> Prop
  observesDueMagisteriumSubmission : PhysicalPersonId -> InstitutionId -> String -> SacredInquiryActivity -> Instant -> Prop
  expressionPrudent : PhysicalPersonId -> String -> Instant -> Prop
  actualActivity : EventId -> PhysicalPersonId -> String -> SacredInquiryActivity -> Prop

def SacredInquiryFreedomByCanon218 (c : SacredInquiryCase) (activity : SacredInquiryActivity) : Prop :=
  c.engagedInSacredDiscipline c.person c.matter c.assessedAt ∧
  c.expertiseInMatter c.person c.matter c.assessedAt ∧
  c.observesDueMagisteriumSubmission c.person c.church c.matter activity c.assessedAt ∧
  (activity = .prudentExpression -> c.expressionPrudent c.person c.matter c.assessedAt)

def ActualSacredInquiryActivityByCanon218 (c : SacredInquiryCase) (activity : SacredInquiryActivity) : Prop :=
  Exists fun event => Exists fun time =>
    c.facts.facts.eventOccurred event time ∧ time.tick <= c.assessedAt.tick ∧
    c.actualActivity event c.person c.matter activity

theorem inquiry_right_requires_expertise_and_retains_submission
    (c : SacredInquiryCase) (activity : SacredInquiryActivity)
    (h : SacredInquiryFreedomByCanon218 c activity) :
    c.expertiseInMatter c.person c.matter c.assessedAt ∧
    c.observesDueMagisteriumSubmission c.person c.church c.matter activity c.assessedAt :=
  ⟨h.2.1, h.2.2.1⟩

structure StateOfLifeFreedom where
  baptismalPerson : BaptismalPersonCase
  selectionProcess : String
  choosingStateOfLife : PhysicalPersonId -> String -> Instant -> Prop
  coercionInSelection : EventId -> PhysicalPersonId -> String -> Prop
  coercionSurveyComplete : Prop

def FreedomByCanon219 (c : StateOfLifeFreedom) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.choosingStateOfLife c.baptismalPerson.person c.selectionProcess c.baptismalPerson.assessedAt

def ActualCoercionByCanon219 (c : StateOfLifeFreedom) : Prop :=
  Exists fun event => Exists fun time =>
    c.baptismalPerson.facts.facts.eventOccurred event time ∧
    c.baptismalPerson.baptism.occurredAt.tick <= time.tick ∧
    time.tick <= c.baptismalPerson.assessedAt.tick ∧
    c.coercionInSelection event c.baptismalPerson.person c.selectionProcess

def FreedomViolatedByCanon219 (c : StateOfLifeFreedom) : Prop :=
  FreedomByCanon219 c ∧ ActualCoercionByCanon219 c

def FreedomObservedByCanon219 (c : StateOfLifeFreedom) : Prop :=
  FreedomByCanon219 c ∧ c.coercionSurveyComplete ∧ Not (ActualCoercionByCanon219 c)

theorem coercion_not_permitted_in_state_selection
    (c : StateOfLifeFreedom)
    (choosing : c.choosingStateOfLife c.baptismalPerson.person c.selectionProcess c.baptismalPerson.assessedAt)
    (coercion : ActualCoercionByCanon219 c) :
    FreedomViolatedByCanon219 c :=
  ⟨⟨coherent_baptism_constitutes_person c.baptismalPerson, choosing⟩, coercion⟩

structure ReputationAndPrivacy where
  facts : CoherentFacts
  person : SubjectId
  actor : SubjectId
  action : EventId
  actionAt : Instant
  assessedAt : Instant
  recognizedPersonAt : SubjectId -> Instant -> Prop
  goodReputationBeforeAction : SubjectId -> EventId -> Instant -> Prop
  harmsReputation : EventId -> SubjectId -> SubjectId -> Prop
  reputationalHarmIllegitimate : EventId -> SubjectId -> SubjectId -> Instant -> Prop
  injuresPrivacyProtectionRight : EventId -> SubjectId -> SubjectId -> Instant -> Prop

/-- The source protects persons without requiring baptized status.
The right to protection of privacy and the protection of good reputation
are separate from evidence of a particular injurious act. -/
def ReputationAndPrivacyProtectionByCanon220 (c : ReputationAndPrivacy) : Prop :=
  c.recognizedPersonAt c.person c.actionAt

def GoodReputationProtectionByCanon220 (c : ReputationAndPrivacy) : Prop :=
  ReputationAndPrivacyProtectionByCanon220 c ∧
  c.goodReputationBeforeAction c.person c.action c.actionAt

def PrivacyRightByCanon220 (c : ReputationAndPrivacy) : Prop :=
  ReputationAndPrivacyProtectionByCanon220 c

def IllegitimateReputationalHarmProhibitedByCanon220 (c : ReputationAndPrivacy) : Prop :=
  GoodReputationProtectionByCanon220 c ∧
  c.reputationalHarmIllegitimate c.action c.actor c.person c.actionAt

def ActualActionByCanon220 (c : ReputationAndPrivacy) : Prop :=
  c.facts.facts.eventOccurred c.action c.actionAt ∧
  c.actionAt.tick <= c.assessedAt.tick

def ActualReputationalViolationByCanon220 (c : ReputationAndPrivacy) : Prop :=
  IllegitimateReputationalHarmProhibitedByCanon220 c ∧
  ActualActionByCanon220 c ∧ c.harmsReputation c.action c.actor c.person

def ActualPrivacyViolationByCanon220 (c : ReputationAndPrivacy) : Prop :=
  PrivacyRightByCanon220 c ∧ ActualActionByCanon220 c ∧
  c.injuresPrivacyProtectionRight c.action c.actor c.person c.actionAt

theorem illegitimate_reputational_harm_is_excluded
    (c : ReputationAndPrivacy)
    (protection : GoodReputationProtectionByCanon220 c)
    (illegitimate : c.reputationalHarmIllegitimate c.action c.actor c.person c.actionAt) :
    IllegitimateReputationalHarmProhibitedByCanon220 c :=
  ⟨protection, illegitimate⟩

/-- The source grants legal recourse over rights possessed by an identified
faithful person. Actual pursuit of the right is a separate act. -/
structure CanonicalRightVindicationCase where
  baptismalPerson : BaptismalPersonCase
  right : String
  forum : InstitutionId
  proposedAct : EventId
  rightPossessedInChurch : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  competentEcclesiasticalForumFor : InstitutionId -> PhysicalPersonId -> String -> Instant -> Prop
  vindicationAccordingToLaw : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  defenseAccordingToLaw : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  actuallyVindicatesRight : EventId -> PhysicalPersonId -> InstitutionId -> String -> Prop
  actuallyDefendsRight : EventId -> PhysicalPersonId -> InstitutionId -> String -> Prop

def VindicationByCanon221p1 (c : CanonicalRightVindicationCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.rightPossessedInChurch c.baptismalPerson.person c.baptismalPerson.church c.right c.baptismalPerson.assessedAt

def CompetentForumByCanon221p1 (c : CanonicalRightVindicationCase) : Prop :=
  c.competentEcclesiasticalForumFor c.forum c.baptismalPerson.person c.right c.baptismalPerson.assessedAt

def LawfulVindicationPermittedByCanon221p1 (c : CanonicalRightVindicationCase) : Prop :=
  VindicationByCanon221p1 c ∧ CompetentForumByCanon221p1 c ∧
  c.vindicationAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt

def LawfulDefensePermittedByCanon221p1 (c : CanonicalRightVindicationCase) : Prop :=
  VindicationByCanon221p1 c ∧ CompetentForumByCanon221p1 c ∧
  c.defenseAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt

def ActualLawfulVindicationByCanon221p1 (c : CanonicalRightVindicationCase) : Prop :=
  LawfulVindicationPermittedByCanon221p1 c ∧
  c.baptismalPerson.facts.facts.eventOccurred c.proposedAct c.baptismalPerson.assessedAt ∧
  c.actuallyVindicatesRight c.proposedAct c.baptismalPerson.person c.forum c.right

def ActualLawfulDefenseByCanon221p1 (c : CanonicalRightVindicationCase) : Prop :=
  LawfulDefensePermittedByCanon221p1 c ∧
  c.baptismalPerson.facts.facts.eventOccurred c.proposedAct c.baptismalPerson.assessedAt ∧
  c.actuallyDefendsRight c.proposedAct c.baptismalPerson.person c.forum c.right

theorem canon221p1_faithful_has_right_to_lawful_vindication_and_defense
    (c : CanonicalRightVindicationCase) (right : VindicationByCanon221p1 c)
    (forum : CompetentForumByCanon221p1 c)
    (vindication : c.vindicationAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt)
    (defense : c.defenseAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt) :
    LawfulVindicationPermittedByCanon221p1 c ∧ LawfulDefensePermittedByCanon221p1 c :=
  ⟨⟨right, forum, vindication⟩, ⟨right, forum, defense⟩⟩

structure CanonicalJudgmentCase where
  baptismalPerson : BaptismalPersonCase
  summoningAuthority : Sum PhysicalPersonId InstitutionId
  trial : EventId
  summons : EventId
  summonsAt : Instant
  judgment : EventId
  judgmentAt : Instant
  authorityCompetentToSummon : Sum PhysicalPersonId InstitutionId -> EventId -> PhysicalPersonId -> Instant -> Prop
  summonedToTrial : EventId -> Sum PhysicalPersonId InstitutionId -> PhysicalPersonId -> EventId -> Instant -> Prop
  judgedInTrial : EventId -> EventId -> PhysicalPersonId -> Instant -> Prop
  legalPrescriptsObserved : EventId -> EventId -> PhysicalPersonId -> Instant -> Prop
  legalPrescriptsAppliedWithEquity : EventId -> EventId -> PhysicalPersonId -> Instant -> Prop

/-- A competent actual summons grounds the person's right to judgment with
the legal prescripts observed and applied with equity. -/
def JudgmentByCanon221p2 (c : CanonicalJudgmentCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  c.baptismalPerson.facts.facts.eventOccurred c.summons c.summonsAt ∧
  c.summonsAt.tick <= c.baptismalPerson.assessedAt.tick ∧
  c.authorityCompetentToSummon c.summoningAuthority c.trial c.baptismalPerson.person c.summonsAt ∧
  c.summonedToTrial c.summons c.summoningAuthority c.baptismalPerson.person c.trial c.summonsAt

def ActualJudgmentByCanon221p2 (c : CanonicalJudgmentCase) : Prop :=
  c.baptismalPerson.facts.facts.eventOccurred c.judgment c.judgmentAt ∧
  c.summonsAt.tick <= c.judgmentAt.tick ∧
  c.judgmentAt.tick <= c.baptismalPerson.assessedAt.tick ∧
  c.judgedInTrial c.judgment c.trial c.baptismalPerson.person c.judgmentAt

def JudgmentRightObservedByCanon221p2 (c : CanonicalJudgmentCase) : Prop :=
  JudgmentByCanon221p2 c ∧ ActualJudgmentByCanon221p2 c ∧
  c.legalPrescriptsObserved c.judgment c.trial c.baptismalPerson.person c.judgmentAt ∧
  c.legalPrescriptsAppliedWithEquity c.judgment c.trial c.baptismalPerson.person c.judgmentAt

theorem actual_judgment_observes_right_when_law_and_equity_applied
    (c : CanonicalJudgmentCase)
    (h : JudgmentByCanon221p2 c)
    (judged : ActualJudgmentByCanon221p2 c)
    (law : c.legalPrescriptsObserved c.judgment c.trial c.baptismalPerson.person c.judgmentAt)
    (equity : c.legalPrescriptsAppliedWithEquity c.judgment c.trial c.baptismalPerson.person c.judgmentAt) :
    JudgmentRightObservedByCanon221p2 c :=
  ⟨h, judged, law, equity⟩

structure CanonicalPenaltyProtectionCase where
  baptismalPerson : BaptismalPersonCase
  penaltyEvent : EventId
  penalty : String
  penaltyAt : Instant
  canonicalPenaltyTreatment : EventId -> PhysicalPersonId -> String -> Instant -> Prop
  penaltyAccordingToApplicableLaw : EventId -> PhysicalPersonId -> String -> Instant -> Prop

/-- The right bars nonconforming canonical penalties independently of whether
a penalty has been imposed, enforced or asserted to have been incurred. -/
def PenaltyByCanon221p3 (c : CanonicalPenaltyProtectionCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def NonconformingCanonicalPenaltyProhibitedByCanon221p3 (c : CanonicalPenaltyProtectionCase) : Prop :=
  PenaltyByCanon221p3 c ∧
  c.canonicalPenaltyTreatment c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt ∧
  c.baptismalPerson.baptism.occurredAt.tick <= c.penaltyAt.tick ∧
  Not (c.penaltyAccordingToApplicableLaw c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt)

def ActualCanonicalPenaltyTreatmentByCanon221p3 (c : CanonicalPenaltyProtectionCase) : Prop :=
  c.canonicalPenaltyTreatment c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt ∧
  c.baptismalPerson.facts.facts.eventOccurred c.penaltyEvent c.penaltyAt ∧
  c.baptismalPerson.baptism.occurredAt.tick <= c.penaltyAt.tick ∧
  c.penaltyAt.tick <= c.baptismalPerson.assessedAt.tick

def ActualPenaltyRightViolationByCanon221p3 (c : CanonicalPenaltyProtectionCase) : Prop :=
  NonconformingCanonicalPenaltyProhibitedByCanon221p3 c ∧
  ActualCanonicalPenaltyTreatmentByCanon221p3 c

/-- Observance of this canon's requirement on an actual penalty is not itself
a complete determination of liability or validity under other penal laws. -/
def PenaltyConstraintObservedByCanon221p3 (c : CanonicalPenaltyProtectionCase) : Prop :=
  PenaltyByCanon221p3 c ∧ ActualCanonicalPenaltyTreatmentByCanon221p3 c ∧
  c.penaltyAccordingToApplicableLaw c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt

theorem canon221p3_prohibits_canonical_penalty_outside_legal_norm
    (c : CanonicalPenaltyProtectionCase)
    (right : PenaltyByCanon221p3 c)
    (canonical : c.canonicalPenaltyTreatment c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt)
    (afterBaptism : c.baptismalPerson.baptism.occurredAt.tick <= c.penaltyAt.tick)
    (nonconforming : Not (c.penaltyAccordingToApplicableLaw c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt)) :
    NonconformingCanonicalPenaltyProhibitedByCanon221p3 c :=
  ⟨right, canonical, afterBaptism, nonconforming⟩

inductive ChurchSupportPurpose where
  | divineWorship | apostolate | charity | decentSupportOfMinisters
  deriving DecidableEq, Repr

structure ChurchSupportCase where
  baptismalPerson : BaptismalPersonCase
  need : String
  purpose : ChurchSupportPurpose
  supportEvent : EventId
  supportAt : Instant
  churchNeedsForPurpose : InstitutionId -> String -> ChurchSupportPurpose -> Instant -> Prop
  assistsNeed : EventId -> PhysicalPersonId -> InstitutionId -> String -> ChurchSupportPurpose -> Instant -> Prop

/-- The faithful are obliged to assist the Church's needs. The material
availability achieved by all such contributions is the intended purpose. -/
def ChurchSupportByCanon222p1 (c : ChurchSupportCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def ChurchNeedByCanon222p1 (c : ChurchSupportCase) : Prop :=
  c.churchNeedsForPurpose c.baptismalPerson.church c.need c.purpose c.supportAt

/-- Identifies a need within the general duty. No personal quota or duty
to satisfy every separate need is inferred. -/
def ChurchNeedWithinSupportDutyByCanon222p1 (c : ChurchSupportCase) : Prop :=
  ChurchSupportByCanon222p1 c ∧ ChurchNeedByCanon222p1 c

/-- Actual assistance with the identified need does not assert that a single
contribution satisfies all church needs or fixes the required individual amount. -/
def ActualChurchNeedAssistanceByCanon222p1 (c : ChurchSupportCase) : Prop :=
  ChurchNeedWithinSupportDutyByCanon222p1 c ∧
  c.baptismalPerson.facts.facts.eventOccurred c.supportEvent c.supportAt ∧
  c.baptismalPerson.baptism.occurredAt.tick <= c.supportAt.tick ∧
  c.supportAt.tick <= c.baptismalPerson.assessedAt.tick ∧
  c.assistsNeed c.supportEvent c.baptismalPerson.person c.baptismalPerson.church c.need c.purpose c.supportAt

theorem canon222p1_identified_purpose_within_support_duty
    (c : ChurchSupportCase)
    (faithful : ChurchSupportByCanon222p1 c)
    (need : ChurchNeedByCanon222p1 c) : ChurchNeedWithinSupportDutyByCanon222p1 c :=
  ⟨faithful, need⟩

structure SocialJusticeAndPoorAssistanceCase where
  baptismalPerson : BaptismalPersonCase
  justiceEvent : EventId
  justiceAt : Instant
  assistanceEvent : EventId
  assistanceAt : Instant
  beneficiaries : String
  incomeResource : String
  promotesSocialJustice : EventId -> PhysicalPersonId -> Instant -> Prop
  poorBeneficiaries : String -> Instant -> Prop
  ownIncomeBeforeContribution : PhysicalPersonId -> String -> EventId -> Instant -> Prop
  assistsFromIncome : EventId -> PhysicalPersonId -> String -> String -> Instant -> Prop

def SocialJusticeByCanon222p2 (c : SocialJusticeAndPoorAssistanceCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

/-- The source's general obligation to assist the poor is expressed with
reference to the precept of the Lord and specifies one's own income. -/
def PoorAssistanceDutyByCanon222p2 (c : SocialJusticeAndPoorAssistanceCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson

def ActualSocialJusticePromotionByCanon222p2 (c : SocialJusticeAndPoorAssistanceCase) : Prop :=
  SocialJusticeByCanon222p2 c ∧
  c.baptismalPerson.facts.facts.eventOccurred c.justiceEvent c.justiceAt ∧
  c.baptismalPerson.baptism.occurredAt.tick <= c.justiceAt.tick ∧
  c.justiceAt.tick <= c.baptismalPerson.assessedAt.tick ∧
  c.promotesSocialJustice c.justiceEvent c.baptismalPerson.person c.justiceAt

/-- Income classification and ownership pertain to this contributor and
resource immediately before assistance, independently of subsequent transfer. -/
def OwnIncomeAssistanceMeansByCanon222p2 (c : SocialJusticeAndPoorAssistanceCase) : Prop :=
  c.ownIncomeBeforeContribution c.baptismalPerson.person c.incomeResource c.assistanceEvent c.assistanceAt

def ActualPoorAssistanceFromOwnIncomeByCanon222p2 (c : SocialJusticeAndPoorAssistanceCase) : Prop :=
  PoorAssistanceDutyByCanon222p2 c ∧
  OwnIncomeAssistanceMeansByCanon222p2 c ∧
  c.poorBeneficiaries c.beneficiaries c.assistanceAt ∧
  c.baptismalPerson.facts.facts.eventOccurred c.assistanceEvent c.assistanceAt ∧
  c.baptismalPerson.baptism.occurredAt.tick <= c.assistanceAt.tick ∧
  c.assistanceAt.tick <= c.baptismalPerson.assessedAt.tick ∧
  c.assistsFromIncome c.assistanceEvent c.baptismalPerson.person c.beneficiaries c.incomeResource c.assistanceAt

theorem canon222p2_faithful_owes_social_justice_and_poor_assistance
    (c : SocialJusticeAndPoorAssistanceCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson) :
    SocialJusticeByCanon222p2 c ∧ PoorAssistanceDutyByCanon222p2 c :=
  ⟨faithful, faithful⟩

inductive RightsExerciseMode where
  | individually
  | inAssociation (association : InstitutionId)
  deriving DecidableEq, Repr

structure ResponsibleRightsExerciseCase where
  baptismalPerson : BaptismalPersonCase
  right : String
  exercise : EventId
  exerciseAt : Instant
  mode : RightsExerciseMode
  exerciseOfOwnRight : EventId -> PhysicalPersonId -> String -> RightsExerciseMode -> Instant -> Prop
  joinedInAssociationAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  takesAccountOfChurchCommonGood : EventId -> PhysicalPersonId -> String -> RightsExerciseMode -> InstitutionId -> Instant -> Prop
  takesAccountOfOthersRights : EventId -> PhysicalPersonId -> String -> RightsExerciseMode -> Instant -> Prop
  takesAccountOfOwnDutiesToOthers : EventId -> PhysicalPersonId -> String -> RightsExerciseMode -> Instant -> Prop

def RightsExerciseModeSupportedByCanon223p1 (c : ResponsibleRightsExerciseCase) : Prop :=
  match c.mode with
  | .individually => True
  | .inAssociation association =>
      c.joinedInAssociationAt c.baptismalPerson.person association c.exerciseAt

/-- The norm applies to an identified exercise of a faithful person's own
right, individually or together in an association. -/
def ResponsibleRightsExerciseByCanon223p1 (c : ResponsibleRightsExerciseCase) : Prop :=
  ChristianFaithfulByCanon204 c.baptismalPerson ∧
  RightsExerciseModeSupportedByCanon223p1 c ∧
  c.exerciseOfOwnRight c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt ∧
  c.baptismalPerson.baptism.occurredAt.tick <= c.exerciseAt.tick

def ActualRightsExerciseByCanon223p1 (c : ResponsibleRightsExerciseCase) : Prop :=
  ResponsibleRightsExerciseByCanon223p1 c ∧
  c.baptismalPerson.facts.facts.eventOccurred c.exercise c.exerciseAt ∧
  c.exerciseAt.tick <= c.baptismalPerson.assessedAt.tick

/-- Taking account of the three considerations is separately evidenced.
This does not assert the ultimate fulfillment of all other duties. -/
def ResponsibleRightsExerciseObservedByCanon223p1 (c : ResponsibleRightsExerciseCase) : Prop :=
  ActualRightsExerciseByCanon223p1 c ∧
  c.takesAccountOfChurchCommonGood c.exercise c.baptismalPerson.person c.right c.mode c.baptismalPerson.church c.exerciseAt ∧
  c.takesAccountOfOthersRights c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt ∧
  c.takesAccountOfOwnDutiesToOthers c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt

theorem canon223p1_observance_accounts_for_all_three_considerations
    (c : ResponsibleRightsExerciseCase) (observed : ResponsibleRightsExerciseObservedByCanon223p1 c) :
    c.takesAccountOfChurchCommonGood c.exercise c.baptismalPerson.person c.right c.mode c.baptismalPerson.church c.exerciseAt ∧
    c.takesAccountOfOthersRights c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt ∧
    c.takesAccountOfOwnDutiesToOthers c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt :=
  observed.2

structure EcclesiasticalRightsRegulationCase where
  facts : CoherentFacts
  authority : Sum PhysicalPersonId InstitutionId
  church : InstitutionId
  right : String
  affectedScope : String
  regulation : EventId
  regulationAt : Instant
  assessedAt : Instant
  authorityCompetentForExerciseRegulation : Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop
  rightProperToChristianFaithful : InstitutionId -> String -> Instant -> Prop
  concernsRegulationOfExercise : EventId -> Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop
  regulationInViewOfCommonGood : EventId -> Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop
  actuallyDirectsExercise : EventId -> Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop

/-- Ecclesiastical authority is competent to regulate exercise of the
faithful's own rights in view of the common good, as a scoped authority
rather than an obligation to regulate or a power to extinguish the right. -/
def EcclesiasticalRegulationByCanon223p2 (c : EcclesiasticalRightsRegulationCase) : Prop :=
  c.authorityCompetentForExerciseRegulation c.authority c.church c.right c.affectedScope c.regulationAt ∧
  c.rightProperToChristianFaithful c.church c.right c.regulationAt ∧
  c.concernsRegulationOfExercise c.regulation c.authority c.church c.right c.affectedScope c.regulationAt ∧
  c.regulationInViewOfCommonGood c.regulation c.authority c.church c.right c.affectedScope c.regulationAt

def ActualEcclesiasticalRegulationByCanon223p2 (c : EcclesiasticalRightsRegulationCase) : Prop :=
  c.facts.facts.eventOccurred c.regulation c.regulationAt ∧
  c.regulationAt.tick <= c.assessedAt.tick ∧
  c.actuallyDirectsExercise c.regulation c.authority c.church c.right c.affectedScope c.regulationAt

def AuthorizedRegulationPerformedByCanon223p2 (c : EcclesiasticalRightsRegulationCase) : Prop :=
  EcclesiasticalRegulationByCanon223p2 c ∧ ActualEcclesiasticalRegulationByCanon223p2 c

theorem authority_regulation_is_conditioned_by_competence_and_common_good
    (c : EcclesiasticalRightsRegulationCase)
    (competence : c.authorityCompetentForExerciseRegulation c.authority c.church c.right c.affectedScope c.regulationAt)
    (properRight : c.rightProperToChristianFaithful c.church c.right c.regulationAt)
    (exercise : c.concernsRegulationOfExercise c.regulation c.authority c.church c.right c.affectedScope c.regulationAt)
    (commonGood : c.regulationInViewOfCommonGood c.regulation c.authority c.church c.right c.affectedScope c.regulationAt) :
    EcclesiasticalRegulationByCanon223p2 c :=
  ⟨competence, properRight, exercise, commonGood⟩

structure LayTitleScope where
  role : EcclesialRoleCase
  canonNumber : Nat
  provision : String
  entitlementKind : EntitlementKind
  entitlement : String
  commonToAllChristianFaithful : Nat -> String -> EntitlementKind -> String -> Prop
  establishedInOtherCanon : Nat -> String -> EntitlementKind -> String -> Prop
  enumeratedInLayTitle : Nat -> String -> EntitlementKind -> String -> Prop
  particularEntitlementConditionsMet : Nat -> String -> EntitlementKind -> String -> PhysicalPersonId -> Instant -> Prop

def LayTitleScopeByCanon224 (c : LayTitleScope) : Prop :=
  LayClassificationByCanon207p1 c.role

def CommonFaithfulEntitlementSourceByCanon224 (c : LayTitleScope) : Prop :=
  c.commonToAllChristianFaithful c.canonNumber c.provision c.entitlementKind c.entitlement

def OtherCanonEntitlementSourceByCanon224 (c : LayTitleScope) : Prop :=
  (c.canonNumber < 224 ∨ 231 < c.canonNumber) ∧
  c.establishedInOtherCanon c.canonNumber c.provision c.entitlementKind c.entitlement

def LayTitleEntitlementSourceByCanon224 (c : LayTitleScope) : Prop :=
  224 <= c.canonNumber ∧ c.canonNumber <= 231 ∧
  c.enumeratedInLayTitle c.canonNumber c.provision c.entitlementKind c.entitlement

/-- The three source routes are cumulative for lay faithful. This provision
does not erase the particular conditions of the concrete right or obligation. -/
def CumulativeLayEntitlementByCanon224 (c : LayTitleScope) : Prop :=
  LayTitleScopeByCanon224 c ∧
  c.particularEntitlementConditionsMet c.canonNumber c.provision c.entitlementKind c.entitlement
    c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt ∧
  (CommonFaithfulEntitlementSourceByCanon224 c ∨ OtherCanonEntitlementSourceByCanon224 c ∨
    LayTitleEntitlementSourceByCanon224 c)

theorem lay_title_adds_to_common_faithful_rights
    (c : LayTitleScope)
    (lay : LayTitleScopeByCanon224 c)
    (conditions : c.particularEntitlementConditionsMet c.canonNumber c.provision c.entitlementKind c.entitlement
      c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt)
    (source : CommonFaithfulEntitlementSourceByCanon224 c ∨ OtherCanonEntitlementSourceByCanon224 c ∨
      LayTitleEntitlementSourceByCanon224 c) : CumulativeLayEntitlementByCanon224 c :=
  ⟨lay, conditions, source⟩

structure LayApostolateCase where
  role : EcclesialRoleCase
  confirmation : Event
  apostolicEvent : EventId
  apostolicAt : Instant
  mode : RightsExerciseMode
  audience : String
  recognizedConfirmation : EventId -> PhysicalPersonId -> Instant -> Prop
  joinedInAssociationAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  worksForUniversalKnowledgeAndAcceptanceOfSalvation : EventId -> PhysicalPersonId -> RightsExerciseMode -> String -> Instant -> Prop
  audienceWithinLayApostolicCircumstances : String -> PhysicalPersonId -> Instant -> Prop
  audienceCanHearGospelAndKnowChristOnlyThroughLaity : String -> InstitutionId -> Instant -> Prop

/-- General lay apostolic duty and right apply by lay faithful status.
Confirmation expressly belongs to the sacramental basis and strengthening
of the apostolate; this is separately evidenced rather than making
actual confirmation a prerequisite to the general apostolic right. -/
def LayApostolateByCanon225p1 (c : LayApostolateCase) : Prop :=
  LayClassificationByCanon207p1 c.role

def LayApostolateRightByCanon225p1 (c : LayApostolateCase) : Prop :=
  LayApostolateByCanon225p1 c

def LayApostolateDutyByCanon225p1 (c : LayApostolateCase) : Prop :=
  LayApostolateByCanon225p1 c

def RecognizedConfirmationForLayApostolateByCanon225p1 (c : LayApostolateCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.confirmation.id c.confirmation.occurredAt ∧
  c.role.baptismalPerson.baptism.occurredAt.tick <= c.confirmation.occurredAt.tick ∧
  c.confirmation.occurredAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.recognizedConfirmation c.confirmation.id c.role.baptismalPerson.person c.confirmation.occurredAt

def LayApostolateSacramentalBasisByCanon225p1 (c : LayApostolateCase) : Prop :=
  LayApostolateByCanon225p1 c ∧ RecognizedConfirmationForLayApostolateByCanon225p1 c

def LayApostolateModeSupportedByCanon225p1 (c : LayApostolateCase) : Prop :=
  match c.mode with
  | .individually => True
  | .inAssociation association =>
      c.joinedInAssociationAt c.role.baptismalPerson.person association c.apostolicAt

def ActualLayApostolicWorkByCanon225p1 (c : LayApostolateCase) : Prop :=
  LayApostolateByCanon225p1 c ∧ LayApostolateModeSupportedByCanon225p1 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.apostolicEvent c.apostolicAt ∧
  c.role.baptismalPerson.baptism.occurredAt.tick <= c.apostolicAt.tick ∧
  c.apostolicAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.worksForUniversalKnowledgeAndAcceptanceOfSalvation c.apostolicEvent c.role.baptismalPerson.person c.mode c.audience c.apostolicAt

def MorePressingLayApostolateDutyByCanon225p1 (c : LayApostolateCase) : Prop :=
  LayApostolateDutyByCanon225p1 c ∧
  c.audienceWithinLayApostolicCircumstances c.audience c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt ∧
  c.audienceCanHearGospelAndKnowChristOnlyThroughLaity c.audience c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt

theorem lay_apostolate_general_right_and_duty_by_canon225p1
    (c : LayApostolateCase) (lay : LayApostolateByCanon225p1 c) :
    LayApostolateRightByCanon225p1 c ∧ LayApostolateDutyByCanon225p1 c :=
  ⟨lay, lay⟩

inductive LayTemporalActivityKind where
  | temporalAffair | secularFunction
  deriving DecidableEq, Repr

structure LayTemporalApostolateCase where
  role : EcclesialRoleCase
  workCondition : StatusKind
  activity : String
  kind : LayTemporalActivityKind
  work : EventId
  workAt : Instant
  activityWithinOwnCondition : PhysicalPersonId -> StatusKind -> EventId -> String -> LayTemporalActivityKind -> Instant -> Prop
  carriesOutActivity : EventId -> PhysicalPersonId -> String -> LayTemporalActivityKind -> Instant -> Prop
  contributesToImbuingWithGospel : EventId -> PhysicalPersonId -> String -> LayTemporalActivityKind -> Instant -> Prop
  contributesToPerfectingWithGospel : EventId -> PhysicalPersonId -> String -> LayTemporalActivityKind -> Instant -> Prop
  witnessesChristThroughActivity : EventId -> PhysicalPersonId -> String -> LayTemporalActivityKind -> Instant -> Prop

/-- The particular temporal apostolate duty follows lay status; its concrete
expression is conditioned by each faithful person's own situation. -/
def LayTemporalApostolateByCanon225p2 (c : LayTemporalApostolateCase) : Prop :=
  LayClassificationByCanon207p1 c.role

def TemporalActivityWithinOwnConditionByCanon225p2 (c : LayTemporalApostolateCase) : Prop :=
  c.role.baptismalPerson.facts.facts.hasStatus c.role.baptismalPerson.person c.workCondition c.workAt ∧
  c.activityWithinOwnCondition c.role.baptismalPerson.person c.workCondition c.work c.activity c.kind c.workAt

def ScopedLayTemporalApostolateDutyByCanon225p2 (c : LayTemporalApostolateCase) : Prop :=
  LayTemporalApostolateByCanon225p2 c ∧ TemporalActivityWithinOwnConditionByCanon225p2 c

def ActualLayTemporalActivityByCanon225p2 (c : LayTemporalApostolateCase) : Prop :=
  ScopedLayTemporalApostolateDutyByCanon225p2 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.work c.workAt ∧
  c.role.baptismalPerson.baptism.occurredAt.tick <= c.workAt.tick ∧
  c.workAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.carriesOutActivity c.work c.role.baptismalPerson.person c.activity c.kind c.workAt

/-- Both Gospel-directed contributions and testimony to Christ are
identified at this activity, without asserting perfection of the entire
temporal order as an accomplished consequence. -/
def ActualLayTemporalApostolateByCanon225p2 (c : LayTemporalApostolateCase) : Prop :=
  ActualLayTemporalActivityByCanon225p2 c ∧
  c.contributesToImbuingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt ∧
  c.contributesToPerfectingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt ∧
  c.witnessesChristThroughActivity c.work c.role.baptismalPerson.person c.activity c.kind c.workAt

theorem canon225p2_lay_temporal_apostolate_imbues_and_witnesses_in_secular_work
    (c : LayTemporalApostolateCase) (observed : ActualLayTemporalApostolateByCanon225p2 c) :
    c.contributesToImbuingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt ∧
    c.contributesToPerfectingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt ∧
    c.witnessesChristThroughActivity c.work c.role.baptismalPerson.person c.activity c.kind c.workAt :=
  observed.2

inductive MaritalVocationSubjectReading where
  | layTitleContext | marriedFaithfulText
  deriving DecidableEq, Repr

structure MaritalVocationCase where
  role : EcclesialRoleCase
  subjectReading : MaritalVocationSubjectReading
  marriage : String
  family : String
  work : EventId
  workAt : Instant
  livesInMaritalState : PhysicalPersonId -> String -> Instant -> Prop
  workAccordingToOwnVocation : EventId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  workThroughMarriageAndFamily : EventId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  worksTowardBuildingUpPeopleOfGod : EventId -> PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop

/-- The contextual reading continues the lay subject from the Title II heading
and preceding canon. The broader wording reading takes the promulgated
marital-state wording as applying to married faithful. Neither legal
reading is selected by this conditional model. -/
def MaritalVocationSubjectByCanon226p1 (c : MaritalVocationCase) : Prop :=
  match c.subjectReading with
  | .layTitleContext => LayClassificationByCanon207p1 c.role
  | .marriedFaithfulText => ChristianFaithfulByCanon204 c.role.baptismalPerson

/-- A special duty arises from life in the marital state. Parent status alone
does not establish that state, and recognition of the relationship remains
a supplied canonical classification. -/
def FamilyVocationByCanon226p1 (c : MaritalVocationCase) : Prop :=
  MaritalVocationSubjectByCanon226p1 c ∧
  c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.role.baptismalPerson.assessedAt

def ActualMaritalVocationWorkByCanon226p1 (c : MaritalVocationCase) : Prop :=
  FamilyVocationByCanon226p1 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.work c.workAt ∧
  c.role.baptismalPerson.baptism.occurredAt.tick <= c.workAt.tick ∧
  c.workAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.workAt ∧
  c.workAccordingToOwnVocation c.work c.role.baptismalPerson.person c.marriage c.family c.workAt ∧
  c.workThroughMarriageAndFamily c.work c.role.baptismalPerson.person c.marriage c.family c.workAt ∧
  c.worksTowardBuildingUpPeopleOfGod c.work c.role.baptismalPerson.person c.role.baptismalPerson.church c.marriage c.family c.workAt

theorem marital_vocation_duty_for_subject_living_in_marital_state
    (c : MaritalVocationCase)
    (subject : MaritalVocationSubjectByCanon226p1 c)
    (maritalState : c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.role.baptismalPerson.assessedAt) :
    FamilyVocationByCanon226p1 c :=
  ⟨subject, maritalState⟩

inductive ParentalEducationSubjectReading where
  | layTitleContext | parentalText
  deriving DecidableEq, Repr

structure ParentalEducationCase where
  facts : CoherentFacts
  parent : PhysicalPersonId
  child : PhysicalPersonId
  subjectReading : ParentalEducationSubjectReading
  assessedAt : Instant
  educationEvent : EventId
  educationAt : Instant
  roleAt : Instant -> Option EcclesialRoleCase
  gaveLifeToChildBy : PhysicalPersonId -> PhysicalPersonId -> Instant -> Prop
  adoption : Option CanonLaw.Stage4.Adoption.AdoptionCase
  educatesChild : EventId -> PhysicalPersonId -> PhysicalPersonId -> Instant -> Prop
  caresForChristianEducationAccordingToChurchDoctrine : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop

/-- Biological parentage is distinguished from the recognized child status
of a civil-law-compliant adoption under c.110, for the same child and adopter. -/
def ParentRelationshipAtByCanon226p2 (c : ParentalEducationCase) (time : Instant) : Prop :=
  c.gaveLifeToChildBy c.parent c.child time ∨
  Exists fun adoption : CanonLaw.Stage4.Adoption.AdoptionCase =>
    c.adoption = some adoption ∧ adoption.child = c.child ∧
    adoption.occurrence.occurredAt.tick <= time.tick ∧
    CanonLaw.Stage4.Adoption.ConsideredChildOfByCanon110 adoption c.parent

def ChristianParentContextAtByCanon226p2 (c : ParentalEducationCase) (time : Instant) (church : InstitutionId) : Prop :=
  Exists fun role : EcclesialRoleCase =>
    c.roleAt time = some role ∧ role.baptismalPerson.person = c.parent ∧
    role.baptismalPerson.assessedAt = time ∧ role.baptismalPerson.church = church ∧
    ChristianFaithfulByCanon204 role.baptismalPerson

/-- Conditional direct Title II scope. The broad textual route recognizes
parental rights/duties without a baptism prerequisite; this does not assert
the application of merely ecclesiastical laws or coercive enforcement. -/
def ParentalSubjectAtByCanon226p2 (c : ParentalEducationCase) (time : Instant) : Prop :=
  match c.subjectReading with
  | .parentalText => True
  | .layTitleContext =>
      Exists fun role : EcclesialRoleCase =>
        c.roleAt time = some role ∧ role.baptismalPerson.person = c.parent ∧
        role.baptismalPerson.assessedAt = time ∧ LayClassificationByCanon207p1 role

def ParentalEducationAtByCanon226p2 (c : ParentalEducationCase) (time : Instant) : Prop :=
  ParentRelationshipAtByCanon226p2 c time ∧ ParentalSubjectAtByCanon226p2 c time

def ParentalEducationByCanon226p2 (c : ParentalEducationCase) : Prop :=
  ParentalEducationAtByCanon226p2 c c.assessedAt

def ParentalEducationRightByCanon226p2 (c : ParentalEducationCase) : Prop :=
  ParentalEducationByCanon226p2 c

def GravestParentalEducationDutyByCanon226p2 (c : ParentalEducationCase) : Prop :=
  ParentalEducationByCanon226p2 c

def PrimaryChristianEducationDutyAtByCanon226p2 (c : ParentalEducationCase) (time : Instant) (church : InstitutionId) : Prop :=
  ParentalEducationAtByCanon226p2 c time ∧ ChristianParentContextAtByCanon226p2 c time church

def PrimaryChristianEducationDutyByCanon226p2 (c : ParentalEducationCase) (church : InstitutionId) : Prop :=
  PrimaryChristianEducationDutyAtByCanon226p2 c c.assessedAt church

def ActualParentalEducationByCanon226p2 (c : ParentalEducationCase) : Prop :=
  ParentalEducationAtByCanon226p2 c c.educationAt ∧
  c.facts.facts.eventOccurred c.educationEvent c.educationAt ∧
  c.educationAt.tick <= c.assessedAt.tick ∧
  c.educatesChild c.educationEvent c.parent c.child c.educationAt

/-- The Christian parent's primary care (which may occur through provision
for education) is independently evidenced, not implied by parental status. -/
def ActualChristianEducationCareByCanon226p2 (c : ParentalEducationCase) (church : InstitutionId) : Prop :=
  PrimaryChristianEducationDutyAtByCanon226p2 c c.educationAt church ∧
  c.facts.facts.eventOccurred c.educationEvent c.educationAt ∧
  c.educationAt.tick <= c.assessedAt.tick ∧
  c.caresForChristianEducationAccordingToChurchDoctrine c.educationEvent c.parent c.child church c.educationAt

theorem parents_hold_both_education_right_and_duty
    (c : ParentalEducationCase) (parent : ParentalEducationByCanon226p2 c) :
    ParentalEducationRightByCanon226p2 c ∧ GravestParentalEducationDutyByCanon226p2 c :=
  ⟨parent, parent⟩

structure CivilFreedomCase where
  role : EcclesialRoleCase
  civilPolity : JurisdictionId
  freedom : String
  civilAffair : String
  recognitionAuthority : Sum PhysicalPersonId InstitutionId
  recognition : EventId
  exercise : EventId
  question : String
  opinion : String
  freedomCommonToCitizensInCivilAffairs : JurisdictionId -> String -> String -> Instant -> Prop
  recognizesFreedom : EventId -> Sum PhysicalPersonId InstitutionId -> PhysicalPersonId -> JurisdictionId -> String -> String -> Instant -> Prop
  exerciseOfSameCivilFreedom : EventId -> PhysicalPersonId -> JurisdictionId -> String -> String -> Instant -> Prop
  takesCareActionImbuedWithGospel : EventId -> PhysicalPersonId -> String -> Instant -> Prop
  attendsToDoctrineOfMagisterium : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  questionOpenToOpinion : String -> String -> Instant -> Prop
  expressesOwnOpinionOnQuestion : EventId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  presentsOwnOpinionAsChurchDoctrine : EventId -> PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop

/-- A lay person's right to recognition of the freedom common to citizens
in a civil affair does not entail actual recognition by another actor. -/
def CivilFreedomByCanon227 (c : CivilFreedomCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.freedomCommonToCitizensInCivilAffairs c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt

def ActualCivilFreedomRecognitionByCanon227 (c : CivilFreedomCase) : Prop :=
  CivilFreedomByCanon227 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.recognition c.role.baptismalPerson.assessedAt ∧
  c.recognizesFreedom c.recognition c.recognitionAuthority c.role.baptismalPerson.person c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt

def CivilFreedomUseDutyByCanon227 (c : CivilFreedomCase) : Prop :=
  CivilFreedomByCanon227 c ∧
  c.exerciseOfSameCivilFreedom c.exercise c.role.baptismalPerson.person c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt

def ActualCivilFreedomUseByCanon227 (c : CivilFreedomCase) : Prop :=
  CivilFreedomUseDutyByCanon227 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.exercise c.role.baptismalPerson.assessedAt

def CivilFreedomCareObservedByCanon227 (c : CivilFreedomCase) : Prop :=
  ActualCivilFreedomUseByCanon227 c ∧
  c.takesCareActionImbuedWithGospel c.exercise c.role.baptismalPerson.person c.civilAffair c.role.baptismalPerson.assessedAt ∧
  c.attendsToDoctrineOfMagisterium c.exercise c.role.baptismalPerson.person c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt

/-- In a question open to opinion during the scoped exercise of freedom,
the person must avoid presenting his or her own view as Church doctrine. -/
def OpinionAttributionProhibitionByCanon227 (c : CivilFreedomCase) : Prop :=
  CivilFreedomUseDutyByCanon227 c ∧
  c.questionOpenToOpinion c.question c.civilAffair c.role.baptismalPerson.assessedAt ∧
  c.expressesOwnOpinionOnQuestion c.exercise c.role.baptismalPerson.person c.question c.opinion c.role.baptismalPerson.assessedAt

def ActualOpinionAttributionViolationByCanon227 (c : CivilFreedomCase) : Prop :=
  OpinionAttributionProhibitionByCanon227 c ∧ ActualCivilFreedomUseByCanon227 c ∧
  c.presentsOwnOpinionAsChurchDoctrine c.exercise c.role.baptismalPerson.person c.role.baptismalPerson.church c.question c.opinion c.role.baptismalPerson.assessedAt

theorem lay_opinion_must_not_be_falsely_attributed_to_church
    (c : CivilFreedomCase)
    (useDuty : CivilFreedomUseDutyByCanon227 c)
    (openQuestion : c.questionOpenToOpinion c.question c.civilAffair c.role.baptismalPerson.assessedAt)
    (ownOpinion : c.expressesOwnOpinionOnQuestion c.exercise c.role.baptismalPerson.person c.question c.opinion c.role.baptismalPerson.assessedAt) :
    OpinionAttributionProhibitionByCanon227 c :=
  ⟨useDuty, openQuestion, ownOpinion⟩

inductive LayEcclesiasticalServiceKind where
  | office (office : OfficeId)
  | function (functionName : String)
  deriving DecidableEq, Repr

structure LayOfficeAdmissionCase where
  role : EcclesialRoleCase
  service : LayEcclesiasticalServiceKind
  pastor : PhysicalPersonId
  admission : EventId
  foundSuitableFor : PhysicalPersonId -> InstitutionId -> LayEcclesiasticalServiceKind -> Instant -> Prop
  canExerciseAccordingToLaw : PhysicalPersonId -> InstitutionId -> LayEcclesiasticalServiceKind -> Instant -> Prop
  sacredPastorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  competentToAdmitToService : PhysicalPersonId -> InstitutionId -> LayEcclesiasticalServiceKind -> Instant -> Prop
  admittedToService : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> LayEcclesiasticalServiceKind -> Instant -> Prop

/-- Habiles identifies eligibility for admission, not automatic admission,
office possession, actual exercise or a right to be appointed. -/
def LayOfficeAdmissionByCanon228p1 (c : LayOfficeAdmissionCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.foundSuitableFor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt ∧
  c.canExerciseAccordingToLaw c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt

def ActualAdmissionBySacredPastorByCanon228p1 (c : LayOfficeAdmissionCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.admission c.role.baptismalPerson.assessedAt ∧
  c.sacredPastorAt c.pastor c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt ∧
  c.admittedToService c.admission c.pastor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt

def QualifiedAdmissionPerformedByCanon228p1 (c : LayOfficeAdmissionCase) : Prop :=
  LayOfficeAdmissionByCanon228p1 c ∧ ActualAdmissionBySacredPastorByCanon228p1 c ∧
  c.competentToAdmitToService c.pastor c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt

theorem lay_office_requires_suitability_and_legal_openness
    (c : LayOfficeAdmissionCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (suitable : c.foundSuitableFor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)
    (allowed : c.canExerciseAccordingToLaw c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt) :
    LayOfficeAdmissionByCanon228p1 c :=
  ⟨lay, suitable, allowed⟩

inductive LayAdvisoryRole where
  | expert | advisor
  deriving DecidableEq, Repr

inductive LayAdvisorySetting where
  | direct | council (council : InstitutionId)
  deriving DecidableEq, Repr

structure LayAdvisoryCase where
  role : EcclesialRoleCase
  pastor : PhysicalPersonId
  subject : String
  advisoryRole : LayAdvisoryRole
  setting : LayAdvisorySetting
  assistance : EventId
  possessesRequiredKnowledge : PhysicalPersonId -> String -> LayAdvisoryRole -> Instant -> Prop
  possessesRequiredPrudence : PhysicalPersonId -> String -> LayAdvisoryRole -> Instant -> Prop
  possessesRequiredIntegrity : PhysicalPersonId -> String -> LayAdvisoryRole -> Instant -> Prop
  churchPastorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  councilAssistanceAccordingToLaw : InstitutionId -> PhysicalPersonId -> PhysicalPersonId -> String -> LayAdvisoryRole -> Instant -> Prop
  actuallyAssistsPastor : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> String -> LayAdvisoryRole -> LayAdvisorySetting -> Instant -> Prop

def LayAdvisorQualificationByCanon228p2 (c : LayAdvisoryCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.possessesRequiredKnowledge c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt ∧
  c.possessesRequiredPrudence c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt ∧
  c.possessesRequiredIntegrity c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt

def LayAdvisorySettingSupportedByCanon228p2 (c : LayAdvisoryCase) : Prop :=
  match c.setting with
  | .direct => True
  | .council council =>
      c.councilAssistanceAccordingToLaw council c.role.baptismalPerson.person c.pastor c.subject c.advisoryRole c.role.baptismalPerson.assessedAt

/-- Suitability for assisting pastors includes the legally qualified council
route without inferring appointment, membership or actual assistance. -/
def QualifiedLayPastoralAssistanceByCanon228p2 (c : LayAdvisoryCase) : Prop :=
  LayAdvisorQualificationByCanon228p2 c ∧
  c.churchPastorAt c.pastor c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt ∧
  LayAdvisorySettingSupportedByCanon228p2 c

def ActualLayPastoralAssistanceByCanon228p2 (c : LayAdvisoryCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.assistance c.role.baptismalPerson.assessedAt ∧
  c.actuallyAssistsPastor c.assistance c.role.baptismalPerson.person c.pastor c.role.baptismalPerson.church c.subject c.advisoryRole c.setting c.role.baptismalPerson.assessedAt

def QualifiedLayPastoralAssistancePerformedByCanon228p2 (c : LayAdvisoryCase) : Prop :=
  QualifiedLayPastoralAssistanceByCanon228p2 c ∧ ActualLayPastoralAssistanceByCanon228p2 c

theorem qualified_laypersons_can_assist_as_experts_or_advisors
    (c : LayAdvisoryCase)
    (qualification : LayAdvisorQualificationByCanon228p2 c)
    (pastor : c.churchPastorAt c.pastor c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt)
    (setting : LayAdvisorySettingSupportedByCanon228p2 c) :
    QualifiedLayPastoralAssistanceByCanon228p2 c :=
  ⟨qualification, pastor, setting⟩

inductive LayDoctrineFormationAim where
  | livingAccordingToDoctrine | proclaimingDoctrine | defendingDoctrineWhenNeeded | apostolicParticipation
  deriving DecidableEq, Repr

structure LayDoctrineFormationCase where
  role : EcclesialRoleCase
  knowledge : String
  acquisition : EventId
  christianDoctrineKnowledge : InstitutionId -> String -> Prop
  knowledgeAppropriateToCapacity : PhysicalPersonId -> String -> Instant -> Prop
  knowledgeAppropriateToCondition : PhysicalPersonId -> StatusKind -> String -> Instant -> Prop
  knowledgePreparesForAim : PhysicalPersonId -> InstitutionId -> String -> LayDoctrineFormationAim -> Instant -> Prop
  acquiredKnowledge : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

def DoctrineFormationByCanon229p1 (c : LayDoctrineFormationCase) : Prop :=
  LayClassificationByCanon207p1 c.role

def DoctrineFormationRightByCanon229p1 (c : LayDoctrineFormationCase) : Prop :=
  DoctrineFormationByCanon229p1 c

def DoctrineFormationDutyByCanon229p1 (c : LayDoctrineFormationCase) : Prop :=
  DoctrineFormationByCanon229p1 c

/-- The knowledge covered by the right and duty is Christian doctrine
adapted to both capacity and condition of the identified lay faithful. -/
def AdaptedDoctrineKnowledgeByCanon229p1 (c : LayDoctrineFormationCase) : Prop :=
  DoctrineFormationByCanon229p1 c ∧
  c.christianDoctrineKnowledge c.role.baptismalPerson.church c.knowledge ∧
  c.knowledgeAppropriateToCapacity c.role.baptismalPerson.person c.knowledge c.role.baptismalPerson.assessedAt ∧
  c.knowledgeAppropriateToCondition c.role.baptismalPerson.person c.role.baptismalPerson.condition c.knowledge c.role.baptismalPerson.assessedAt

/-- All four ends of acquiring doctrine, including conditional defense and
participation in the apostolate, are represented as preparation purposes. -/
def DoctrineFormationPurposesByCanon229p1 (c : LayDoctrineFormationCase) : Prop :=
  AdaptedDoctrineKnowledgeByCanon229p1 c ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .livingAccordingToDoctrine c.role.baptismalPerson.assessedAt ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .proclaimingDoctrine c.role.baptismalPerson.assessedAt ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .defendingDoctrineWhenNeeded c.role.baptismalPerson.assessedAt ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .apostolicParticipation c.role.baptismalPerson.assessedAt

def ActualDoctrineKnowledgeAcquisitionByCanon229p1 (c : LayDoctrineFormationCase) : Prop :=
  AdaptedDoctrineKnowledgeByCanon229p1 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.acquisition c.role.baptismalPerson.assessedAt ∧
  c.acquiredKnowledge c.acquisition c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge c.role.baptismalPerson.assessedAt

theorem lay_doctrine_formation_serves_life_and_apostolate
    (c : LayDoctrineFormationCase) (purpose : DoctrineFormationPurposesByCanon229p1 c) :
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .livingAccordingToDoctrine c.role.baptismalPerson.assessedAt ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .proclaimingDoctrine c.role.baptismalPerson.assessedAt ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .defendingDoctrineWhenNeeded c.role.baptismalPerson.assessedAt ∧
  c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .apostolicParticipation c.role.baptismalPerson.assessedAt :=
  purpose.2

inductive SacredStudiesInstitutionKind where
  | ecclesiasticalUniversity | ecclesiasticalFaculty | instituteOfReligiousSciences
  deriving DecidableEq, Repr

structure SacredStudiesCase where
  role : EcclesialRoleCase
  teachingInstitution : InstitutionId
  institutionKind : SacredStudiesInstitutionKind
  program : String
  sacredScience : String
  lecture : EventId
  degree : String
  awardingInstitution : InstitutionId
  degreeAward : EventId
  recognizedInstitutionKind : InstitutionId -> SacredStudiesInstitutionKind -> Instant -> Prop
  teachesFullerSacredScienceKnowledge : InstitutionId -> String -> String -> Instant -> Prop
  academicDegreeRouteThroughProgram : InstitutionId -> InstitutionId -> String -> String -> String -> Instant -> Prop
  attendsLecture : EventId -> PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop
  applicableAcademicDegreeConditionsMet : PhysicalPersonId -> InstitutionId -> InstitutionId -> String -> String -> String -> Instant -> Prop
  competentDegreeAwardingInstitution : InstitutionId -> String -> String -> Instant -> Prop
  degreeGranted : EventId -> InstitutionId -> PhysicalPersonId -> InstitutionId -> String -> String -> String -> Instant -> Prop

def SacredStudiesByCanon229p2 (c : SacredStudiesCase) : Prop :=
  LayClassificationByCanon207p1 c.role

def SacredStudiesInstitutionalScopeByCanon229p2 (c : SacredStudiesCase) : Prop :=
  SacredStudiesByCanon229p2 c ∧
  c.recognizedInstitutionKind c.teachingInstitution c.institutionKind c.role.baptismalPerson.assessedAt ∧
  c.teachesFullerSacredScienceKnowledge c.teachingInstitution c.program c.sacredScience c.role.baptismalPerson.assessedAt

def SacredLectureAttendanceRightByCanon229p2 (c : SacredStudiesCase) : Prop :=
  SacredStudiesInstitutionalScopeByCanon229p2 c

/-- The opportunity to pursue an academic degree through the study program
does not grant it automatically or independently of the academic conditions. -/
def SacredDegreePursuitRightByCanon229p2 (c : SacredStudiesCase) : Prop :=
  SacredStudiesInstitutionalScopeByCanon229p2 c ∧
  c.academicDegreeRouteThroughProgram c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt

def ActualSacredLectureAttendanceByCanon229p2 (c : SacredStudiesCase) : Prop :=
  SacredLectureAttendanceRightByCanon229p2 c ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.lecture c.role.baptismalPerson.assessedAt ∧
  c.attendsLecture c.lecture c.role.baptismalPerson.person c.teachingInstitution c.program c.sacredScience c.role.baptismalPerson.assessedAt

def ActualSacredDegreeConferralByCanon229p2 (c : SacredStudiesCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.degreeAward c.role.baptismalPerson.assessedAt ∧
  c.degreeGranted c.degreeAward c.awardingInstitution c.role.baptismalPerson.person c.teachingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt

def QualifiedSacredDegreeConferralByCanon229p2 (c : SacredStudiesCase) : Prop :=
  SacredDegreePursuitRightByCanon229p2 c ∧
  c.applicableAcademicDegreeConditionsMet c.role.baptismalPerson.person c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt ∧
  c.competentDegreeAwardingInstitution c.awardingInstitution c.sacredScience c.degree c.role.baptismalPerson.assessedAt ∧
  ActualSacredDegreeConferralByCanon229p2 c

theorem layperson_may_acquire_fuller_sacred_studies
    (c : SacredStudiesCase) (scope : SacredStudiesInstitutionalScopeByCanon229p2 c)
    (degreeRoute : c.academicDegreeRouteThroughProgram c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt) :
    SacredLectureAttendanceRightByCanon229p2 c ∧ SacredDegreePursuitRightByCanon229p2 c :=
  ⟨scope, scope, degreeRoute⟩

structure SacredTeachingMandateCase where
  role : EcclesialRoleCase
  science : String
  teachingInstitution : InstitutionId
  teachingScope : String
  authority : Sum PhysicalPersonId InstitutionId
  mandate : EventId
  sacredScience : InstitutionId -> String -> Prop
  requisitesForSuitabilityDetermined : InstitutionId -> String -> String -> Instant -> Prop
  requisiteSuitabilityPrescriptsObserved : PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop
  legitimateEcclesiasticalMandatingAuthority : Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop
  receivedTeachingMandateFrom : EventId -> PhysicalPersonId -> Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop

/-- Qualification to receive a sacred-sciences teaching mandate is
conditional on the prescribed suitability requirements for this person and
teaching scope. It does not establish receipt or actual teaching. -/
def TeachingMandateByCanon229p3 (c : SacredTeachingMandateCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.sacredScience c.teachingInstitution c.science ∧
  c.requisitesForSuitabilityDetermined c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt ∧
  c.requisiteSuitabilityPrescriptsObserved c.role.baptismalPerson.person c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt

def ActualTeachingMandateReceiptByCanon229p3 (c : SacredTeachingMandateCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.mandate c.role.baptismalPerson.assessedAt ∧
  c.receivedTeachingMandateFrom c.mandate c.role.baptismalPerson.person c.authority c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt

def QualifiedTeachingMandateReceiptByCanon229p3 (c : SacredTeachingMandateCase) : Prop :=
  TeachingMandateByCanon229p3 c ∧
  c.legitimateEcclesiasticalMandatingAuthority c.authority c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt ∧
  ActualTeachingMandateReceiptByCanon229p3 c

theorem sacred_teaching_mandate_requires_suitability
    (c : SacredTeachingMandateCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (science : c.sacredScience c.teachingInstitution c.science)
    (determined : c.requisitesForSuitabilityDetermined c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)
    (observed : c.requisiteSuitabilityPrescriptsObserved c.role.baptismalPerson.person c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt) :
    TeachingMandateByCanon229p3 c :=
  ⟨lay, science, determined, observed⟩

inductive StableLayMinistryKind where
  | lector | acolyte
  deriving DecidableEq, Repr

inductive StableMinistrySexClassification where
  | male | female | unclassified
  deriving DecidableEq, Repr

inductive StableMinistryFinancialBasis where
  | conferralAlone | independentBasis
  deriving DecidableEq, Repr

inductive StableMinistryFinancialKind where
  | support | remuneration
  deriving DecidableEq, Repr

structure StableLayMinistryCase where
  role : EcclesialRoleCase
  candidateSex : StableMinistrySexClassification
  ministry : StableLayMinistryKind
  conference : InstitutionId
  decree : String
  ageYearsAt : PhysicalPersonId -> Instant -> Nat
  rite : String
  institutingAuthority : Sum PhysicalPersonId InstitutionId
  conferralEvent : EventId
  conferenceDecreeGoverns : InstitutionId -> InstitutionId -> String -> StableLayMinistryKind -> Instant -> Prop
  ageMeetsDecree : InstitutionId -> String -> StableLayMinistryKind -> Nat -> Instant -> Prop
  qualificationsMeetDecree : PhysicalPersonId -> InstitutionId -> String -> StableLayMinistryKind -> Instant -> Prop
  prescribedLiturgicalRiteFor : InstitutionId -> StableLayMinistryKind -> String -> Instant -> Prop
  competentToInstitute : Sum PhysicalPersonId InstitutionId -> InstitutionId -> StableLayMinistryKind -> Instant -> Prop
  stableConferralByRite : EventId -> Sum PhysicalPersonId InstitutionId -> PhysicalPersonId -> InstitutionId -> StableLayMinistryKind -> String -> Instant -> Prop

/-- Common lay candidacy and conference qualifications in the original
1983 and registered 2021 wording. The version-specific candidate
qualification and actual conferral are assessed separately. -/
def LayCandidateMeetsStableMinistryDecree (c : StableLayMinistryCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree c.ministry c.role.baptismalPerson.assessedAt ∧
  c.ageMeetsDecree c.conference c.decree c.ministry (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt ∧
  c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree c.ministry c.role.baptismalPerson.assessedAt

/-- The 2021 replacement uses Laici, without the earlier sex qualification.
Actual conferral by the prescribed rite remains distinct from eligibility. -/
def StableLectorAcolyteBySpiritusDomini2021 (c : StableLayMinistryCase) : Prop :=
  LayCandidateMeetsStableMinistryDecree c

def ActualStableMinistryConferralByCanon230p1 (c : StableLayMinistryCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.conferralEvent c.role.baptismalPerson.assessedAt ∧
  c.stableConferralByRite c.conferralEvent c.institutingAuthority c.role.baptismalPerson.person
    c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt

def QualifiedStableMinistryConferralBySpiritusDomini2021 (c : StableLayMinistryCase) : Prop :=
  StableLectorAcolyteBySpiritusDomini2021 c ∧
  c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt ∧
  c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church c.ministry c.role.baptismalPerson.assessedAt ∧
  ActualStableMinistryConferralByCanon230p1 c

/-- Conferral itself supplies neither support nor remuneration entitlement.
The source-specific denial does not exclude other independent legal grounds. -/
inductive FinancialEntitlementExcludedBySpiritusDomini2021 (c : StableLayMinistryCase) :
    StableMinistryFinancialBasis -> StableMinistryFinancialKind -> Prop where
  | conferralAlone (kind : StableMinistryFinancialKind) :
      QualifiedStableMinistryConferralBySpiritusDomini2021 c ->
      FinancialEntitlementExcludedBySpiritusDomini2021 c .conferralAlone kind

theorem spiritus_domini_2021_qualification_requires_conference_decree_age_and_qualities
    (c : StableLayMinistryCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (decree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree c.ministry c.role.baptismalPerson.assessedAt)
    (age : c.ageMeetsDecree c.conference c.decree c.ministry (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt)
    (qualities : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree c.ministry c.role.baptismalPerson.assessedAt) :
    StableLectorAcolyteBySpiritusDomini2021 c :=
  ⟨lay, decree, age, qualities⟩

/-- The pinned Vatican archive already reflects the 2021 replacement.
This separately named archive witness shares the 2021 source-relative model,
and is not the 1983 original male-specific rule. -/
def StableLectorAcolyteByCanon230p1 (c : StableLayMinistryCase) : Prop :=
  StableLectorAcolyteBySpiritusDomini2021 c

theorem archive_2021_stable_ministry_matches_spiritus_domini
    (c : StableLayMinistryCase) :
    StableLectorAcolyteByCanon230p1 c <-> StableLectorAcolyteBySpiritusDomini2021 c :=
  Iff.rfl

/-- The original 1983 AAS wording has the additional Viri laici
qualification. This is candidacy under the supplied historical source,
independent of the actual act of institution. -/
def StableLectorAcolyteByCanon230p1Original1983 (c : StableLayMinistryCase) : Prop :=
  c.candidateSex = .male ∧ LayCandidateMeetsStableMinistryDecree c

/-- The historical institution uses the prescribed rite for the
particular ministry, the competent instituting authority, and the actual
stable conferral. This source-relative route does not select an operative
version, establish an obligation to confer, or determine general validity. -/
def QualifiedStableMinistryConferralByCanon230p1Original1983 (c : StableLayMinistryCase) : Prop :=
  StableLectorAcolyteByCanon230p1Original1983 c ∧
  c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt ∧
  c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church c.ministry c.role.baptismalPerson.assessedAt ∧
  ActualStableMinistryConferralByCanon230p1 c

/-- The financial consequence concerns conferral alone. Support and
remuneration may have independent bases outside this historical provision. -/
inductive FinancialEntitlementExcludedByCanon230p1Original1983 (c : StableLayMinistryCase) :
    StableMinistryFinancialBasis -> StableMinistryFinancialKind -> Prop where
  | conferralAlone (kind : StableMinistryFinancialKind) :
      QualifiedStableMinistryConferralByCanon230p1Original1983 c ->
      FinancialEntitlementExcludedByCanon230p1Original1983 c .conferralAlone kind

theorem original_1983_stable_ministry_conferral_requires_male_lay_candidate
    (c : StableLayMinistryCase) (h : QualifiedStableMinistryConferralByCanon230p1Original1983 c) :
    c.candidateSex = .male ∧ LayClassificationByCanon207p1 c.role :=
  ⟨h.1.1, h.1.2.1⟩

theorem original_1983_conferral_alone_excludes_support_and_remuneration_entitlement
    (c : StableLayMinistryCase) (h : QualifiedStableMinistryConferralByCanon230p1Original1983 c) :
    FinancialEntitlementExcludedByCanon230p1Original1983 c .conferralAlone .support ∧
      FinancialEntitlementExcludedByCanon230p1Original1983 c .conferralAlone .remuneration :=
  ⟨.conferralAlone .support h, .conferralAlone .remuneration h⟩

inductive TemporaryLiturgicalRole where
  | lector | commentator | cantor | altarServer | other (name : String)
  deriving DecidableEq, Repr

structure TemporaryLiturgicalCase where
  role : EcclesialRoleCase
  candidateSex : StableMinistrySexClassification
  diocese : InstitutionId
  liturgicalAction : EventId
  function : TemporaryLiturgicalRole
  designation : EventId
  designationAt : Instant
  designatingAuthority : Sum PhysicalPersonId InstitutionId
  bishop : PhysicalPersonId
  bishopDecision : EventId
  bishopDecisionAt : Instant
  actionInDiocese : EventId -> InstitutionId -> Instant -> Prop
  competentToDesignate : Sum PhysicalPersonId InstitutionId -> InstitutionId -> TemporaryLiturgicalRole -> Instant -> Prop
  temporaryDesignationFor : EventId -> Sum PhysicalPersonId InstitutionId -> PhysicalPersonId -> InstitutionId -> EventId -> TemporaryLiturgicalRole -> Instant -> Instant -> Prop
  functionPermittedByLaw : PhysicalPersonId -> InstitutionId -> EventId -> TemporaryLiturgicalRole -> Instant -> Prop
  otherFunctionDistinct : String -> EventId -> Instant -> Prop
  diocesanBishopAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  conferenceOpinionHeard : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  bishopPolicyPermits : EventId -> PhysicalPersonId -> InstitutionId -> StableMinistrySexClassification -> EventId -> Instant -> Prop
  functionPerformed : EventId -> PhysicalPersonId -> InstitutionId -> TemporaryLiturgicalRole -> Instant -> Prop
  femaleAltarPermissionForParticularReasons : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  maleServerGroupsContinuedAndSupported : InstitutionId -> Instant -> Prop
  femaleAltarPermissionExplainedToFaithful : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop

/-- The candidacy assessment concerns a particular liturgical action.
Temporary deputation is a distinct actual act by an appropriately competent
person or institution, not stable institution under paragraph 1. -/
def ActualTemporaryDesignationByCanon230p2 (c : TemporaryLiturgicalCase) : Prop :=
  c.designationAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.designation c.designationAt ∧
  c.competentToDesignate c.designatingAuthority c.diocese c.function c.designationAt ∧
  c.temporaryDesignationFor c.designation c.designatingAuthority c.role.baptismalPerson.person
    c.diocese c.liturgicalAction c.function c.designationAt c.role.baptismalPerson.assessedAt

def TemporaryLectorPermissionByCanon230p2 (c : TemporaryLiturgicalCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.function = .lector ∧
  c.actionInDiocese c.liturgicalAction c.diocese c.role.baptismalPerson.assessedAt ∧
  ActualTemporaryDesignationByCanon230p2 c

/-- The authentic interpretation approved 11 July 1992 includes altar
service subject to the forthcoming instructions. The 15 March 1994
circular identifies diocesan discretion after conference consultation.
These predicates concern the permission operative for this candidate and
action, not a general right of the candidate to exercise the function. -/
def AltarServicePermissionByAuthenticInterpretation230p2 (c : TemporaryLiturgicalCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.function = .altarServer ∧
  c.actionInDiocese c.liturgicalAction c.diocese c.role.baptismalPerson.assessedAt ∧
  c.functionPermittedByLaw c.role.baptismalPerson.person c.diocese c.liturgicalAction c.function c.role.baptismalPerson.assessedAt ∧
  ActualTemporaryDesignationByCanon230p2 c ∧
  c.bishopDecisionAt.tick <= c.role.baptismalPerson.assessedAt.tick ∧
  c.role.baptismalPerson.facts.facts.eventOccurred c.bishopDecision c.bishopDecisionAt ∧
  c.diocesanBishopAt c.bishop c.diocese c.bishopDecisionAt ∧
  c.conferenceOpinionHeard c.bishopDecision c.bishop c.diocese c.bishopDecisionAt ∧
  c.bishopPolicyPermits c.bishopDecision c.bishop c.diocese c.candidateSex
    c.liturgicalAction c.role.baptismalPerson.assessedAt

def OtherLiturgicalFunctionPermissionByCanon230p2 (c : TemporaryLiturgicalCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.actionInDiocese c.liturgicalAction c.diocese c.role.baptismalPerson.assessedAt ∧
  c.functionPermittedByLaw c.role.baptismalPerson.person c.diocese c.liturgicalAction c.function c.role.baptismalPerson.assessedAt ∧
  match c.function with
  | .lector => False
  | .commentator | .cantor => True
  | .altarServer => AltarServicePermissionByAuthenticInterpretation230p2 c
  | .other name => c.otherFunctionDistinct name c.liturgicalAction c.role.baptismalPerson.assessedAt

def TemporaryLiturgicalFunctionByCanon230p2 (c : TemporaryLiturgicalCase) : Prop :=
  TemporaryLectorPermissionByCanon230p2 c ∨ OtherLiturgicalFunctionPermissionByCanon230p2 c

def ActualTemporaryLiturgicalFunctionByCanon230p2 (c : TemporaryLiturgicalCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.liturgicalAction c.role.baptismalPerson.assessedAt ∧
  c.functionPerformed c.liturgicalAction c.role.baptismalPerson.person c.diocese c.function c.role.baptismalPerson.assessedAt

inductive AltarServiceEntitlementBasis where
  | temporaryDesignationAlone | independentBasis
  deriving DecidableEq, Repr

/-- The 1994 circular expressly distinguishes permission from a right to
exercise the function; this consequence is specific to that permission. -/
inductive AltarServiceEntitlementExcludedByAuthenticInterpretation230p2
    (c : TemporaryLiturgicalCase) : AltarServiceEntitlementBasis -> Prop where
  | designationAlone : AltarServicePermissionByAuthenticInterpretation230p2 c ->
      AltarServiceEntitlementExcludedByAuthenticInterpretation230p2 c .temporaryDesignationAlone

/-- Ancillary circular duties do not turn permission into mandatory admission.
Continuing and supporting boys' server groups is distinct from their actual
continuation and from the separate permission of women. -/
def MaleServerGroupSupportDutyByCircular230p2 (c : TemporaryLiturgicalCase) : Prop :=
  c.diocesanBishopAt c.bishop c.diocese c.role.baptismalPerson.assessedAt

def FemaleAltarPermissionExplanationDutyByCircular230p2 (c : TemporaryLiturgicalCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.bishopDecision c.bishopDecisionAt ∧
  c.diocesanBishopAt c.bishop c.diocese c.bishopDecisionAt ∧
  c.femaleAltarPermissionForParticularReasons c.bishopDecision c.bishop c.diocese c.bishopDecisionAt

theorem canon230p2_temporary_lector_designation_and_other_lawful_functions
    (c : TemporaryLiturgicalCase)
    (h : TemporaryLectorPermissionByCanon230p2 c ∨ OtherLiturgicalFunctionPermissionByCanon230p2 c) :
    TemporaryLiturgicalFunctionByCanon230p2 c := h

inductive MaleAltarServerGroup where
  | men | boys
  deriving DecidableEq, Repr

structure FemaleAltarServiceAuthorizationCase where
  facts : CoherentFacts
  authorization : EventId
  bishop : PhysicalPersonId
  diocese : InstitutionId
  issuedAt : Instant
  assessedAt : Instant
  diocesanBishopAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  authorizesFemaleAltarService : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  letterApplicationEstablishedAt : EventId -> InstitutionId -> Instant -> Prop
  authorizationContentsReviewedAt : EventId -> InstitutionId -> Instant -> Prop
  priestOfDioceseAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  authorizationRequiresFemaleServers : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  authorizationExcludesFromAltarService : EventId -> InstitutionId -> MaleAltarServerGroup -> Instant -> Prop

/-- A source-relative application of the 27 July 2001 letter to an actual
diocesan authorization. Applicability to the particular authorization is
supplied. The condition is independent of any individual deputation or
altar service and of the authorization's compliance with the limits. -/
def LimitsApplyByAltarServiceLetter2001 (c : FemaleAltarServiceAuthorizationCase) : Prop :=
  c.issuedAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.authorization c.issuedAt ∧
  c.diocesanBishopAt c.bishop c.diocese c.issuedAt ∧
  c.authorizesFemaleAltarService c.authorization c.bishop c.diocese c.issuedAt ∧
  c.letterApplicationEstablishedAt c.authorization c.diocese c.assessedAt

/-- The prohibition concerns requiring a priest of this diocese to use
female altar servers through this authorization. -/
def CompulsionProhibitedByAltarServiceLetter2001
    (c : FemaleAltarServiceAuthorizationCase) (priest : PhysicalPersonId) : Prop :=
  LimitsApplyByAltarServiceLetter2001 c ∧ c.priestOfDioceseAt priest c.diocese c.assessedAt

/-- The separately published application protects men and boys against
exclusion as eligible groups by this authorization. Individual selection,
qualification and entitlement are separate questions. -/
def ExclusionProhibitedByAltarServiceLetter2001
    (c : FemaleAltarServiceAuthorizationCase) (_group : MaleAltarServerGroup) : Prop :=
  LimitsApplyByAltarServiceLetter2001 c

def AuthorizationMeetsAltarServiceLetter2001Limits (c : FemaleAltarServiceAuthorizationCase) : Prop :=
  LimitsApplyByAltarServiceLetter2001 c ∧
  c.authorizationContentsReviewedAt c.authorization c.diocese c.assessedAt ∧
  (∀ priest, c.priestOfDioceseAt priest c.diocese c.assessedAt →
    ¬ c.authorizationRequiresFemaleServers c.authorization priest c.diocese c.assessedAt) ∧
  (∀ group, ¬ c.authorizationExcludesFromAltarService c.authorization c.diocese group c.assessedAt)

theorem altar_service_letter_2001_forbids_compulsion_and_exclusion
    (c : FemaleAltarServiceAuthorizationCase)
    (scope : LimitsApplyByAltarServiceLetter2001 c) :
    (∀ priest, c.priestOfDioceseAt priest c.diocese c.assessedAt →
      CompulsionProhibitedByAltarServiceLetter2001 c priest) ∧
    (∀ group, ExclusionProhibitedByAltarServiceLetter2001 c group) :=
  ⟨fun _ membership => ⟨scope, membership⟩, fun _ => scope⟩

/-- The case-level 1992/1994 permission and the 2001 policy conditions
are tested separately. The compared policy is the same local authorization
underlying the proposed female candidate's permission. -/
def FemaleAltarServiceMeetsLetter2001Limits
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase) : Prop :=
  AltarServicePermissionByAuthenticInterpretation230p2 candidate ∧
  candidate.candidateSex = .female ∧
  candidate.bishopDecision = c.authorization ∧ candidate.bishopDecisionAt = c.issuedAt ∧
  candidate.bishop = c.bishop ∧ candidate.diocese = c.diocese ∧
  candidate.role.baptismalPerson.assessedAt = c.assessedAt ∧
  AuthorizationMeetsAltarServiceLetter2001Limits c

theorem female_altar_service_letter_2001_scope_preserves_distinct_permission
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase)
    (h : FemaleAltarServiceMeetsLetter2001Limits c candidate) :
    AltarServicePermissionByAuthenticInterpretation230p2 candidate ∧
      AuthorizationMeetsAltarServiceLetter2001Limits c :=
  ⟨h.1, h.2.2.2.2.2.2.2⟩

inductive LaySupplyFunction where
  | ministryOfWord (reservedHomily : Bool)
  | presideLiturgicalPrayer (reservedPriestlyEucharisticPrayerOrAct : Bool)
  | conferBaptism
  | distributeHolyCommunion
  deriving DecidableEq, Repr

structure LaySupplyCase where
  role : EcclesialRoleCase
  community : InstitutionId
  action : EventId
  function : LaySupplyFunction
  churchNeedWarrants : InstitutionId -> EventId -> LaySupplyFunction -> Instant -> Prop
  ministersLacking : InstitutionId -> EventId -> LaySupplyFunction -> Instant -> Prop
  prescriptsPermit : PhysicalPersonId -> InstitutionId -> EventId -> LaySupplyFunction -> Instant -> Prop
  licitSubstituteBaptismRoute : PhysicalPersonId -> InstitutionId -> EventId -> Instant -> Prop
  institutedAcolyteAt : PhysicalPersonId -> Instant -> Prop
  holyCommunionDeputation : PhysicalPersonId -> InstitutionId -> EventId -> Instant -> Prop
  actualSupply : EventId -> PhysicalPersonId -> InstitutionId -> LaySupplyFunction -> Instant -> Prop

/-- The four functions named by c.230 §3 remain constrained by the
applicable law. The typed cross-canon facts are supplied for the identical
person and action, and do not certify the interpretation or validity of a
sacramental act. A homily reserved to a priest or deacon (c.767 §1), or a
prayer or act reserved to the priest celebrant (c.907), cannot be supplied
on this lay route. The baptism and communion facts refer to c.861 §2 and
c.910 §2 respectively. -/
def LaySupplyPrescriptsByCanon230p3 (c : LaySupplyCase) : Prop :=
  c.prescriptsPermit c.role.baptismalPerson.person c.community c.action c.function c.role.baptismalPerson.assessedAt ∧
  match c.function with
  | .ministryOfWord reserved => reserved = false
  | .presideLiturgicalPrayer reserved => reserved = false
  | .conferBaptism => c.licitSubstituteBaptismRoute c.role.baptismalPerson.person c.community c.action c.role.baptismalPerson.assessedAt
  | .distributeHolyCommunion =>
      c.institutedAcolyteAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt ∨
      c.holyCommunionDeputation c.role.baptismalPerson.person c.community c.action c.role.baptismalPerson.assessedAt

/-- Need of the Church, scarcity of ministers, and the relevant legal
prescripts permit the particular supply by a layperson. Stable institution
as a lector or acolyte is not a general prerequisite. -/
def LaySupplyByCanon230p3 (c : LaySupplyCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.churchNeedWarrants c.community c.action c.function c.role.baptismalPerson.assessedAt ∧
  c.ministersLacking c.community c.action c.function c.role.baptismalPerson.assessedAt ∧
  LaySupplyPrescriptsByCanon230p3 c

def ActualLaySupplyByCanon230p3 (c : LaySupplyCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.action c.role.baptismalPerson.assessedAt ∧
  c.actualSupply c.action c.role.baptismalPerson.person c.community c.function c.role.baptismalPerson.assessedAt

def QualifiedActualLaySupplyByCanon230p3 (c : LaySupplyCase) : Prop :=
  LaySupplyByCanon230p3 c ∧ ActualLaySupplyByCanon230p3 c

theorem lay_supply_requires_need_lack_and_legal_prescript
    (c : LaySupplyCase) (lay : LayClassificationByCanon207p1 c.role)
    (need : c.churchNeedWarrants c.community c.action c.function c.role.baptismalPerson.assessedAt)
    (lacking : c.ministersLacking c.community c.action c.function c.role.baptismalPerson.assessedAt)
    (law : LaySupplyPrescriptsByCanon230p3 c) : LaySupplyByCanon230p3 c :=
  ⟨lay, need, lacking, law⟩

inductive LayChurchServiceDuration where
  | permanent | temporary
  deriving DecidableEq, Repr

structure LayChurchServiceCase where
  role : EcclesialRoleCase
  churchInstitution : InstitutionId
  service : EventId
  function : String
  duration : LayChurchServiceDuration
  specialChurchServiceAt : PhysicalPersonId -> InstitutionId -> EventId -> String -> LayChurchServiceDuration -> Instant -> Prop
  formationAppropriateAndRequired : PhysicalPersonId -> InstitutionId -> EventId -> String -> String -> Instant -> Prop
  formationEvent : EventId
  acquiredFormation : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> String -> String -> Instant -> Prop
  performanceEvent : EventId
  performsFunction : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> String -> Instant -> Prop
  conscientiousPerformance : EventId -> PhysicalPersonId -> EventId -> String -> Instant -> Prop
  earnestPerformance : EventId -> PhysicalPersonId -> EventId -> String -> Instant -> Prop
  diligentPerformance : EventId -> PhysicalPersonId -> EventId -> String -> Instant -> Prop

/-- The scope of the duty is lay special service of the Church, permanent
or temporary. Being engaged in the service need not entail its performance. -/
def LaySpecialChurchServiceByCanon231p1 (c : LayChurchServiceCase) : Prop :=
  LayClassificationByCanon207p1 c.role ∧
  c.specialChurchServiceAt c.role.baptismalPerson.person c.churchInstitution c.service c.function c.duration c.role.baptismalPerson.assessedAt

def FormationDutyByCanon231p1 (c : LayChurchServiceCase) : Prop :=
  LaySpecialChurchServiceByCanon231p1 c

def FormationAcquisitionDutyByCanon231p1 (c : LayChurchServiceCase) (formation : String) : Prop :=
  FormationDutyByCanon231p1 c ∧
  c.formationAppropriateAndRequired c.role.baptismalPerson.person c.churchInstitution c.service c.function formation c.role.baptismalPerson.assessedAt

def ServicePerformanceDutyByCanon231p1 (c : LayChurchServiceCase) : Prop :=
  LaySpecialChurchServiceByCanon231p1 c

def ActualAppropriateFormationAcquisitionByCanon231p1 (c : LayChurchServiceCase) (formation : String) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.formationEvent c.role.baptismalPerson.assessedAt ∧
  c.acquiredFormation c.formationEvent c.role.baptismalPerson.person c.churchInstitution c.service c.function formation c.role.baptismalPerson.assessedAt

def SpecifiedFormationDutyFulfilledByCanon231p1 (c : LayChurchServiceCase) (formation : String) : Prop :=
  FormationAcquisitionDutyByCanon231p1 c formation ∧ ActualAppropriateFormationAcquisitionByCanon231p1 c formation

def ActualServicePerformanceByCanon231p1 (c : LayChurchServiceCase) : Prop :=
  c.role.baptismalPerson.facts.facts.eventOccurred c.performanceEvent c.role.baptismalPerson.assessedAt ∧
  c.performsFunction c.performanceEvent c.role.baptismalPerson.person c.churchInstitution c.service c.function c.role.baptismalPerson.assessedAt

/-- The three qualities are conjunctive and concern the same performance. -/
def ServicePerformanceDutyFulfilledByCanon231p1 (c : LayChurchServiceCase) : Prop :=
  ServicePerformanceDutyByCanon231p1 c ∧ ActualServicePerformanceByCanon231p1 c ∧
  c.conscientiousPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt ∧
  c.earnestPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt ∧
  c.diligentPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt

theorem special_church_service_requires_formation_and_diligence
    (c : LayChurchServiceCase) (service : LaySpecialChurchServiceByCanon231p1 c) :
    FormationDutyByCanon231p1 c ∧ ServicePerformanceDutyByCanon231p1 c :=
  ⟨service, service⟩

inductive LayServiceRemunerationBasis where
  | specialChurchService | stableMinistryConferralAlone
  deriving DecidableEq, Repr

inductive LayServiceBenefitKind where
  | socialProvision | socialSecurity | healthAssistance
  deriving DecidableEq, Repr

structure LayServiceRemunerationCase where
  service : LayChurchServiceCase
  basis : LayServiceRemunerationBasis
  arrangement : String
  payment : EventId
  amount : Nat
  currency : String
  remunerationAppropriateAndDecent : PhysicalPersonId -> InstitutionId -> EventId -> String -> Nat -> String -> Instant -> Prop
  providesDecentlyForOwnNeeds : PhysicalPersonId -> EventId -> String -> Nat -> String -> Instant -> Prop
  providesDecentlyForFamilyNeedsAsApplicable : PhysicalPersonId -> EventId -> String -> Nat -> String -> Instant -> Prop
  remunerationPrescriptsOfCivilLawObserved : PhysicalPersonId -> InstitutionId -> EventId -> String -> Nat -> String -> Instant -> Prop
  actualRemunerationPayment : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> String -> Nat -> String -> Instant -> Prop
  benefitArrangement : String
  benefitProvisionEvent : EventId
  benefitDulyProvided : EventId -> PhysicalPersonId -> InstitutionId -> EventId -> String -> LayServiceBenefitKind -> Instant -> Prop

/-- The special-service entitlement and the c.230 paragraph 1 exclusion
from stable conferral alone concern distinct bases. The scope of this
right does not establish an amount due without assessment of the legal
prescripts and the person's condition and needs. -/
def RemunerationByCanon231p2 (c : LayServiceRemunerationCase) : Prop :=
  LaySpecialChurchServiceByCanon231p1 c.service ∧ c.basis = .specialChurchService

def AdequateLawfulRemunerationByCanon231p2 (c : LayServiceRemunerationCase) : Prop :=
  c.remunerationAppropriateAndDecent c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt ∧
  c.providesDecentlyForOwnNeeds c.service.role.baptismalPerson.person c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt ∧
  c.providesDecentlyForFamilyNeedsAsApplicable c.service.role.baptismalPerson.person c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt ∧
  c.remunerationPrescriptsOfCivilLawObserved c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt

def ActualRemunerationPaymentByCanon231p2 (c : LayServiceRemunerationCase) : Prop :=
  c.service.role.baptismalPerson.facts.facts.eventOccurred c.payment c.service.role.baptismalPerson.assessedAt ∧
  c.actualRemunerationPayment c.payment c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt

def RemunerationRightFulfilledByCanon231p2 (c : LayServiceRemunerationCase) : Prop :=
  RemunerationByCanon231p2 c ∧ AdequateLawfulRemunerationByCanon231p2 c ∧ ActualRemunerationPaymentByCanon231p2 c

/-- Each benefit right is distinct from remuneration and from actual duly
made provision. This source does not set a uniform civil-law scheme. -/
def LayServiceBenefitRightByCanon231p2 (c : LayServiceRemunerationCase) (_kind : LayServiceBenefitKind) : Prop :=
  LaySpecialChurchServiceByCanon231p1 c.service

def ActualDueBenefitProvisionByCanon231p2 (c : LayServiceRemunerationCase) (kind : LayServiceBenefitKind) : Prop :=
  c.service.role.baptismalPerson.facts.facts.eventOccurred c.benefitProvisionEvent c.service.role.baptismalPerson.assessedAt ∧
  c.benefitDulyProvided c.benefitProvisionEvent c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.benefitArrangement kind c.service.role.baptismalPerson.assessedAt

def BenefitRightFulfilledByCanon231p2 (c : LayServiceRemunerationCase) (kind : LayServiceBenefitKind) : Prop :=
  LayServiceBenefitRightByCanon231p2 c kind ∧ ActualDueBenefitProvisionByCanon231p2 c kind

theorem lay_service_remuneration_respects_civil_law_condition
    (c : LayServiceRemunerationCase) (h : RemunerationRightFulfilledByCanon231p2 c) :
    c.remunerationPrescriptsOfCivilLawObserved c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt :=
  h.2.1.2.2.2

end CanonLaw.Stage4.FaithfulRights
