import CanonLaw.Stage4.PeopleOfGod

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

structure EcclesiasticalJudicialProtection where
  faithful : Prop
  hasCanonicalRight : Prop
  competentlySummoned : Prop
  competentEcclesiasticalForum : Prop
  lawfullyDefended : Prop
  judgedAccordingToLawAndEquity : Prop
  canonicalPenaltyImposed : Prop
  penaltyAccordingToLaw : Prop

def VindicationByCanon221p1 (c : EcclesiasticalJudicialProtection) : Prop :=
  (c.faithful ∧ c.hasCanonicalRight) →
    (c.competentEcclesiasticalForum ∧ c.lawfullyDefended)

def JudgmentByCanon221p2 (c : EcclesiasticalJudicialProtection) : Prop :=
  (c.faithful ∧ c.competentlySummoned) → c.judgedAccordingToLawAndEquity

theorem faithful_rights_are_vindicated_in_competent_forum
    (c : EcclesiasticalJudicialProtection) (h : VindicationByCanon221p1 c)
    (faithful : c.faithful) (right : c.hasCanonicalRight) :
    c.competentEcclesiasticalForum ∧ c.lawfullyDefended := h ⟨faithful, right⟩

theorem summoned_faithful_is_judged_by_law_applied_with_equity
    (c : EcclesiasticalJudicialProtection) (h : JudgmentByCanon221p2 c)
    (faithful : c.faithful) (summoned : c.competentlySummoned) :
    c.judgedAccordingToLawAndEquity := h ⟨faithful, summoned⟩

def PenaltyByCanon221p3 (c : EcclesiasticalJudicialProtection) : Prop :=
  c.canonicalPenaltyImposed → c.penaltyAccordingToLaw

theorem canonical_penalty_requires_legal_norm
    (c : EcclesiasticalJudicialProtection) (h : PenaltyByCanon221p3 c)
    (imposed : c.canonicalPenaltyImposed) : c.penaltyAccordingToLaw := h imposed

structure ChurchSupportDuties where
  faithful : Prop
  resourcesAvailableForWorship : Prop
  resourcesAvailableForApostolateAndCharity : Prop
  resourcesAvailableForDecentMinisterSupport : Prop
  promotesSocialJustice : Prop
  ownIncome : Prop
  assistsPoorFromOwnResources : Prop

def ChurchSupportByCanon222p1 (c : ChurchSupportDuties) : Prop :=
  c.faithful → (c.resourcesAvailableForWorship ∧
    c.resourcesAvailableForApostolateAndCharity ∧
    c.resourcesAvailableForDecentMinisterSupport)

theorem church_support_duty_names_worship_apostolate_and_ministers
    (c : ChurchSupportDuties) (h : ChurchSupportByCanon222p1 c)
    (faithful : c.faithful) :
    c.resourcesAvailableForWorship ∧ c.resourcesAvailableForApostolateAndCharity ∧
      c.resourcesAvailableForDecentMinisterSupport := h faithful

def SocialJusticeByCanon222p2 (c : ChurchSupportDuties) : Prop :=
  c.faithful → (c.promotesSocialJustice ∧
    (c.ownIncome → c.assistsPoorFromOwnResources))

theorem poor_assistance_is_conditioned_on_own_income
    (c : ChurchSupportDuties) (h : SocialJusticeByCanon222p2 c)
    (faithful : c.faithful) (income : c.ownIncome) :
    c.assistsPoorFromOwnResources := (h faithful).2 income

structure RightsExerciseCase where
  faithful : Prop
  commonGoodChurch : Prop
  respectsRightsOfOthers : Prop
  performsDutiesToOthers : Prop
  authorityActsForCommonGood : Prop
  ecclesiasticalAuthorityCompetent : Prop
  mayRegulateRightsExercise : Prop
  authorityRegulatesExercise : Prop

def ResponsibleRightsExerciseByCanon223p1 (c : RightsExerciseCase) : Prop :=
  c.faithful → (c.commonGoodChurch ∧ c.respectsRightsOfOthers ∧
    c.performsDutiesToOthers)

def EcclesiasticalRegulationByCanon223p2 (c : RightsExerciseCase) : Prop :=
  (c.ecclesiasticalAuthorityCompetent ∧ c.authorityActsForCommonGood) →
    c.mayRegulateRightsExercise

theorem authority_regulation_is_conditioned_by_competence_and_common_good
    (c : RightsExerciseCase) (h : EcclesiasticalRegulationByCanon223p2 c)
    (competent : c.ecclesiasticalAuthorityCompetent)
    (commonGood : c.authorityActsForCommonGood) : c.mayRegulateRightsExercise :=
  h ⟨competent, commonGood⟩

structure LayTitleScope where
  layFaithful : Prop
  commonFaithfulRights : Prop
  additionalTitleIIRightsAndDuties : Prop

def LayTitleScopeByCanon224 (c : LayTitleScope) : Prop :=
  c.layFaithful → (c.commonFaithfulRights ∧ c.additionalTitleIIRightsAndDuties)

theorem lay_title_adds_to_common_faithful_rights
    (c : LayTitleScope) (h : LayTitleScopeByCanon224 c)
    (lay : c.layFaithful) :
    c.commonFaithfulRights ∧ c.additionalTitleIIRightsAndDuties := h lay

theorem private_rights_exercise_retains_common_good_constraints
    (c : RightsExerciseCase) (h : ResponsibleRightsExerciseByCanon223p1 c)
    (faithful : c.faithful) : c.commonGoodChurch ∧ c.respectsRightsOfOthers :=
  ⟨(h faithful).1, (h faithful).2.1⟩

structure LayStatusCase where
  baptized : Prop
  confirmed : Prop
  layState : Prop
  apostolicWork : Prop
  salvationMessageReachesAll : Prop
  onlyLayCanReachAudience : Prop
  temporalOrder : Prop
  imbuedWithGospel : Prop
  secularFunction : Prop
  witnessesChristInTemporalAndSecularWork : Prop

def LayApostolateByCanon225p1 (c : LayStatusCase) : Prop :=
  (c.baptized ∧ c.confirmed ∧ c.layState) →
    (c.apostolicWork ∧ c.salvationMessageReachesAll)

def LayTemporalApostolateByCanon225p2 (c : LayStatusCase) : Prop :=
  (c.layState ∧ c.temporalOrder ∧ c.secularFunction) →
    (c.imbuedWithGospel ∧ c.witnessesChristInTemporalAndSecularWork)

theorem lay_apostolate_is_rooted_in_baptism_and_confirmation
    (c : LayStatusCase) (h : LayApostolateByCanon225p1 c)
    (baptism : c.baptized) (confirmation : c.confirmed) (lay : c.layState) :
    c.apostolicWork := (h ⟨baptism, confirmation, lay⟩).1

theorem canon225p2_lay_temporal_apostolate_imbues_and_witnesses_in_secular_work
    (c : LayStatusCase) (h : LayTemporalApostolateByCanon225p2 c)
    (lay : c.layState) (order : c.temporalOrder) (secularWork : c.secularFunction) :
    c.imbuedWithGospel ∧ c.witnessesChristInTemporalAndSecularWork := h ⟨lay, order, secularWork⟩

structure FamilyVocationCase where
  spouseOrParent : Prop
  maritalVocation : Prop
  buildsPeopleOfGodThroughFamily : Prop
  parentOfChild : Prop
  rightToEducate : Prop
  graveDutyToEducate : Prop
  christianEducationAccordingToChurchDoctrine : Prop

def FamilyVocationByCanon226p1 (c : FamilyVocationCase) : Prop :=
  (c.spouseOrParent ∧ c.maritalVocation) → c.buildsPeopleOfGodThroughFamily

theorem marital_vocation_builds_up_people_of_god
    (c : FamilyVocationCase) (h : FamilyVocationByCanon226p1 c)
    (spouse : c.spouseOrParent) (vocation : c.maritalVocation) :
    c.buildsPeopleOfGodThroughFamily := h ⟨spouse, vocation⟩

def ParentalEducationByCanon226p2 (c : FamilyVocationCase) : Prop :=
  c.parentOfChild →
    (c.rightToEducate ∧ c.graveDutyToEducate ∧
      c.christianEducationAccordingToChurchDoctrine)

theorem parents_hold_both_education_right_and_duty
    (c : FamilyVocationCase) (h : ParentalEducationByCanon226p2 c)
    (parent : c.parentOfChild) : c.rightToEducate ∧ c.graveDutyToEducate :=
  ⟨(h parent).1, (h parent).2.1⟩

structure CivilFreedomCase where
  layFaithful : Prop
  civilAffair : Prop
  freedomRecognizedByCivilSociety : Prop
  actionImbuedWithGospel : Prop
  heedsMagisterialDoctrine : Prop
  expressesOpinion : Prop
  presentsOwnOpinionAsChurchDoctrine : Prop

def CivilFreedomByCanon227 (c : CivilFreedomCase) : Prop :=
  (c.layFaithful ∧ c.civilAffair) →
    (c.freedomRecognizedByCivilSociety ∧
      (c.actionImbuedWithGospel ∧ c.heedsMagisterialDoctrine) ∧
      (c.expressesOpinion → ¬ c.presentsOwnOpinionAsChurchDoctrine))

theorem lay_opinion_must_not_be_falsely_attributed_to_church
    (c : CivilFreedomCase) (h : CivilFreedomByCanon227 c)
    (lay : c.layFaithful) (civilAffair : c.civilAffair)
    (opinion : c.expressesOpinion) :
    ¬ c.presentsOwnOpinionAsChurchDoctrine := (h ⟨lay, civilAffair⟩).2.2 opinion

structure LayOfficeAndConsultation where
  layPerson : Prop
  suitableForOffice : Prop
  officeAllowedByLaw : Prop
  admittedBySacredPastor : Prop
  necessaryKnowledge : Prop
  prudence : Prop
  integrity : Prop
  servesAsExpertOrAdvisor : Prop

def LayOfficeAdmissionByCanon228p1 (c : LayOfficeAndConsultation) : Prop :=
  (c.layPerson ∧ c.suitableForOffice ∧ c.officeAllowedByLaw) →
    c.admittedBySacredPastor

def LayAdvisorQualificationByCanon228p2 (c : LayOfficeAndConsultation) : Prop :=
  (c.layPerson ∧ c.necessaryKnowledge ∧ c.prudence ∧ c.integrity) →
    c.servesAsExpertOrAdvisor

theorem qualified_laypersons_can_assist_as_experts_or_advisors
    (c : LayOfficeAndConsultation) (h : LayAdvisorQualificationByCanon228p2 c)
    (lay : c.layPerson) (knowledge : c.necessaryKnowledge)
    (prudence : c.prudence) (integrity : c.integrity) : c.servesAsExpertOrAdvisor :=
  h ⟨lay, knowledge, prudence, integrity⟩

theorem lay_office_requires_suitability_and_legal_openness
    (c : LayOfficeAndConsultation) (h : LayOfficeAdmissionByCanon228p1 c)
    (lay : c.layPerson) (suitable : c.suitableForOffice)
    (allowed : c.officeAllowedByLaw) : c.admittedBySacredPastor :=
  h ⟨lay, suitable, allowed⟩

structure LayDoctrineFormation where
  layPerson : Prop
  capacityAndCondition : Prop
  acquiresChristianDoctrine : Prop
  livesDoctrine : Prop
  announcesDoctrine : Prop
  defendsDoctrineWhenNeeded : Prop
  sacredStudiesAccess : Prop
  followsRequiredSuitability : Prop
  receivesLegitimateTeachingMandate : Prop

def DoctrineFormationByCanon229p1 (c : LayDoctrineFormation) : Prop :=
  c.layPerson → (c.capacityAndCondition ∧ c.acquiresChristianDoctrine ∧
    c.livesDoctrine ∧ c.announcesDoctrine ∧ c.defendsDoctrineWhenNeeded)

theorem lay_doctrine_formation_serves_life_and_apostolate
    (c : LayDoctrineFormation) (h : DoctrineFormationByCanon229p1 c)
    (lay : c.layPerson) :
    c.acquiresChristianDoctrine ∧ c.livesDoctrine ∧ c.announcesDoctrine ∧
      c.defendsDoctrineWhenNeeded := (h lay).2

def SacredStudiesByCanon229p2 (c : LayDoctrineFormation) : Prop :=
  c.layPerson → c.sacredStudiesAccess

theorem layperson_may_acquire_fuller_sacred_studies
    (c : LayDoctrineFormation) (h : SacredStudiesByCanon229p2 c)
    (lay : c.layPerson) : c.sacredStudiesAccess := h lay

def TeachingMandateByCanon229p3 (c : LayDoctrineFormation) : Prop :=
  (c.layPerson ∧ c.followsRequiredSuitability) → c.receivesLegitimateTeachingMandate

theorem sacred_teaching_mandate_requires_suitability
    (c : LayDoctrineFormation) (h : TeachingMandateByCanon229p3 c)
    (lay : c.layPerson) (suitable : c.followsRequiredSuitability) :
    c.receivesLegitimateTeachingMandate := h ⟨lay, suitable⟩

structure LayLiturgicalMinistry where
  layPerson : Prop
  ageFixedByConference : Prop
  qualificationsFixedByConference : Prop
  stableMinistry : Prop
  prescribedLiturgicalRite : Prop
  institutedByCompetentAuthority : Prop
  rightToSupportOrRemuneration : Prop
  temporaryLectorDesignation : Prop
  mayFulfillTemporaryLectorFunction : Prop
  otherLiturgicalFunction : Prop
  mayPerformOtherLiturgicalFunction : Prop
  functionPermittedByLaw : Prop
  needOfChurch : Prop
  ministersLacking : Prop
  performsSpecifiedMinisterialSupply : Prop

def StableLectorAcolyteByCanon230p1 (c : LayLiturgicalMinistry) : Prop :=
  (c.layPerson ∧ c.ageFixedByConference ∧ c.qualificationsFixedByConference ∧
    c.stableMinistry ∧ c.prescribedLiturgicalRite) →
    (c.institutedByCompetentAuthority ∧ ¬ c.rightToSupportOrRemuneration)

theorem stable_ministry_requires_conference_age_qualifications_and_liturgy
    (c : LayLiturgicalMinistry) (h : StableLectorAcolyteByCanon230p1 c)
    (lay : c.layPerson) (age : c.ageFixedByConference)
    (qualifications : c.qualificationsFixedByConference)
    (stable : c.stableMinistry) (rite : c.prescribedLiturgicalRite) :
    c.institutedByCompetentAuthority ∧ ¬ c.rightToSupportOrRemuneration :=
  h ⟨lay, age, qualifications, stable, rite⟩

def TemporaryLiturgicalFunctionByCanon230p2 (c : LayLiturgicalMinistry) : Prop :=
  ((c.layPerson ∧ c.temporaryLectorDesignation) → c.mayFulfillTemporaryLectorFunction) ∧
    ((c.layPerson ∧ c.otherLiturgicalFunction ∧ c.functionPermittedByLaw) →
      c.mayPerformOtherLiturgicalFunction)

theorem canon230p2_temporary_lector_designation_and_other_lawful_functions
    (c : LayLiturgicalMinistry) (h : TemporaryLiturgicalFunctionByCanon230p2 c)
    (lay : c.layPerson) (designated : c.temporaryLectorDesignation)
    (other : c.otherLiturgicalFunction) (lawful : c.functionPermittedByLaw) :
    c.mayFulfillTemporaryLectorFunction ∧ c.mayPerformOtherLiturgicalFunction :=
  ⟨h.1 ⟨lay, designated⟩, h.2 ⟨lay, other, lawful⟩⟩

def LaySupplyByCanon230p3 (c : LayLiturgicalMinistry) : Prop :=
  (c.needOfChurch ∧ c.ministersLacking ∧ c.functionPermittedByLaw) →
    c.performsSpecifiedMinisterialSupply

theorem lay_supply_requires_need_lack_and_legal_prescript
    (c : LayLiturgicalMinistry) (h : LaySupplyByCanon230p3 c)
    (need : c.needOfChurch) (lacking : c.ministersLacking)
    (law : c.functionPermittedByLaw) : c.performsSpecifiedMinisterialSupply :=
  h ⟨need, lacking, law⟩

structure LayChurchService where
  layPerson : Prop
  specialChurchService : Prop
  formationRequiredForFunction : Prop
  acquiresAppropriateFormation : Prop
  servesConscientiously : Prop
  servesDiligently : Prop
  civilLawObserved : Prop
  decentRemuneration : Prop
  socialAndHealthBenefits : Prop

def FormationDutyByCanon231p1 (c : LayChurchService) : Prop :=
  (c.layPerson ∧ c.specialChurchService ∧ c.formationRequiredForFunction) →
    (c.acquiresAppropriateFormation ∧ c.servesConscientiously ∧ c.servesDiligently)

theorem special_church_service_requires_formation_and_diligence
    (c : LayChurchService) (h : FormationDutyByCanon231p1 c)
    (lay : c.layPerson) (service : c.specialChurchService)
    (formationRequired : c.formationRequiredForFunction) :
    c.acquiresAppropriateFormation ∧ c.servesConscientiously ∧ c.servesDiligently :=
  h ⟨lay, service, formationRequired⟩

def RemunerationByCanon231p2 (c : LayChurchService) : Prop :=
  (c.layPerson ∧ c.specialChurchService ∧ c.civilLawObserved) →
    (c.decentRemuneration ∧ c.socialAndHealthBenefits)

theorem lay_service_remuneration_respects_civil_law_condition
    (c : LayChurchService) (h : RemunerationByCanon231p2 c)
    (lay : c.layPerson) (service : c.specialChurchService)
    (civilLaw : c.civilLawObserved) :
    c.decentRemuneration ∧ c.socialAndHealthBenefits := h ⟨lay, service, civilLaw⟩

end CanonLaw.Stage4.FaithfulRights
