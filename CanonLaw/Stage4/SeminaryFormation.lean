import CanonLaw.Stage4.ClericalIncardination
import CanonLaw.Stage4.CanonicalOfficeProvision

/-! Book II, cc.232-245. Formation obligations and institutional acts are
modeled with competence, exceptions, and duration conditions explicit. -/
namespace CanonLaw.Stage4.SeminaryFormation

open CanonLaw.Ontology

inductive SacredFormationAuthorityBasis where
  | churchOwnCompetence | ecclesialAuthorization | independentSacredFormationClaim
  deriving DecidableEq, Repr

structure SacredMinisterFormationRight where
  church : InstitutionId
  candidate : PhysicalPersonId
  sacredMinistry : String
  assessedAt : Instant
  provider : Sum PhysicalPersonId InstitutionId
  formationEvent : EventId
  facts : CoherentFacts
  isChurchAt : InstitutionId -> Instant -> Prop
  designatedForSacredMinistryAt : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  authorizedFormationProviderAt : Sum PhysicalPersonId InstitutionId -> InstitutionId -> PhysicalPersonId -> String -> Instant -> Prop
  formationOccurred : EventId -> Sum PhysicalPersonId InstitutionId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

/-- The Church itself has the duty and proper right of formation of those
identified as designated for sacred ministry. This source does not by
itself designate or ordain a candidate. -/
def SacredFormationSubjectByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  c.isChurchAt c.church c.assessedAt ∧
  c.designatedForSacredMinistryAt c.candidate c.church c.sacredMinistry c.assessedAt

def FormationDutyByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  SacredFormationSubjectByCanon232 c

def FormationRightByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  SacredFormationSubjectByCanon232 c

/-- The proper and exclusive competence does not exclude authorized
providers acting on behalf of the Church or decide rights to unrelated
secular education. The consequence concerns an independent claim to the
Church's specific sacred-ministry formation competence. -/
inductive FormationAuthorityExcludedByCanon232 (c : SacredMinisterFormationRight) : SacredFormationAuthorityBasis -> Prop where
  | independentSacredFormationClaim : FormationRightByCanon232 c ->
      FormationAuthorityExcludedByCanon232 c .independentSacredFormationClaim

def QualifiedFormationProviderByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  FormationRightByCanon232 c ∧
  c.authorizedFormationProviderAt c.provider c.church c.candidate c.sacredMinistry c.assessedAt

def ActualSacredMinistryFormationByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  c.facts.facts.eventOccurred c.formationEvent c.assessedAt ∧
  c.formationOccurred c.formationEvent c.provider c.candidate c.church c.sacredMinistry c.assessedAt

def QualifiedActualSacredMinistryFormationByCanon232 (c : SacredMinisterFormationRight) : Prop :=
  QualifiedFormationProviderByCanon232 c ∧ ActualSacredMinistryFormationByCanon232 c

theorem church_formation_right_is_proper_and_exclusive
    (c : SacredMinisterFormationRight) (h : SacredFormationSubjectByCanon232 c) :
    FormationDutyByCanon232 c ∧ FormationRightByCanon232 c ∧
      FormationAuthorityExcludedByCanon232 c .independentSacredFormationClaim :=
  ⟨h, h, .independentSacredFormationClaim h⟩

inductive VocationDutySubject where
  | wholeChristianCommunity (community : InstitutionId)
  | christianFamily (family : InstitutionId)
  | educator (person : PhysicalPersonId)
  | priest (person : PhysicalPersonId)
  | pastor (person : PhysicalPersonId)
  | diocesanBishop (person : PhysicalPersonId)
  deriving DecidableEq, Repr

inductive VocationDutyEmphasis where
  | wholeCommunity | especially | particularManner | especiallyPastors | foremostBishops
  deriving DecidableEq, Repr

structure VocationPromotionCase where
  subject : VocationDutySubject
  church : InstitutionId
  community : InstitutionId
  diocese : InstitutionId
  assessedAt : Instant
  facts : CoherentFacts
  subjectRoleAt : VocationDutySubject -> InstitutionId -> InstitutionId -> InstitutionId -> Instant -> Prop
  entrustedPeopleAt : PhysicalPersonId -> InstitutionId -> InstitutionId -> Instant -> Prop
  sufficientMinistryProvidedForUniversalChurch : InstitutionId -> Instant -> Prop
  promotionAct : EventId
  actuallyFostersVocations : EventId -> VocationDutySubject -> InstitutionId -> InstitutionId -> Instant -> Prop
  teachingAct : EventId
  taughtImportanceOfSacredMinistry : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  taughtNeedOfMinisters : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> Instant -> Prop
  initiative : String
  initiativeFostersVocations : String -> InstitutionId -> Instant -> Prop
  institutedProjectForVocations : String -> InstitutionId -> Instant -> Prop
  encouragementAct : EventId
  supportAct : EventId
  encouragedInitiative : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  supportedInitiative : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

def VocationDutyEmphasisByCanon233p1 (subject : VocationDutySubject) : VocationDutyEmphasis :=
  match subject with
  | .wholeChristianCommunity _ => .wholeCommunity
  | .christianFamily _ | .educator _ => .especially
  | .priest _ => .particularManner
  | .pastor _ => .especiallyPastors
  | .diocesanBishop _ => .foremostBishops

/-- Fostering vocations is a duty with the stated purpose of sufficiently
providing for the universal Church's sacred ministry. Actual recruitment
or provision of sufficient ministers is not inferred from that duty. -/
def CommunityVocationDutyByCanon233p1 (c : VocationPromotionCase) : Prop :=
  c.subjectRoleAt c.subject c.community c.diocese c.church c.assessedAt

def ActualVocationPromotionByCanon233p1 (c : VocationPromotionCase) : Prop :=
  c.facts.facts.eventOccurred c.promotionAct c.assessedAt ∧
  c.actuallyFostersVocations c.promotionAct c.subject c.community c.church c.assessedAt

def BishopVocationCareDutyByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  CommunityVocationDutyByCanon233p1 c ∧ c.subject = .diocesanBishop bishop

def BishopVocationTeachingDutyByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  BishopVocationCareDutyByCanon233p1 c bishop ∧
  c.entrustedPeopleAt bishop c.diocese c.community c.assessedAt

def ActualBishopVocationTeachingByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  c.facts.facts.eventOccurred c.teachingAct c.assessedAt ∧
  c.taughtImportanceOfSacredMinistry c.teachingAct bishop c.community c.assessedAt ∧
  c.taughtNeedOfMinisters c.teachingAct bishop c.community c.church c.assessedAt

def BishopVocationInitiativeDutyByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  BishopVocationCareDutyByCanon233p1 c bishop

/-- The duty to encourage and support initiatives specially emphasizes
instituted vocation projects, without limiting the duty to such projects. -/
def IdentifiedVocationInitiativeDutyByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  BishopVocationInitiativeDutyByCanon233p1 c bishop ∧ c.initiativeFostersVocations c.initiative c.diocese c.assessedAt

def EspeciallyInstitutedVocationProjectByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  IdentifiedVocationInitiativeDutyByCanon233p1 c bishop ∧ c.institutedProjectForVocations c.initiative c.diocese c.assessedAt

def ActualBishopEncouragementByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  c.facts.facts.eventOccurred c.encouragementAct c.assessedAt ∧
  c.encouragedInitiative c.encouragementAct bishop c.diocese c.initiative c.assessedAt

def ActualBishopSupportByCanon233p1 (c : VocationPromotionCase) (bishop : PhysicalPersonId) : Prop :=
  c.facts.facts.eventOccurred c.supportAct c.assessedAt ∧
  c.supportedInitiative c.supportAct bishop c.diocese c.initiative c.assessedAt

theorem christian_community_fosters_sacred_vocations
    (c : VocationPromotionCase) (h : c.subjectRoleAt c.subject c.community c.diocese c.church c.assessedAt) :
    CommunityVocationDutyByCanon233p1 c := h

inductive MatureVocationCareRole where
  | priest | diocesanBishop
  deriving DecidableEq, Repr

structure MatureVocationCareCase where
  caregiver : PhysicalPersonId
  caregiverRole : MatureVocationCareRole
  community : InstitutionId
  candidate : PhysicalPersonId
  sacredMinistry : String
  assessedAt : Instant
  facts : CoherentFacts
  caregiverRoleAt : PhysicalPersonId -> MatureVocationCareRole -> InstitutionId -> Instant -> Prop
  candidateIsManAt : PhysicalPersonId -> Instant -> Prop
  candidateOfMoreMatureAgeAt : PhysicalPersonId -> Instant -> Prop
  considersSelfCalledAt : PhysicalPersonId -> String -> Instant -> Prop
  wordAssistanceEvent : EventId
  deedAssistanceEvent : EventId
  preparationEvent : EventId
  prudentlyAssistedInWord : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  prudentlyAssistedInDeed : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  dulyPreparedCandidate : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

/-- The source expressly refers to men of more mature age who consider
 themselves called. The qualified age predicate supplies no invented
 numerical threshold, and self-assessment does not establish an objective
 vocation, designation, or suitability. Priests have this duty, with
 special emphasis on diocesan bishops. -/
def MatureCandidateCareByCanon233p2 (c : MatureVocationCareCase) : Prop :=
  c.caregiverRoleAt c.caregiver c.caregiverRole c.community c.assessedAt ∧
  c.candidateIsManAt c.candidate c.assessedAt ∧
  c.candidateOfMoreMatureAgeAt c.candidate c.assessedAt ∧
  c.considersSelfCalledAt c.candidate c.sacredMinistry c.assessedAt

def SpecialBishopMatureCandidateCareByCanon233p2 (c : MatureVocationCareCase) : Prop :=
  MatureCandidateCareByCanon233p2 c ∧ c.caregiverRole = .diocesanBishop

def ActualPrudentWordAssistanceByCanon233p2 (c : MatureVocationCareCase) : Prop :=
  c.facts.facts.eventOccurred c.wordAssistanceEvent c.assessedAt ∧
  c.prudentlyAssistedInWord c.wordAssistanceEvent c.caregiver c.candidate c.community c.sacredMinistry c.assessedAt

def ActualPrudentDeedAssistanceByCanon233p2 (c : MatureVocationCareCase) : Prop :=
  c.facts.facts.eventOccurred c.deedAssistanceEvent c.assessedAt ∧
  c.prudentlyAssistedInDeed c.deedAssistanceEvent c.caregiver c.candidate c.community c.sacredMinistry c.assessedAt

def ActualDueCandidatePreparationByCanon233p2 (c : MatureVocationCareCase) : Prop :=
  c.facts.facts.eventOccurred c.preparationEvent c.assessedAt ∧
  c.dulyPreparedCandidate c.preparationEvent c.candidate c.community c.sacredMinistry c.assessedAt

def MatureCandidateCareFulfilledByCanon233p2 (c : MatureVocationCareCase) : Prop :=
  MatureCandidateCareByCanon233p2 c ∧ ActualPrudentWordAssistanceByCanon233p2 c ∧
  ActualPrudentDeedAssistanceByCanon233p2 c ∧ ActualDueCandidatePreparationByCanon233p2 c

theorem mature_candidate_is_prudently_assisted_and_prepared
    (c : MatureVocationCareCase) (h : MatureCandidateCareFulfilledByCanon233p2 c) :
    ActualPrudentWordAssistanceByCanon233p2 c ∧ ActualPrudentDeedAssistanceByCanon233p2 c ∧
    ActualDueCandidatePreparationByCanon233p2 c := h.2

inductive MinorSeminaryInstitutionKind where
  | minorSeminary | similarInstitution
  deriving DecidableEq, Repr

structure MinorSeminaryInstitutionCase where
  institution : InstitutionId
  kind : MinorSeminaryInstitutionKind
  diocese : InstitutionId
  assessedAt : Instant
  facts : CoherentFacts
  bishop : PhysicalPersonId
  classificationAt : InstitutionId -> MinorSeminaryInstitutionKind -> InstitutionId -> Instant -> Prop
  institutionExistsAt : InstitutionId -> InstitutionId -> Instant -> Prop
  preservationAct : EventId
  fosteringAct : EventId
  preservedInstitution : EventId -> InstitutionId -> InstitutionId -> Instant -> Prop
  fosteredInstitution : EventId -> InstitutionId -> InstitutionId -> Instant -> Prop
  educationalProgram : String
  specialReligiousFormation : InstitutionId -> InstitutionId -> String -> Instant -> Prop
  humanisticInstruction : InstitutionId -> InstitutionId -> String -> Instant -> Prop
  scientificInstruction : InstitutionId -> InstitutionId -> String -> Instant -> Prop
  programForFosteringVocations : InstitutionId -> InstitutionId -> String -> Instant -> Prop
  judgment : EventId
  judgmentAt : Instant
  diocesanBishopAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  judgedExpedientToErect : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> MinorSeminaryInstitutionKind -> Instant -> Prop
  judgmentOperativeAt : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> Instant -> Prop
  provisionAct : EventId
  providedForErection : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> MinorSeminaryInstitutionKind -> Instant -> Prop
  erectionAct : EventId
  institutionErected : EventId -> InstitutionId -> InstitutionId -> MinorSeminaryInstitutionKind -> Instant -> Prop

/-- Preservation and fostering concern existing minor seminaries or
similar institutions. Provision of the required educational program is
also a duty rather than an inference of its actual delivery. -/
def ExistingMinorSeminaryByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.classificationAt c.institution c.kind c.diocese c.assessedAt ∧
  c.institutionExistsAt c.institution c.diocese c.assessedAt

def MinorSeminaryPreservationDutyByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  ExistingMinorSeminaryByCanon234p1 c

def MinorSeminaryFosteringDutyByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  ExistingMinorSeminaryByCanon234p1 c

def MinorSeminaryFormationProvisionDutyByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  ExistingMinorSeminaryByCanon234p1 c

def ActualMinorSeminaryPreservationByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.facts.facts.eventOccurred c.preservationAct c.assessedAt ∧
  c.preservedInstitution c.preservationAct c.institution c.diocese c.assessedAt

def ActualMinorSeminaryFosteringByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.facts.facts.eventOccurred c.fosteringAct c.assessedAt ∧
  c.fosteredInstitution c.fosteringAct c.institution c.diocese c.assessedAt

def ActualMinorSeminaryFormationByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.specialReligiousFormation c.institution c.diocese c.educationalProgram c.assessedAt ∧
  c.humanisticInstruction c.institution c.diocese c.educationalProgram c.assessedAt ∧
  c.scientificInstruction c.institution c.diocese c.educationalProgram c.assessedAt ∧
  c.programForFosteringVocations c.institution c.diocese c.educationalProgram c.assessedAt

def ExpedientErectionJudgmentByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.classificationAt c.institution c.kind c.diocese c.assessedAt ∧
  c.judgmentAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.judgment c.judgmentAt ∧
  c.diocesanBishopAt c.bishop c.diocese c.judgmentAt ∧
  c.judgedExpedientToErect c.judgment c.bishop c.diocese c.institution c.kind c.judgmentAt ∧
  c.judgmentOperativeAt c.judgment c.bishop c.diocese c.institution c.assessedAt

/-- Erectioni prospiciat: on the diocesan bishop's positive judgment of
expediency, he has the duty to provide for erection. It does not itself
establish the institution's existence or a completed juridic erection. -/
def ErectionByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  ExpedientErectionJudgmentByCanon234p1 c ∧ c.diocesanBishopAt c.bishop c.diocese c.assessedAt

def ActualProvisionForErectionByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.facts.facts.eventOccurred c.provisionAct c.assessedAt ∧
  c.providedForErection c.provisionAct c.bishop c.diocese c.institution c.kind c.assessedAt

def ActualInstitutionErectionByCanon234p1 (c : MinorSeminaryInstitutionCase) : Prop :=
  c.facts.facts.eventOccurred c.erectionAct c.assessedAt ∧
  c.institutionErected c.erectionAct c.institution c.diocese c.kind c.assessedAt

theorem existing_minor_seminary_is_preserved_and_fostered
    (c : MinorSeminaryInstitutionCase) (h : ExistingMinorSeminaryByCanon234p1 c) :
    MinorSeminaryPreservationDutyByCanon234p1 c ∧ MinorSeminaryFosteringDutyByCanon234p1 c ∧
      MinorSeminaryFormationProvisionDutyByCanon234p1 c := ⟨h,h,h⟩

theorem bishop_erects_minor_seminary_when_judged_expedient
    (c : MinorSeminaryInstitutionCase) (h : ExpedientErectionJudgmentByCanon234p1 c)
    (bishop : c.diocesanBishopAt c.bishop c.diocese c.assessedAt) :
    ErectionByCanon234p1 c := ⟨h,bishop⟩

structure PriesthoodPreparatoryStudiesCase where
  candidate : PhysicalPersonId
  region : TerritoryId
  curriculum : String
  assessedAt : Instant
  facts : CoherentFacts
  youthAt : PhysicalPersonId -> Instant -> Prop
  intendsPriesthoodAt : PhysicalPersonId -> Instant -> Prop
  ownRegionAt : PhysicalPersonId -> TerritoryId -> Instant -> Prop
  exceptionReviewComplete : PhysicalPersonId -> TerritoryId -> Instant -> Prop
  particularCircumstancesSuggestOtherwise : PhysicalPersonId -> TerritoryId -> Instant -> Prop
  preparesRegionalYouthForHigherStudies : TerritoryId -> String -> Instant -> Prop
  humanisticInstructionEvent : EventId
  scientificInstructionEvent : EventId
  humanisticInstructionAt : Instant
  scientificInstructionAt : Instant
  receivedHumanisticFormation : EventId -> PhysicalPersonId -> TerritoryId -> String -> Instant -> Prop
  receivedScientificFormation : EventId -> PhysicalPersonId -> TerritoryId -> String -> Instant -> Prop

def PreparatoryStudiesSubjectByCanon234p2 (c : PriesthoodPreparatoryStudiesCase) : Prop :=
  c.youthAt c.candidate c.assessedAt ∧ c.intendsPriesthoodAt c.candidate c.assessedAt ∧
  c.ownRegionAt c.candidate c.region c.assessedAt

/-- Nisi ... adiuncta aliud suadeant: a positive case-specific exception
removes this source's ordinary regional route. It does not prescribe a
particular alternative or exempt the candidate from all formation. -/
def ParticularStudiesExceptionByCanon234p2 (c : PriesthoodPreparatoryStudiesCase) : Prop :=
  PreparatoryStudiesSubjectByCanon234p2 c ∧
  c.particularCircumstancesSuggestOtherwise c.candidate c.region c.assessedAt

/-- Establish the ordinary duty only for the identified aspiration and
region under a complete, nonexceptional review. A missing review does not
establish an exception or discharge the underlying legal obligation. -/
def OrdinaryPreparatoryStudiesDutyByCanon234p2 (c : PriesthoodPreparatoryStudiesCase) : Prop :=
  PreparatoryStudiesSubjectByCanon234p2 c ∧
  c.exceptionReviewComplete c.candidate c.region c.assessedAt ∧
  Not (ParticularStudiesExceptionByCanon234p2 c)

def PreparatoryStudiesByCanon234p2 (c : PriesthoodPreparatoryStudiesCase) : Prop :=
  OrdinaryPreparatoryStudiesDutyByCanon234p2 c ∧
  c.preparesRegionalYouthForHigherStudies c.region c.curriculum c.assessedAt

def ActualPreparatoryStudiesByCanon234p2 (c : PriesthoodPreparatoryStudiesCase) : Prop :=
  c.humanisticInstructionAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.humanisticInstructionEvent c.humanisticInstructionAt ∧
  c.receivedHumanisticFormation c.humanisticInstructionEvent c.candidate c.region c.curriculum c.humanisticInstructionAt ∧
  c.scientificInstructionAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.scientificInstructionEvent c.scientificInstructionAt ∧
  c.receivedScientificFormation c.scientificInstructionEvent c.candidate c.region c.curriculum c.scientificInstructionAt

def PreparatoryStudiesDutyFulfilledByCanon234p2 (c : PriesthoodPreparatoryStudiesCase) : Prop :=
  PreparatoryStudiesByCanon234p2 c ∧ ActualPreparatoryStudiesByCanon234p2 c

theorem canon234p2_preparation_includes_humanities_sciences_and_regional_higher_studies
    (c : PriesthoodPreparatoryStudiesCase) (h : PreparatoryStudiesDutyFulfilledByCanon234p2 c) :
    c.preparesRegionalYouthForHigherStudies c.region c.curriculum c.assessedAt ∧
    c.receivedHumanisticFormation c.humanisticInstructionEvent c.candidate c.region c.curriculum c.humanisticInstructionAt ∧
    c.receivedScientificFormation c.scientificInstructionEvent c.candidate c.region c.curriculum c.scientificInstructionAt :=
  ⟨h.1.2,h.2.2.2.1,h.2.2.2.2.2.2⟩

theorem exception_does_not_trigger_universal_local_curriculum_rule
    (c : PriesthoodPreparatoryStudiesCase) (exception : ParticularStudiesExceptionByCanon234p2 c) :
    Not (PreparatoryStudiesByCanon234p2 c) := fun h => h.1.2.2 exception

structure MajorSeminaryTrainingPeriod where
  seminary : InstitutionId
  period : Interval

structure MajorSeminaryTrainingCase where
  candidate : PhysicalPersonId
  diocese : InstitutionId
  formationCourse : String
  formationTime : Interval
  assessedAt : Instant
  facts : CoherentFacts
  youthAt : PhysicalPersonId -> Instant -> Prop
  intendsPriesthoodAt : PhysicalPersonId -> Instant -> Prop
  trainingPeriods : List MajorSeminaryTrainingPeriod
  majorSeminaryDuring : InstitutionId -> Interval -> Prop
  actuallyFormedInMajorSeminary : PhysicalPersonId -> InstitutionId -> String -> Interval -> Prop
  completedDistinctSeminaryYears : Nat
  verifiedDistinctSeminaryYears : PhysicalPersonId -> String -> Interval -> List MajorSeminaryTrainingPeriod -> Nat -> Prop
  bishop : PhysicalPersonId
  episcopalJudgment : EventId
  episcopalJudgmentAt : Instant
  diocesanBishopAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  bishopCompetentForFormationCourse : PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> String -> Instant -> Prop
  bishopJudgedCircumstancesDemandShorterRoute : EventId -> PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> String -> Interval -> Instant -> Prop
  judgmentOperativeForCourse : EventId -> PhysicalPersonId -> String -> Interval -> Instant -> Prop
  suitableSpiritualFormationDelivered : PhysicalPersonId -> String -> Interval -> List MajorSeminaryTrainingPeriod -> Prop
  properPriestlyDutiesPreparationDelivered : PhysicalPersonId -> String -> Interval -> List MajorSeminaryTrainingPeriod -> Prop

def MajorSeminaryFormationDutyByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  c.youthAt c.candidate c.assessedAt ∧ c.intendsPriesthoodAt c.candidate c.assessedAt

def QualifiedMajorSeminaryTrainingPeriodsByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  c.formationTime.start.tick < c.formationTime.finish.tick ∧
  c.formationTime.finish.tick <= c.assessedAt.tick ∧
  c.trainingPeriods ≠ [] ∧
  forall period, period ∈ c.trainingPeriods ->
    c.formationTime.start.tick <= period.period.start.tick ∧
    period.period.finish.tick <= c.formationTime.finish.tick ∧
    c.majorSeminaryDuring period.seminary period.period ∧
    c.actuallyFormedInMajorSeminary c.candidate period.seminary c.formationCourse period.period

/-- Periods of actual major seminary formation for the same candidate and
course cover the entire formation interval. This concerns formation
placement, not continuous physical presence in one institution. -/
def WholeCourseMajorSeminaryFormationByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  QualifiedMajorSeminaryTrainingPeriodsByCanon235p1 c ∧
  forall time : Instant,
    c.formationTime.start.tick <= time.tick -> time.tick <= c.formationTime.finish.tick ->
    ∃ period, period ∈ c.trainingPeriods ∧
      period.period.start.tick <= time.tick ∧ time.tick <= period.period.finish.tick

def BishopShorterFormationJudgmentByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  c.episcopalJudgmentAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.episcopalJudgment c.episcopalJudgmentAt ∧
  c.diocesanBishopAt c.bishop c.diocese c.episcopalJudgmentAt ∧
  c.bishopCompetentForFormationCourse c.bishop c.diocese c.candidate c.formationCourse c.episcopalJudgmentAt ∧
  c.bishopJudgedCircumstancesDemandShorterRoute c.episcopalJudgment c.bishop c.diocese c.candidate c.formationCourse c.formationTime c.episcopalJudgmentAt ∧
  c.judgmentOperativeForCourse c.episcopalJudgment c.candidate c.formationCourse c.formationTime c.assessedAt

/-- The four-year floor is tied to verified distinct years of actual
qualified seminary formation. This source does not prescribe a calendar
convention or reduction of other formation requirements. -/
def ShorterMajorSeminaryFormationByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  QualifiedMajorSeminaryTrainingPeriodsByCanon235p1 c ∧
  BishopShorterFormationJudgmentByCanon235p1 c ∧
  c.verifiedDistinctSeminaryYears c.candidate c.formationCourse c.formationTime c.trainingPeriods c.completedDistinctSeminaryYears ∧
  4 <= c.completedDistinctSeminaryYears

def MajorSeminaryDurationByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  WholeCourseMajorSeminaryFormationByCanon235p1 c ∨ ShorterMajorSeminaryFormationByCanon235p1 c

def MajorSeminaryFormationDutyFulfilledByCanon235p1 (c : MajorSeminaryTrainingCase) : Prop :=
  MajorSeminaryFormationDutyByCanon235p1 c ∧ MajorSeminaryDurationByCanon235p1 c ∧
  c.suitableSpiritualFormationDelivered c.candidate c.formationCourse c.formationTime c.trainingPeriods ∧
  c.properPriestlyDutiesPreparationDelivered c.candidate c.formationCourse c.formationTime c.trainingPeriods

theorem shorter_major_formation_route_never_falls_below_four_years
    (c : MajorSeminaryTrainingCase) (duration : MajorSeminaryDurationByCanon235p1 c)
    (notWhole : Not (WholeCourseMajorSeminaryFormationByCanon235p1 c)) :
    BishopShorterFormationJudgmentByCanon235p1 c ∧ 4 <= c.completedDistinctSeminaryYears := by
  rcases duration with whole | shorter
  · exact False.elim (notWhole whole)
  · exact ⟨shorter.2.1,shorter.2.2.2⟩

structure OutsideSeminaryFormationCase where
  candidate : PhysicalPersonId
  diocese : InstitutionId
  residence : String
  formationCourse : String
  assessedAt : Instant
  facts : CoherentFacts
  bishop : PhysicalPersonId
  priest : PhysicalPersonId
  entrustment : EventId
  entrustmentAt : Instant
  priesthoodFormationCandidateAt : PhysicalPersonId -> String -> Instant -> Prop
  legitimatelyResidesOutsideSeminaryAt : PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop
  competentDiocesanBishopForCandidateAt : PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> String -> Instant -> Prop
  priestAt : PhysicalPersonId -> Instant -> Prop
  piousPriestForCandidateAt : PhysicalPersonId -> PhysicalPersonId -> String -> Instant -> Prop
  suitablePriestForCandidateAt : PhysicalPersonId -> PhysicalPersonId -> String -> Instant -> Prop
  bishopEntrustedCandidateToPriest : EventId -> PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  entrustmentOperativeAt : EventId -> PhysicalPersonId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  spiritualSupervisionAct : EventId
  disciplineSupervisionAct : EventId
  spiritualSupervisionAt : Instant
  disciplineSupervisionAt : Instant
  diligentlyOverseesSpiritualLifeFormation : EventId -> PhysicalPersonId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  diligentlyOverseesDisciplineFormation : EventId -> PhysicalPersonId -> PhysicalPersonId -> String -> String -> Instant -> Prop
  actualSpiritualLifeFormation : PhysicalPersonId -> String -> Instant -> Prop
  actualDisciplineFormation : PhysicalPersonId -> String -> Instant -> Prop

def LegitimateOutsideSeminaryResidenceByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  c.priesthoodFormationCandidateAt c.candidate c.formationCourse c.assessedAt ∧
  c.legitimatelyResidesOutsideSeminaryAt c.candidate c.diocese c.residence c.formationCourse c.assessedAt

/-- The competent bishop must entrust the candidate to a devout and
suitable priest. The duty attaches before an entrusted priest is found. -/
def OutsideSeminaryFormationByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  LegitimateOutsideSeminaryResidenceByCanon235p2 c ∧
  c.competentDiocesanBishopForCandidateAt c.bishop c.diocese c.candidate c.formationCourse c.assessedAt

def ActualOutsideSeminaryEntrustmentByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  c.entrustmentAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.entrustment c.entrustmentAt ∧
  c.bishopEntrustedCandidateToPriest c.entrustment c.bishop c.diocese c.candidate c.priest c.residence c.formationCourse c.entrustmentAt

def QualifiedOutsideSeminaryEntrustmentByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  LegitimateOutsideSeminaryResidenceByCanon235p2 c ∧
  ActualOutsideSeminaryEntrustmentByCanon235p2 c ∧
  c.competentDiocesanBishopForCandidateAt c.bishop c.diocese c.candidate c.formationCourse c.entrustmentAt ∧
  c.priestAt c.priest c.entrustmentAt ∧
  c.piousPriestForCandidateAt c.priest c.candidate c.formationCourse c.entrustmentAt ∧
  c.suitablePriestForCandidateAt c.priest c.candidate c.formationCourse c.entrustmentAt

def OutsideSeminarySupervisionDutyByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  QualifiedOutsideSeminaryEntrustmentByCanon235p2 c ∧
  c.priestAt c.priest c.assessedAt ∧
  c.entrustmentOperativeAt c.entrustment c.priest c.candidate c.residence c.formationCourse c.assessedAt

/-- Watchful spiritual-life and discipline oversight is distinct from
successful formation of the candidate. The two aspects may be evidenced
by distinct instances of ongoing oversight. -/
def ActualOutsideSeminarySupervisionByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  c.spiritualSupervisionAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.spiritualSupervisionAct c.spiritualSupervisionAt ∧
  c.diligentlyOverseesSpiritualLifeFormation c.spiritualSupervisionAct c.priest c.candidate c.residence c.formationCourse c.spiritualSupervisionAt ∧
  c.disciplineSupervisionAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.disciplineSupervisionAct c.disciplineSupervisionAt ∧
  c.diligentlyOverseesDisciplineFormation c.disciplineSupervisionAct c.priest c.candidate c.residence c.formationCourse c.disciplineSupervisionAt

def ActualOutsideSeminaryFormationOutcomeByCanon235p2 (c : OutsideSeminaryFormationCase) : Prop :=
  c.actualSpiritualLifeFormation c.candidate c.formationCourse c.assessedAt ∧
  c.actualDisciplineFormation c.candidate c.formationCourse c.assessedAt

theorem priest_supervises_legitimately_external_candidate
    (c : OutsideSeminaryFormationCase) (h : QualifiedOutsideSeminaryEntrustmentByCanon235p2 c)
    (priest : c.priestAt c.priest c.assessedAt)
    (operative : c.entrustmentOperativeAt c.entrustment c.priest c.candidate c.residence c.formationCourse c.assessedAt) :
    OutsideSeminarySupervisionDutyByCanon235p2 c := ⟨h,priest,operative⟩

structure PermanentDeaconFormationCase where
  candidate : PhysicalPersonId
  diocese : InstitutionId
  program : String
  assessedAt : Instant
  facts : CoherentFacts
  conference : InstitutionId
  conferencePrescript : String
  aspiresToPermanentDiaconateAt : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  competentConferenceForDioceseAt : InstitutionId -> InstitutionId -> Instant -> Prop
  conferencePrescriptGovernsProgramAt : InstitutionId -> InstitutionId -> String -> String -> Instant -> Prop
  programFollowsConferencePrescriptAt : PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop
  spiritualFormationAct : EventId
  dutiesInstructionAct : EventId
  spiritualFormationAt : Instant
  dutiesInstructionAt : Instant
  receivedFormationNourishingSpiritualLife : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  receivedInstructionInProperDiaconalDuties : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

/-- The general duties attach to permanent-diaconate aspirants. The
relevant conference prescripts govern the program rather than creating
a completed formation outcome. -/
def PermanentDeaconGeneralFormationByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  c.aspiresToPermanentDiaconateAt c.candidate c.diocese c.program c.assessedAt

def PermanentDeaconSpiritualFormationDutyByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationByCanon236 c

def PermanentDeaconProperDutiesInstructionDutyByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationByCanon236 c

def GoverningPermanentDeaconConferencePrescriptByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  c.competentConferenceForDioceseAt c.conference c.diocese c.assessedAt ∧
  c.conferencePrescriptGovernsProgramAt c.conference c.diocese c.program c.conferencePrescript c.assessedAt

def ConferenceConformingDeaconProgramByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  GoverningPermanentDeaconConferencePrescriptByCanon236 c ∧
  c.programFollowsConferencePrescriptAt c.candidate c.conference c.program c.conferencePrescript c.assessedAt

def ActualPermanentDeaconSpiritualFormationByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  c.spiritualFormationAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.spiritualFormationAct c.spiritualFormationAt ∧
  c.receivedFormationNourishingSpiritualLife c.spiritualFormationAct c.candidate c.diocese c.program c.spiritualFormationAt

def ActualPermanentDeaconProperDutiesInstructionByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  c.dutiesInstructionAt.tick <= c.assessedAt.tick ∧
  c.facts.facts.eventOccurred c.dutiesInstructionAct c.dutiesInstructionAt ∧
  c.receivedInstructionInProperDiaconalDuties c.dutiesInstructionAct c.candidate c.diocese c.program c.dutiesInstructionAt

def PermanentDeaconGeneralFormationFulfilledByCanon236 (c : PermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationByCanon236 c ∧ ConferenceConformingDeaconProgramByCanon236 c ∧
  ActualPermanentDeaconSpiritualFormationByCanon236 c ∧ ActualPermanentDeaconProperDutiesInstructionByCanon236 c

theorem permanent_deacon_formation_is_governed_by_conference_norms
    (c : PermanentDeaconFormationCase) (h : PermanentDeaconGeneralFormationFulfilledByCanon236 c) :
    GoverningPermanentDeaconConferencePrescriptByCanon236 c ∧
      ActualPermanentDeaconSpiritualFormationByCanon236 c ∧ ActualPermanentDeaconProperDutiesInstructionByCanon236 c :=
  ⟨h.2.1.1,h.2.2.1,h.2.2.2⟩

structure PermanentDeaconTrainingDurationCase where
  formation : PermanentDeaconFormationCase
  formalTrainingPeriod : Interval
  completedFormalTrainingYears : Nat
  verifiedFormalTrainingYearsExcludingPropaedeutic : PhysicalPersonId -> InstitutionId -> String -> Interval -> Nat -> Prop

/-- The separately identified 1998 Ratio fundamentalis n.49 minimum
concerns formation after the propaedeutic stage. It does not certify
applicability of that instrument or set a calendar reckoning convention. -/
def ThreeYearPermanentDeaconTrainingByRatio1998 (c : PermanentDeaconTrainingDurationCase) : Prop :=
  c.formalTrainingPeriod.start.tick < c.formalTrainingPeriod.finish.tick ∧
  c.formalTrainingPeriod.finish.tick <= c.formation.assessedAt.tick ∧
  c.verifiedFormalTrainingYearsExcludingPropaedeutic c.formation.candidate c.formation.diocese c.formation.program c.formalTrainingPeriod c.completedFormalTrainingYears ∧
  3 <= c.completedFormalTrainingYears

structure YoungPermanentDeaconFormationCase where
  training : PermanentDeaconTrainingDurationCase
  house : InstitutionId
  residencePeriod : Interval
  residenceYears : Nat
  youngAspirantAt : PhysicalPersonId -> String -> Instant -> Prop
  specialFormationHouseDuring : InstitutionId -> InstitutionId -> String -> Interval -> Prop
  livedInFormationHouseDuring : PhysicalPersonId -> InstitutionId -> String -> Interval -> Prop
  verifiedResidenceYears : PhysicalPersonId -> InstitutionId -> String -> Interval -> Nat -> Prop
  bishop : PhysicalPersonId
  exceptionDecision : EventId
  exceptionDecisionAt : Instant
  exceptionReviewComplete : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  competentDiocesanBishopAt : PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> String -> Instant -> Prop
  decidedOtherwiseForGraveReasons : EventId -> PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> String -> Instant -> Prop
  exceptionOperativeForCandidate : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  adoptedAlternativeResidenceArrangement : EventId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

def YoungPermanentDiaconateAspirantByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationByCanon236 c.training.formation ∧
  c.youngAspirantAt c.training.formation.candidate c.training.formation.program c.training.formation.assessedAt

def QualifiedHouseFormationExceptionDecisionByCanon236i1 (c : YoungPermanentDeaconFormationCase)
    (bishop : PhysicalPersonId) (decision : EventId) (decidedAt : Instant) : Prop :=
  YoungPermanentDiaconateAspirantByCanon236i1 c ∧
  decidedAt.tick <= c.training.formation.assessedAt.tick ∧
  c.training.formation.facts.facts.eventOccurred decision decidedAt ∧
  c.competentDiocesanBishopAt bishop c.training.formation.diocese c.training.formation.candidate c.training.formation.program decidedAt ∧
  c.decidedOtherwiseForGraveReasons decision bishop c.training.formation.diocese c.training.formation.candidate c.training.formation.program decidedAt ∧
  c.exceptionOperativeForCandidate decision c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt

def BishopHouseFormationExceptionByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  QualifiedHouseFormationExceptionDecisionByCanon236i1 c c.bishop c.exceptionDecision c.exceptionDecisionAt

def AnyHouseFormationExceptionByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  ∃ bishop decision decidedAt, QualifiedHouseFormationExceptionDecisionByCanon236i1 c bishop decision decidedAt

/-- The ordinary special-house requirement does not presuppose actual
residence. An exception is a positive qualified episcopal decision, not
a missing fact or an unrecorded assertion of grave reasons. -/
def YoungDeaconFormationByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  YoungPermanentDiaconateAspirantByCanon236i1 c ∧
  c.exceptionReviewComplete c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt ∧
  Not (AnyHouseFormationExceptionByCanon236i1 c)

def ActualThreeYearHouseResidenceByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  c.residencePeriod.start.tick < c.residencePeriod.finish.tick ∧
  c.training.formalTrainingPeriod.start.tick <= c.residencePeriod.start.tick ∧
  c.residencePeriod.finish.tick <= c.training.formalTrainingPeriod.finish.tick ∧
  c.residencePeriod.finish.tick <= c.training.formation.assessedAt.tick ∧
  c.specialFormationHouseDuring c.house c.training.formation.diocese c.training.formation.program c.residencePeriod ∧
  c.livedInFormationHouseDuring c.training.formation.candidate c.house c.training.formation.program c.residencePeriod ∧
  c.verifiedResidenceYears c.training.formation.candidate c.house c.training.formation.program c.residencePeriod c.residenceYears ∧
  3 <= c.residenceYears

def OrdinaryHouseFormationFulfilledByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  YoungDeaconFormationByCanon236i1 c ∧ ActualThreeYearHouseResidenceByCanon236i1 c

def AlternativeHouseFormationFulfilledByCanon236i1 (c : YoungPermanentDeaconFormationCase) : Prop :=
  BishopHouseFormationExceptionByCanon236i1 c ∧
  c.adoptedAlternativeResidenceArrangement c.exceptionDecision c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt

/-- The 1998 Ratio combines the distinct training duration and formation
conditions with either qualified residence route. A residence exception
does not by itself satisfy or waive the formation minimum. -/
def YoungDeaconFormationFulfilledUnderRatio1998 (c : YoungPermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationFulfilledByCanon236 c.training.formation ∧
  ThreeYearPermanentDeaconTrainingByRatio1998 c.training ∧
  (OrdinaryHouseFormationFulfilledByCanon236i1 c ∨ AlternativeHouseFormationFulfilledByCanon236i1 c)

theorem young_deacon_candidate_has_three_year_house_formation_unless_excepted
    (c : YoungPermanentDeaconFormationCase) (h : OrdinaryHouseFormationFulfilledByCanon236i1 c) :
    3 <= c.residenceYears := h.2.2.2.2.2.2.2.2

theorem grave_reason_exception_is_reserved_to_bishop
    (c : YoungPermanentDeaconFormationCase) (h : BishopHouseFormationExceptionByCanon236i1 c) :
    c.competentDiocesanBishopAt c.bishop c.training.formation.diocese c.training.formation.candidate c.training.formation.program c.exceptionDecisionAt :=
  h.2.2.2.1

inductive MatureDeaconStateOfLife where
  | celibate | married
  deriving DecidableEq, Repr

structure MaturePermanentDeaconFormationCase where
  training : PermanentDeaconTrainingDurationCase
  stateOfLife : MatureDeaconStateOfLife
  plannedFormationYears : Nat
  matureManAt : PhysicalPersonId -> Instant -> Prop
  stateOfLifeAt : PhysicalPersonId -> MatureDeaconStateOfLife -> Instant -> Prop
  sameConferenceDefinedProgramDuration : InstitutionId -> InstitutionId -> String -> String -> Nat -> Instant -> Prop
  difficultCircumstancesForLongerProgram : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  longerTimetablePermittedByConferencePrescript : InstitutionId -> PhysicalPersonId -> String -> String -> Nat -> Instant -> Prop

/-- Both states of life enter this scoped mature-aspirant duty. This
source does not set an age threshold or establish ordination eligibility. -/
def MatureDeaconFormationByCanon236i2 (c : MaturePermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationByCanon236 c.training.formation ∧
  c.matureManAt c.training.formation.candidate c.training.formation.assessedAt ∧
  c.stateOfLifeAt c.training.formation.candidate c.stateOfLife c.training.formation.assessedAt

def ConferenceDefinedMatureDeaconProgramByCanon236i2 (c : MaturePermanentDeaconFormationCase) : Prop :=
  MatureDeaconFormationByCanon236i2 c ∧
  GoverningPermanentDeaconConferencePrescriptByCanon236 c.training.formation ∧
  c.sameConferenceDefinedProgramDuration c.training.formation.conference c.training.formation.diocese c.training.formation.program c.training.formation.conferencePrescript c.plannedFormationYears c.training.formation.assessedAt

/-- Canon 236 n.2 specifies the conference-defined three-year program.
The specified plan duration is distinct from actual measured elapsed
formation. The separate 1998 Ratio lists qualified longer arrangements. -/
def ThreeYearMatureDeaconProgramByCanon236i2 (c : MaturePermanentDeaconFormationCase) : Prop :=
  ConferenceDefinedMatureDeaconProgramByCanon236i2 c ∧ c.plannedFormationYears = 3

def LongerMatureDeaconProgramByRatio1998 (c : MaturePermanentDeaconFormationCase) : Prop :=
  ConferenceDefinedMatureDeaconProgramByCanon236i2 c ∧
  3 < c.plannedFormationYears ∧
  c.difficultCircumstancesForLongerProgram c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt ∧
  c.longerTimetablePermittedByConferencePrescript c.training.formation.conference c.training.formation.candidate c.training.formation.program c.training.formation.conferencePrescript c.plannedFormationYears c.training.formation.assessedAt

def MatureDeaconFormationFulfilledUnderRatio1998 (c : MaturePermanentDeaconFormationCase) : Prop :=
  PermanentDeaconGeneralFormationFulfilledByCanon236 c.training.formation ∧
  ThreeYearPermanentDeaconTrainingByRatio1998 c.training ∧
  (ThreeYearMatureDeaconProgramByCanon236i2 c ∨ LongerMatureDeaconProgramByRatio1998 c) ∧
  c.plannedFormationYears <= c.training.completedFormalTrainingYears

theorem mature_deacon_candidate_follows_conference_program
    (c : MaturePermanentDeaconFormationCase) (h : ThreeYearMatureDeaconProgramByCanon236i2 c) :
    MatureDeaconFormationByCanon236i2 c ∧
    GoverningPermanentDeaconConferencePrescriptByCanon236 c.training.formation ∧
    c.plannedFormationYears = 3 := ⟨h.1.1,h.1.2.1,h.2⟩

structure DiocesanSeminaryProvisionCase where
  diocese : InstitutionId
  localSeminary : InstitutionId
  interdiocesanSeminary : InstitutionId
  erectionAct : EventId
  erectionAt : Instant
  assessedAt : Instant
  facts : CoherentFacts
  isDioceseAt : InstitutionId -> Instant -> Prop
  localMajorSeminaryPossibleAt : InstitutionId -> Instant -> Prop
  localMajorSeminaryExpedientAt : InstitutionId -> Instant -> Prop
  localConditionsReviewedAt : InstitutionId -> Instant -> Prop
  localMajorSeminaryExistsAt : InstitutionId -> InstitutionId -> Instant -> Prop
  studentPreparesForSacredMinistriesAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  studentPlacementSurveyCompleteAt : InstitutionId -> Instant -> Prop
  otherSeminaryAvailableForStudentAt : InstitutionId -> InstitutionId -> PhysicalPersonId -> Instant -> Prop
  studentActuallyEntrusted : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> Instant -> Prop
  placementOperativeAt : EventId -> PhysicalPersonId -> InstitutionId -> InstitutionId -> Instant -> Prop
  interdiocesanSeminaryErected : EventId -> InstitutionId -> Instant -> Prop
  interdiocesanSeminaryServesDioceseAt : InstitutionId -> InstitutionId -> Instant -> Prop
  applicableInterdiocesanErectionPrescriptsObserved : EventId -> InstitutionId -> Instant -> Prop

/-- A diocesan major seminary is required when both possible and
expedient. A different placement may be useful but does not discharge
this source's separate local duty when both conditions obtain. -/
def DiocesanSeminaryProvisionByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  c.isDioceseAt c.diocese c.assessedAt ∧
  c.localMajorSeminaryPossibleAt c.diocese c.assessedAt ∧
  c.localMajorSeminaryExpedientAt c.diocese c.assessedAt

/-- Secus creates a duty to make either alternative provision if the
local provision is not possible or not expedient. An incomplete inquiry
is not established to be a case of either failure. -/
def AlternativeSeminaryProvisionDutyByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  c.isDioceseAt c.diocese c.assessedAt ∧ c.localConditionsReviewedAt c.diocese c.assessedAt ∧
  (Not (c.localMajorSeminaryPossibleAt c.diocese c.assessedAt) ∨ Not (c.localMajorSeminaryExpedientAt c.diocese c.assessedAt))

def ActualDiocesanMajorSeminaryByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  c.localMajorSeminaryExistsAt c.localSeminary c.diocese c.assessedAt

def DiocesanSeminaryDutyFulfilledByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  DiocesanSeminaryProvisionByCanon237p1 c ∧ ActualDiocesanMajorSeminaryByCanon237p1 c

def ActualOtherSeminaryEntrustmentByCanon237p1
    (c : DiocesanSeminaryProvisionCase) (student : PhysicalPersonId) (otherSeminary : InstitutionId)
    (entrustment : EventId) (entrustedAt : Instant) : Prop :=
  c.studentPreparesForSacredMinistriesAt student c.diocese c.assessedAt ∧
  otherSeminary ≠ c.localSeminary ∧
  c.otherSeminaryAvailableForStudentAt otherSeminary c.diocese student c.assessedAt ∧
  entrustedAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred entrustment entrustedAt ∧
  c.studentActuallyEntrusted entrustment student c.diocese otherSeminary entrustedAt ∧
  c.placementOperativeAt entrustment student c.diocese otherSeminary c.assessedAt

/-- A single placement does not discharge the other-seminary alternative
for all affected students. Verify the set and place each covered student. -/
def OtherSeminaryEntrustmentsForStudentsByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  c.studentPlacementSurveyCompleteAt c.diocese c.assessedAt ∧
  forall student, c.studentPreparesForSacredMinistriesAt student c.diocese c.assessedAt ->
    ∃ seminary entrustment entrustedAt, ActualOtherSeminaryEntrustmentByCanon237p1 c student seminary entrustment entrustedAt

def ActualInterdiocesanErectionByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  c.erectionAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred c.erectionAct c.erectionAt ∧
  c.interdiocesanSeminaryErected c.erectionAct c.interdiocesanSeminary c.erectionAt

/-- Canon 237 paragraph 1 is not an independent permission to erect.
The legal prescripts applicable to the same erection are qualified facts,
and do not follow from the existence of this alternative duty. -/
def QualifiedInterdiocesanAlternativeByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  ActualInterdiocesanErectionByCanon237p1 c ∧
  c.interdiocesanSeminaryServesDioceseAt c.interdiocesanSeminary c.diocese c.assessedAt ∧
  c.applicableInterdiocesanErectionPrescriptsObserved c.erectionAct c.interdiocesanSeminary c.erectionAt

def AlternativeSeminaryDutyFulfilledByCanon237p1 (c : DiocesanSeminaryProvisionCase) : Prop :=
  AlternativeSeminaryProvisionDutyByCanon237p1 c ∧
  (OtherSeminaryEntrustmentsForStudentsByCanon237p1 c ∨ QualifiedInterdiocesanAlternativeByCanon237p1 c)

theorem seminary_provision_observes_feasibility_and_expediency
    (c : DiocesanSeminaryProvisionCase) (h : DiocesanSeminaryProvisionByCanon237p1 c) :
    Not (AlternativeSeminaryProvisionDutyByCanon237p1 c) :=
  fun alt => alt.2.2.elim (fun no => no h.2.1) (fun no => no h.2.2)

inductive SeminaryApostolicInterventionKind where
  | approval | confirmation
  deriving DecidableEq, Repr

inductive SeminaryApostolicInterventionObject where
  | erection | statutes (version : String)
  deriving DecidableEq, Repr

inductive InterdiocesanSeminaryApplicant where
  | episcopalConference (conference : InstitutionId)
  | interestedBishops (bishops : List PhysicalPersonId)
  deriving DecidableEq, Repr

structure ApostolicSeminaryInterventionReceipt where
  applicant : InterdiocesanSeminaryApplicant
  issueEvent : EventId
  issueAt : Instant
  receiptEvent : EventId
  obtainedAt : Instant

structure InterdiocesanSeminaryErectionCase where
  seminary : InstitutionId
  proposal : String
  statutes : String
  conference : InstitutionId
  plannedTerritory : TerritoryId
  territoryCoversEntireConference : Bool
  apostolicSee : InstitutionId
  erection : EventId
  erectionAt : Instant
  facts : CoherentFacts
  interdiocesanSeminaryProposalAt : InstitutionId -> String -> TerritoryId -> Instant -> Prop
  conferenceTerritorialScopeVerifiedAt : InstitutionId -> TerritoryId -> InstitutionId -> String -> Bool -> Instant -> Prop
  interestedDiocesanBishopAt : PhysicalPersonId -> InstitutionId -> TerritoryId -> String -> Instant -> Prop
  isApostolicSeeAt : InstitutionId -> Instant -> Prop
  issuedIntervention : EventId -> InstitutionId -> SeminaryApostolicInterventionKind -> InterdiocesanSeminaryApplicant -> InstitutionId -> String -> SeminaryApostolicInterventionObject -> Instant -> Prop
  applicantObtainedIntervention : EventId -> EventId -> InterdiocesanSeminaryApplicant -> InstitutionId -> String -> SeminaryApostolicInterventionObject -> Instant -> Prop
  interventionOperativeAt : EventId -> InstitutionId -> String -> SeminaryApostolicInterventionObject -> Instant -> Prop
  seminaryErectedByAct : EventId -> InstitutionId -> String -> TerritoryId -> Instant -> Prop

def InterdiocesanSeminaryApplicantByCanon237p2
    (c : InterdiocesanSeminaryErectionCase) (applicant : InterdiocesanSeminaryApplicant) (obtainedAt : Instant) : Prop :=
  c.conferenceTerritorialScopeVerifiedAt c.conference c.plannedTerritory c.seminary c.proposal c.territoryCoversEntireConference obtainedAt ∧
  match c.territoryCoversEntireConference, applicant with
  | true, .episcopalConference conference => conference = c.conference
  | false, .interestedBishops bishops =>
      bishops ≠ [] ∧ bishops.Nodup ∧
      forall bishop, bishop ∈ bishops <-> c.interestedDiocesanBishopAt bishop c.seminary c.plannedTerritory c.proposal obtainedAt
  | _, _ => False

/-- The object, recipient, actual issuance and acquisition, and strict
priority concern the same proposed erection. A single document may meet
both object requirements when both respective facts are witnessed. -/
def PriorApostolicSeminaryInterventionByCanon237p2 (c : InterdiocesanSeminaryErectionCase)
    (kind : SeminaryApostolicInterventionKind) (object : SeminaryApostolicInterventionObject)
    (receipt : ApostolicSeminaryInterventionReceipt) : Prop :=
  receipt.issueAt.tick <= receipt.obtainedAt.tick ∧ receipt.obtainedAt.tick < c.erectionAt.tick ∧
  InterdiocesanSeminaryApplicantByCanon237p2 c receipt.applicant receipt.obtainedAt ∧
  c.facts.facts.eventOccurred receipt.issueEvent receipt.issueAt ∧
  c.facts.facts.eventOccurred receipt.receiptEvent receipt.obtainedAt ∧
  c.isApostolicSeeAt c.apostolicSee receipt.issueAt ∧
  c.issuedIntervention receipt.issueEvent c.apostolicSee kind receipt.applicant c.seminary c.proposal object receipt.issueAt ∧
  c.applicantObtainedIntervention receipt.receiptEvent receipt.issueEvent receipt.applicant c.seminary c.proposal object receipt.obtainedAt ∧
  c.interventionOperativeAt receipt.issueEvent c.seminary c.proposal object c.erectionAt

def HasPriorApostolicSeminaryInterventionByCanon237p2 (c : InterdiocesanSeminaryErectionCase)
    (kind : SeminaryApostolicInterventionKind) (object : SeminaryApostolicInterventionObject) : Prop :=
  ∃ receipt, PriorApostolicSeminaryInterventionByCanon237p2 c kind object receipt

/-- Article 1 of Competentias quasdam decernere uses confirmation for
both erection and its statutes. These are conditions of the source's
specific gate, before and independent of actual erection. -/
def InterdiocesanErectionByCanon237p2Revised2022 (c : InterdiocesanSeminaryErectionCase) : Prop :=
  c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt ∧
  HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation .erection ∧
  HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes c.statutes)

/-- An established missing prior confirmation gives the prohibition for
this project. An unknown source or unverified file is not a proof of
absence of all qualifying confirmation receipts. -/
def ErectionProhibitedByRevisedCanon237p2 (c : InterdiocesanSeminaryErectionCase) : Prop :=
  c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt ∧
  (Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation .erection) ∨
    Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes c.statutes)))

def ActualInterdiocesanSeminaryErectionByCanon237p2 (c : InterdiocesanSeminaryErectionCase) : Prop :=
  c.facts.facts.eventOccurred c.erection c.erectionAt ∧
  c.seminaryErectedByAct c.erection c.seminary c.proposal c.plannedTerritory c.erectionAt

def ActualErectionMeetsRevisedCanon237p2Gate (c : InterdiocesanSeminaryErectionCase) : Prop :=
  ActualInterdiocesanSeminaryErectionByCanon237p2 c ∧ InterdiocesanErectionByCanon237p2Revised2022 c

theorem revised_interdiocesan_seminary_needs_confirmation_and_statutes
    (c : InterdiocesanSeminaryErectionCase) (gate : InterdiocesanErectionByCanon237p2Revised2022 c) :
    HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation .erection ∧
    HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes c.statutes) := gate.2

/-- The archived statutory wording, matching the 1983 promulgated
Latin, requires approval for both erection and statutes. The later
confirmation gate is a separate version and cannot satisfy this one by
substitution. Neither proposition decides which version applies. -/
def InterdiocesanErectionByCanon237p2Archive (c : InterdiocesanSeminaryErectionCase) : Prop :=
  c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt ∧
  HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection ∧
  HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes c.statutes)

def ErectionProhibitedByArchiveCanon237p2 (c : InterdiocesanSeminaryErectionCase) : Prop :=
  c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt ∧
  (Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection) ∨
    Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes c.statutes)))

def ActualErectionMeetsArchiveCanon237p2Gate (c : InterdiocesanSeminaryErectionCase) : Prop :=
  ActualInterdiocesanSeminaryErectionByCanon237p2 c ∧ InterdiocesanErectionByCanon237p2Archive c

theorem archived_interdiocesan_seminary_needs_prior_approval_and_statutes
    (c : InterdiocesanSeminaryErectionCase) (gate : InterdiocesanErectionByCanon237p2Archive c) :
    HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection ∧
    HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes c.statutes) := gate.2

structure SeminaryPersonalityAcquisitionCase where
  seminary : InstitutionId
  canonicalPerson : JuridicPersonId
  erectionAct : EventId
  erectionAt : Instant
  facts : CoherentFacts
  isSeminaryErectedBy : EventId -> InstitutionId -> Instant -> Prop
  canonicallyLegitimateErectionAt : EventId -> InstitutionId -> Instant -> Prop
  canonicalIdentityOfSeminaryAt : JuridicPersonId -> InstitutionId -> Instant -> Prop
  separateCanonicalPersonalityGrantAt : InstitutionId -> Instant -> Prop
  personalitySurvivesCanonicalExtinctionRulesAt : InstitutionId -> Instant -> Instant -> Prop

def ActualSeminaryErectionByCanon238p1 (c : SeminaryPersonalityAcquisitionCase) : Prop :=
  c.facts.facts.eventOccurred c.erectionAct c.erectionAt ∧
  c.isSeminaryErectedBy c.erectionAct c.seminary c.erectionAt

def LegitimateSeminaryErectionByCanon238p1 (c : SeminaryPersonalityAcquisitionCase) : Prop :=
  ActualSeminaryErectionByCanon238p1 c ∧
  c.canonicallyLegitimateErectionAt c.erectionAct c.seminary c.erectionAt

/-- Ipso iure confers ecclesiastical juridic personality at lawful
erection. No additional constitutive grant, record, or civil status
is a condition of this acquisition rule. -/
def SeminaryPersonalityByCanon238p1 (c : SeminaryPersonalityAcquisitionCase) : Prop :=
  LegitimateSeminaryErectionByCanon238p1 c

def IdentifiedSeminaryJuridicPersonByCanon238p1 (c : SeminaryPersonalityAcquisitionCase) : Prop :=
  SeminaryPersonalityByCanon238p1 c ∧
  c.canonicalIdentityOfSeminaryAt c.canonicalPerson c.seminary c.erectionAt

/-- Continuing personality after erection requires separate continuity
facts. Canon 238 paragraph 1 identifies the acquisition basis and
does not decide any later extinction question. -/
def ContinuingSeminaryPersonalityByCanon238p1
    (c : SeminaryPersonalityAcquisitionCase) (assessment : Instant) : Prop :=
  SeminaryPersonalityByCanon238p1 c ∧ c.erectionAt.tick <= assessment.tick ∧
  c.personalitySurvivesCanonicalExtinctionRulesAt c.seminary c.erectionAt assessment

theorem legitimate_erection_confers_seminary_personality_by_law
    (c : SeminaryPersonalityAcquisitionCase) (erected : LegitimateSeminaryErectionByCanon238p1 c) :
    SeminaryPersonalityByCanon238p1 c := erected

structure SeminaryRectorRepresentationCase where
  personality : SeminaryPersonalityAcquisitionCase
  rector : PhysicalPersonId
  affair : String
  assessedAt : Instant
  representationAct : EventId
  rectorOfSeminaryAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  affairBelongsToSeminaryAt : String -> InstitutionId -> JuridicPersonId -> Instant -> Prop
  exceptionSurveyCompleteAt : InstitutionId -> String -> Instant -> Prop
  authorityCompetentForAffairAt : Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> Instant -> Prop
  authoritySpecifiedOtherwise : EventId -> Sum PhysicalPersonId InstitutionId -> InstitutionId -> String -> Instant -> Prop
  exceptionOperativeForAffairAt : EventId -> InstitutionId -> String -> Instant -> Prop
  rectorActuallyActedForSeminary : EventId -> PhysicalPersonId -> InstitutionId -> JuridicPersonId -> String -> Instant -> Prop

def SeminaryAffairRepresentationScopeByCanon238p2 (c : SeminaryRectorRepresentationCase) : Prop :=
  ContinuingSeminaryPersonalityByCanon238p1 c.personality c.assessedAt ∧
  c.personality.canonicalIdentityOfSeminaryAt c.personality.canonicalPerson c.personality.seminary c.assessedAt ∧
  c.rectorOfSeminaryAt c.rector c.personality.seminary c.assessedAt ∧
  c.affairBelongsToSeminaryAt c.affair c.personality.seminary c.personality.canonicalPerson c.assessedAt

def ParticularSeminaryRepresentationExceptionByCanon238p2 (c : SeminaryRectorRepresentationCase)
    (act : EventId) (authority : Sum PhysicalPersonId InstitutionId) (issuedAt : Instant) : Prop :=
  issuedAt.tick <= c.assessedAt.tick ∧
  c.personality.facts.facts.eventOccurred act issuedAt ∧
  c.authorityCompetentForAffairAt authority c.personality.seminary c.affair issuedAt ∧
  c.authoritySpecifiedOtherwise act authority c.personality.seminary c.affair issuedAt ∧
  c.exceptionOperativeForAffairAt act c.personality.seminary c.affair c.assessedAt

def AnySeminaryRepresentationExceptionByCanon238p2 (c : SeminaryRectorRepresentationCase) : Prop :=
  ∃ act authority issuedAt, ParticularSeminaryRepresentationExceptionByCanon238p2 c act authority issuedAt

/-- The rector's office supplies ordinary legal representation in the
same seminary affair. A competent operative contrary provision can
supersede that route for the affair. Its absence is not inferred merely
from missing evidence or from the choice of one invalid exception. -/
def RectorRepresentationByCanon238p2 (c : SeminaryRectorRepresentationCase) : Prop :=
  SeminaryAffairRepresentationScopeByCanon238p2 c ∧
  c.exceptionSurveyCompleteAt c.personality.seminary c.affair c.assessedAt ∧
  Not (AnySeminaryRepresentationExceptionByCanon238p2 c)

def ActualRectorRepresentationByCanon238p2 (c : SeminaryRectorRepresentationCase) : Prop :=
  c.personality.facts.facts.eventOccurred c.representationAct c.assessedAt ∧
  c.rectorActuallyActedForSeminary c.representationAct c.rector c.personality.seminary c.personality.canonicalPerson c.affair c.assessedAt

def ActualRepresentationOnOrdinaryRectorRouteByCanon238p2 (c : SeminaryRectorRepresentationCase) : Prop :=
  RectorRepresentationByCanon238p2 c ∧ ActualRectorRepresentationByCanon238p2 c

theorem rector_represents_seminary_unless_competent_exception
    (c : SeminaryRectorRepresentationCase) (scope : SeminaryAffairRepresentationScopeByCanon238p2 c)
    (reviewed : c.exceptionSurveyCompleteAt c.personality.seminary c.affair c.assessedAt)
    (noException : Not (AnySeminaryRepresentationExceptionByCanon238p2 c)) :
    RectorRepresentationByCanon238p2 c := ⟨scope,reviewed,noException⟩

inductive SeminaryStaffOffice where
  | rector | viceRector | financeOfficer
  deriving DecidableEq, Repr

structure SeminaryStaffingCase where
  seminary : InstitutionId
  assessedAt : Instant
  facts : CoherentFacts
  curriculum : String
  disciplines : List String
  seminaryAt : InstitutionId -> Instant -> Prop
  circumstancesCallForViceRectorAt : InstitutionId -> Instant -> Prop
  alumnusStudiesInSeminaryAt : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  holdsSeminaryOfficeAt : PhysicalPersonId -> InstitutionId -> SeminaryStaffOffice -> Instant -> Prop
  rectorActuallyPresidesAt : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  disciplinesConstituteProgramAt : InstitutionId -> String -> List String -> Instant -> Prop
  disciplinesCoordinatedAppropriatelyAt : InstitutionId -> String -> List String -> Instant -> Prop
  teacherInDisciplineAt : PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop
  taughtDisciplineAt : EventId -> PhysicalPersonId -> InstitutionId -> String -> String -> Instant -> Prop

/-- The seminary must have a rector and finance officer. The vice-rector
is required where circumstances call for one. No officeholder is inferred
from the existence of any of these duties. -/
def SeminaryStaffingByCanon239p1 (c : SeminaryStaffingCase) (office : SeminaryStaffOffice) : Prop :=
  c.seminaryAt c.seminary c.assessedAt ∧
  match office with
  | .rector | .financeOfficer => True
  | .viceRector => c.circumstancesCallForViceRectorAt c.seminary c.assessedAt

def SeminaryOfficeProvidedByCanon239p1 (c : SeminaryStaffingCase) (office : SeminaryStaffOffice) : Prop :=
  ∃ person, c.holdsSeminaryOfficeAt person c.seminary office c.assessedAt

def SeminaryRectorPresidingDutyByCanon239p1 (c : SeminaryStaffingCase) (rector : PhysicalPersonId) : Prop :=
  c.seminaryAt c.seminary c.assessedAt ∧ c.holdsSeminaryOfficeAt rector c.seminary .rector c.assessedAt

def ActualSeminaryRectorPresidingByCanon239p1 (c : SeminaryStaffingCase)
    (rector : PhysicalPersonId) (act : EventId) : Prop :=
  c.facts.facts.eventOccurred act c.assessedAt ∧
  c.rectorActuallyPresidesAt act rector c.seminary c.assessedAt

def SeminaryTeachersDutyByCanon239p1 (c : SeminaryStaffingCase) : Prop :=
  c.seminaryAt c.seminary c.assessedAt ∧
  ∃ alumnus, c.alumnusStudiesInSeminaryAt alumnus c.seminary c.curriculum c.assessedAt

/-- Where study occurs in the seminary itself, the scoped program has
qualified teachers delivering its several appropriately coordinated
disciplines. Instants of delivery need not coincide. -/
def SeminaryTeachingProvidedByCanon239p1 (c : SeminaryStaffingCase) : Prop :=
  c.disciplinesConstituteProgramAt c.seminary c.curriculum c.disciplines c.assessedAt ∧
  c.disciplinesCoordinatedAppropriatelyAt c.seminary c.curriculum c.disciplines c.assessedAt ∧
  c.disciplines.Nodup ∧ 2 <= c.disciplines.length ∧
  forall discipline, discipline ∈ c.disciplines ->
    ∃ (teacher : PhysicalPersonId) (act : EventId) (taughtAt : Instant), taughtAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred act taughtAt ∧
      c.teacherInDisciplineAt teacher c.seminary c.curriculum discipline taughtAt ∧
      c.taughtDisciplineAt act teacher c.seminary c.curriculum discipline taughtAt

def SeminaryTeachersDutyFulfilledByCanon239p1 (c : SeminaryStaffingCase) : Prop :=
  SeminaryTeachersDutyByCanon239p1 c ∧ SeminaryTeachingProvidedByCanon239p1 c

theorem seminary_required_staff_is_provided
    (c : SeminaryStaffingCase) (seminary : c.seminaryAt c.seminary c.assessedAt) :
    SeminaryStaffingByCanon239p1 c .rector ∧ SeminaryStaffingByCanon239p1 c .financeOfficer :=
  ⟨⟨seminary,True.intro⟩,⟨seminary,True.intro⟩⟩

structure SeminarySpiritualDirectionCase where
  seminary : InstitutionId
  student : PhysicalPersonId
  alternatePriest : PhysicalPersonId
  bishop : PhysicalPersonId
  designation : EventId
  designatedAt : Instant
  assessedAt : Instant
  approachAct : EventId
  facts : CoherentFacts
  seminaryAt : InstitutionId -> Instant -> Prop
  seminarianAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  availableSpiritualDirectorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  competentBishopForSpiritualDirectionAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  priestAt : PhysicalPersonId -> Instant -> Prop
  bishopDesignatedPriestForSpiritualDirection : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  spiritualDirectionDesignationOperativeAt : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  isAlternativePriestForStudentAt : PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  studentApproachedForSpiritualDirection : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop

def SeminarySpiritualDirectionByCanon239p2 (c : SeminarySpiritualDirectionCase) : Prop :=
  c.seminaryAt c.seminary c.assessedAt

def SpiritualDirectorProvidedByCanon239p2 (c : SeminarySpiritualDirectionCase) : Prop :=
  ∃ director, c.availableSpiritualDirectorAt director c.seminary c.assessedAt

def SpiritualDirectorDutyFulfilledByCanon239p2 (c : SeminarySpiritualDirectionCase) : Prop :=
  SeminarySpiritualDirectionByCanon239p2 c ∧ SpiritualDirectorProvidedByCanon239p2 c

def QualifiedSpiritualDirectionDesignationByCanon239p2 (c : SeminarySpiritualDirectionCase) : Prop :=
  c.designatedAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred c.designation c.designatedAt ∧
  c.competentBishopForSpiritualDirectionAt c.bishop c.seminary c.designatedAt ∧
  c.priestAt c.alternatePriest c.assessedAt ∧
  c.bishopDesignatedPriestForSpiritualDirection c.designation c.bishop c.alternatePriest c.seminary c.designatedAt ∧
  c.spiritualDirectionDesignationOperativeAt c.designation c.alternatePriest c.seminary c.assessedAt

/-- The seminarian remains free to approach an alternative priest with
an operative designation for this function from the competent bishop.
Personal exercise and the seminary's own director staffing obligation
are each distinct. -/
def StudentSpiritualDirectionFreedomByCanon239p2 (c : SeminarySpiritualDirectionCase) : Prop :=
  c.seminaryAt c.seminary c.assessedAt ∧ c.seminarianAt c.student c.seminary c.assessedAt ∧
  c.isAlternativePriestForStudentAt c.alternatePriest c.student c.seminary c.assessedAt ∧
  QualifiedSpiritualDirectionDesignationByCanon239p2 c

def ActualSpiritualDirectionApproachByCanon239p2 (c : SeminarySpiritualDirectionCase) : Prop :=
  c.facts.facts.eventOccurred c.approachAct c.assessedAt ∧
  c.studentApproachedForSpiritualDirection c.approachAct c.student c.alternatePriest c.seminary c.assessedAt

theorem student_may_approach_bishop_designated_other_priest
    (c : SeminarySpiritualDirectionCase) (sem : c.seminaryAt c.seminary c.assessedAt)
    (student : c.seminarianAt c.student c.seminary c.assessedAt)
    (other : c.isAlternativePriestForStudentAt c.alternatePriest c.student c.seminary c.assessedAt)
    (qualified : QualifiedSpiritualDirectionDesignationByCanon239p2 c) :
    StudentSpiritualDirectionFreedomByCanon239p2 c := ⟨sem,student,other,qualified⟩

inductive SeminaryParticipationRole where
  | otherModerator | teacher | student
  deriving DecidableEq, Repr

inductive SeminaryParticipationMatter where
  | maintainingDiscipline | otherRectorCare (matter : String)
  deriving DecidableEq, Repr

structure SeminaryParticipationCase where
  seminary : InstitutionId
  rector : PhysicalPersonId
  statutes : String
  assessedAt : Instant
  facts : CoherentFacts
  seminaryAt : InstitutionId -> Instant -> Prop
  operativeSeminaryStatutesAt : InstitutionId -> String -> Instant -> Prop
  methodProvidedForRoleAt : InstitutionId -> String -> SeminaryParticipationRole -> String -> Instant -> Prop
  methodAddressesRectorCareMatterAt : InstitutionId -> String -> String -> SeminaryParticipationMatter -> Instant -> Prop
  methodEmphasizesDisciplineAt : InstitutionId -> String -> String -> Instant -> Prop
  rectorOfSeminaryAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  participantInSeminaryRoleAt : PhysicalPersonId -> InstitutionId -> SeminaryParticipationRole -> Instant -> Prop
  matterWithinRectorCareAt : PhysicalPersonId -> InstitutionId -> SeminaryParticipationMatter -> Instant -> Prop
  actuallyParticipatesInRectorCare : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> String -> String -> SeminaryParticipationMatter -> Instant -> Prop

def SeminaryParticipationByCanon239p3 (c : SeminaryParticipationCase) : Prop :=
  c.seminaryAt c.seminary c.assessedAt

def SeminaryParticipationMethodByCanon239p3 (c : SeminaryParticipationCase)
    (role : SeminaryParticipationRole) (method : String) (matter : SeminaryParticipationMatter) : Prop :=
  c.operativeSeminaryStatutesAt c.seminary c.statutes c.assessedAt ∧
  c.methodProvidedForRoleAt c.seminary c.statutes role method c.assessedAt ∧
  c.methodAddressesRectorCareMatterAt c.seminary c.statutes method matter c.assessedAt

/-- Each class is included in the statutes, with special attention to
maintaining discipline. The methods do not transfer the rector's office
or entail the actual exercise of participation. -/
def SeminaryParticipationStatutesFulfilledByCanon239p3 (c : SeminaryParticipationCase) : Prop :=
  SeminaryParticipationByCanon239p3 c ∧
  forall role, ∃ method, SeminaryParticipationMethodByCanon239p3 c role method .maintainingDiscipline ∧
    c.methodEmphasizesDisciplineAt c.seminary c.statutes method c.assessedAt

def SeminaryParticipationRouteByCanon239p3 (c : SeminaryParticipationCase)
    (person : PhysicalPersonId) (role : SeminaryParticipationRole) (method : String) (matter : SeminaryParticipationMatter) : Prop :=
  SeminaryParticipationMethodByCanon239p3 c role method matter ∧
  c.rectorOfSeminaryAt c.rector c.seminary c.assessedAt ∧
  c.participantInSeminaryRoleAt person c.seminary role c.assessedAt ∧
  c.matterWithinRectorCareAt c.rector c.seminary matter c.assessedAt

def ActualSeminaryParticipationByCanon239p3 (c : SeminaryParticipationCase)
    (person : PhysicalPersonId) (act : EventId) (method : String) (matter : SeminaryParticipationMatter) : Prop :=
  c.facts.facts.eventOccurred act c.assessedAt ∧
  c.actuallyParticipatesInRectorCare act person c.rector c.seminary c.statutes method matter c.assessedAt

theorem seminary_statutes_provide_participation_routes
    (c : SeminaryParticipationCase) (h : SeminaryParticipationStatutesFulfilledByCanon239p3 c)
    (role : SeminaryParticipationRole) :
    ∃ method, SeminaryParticipationMethodByCanon239p3 c role method .maintainingDiscipline := by
  obtain ⟨method,route,_emphasis⟩ := h.2 role
  exact ⟨method,route⟩

inductive SeminaryConfessorLocation where
  | insideSeminary | outsideSeminary
  deriving DecidableEq, Repr

structure SeminaryConfessorVisit where
  confessor : PhysicalPersonId
  event : EventId
  visitedAt : Instant

structure SeminaryConfessorAccessCase where
  seminary : InstitutionId
  student : PhysicalPersonId
  confessor : PhysicalPersonId
  location : SeminaryConfessorLocation
  assessedAt : Instant
  facts : CoherentFacts
  visits : List SeminaryConfessorVisit
  approach : EventId
  seminaryAt : InstitutionId -> Instant -> Prop
  seminarianAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  qualifiedConfessorForPenitentAt : PhysicalPersonId -> PhysicalPersonId -> Instant -> Prop
  confessorAtLocation : PhysicalPersonId -> InstitutionId -> SeminaryConfessorLocation -> Instant -> Prop
  approachRespectsSeminaryDisciplineAt : PhysicalPersonId -> InstitutionId -> SeminaryConfessorLocation -> Instant -> Prop
  visitingNonordinaryConfessorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  visitedSeminaryForConfessions : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  regularVisitsForSeminaryAt : InstitutionId -> List SeminaryConfessorVisit -> Instant -> Prop
  studentApproachedConfessor : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> SeminaryConfessorLocation -> Instant -> Prop

def RegularVisitingConfessorsDutyByCanon240p1 (c : SeminaryConfessorAccessCase) : Prop :=
  c.seminaryAt c.seminary c.assessedAt

def RegularVisitingConfessorsProvidedByCanon240p1 (c : SeminaryConfessorAccessCase) : Prop :=
  c.visits ≠ [] ∧ c.regularVisitsForSeminaryAt c.seminary c.visits c.assessedAt ∧
  forall visit, visit ∈ c.visits ->
    visit.visitedAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred visit.event visit.visitedAt ∧
    c.visitingNonordinaryConfessorAt visit.confessor c.seminary visit.visitedAt ∧
    c.visitedSeminaryForConfessions visit.event visit.confessor c.seminary visit.visitedAt

/-- The student's choice of a qualified confessor is protected, inside
or outside the seminary. Ordinary discipline governs the particular
exercise rather than substituting a different confessor or extinguishing
this source's protection. -/
def ConfessorAccessByCanon240p1 (c : SeminaryConfessorAccessCase) : Prop :=
  c.seminaryAt c.seminary c.assessedAt ∧ c.seminarianAt c.student c.seminary c.assessedAt ∧
  c.qualifiedConfessorForPenitentAt c.confessor c.student c.assessedAt

def DisciplineCompliantConfessorApproachByCanon240p1 (c : SeminaryConfessorAccessCase) : Prop :=
  ConfessorAccessByCanon240p1 c ∧
  c.confessorAtLocation c.confessor c.seminary c.location c.assessedAt ∧
  c.approachRespectsSeminaryDisciplineAt c.student c.seminary c.location c.assessedAt

def ActualConfessorApproachByCanon240p1 (c : SeminaryConfessorAccessCase) : Prop :=
  c.facts.facts.eventOccurred c.approach c.assessedAt ∧
  c.studentApproachedConfessor c.approach c.student c.confessor c.seminary c.location c.assessedAt

theorem seminary_students_retain_confessor_choice
    (c : SeminaryConfessorAccessCase) (permitted : DisciplineCompliantConfessorApproachByCanon240p1 c) :
    ConfessorAccessByCanon240p1 c := permitted.1

inductive SeminaryFormationDecisionKind where
  | admissionToOrders | dismissalFromSeminary | otherMatter
  deriving DecidableEq, Repr

inductive ProtectedFormationOpinionRole where
  | spiritualDirector | confessor
  deriving DecidableEq, Repr

structure SeminaryDecisionNonconsultationCase where
  seminary : InstitutionId
  student : PhysicalPersonId
  decision : EventId
  decisionKind : SeminaryFormationDecisionKind
  adviser : PhysicalPersonId
  protectedRole : ProtectedFormationOpinionRole
  requester : PhysicalPersonId
  request : EventId
  assessedAt : Instant
  facts : CoherentFacts
  seminaryStudentAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  decisionConsideredForStudentAt : EventId -> SeminaryFormationDecisionKind -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  protectedAdviserForDecisionAt : PhysicalPersonId -> ProtectedFormationOpinionRole -> EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  soughtOpinionForDecisionAt : EventId -> PhysicalPersonId -> PhysicalPersonId -> ProtectedFormationOpinionRole -> EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop

/-- The prohibition attaches while either specified decision is being
made, before any final action. Both protected roles independently fall
within it, regardless of whether the requested person answered. -/
def ConfessorNonconsultationByCanon240p2 (c : SeminaryDecisionNonconsultationCase) : Prop :=
  c.seminaryStudentAt c.student c.seminary c.assessedAt ∧
  c.decisionConsideredForStudentAt c.decision c.decisionKind c.student c.seminary c.assessedAt ∧
  (c.decisionKind = .admissionToOrders ∨ c.decisionKind = .dismissalFromSeminary) ∧
  c.protectedAdviserForDecisionAt c.adviser c.protectedRole c.decision c.student c.seminary c.assessedAt

def ActualProtectedOpinionRequestedByCanon240p2 (c : SeminaryDecisionNonconsultationCase) : Prop :=
  c.facts.facts.eventOccurred c.request c.assessedAt ∧
  c.soughtOpinionForDecisionAt c.request c.requester c.adviser c.protectedRole c.decision c.student c.seminary c.assessedAt

def ProtectedOpinionConsultationViolationByCanon240p2 (c : SeminaryDecisionNonconsultationCase) : Prop :=
  ConfessorNonconsultationByCanon240p2 c ∧ ActualProtectedOpinionRequestedByCanon240p2 c

theorem confessor_opinion_must_not_be_sought_for_admission_or_dismissal
    (c : SeminaryDecisionNonconsultationCase) (prohibited : ConfessorNonconsultationByCanon240p2 c)
    (requested : ActualProtectedOpinionRequestedByCanon240p2 c) :
    ProtectedOpinionConsultationViolationByCanon240p2 c := ⟨prohibited,requested⟩

inductive SeminaryAdmissionConsideration where
  | humanQualities | moralQualities | spiritualQualities | intellectualQualities
  | physicalHealth | psychicHealth | correctIntention
  deriving DecidableEq, Repr

structure MajorSeminaryAdmissionCase where
  candidate : PhysicalPersonId
  seminary : InstitutionId
  diocese : InstitutionId
  bishop : PhysicalPersonId
  judgment : EventId
  judgmentAt : Instant
  admission : EventId
  admissionAt : Instant
  facts : CoherentFacts
  candidateForMajorSeminaryAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  majorSeminaryAt : InstitutionId -> Instant -> Prop
  competentDiocesanBishopForAdmissionAt : PhysicalPersonId -> InstitutionId -> InstitutionId -> PhysicalPersonId -> Instant -> Prop
  consideredCandidateFactor : EventId -> PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> SeminaryAdmissionConsideration -> Instant -> Prop
  judgedFitForPermanentSacredMinistry : EventId -> PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> Instant -> Prop
  judgmentOperativeAt : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  admittedCandidate : EventId -> PhysicalPersonId -> InstitutionId -> PhysicalPersonId -> Instant -> Prop

/-- Consideration of each prescribed factor is distinct from the
bishop's overall affirmative judgment and from actual admission. -/
def ConsideredMajorSeminaryAdmissionFactorsByCanon241p1 (c : MajorSeminaryAdmissionCase) : Prop :=
  forall factor, c.consideredCandidateFactor c.judgment c.bishop c.seminary c.candidate factor c.judgmentAt

def AdmissionByCanon241p1 (c : MajorSeminaryAdmissionCase) : Prop :=
  c.candidateForMajorSeminaryAt c.candidate c.seminary c.admissionAt ∧
  c.majorSeminaryAt c.seminary c.admissionAt ∧
  c.competentDiocesanBishopForAdmissionAt c.bishop c.diocese c.seminary c.candidate c.admissionAt ∧
  c.judgmentAt.tick <= c.admissionAt.tick ∧ c.facts.facts.eventOccurred c.judgment c.judgmentAt ∧
  c.competentDiocesanBishopForAdmissionAt c.bishop c.diocese c.seminary c.candidate c.judgmentAt ∧
  ConsideredMajorSeminaryAdmissionFactorsByCanon241p1 c ∧
  c.judgedFitForPermanentSacredMinistry c.judgment c.bishop c.seminary c.candidate c.judgmentAt ∧
  c.judgmentOperativeAt c.judgment c.candidate c.seminary c.admissionAt

def ActualMajorSeminaryAdmissionByCanon241p1 (c : MajorSeminaryAdmissionCase) : Prop :=
  c.facts.facts.eventOccurred c.admission c.admissionAt ∧
  c.admittedCandidate c.admission c.bishop c.seminary c.candidate c.admissionAt

def ActualAdmissionMeetsCanon241p1Gate (c : MajorSeminaryAdmissionCase) : Prop :=
  AdmissionByCanon241p1 c ∧ ActualMajorSeminaryAdmissionByCanon241p1 c

theorem seminary_admission_considers_all_stated_qualifications
    (c : MajorSeminaryAdmissionCase) (h : AdmissionByCanon241p1 c) :
    ConsideredMajorSeminaryAdmissionFactorsByCanon241p1 c := h.2.2.2.2.2.2.1

inductive SeminaryAdmissionDocumentKind where
  | baptism | confirmation | additional (requirement : String)
  deriving DecidableEq, Repr

structure SeminaryAdmissionDocumentCase where
  admission : MajorSeminaryAdmissionCase
  program : String
  operativeFormationProgramAt : String -> InstitutionId -> Instant -> Prop
  programDocumentRequirementsReviewedAt : String -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  programRequiresDocumentAt : String -> String -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  evidenceDocumentForCandidate : String -> SeminaryAdmissionDocumentKind -> PhysicalPersonId -> Instant -> Prop
  presentedDocumentToSeminary : EventId -> PhysicalPersonId -> String -> InstitutionId -> Instant -> Prop

/-- Documentary duty is prior to acceptance. A submitted record is not
itself a kernel proof that a sacrament actually or validly occurred. -/
def SeminaryAdmissionDocumentsDutyByCanon241p2 (c : SeminaryAdmissionDocumentCase) : Prop :=
  c.admission.candidateForMajorSeminaryAt c.admission.candidate c.admission.seminary c.admission.admissionAt ∧
  c.admission.majorSeminaryAt c.admission.seminary c.admission.admissionAt

def AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2
    (c : SeminaryAdmissionDocumentCase) (kind : SeminaryAdmissionDocumentKind) : Prop :=
  ∃ (document : String) (act : EventId) (presentedAt : Instant), presentedAt.tick < c.admission.admissionAt.tick ∧
    c.admission.facts.facts.eventOccurred act presentedAt ∧
    c.evidenceDocumentForCandidate document kind c.admission.candidate presentedAt ∧
    c.presentedDocumentToSeminary act c.admission.candidate document c.admission.seminary presentedAt

def FormationProgramDocumentsByCanon241p2 (c : SeminaryAdmissionDocumentCase) : Prop :=
  c.operativeFormationProgramAt c.program c.admission.seminary c.admission.admissionAt ∧
  c.programDocumentRequirementsReviewedAt c.program c.admission.candidate c.admission.seminary c.admission.admissionAt ∧
  forall requirement, c.programRequiresDocumentAt c.program requirement c.admission.candidate c.admission.seminary c.admission.admissionAt ->
    AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c (.additional requirement)

def AdmissionDocumentsByCanon241p2 (c : SeminaryAdmissionDocumentCase) : Prop :=
  SeminaryAdmissionDocumentsDutyByCanon241p2 c ∧
  AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .baptism ∧
  AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .confirmation ∧
  FormationProgramDocumentsByCanon241p2 c

theorem seminary_admission_requires_baptism_confirmation_and_program_documents
    (c : SeminaryAdmissionDocumentCase) (h : AdmissionDocumentsByCanon241p2 c) :
    AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .baptism ∧
    AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .confirmation ∧
    FormationProgramDocumentsByCanon241p2 c := h.2

inductive SeminaryPriorInstitutionKind where
  | anotherSeminary | religiousInstitute
  deriving DecidableEq, Repr

inductive SeminaryTestimonySubject where
  | causeOfDismissal | causeOfDeparture
  deriving DecidableEq, Repr

structure SeminaryPriorDismissalCase where
  admission : MajorSeminaryAdmissionCase
  priorInstitution : InstitutionId
  priorKind : SeminaryPriorInstitutionKind
  dismissal : EventId
  dismissedAt : Instant
  superior : PhysicalPersonId
  testimony : EventId
  testimonyAt : Instant
  subject : SeminaryTestimonySubject
  priorInstitutionKindAt : InstitutionId -> SeminaryPriorInstitutionKind -> Instant -> Prop
  candidateDismissedByPriorInstitution : EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop
  respectiveSuperiorAt : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  testimonyCoversReasonForDeparture : EventId -> PhysicalPersonId -> PhysicalPersonId -> InstitutionId -> EventId -> SeminaryTestimonySubject -> Instant -> Prop
  testimonyAvailableForAdmissionDecision : EventId -> EventId -> PhysicalPersonId -> InstitutionId -> Instant -> Prop

/-- The trigger is a qualified actual dismissal. The required testimony
can describe the reason for dismissal or departure without converting
all voluntary departures into a legally established dismissal. -/
def PriorDismissalTestimonyByCanon241p3 (c : SeminaryPriorDismissalCase) : Prop :=
  c.admission.candidateForMajorSeminaryAt c.admission.candidate c.admission.seminary c.admission.admissionAt ∧
  c.admission.majorSeminaryAt c.admission.seminary c.admission.admissionAt ∧
  c.priorInstitution ≠ c.admission.seminary ∧
  c.priorInstitutionKindAt c.priorInstitution c.priorKind c.dismissedAt ∧
  c.dismissedAt.tick < c.admission.admissionAt.tick ∧
  c.admission.facts.facts.eventOccurred c.dismissal c.dismissedAt ∧
  c.candidateDismissedByPriorInstitution c.dismissal c.admission.candidate c.priorInstitution c.dismissedAt

def ActualPriorSuperiorTestimonyByCanon241p3 (c : SeminaryPriorDismissalCase) : Prop :=
  c.dismissedAt.tick <= c.testimonyAt.tick ∧ c.testimonyAt.tick <= c.admission.admissionAt.tick ∧
  c.admission.facts.facts.eventOccurred c.testimony c.testimonyAt ∧
  c.respectiveSuperiorAt c.superior c.priorInstitution c.testimonyAt ∧
  c.testimonyCoversReasonForDeparture c.testimony c.superior c.admission.candidate c.priorInstitution c.dismissal c.subject c.testimonyAt ∧
  c.testimonyAvailableForAdmissionDecision c.testimony c.admission.admission c.admission.candidate c.admission.seminary c.admission.admissionAt

def PriorDismissalTestimonyRequirementFulfilledByCanon241p3 (c : SeminaryPriorDismissalCase) : Prop :=
  PriorDismissalTestimonyByCanon241p3 c ∧ ActualPriorSuperiorTestimonyByCanon241p3 c

theorem prior_dismissal_requires_superior_testimony
    (c : SeminaryPriorDismissalCase) (h : PriorDismissalTestimonyRequirementFulfilledByCanon241p3 c) :
    ActualPriorSuperiorTestimonyByCanon241p3 c := h.2

structure FormationProgramCase where
  seminaryExists : Prop
  seminaryObservesProgram : Prop
  seminaryOwnRule : Prop
  ownRuleApprovedByCompetentBishops : Prop
  ownRuleAdaptsProgramLocally : Prop

def SeminaryObservanceByCanon242p2 (c : FormationProgramCase) : Prop :=
  c.seminaryExists → c.seminaryObservesProgram

theorem every_seminary_observes_approved_formation_program
    (c : FormationProgramCase) (h : SeminaryObservanceByCanon242p2 c)
    (seminary : c.seminaryExists) : c.seminaryObservesProgram := h seminary

def SeminaryRuleByCanon243 (c : FormationProgramCase) : Prop :=
  (c.seminaryOwnRule ∧ c.ownRuleApprovedByCompetentBishops) →
    c.ownRuleAdaptsProgramLocally

theorem approved_seminary_rule_adapts_general_program
    (c : FormationProgramCase) (h : SeminaryRuleByCanon243 c)
    (ownRule : c.seminaryOwnRule) (approved : c.ownRuleApprovedByCompetentBishops) :
    c.ownRuleAdaptsProgramLocally := h ⟨ownRule, approved⟩

inductive FormationProgramAction where
  | establishment | adaptation (priorVersion : String)
  deriving DecidableEq, Repr

structure NationalFormationProgramCase where
  facts : CoherentFacts
  nation : String
  conference : InstitutionId
  supremeAuthority : InstitutionId
  holySee : InstitutionId
  program : String
  version : String
  action : FormationProgramAction
  assessmentAt : Instant
  localAct : EventId
  actedAt : Instant
  intervention : EventId
  intervenedAt : Instant
  concernedNationAt : String -> Instant -> Prop
  competentConferenceForNationAt : InstitutionId -> String -> Instant -> Prop
  supremeAuthorityOfChurchAt : InstitutionId -> Instant -> Prop
  holySeeAt : InstitutionId -> Instant -> Prop
  operativeProgramVersionForNationAt : String -> String -> String -> Instant -> Prop
  newCircumstancesForProgramAt : String -> String -> String -> Instant -> Prop
  conferenceEnactedProgram : EventId -> InstitutionId -> String -> String -> String -> FormationProgramAction -> Instant -> Prop
  normsOfSupremeAuthorityConsidered : EventId -> InstitutionId -> InstitutionId -> Instant -> Prop
  addressesMainFormationPrinciples : String -> String -> Instant -> Prop
  providesGeneralFormationNorms : String -> String -> Instant -> Prop
  satisfiesRegionalOrProvincialPastoralAdaptation : String -> String -> String -> Instant -> Prop
  holySeeIntervenedForProgram : EventId -> InstitutionId -> String -> String -> String -> FormationProgramAction ->
    SeminaryApostolicInterventionKind -> Instant -> Prop

/-- The duty is assessed for a nation and the competent conference. New
circumstances concern the operative version when the adaptation route is used. -/
def NationalFormationProgramDutyByCanon242p1 (c : NationalFormationProgramCase) : Prop :=
  c.concernedNationAt c.nation c.assessmentAt ∧
  c.competentConferenceForNationAt c.conference c.nation c.assessmentAt ∧
  match c.action with
  | .establishment => True
  | .adaptation before =>
    c.operativeProgramVersionForNationAt c.program before c.nation c.assessmentAt ∧
    c.newCircumstancesForProgramAt c.program before c.nation c.assessmentAt

/-- The local institutional and substantive requirements are separate from
the Holy See's intervention in the particular version and action. -/
def ActualNationalFormationProgramActionByCanon242p1 (c : NationalFormationProgramCase) : Prop :=
  c.actedAt.tick <= c.assessmentAt.tick ∧
  c.facts.facts.eventOccurred c.localAct c.actedAt ∧
  c.competentConferenceForNationAt c.conference c.nation c.actedAt ∧
  c.supremeAuthorityOfChurchAt c.supremeAuthority c.actedAt ∧
  c.conferenceEnactedProgram c.localAct c.conference c.nation c.program c.version c.action c.actedAt ∧
  c.normsOfSupremeAuthorityConsidered c.localAct c.conference c.supremeAuthority c.actedAt ∧
  c.addressesMainFormationPrinciples c.program c.version c.actedAt ∧
  c.providesGeneralFormationNorms c.program c.version c.actedAt ∧
  c.satisfiesRegionalOrProvincialPastoralAdaptation c.program c.version c.nation c.actedAt

def ActualHolySeeProgramInterventionByCanon242p1
    (c : NationalFormationProgramCase) (kind : SeminaryApostolicInterventionKind) : Prop :=
  c.intervenedAt.tick <= c.assessmentAt.tick ∧
  c.facts.facts.eventOccurred c.intervention c.intervenedAt ∧
  c.holySeeAt c.holySee c.intervenedAt ∧
  c.holySeeIntervenedForProgram c.intervention c.holySee c.nation c.program c.version c.action kind c.intervenedAt

def FormationProgramByCanon242p1Revised2022 (c : NationalFormationProgramCase) : Prop :=
  NationalFormationProgramDutyByCanon242p1 c ∧
  ActualNationalFormationProgramActionByCanon242p1 c ∧
  ActualHolySeeProgramInterventionByCanon242p1 c .confirmation

theorem revised_new_formation_program_circumstances_need_confirmation
    (c : NationalFormationProgramCase) (h : FormationProgramByCanon242p1Revised2022 c) :
    ActualHolySeeProgramInterventionByCanon242p1 c .confirmation := h.2.2

def FormationProgramByCanon242p1Archive (c : NationalFormationProgramCase) : Prop :=
  NationalFormationProgramDutyByCanon242p1 c ∧
  ActualNationalFormationProgramActionByCanon242p1 c ∧
  ActualHolySeeProgramInterventionByCanon242p1 c .approval

theorem archived_new_formation_program_circumstances_need_approval
    (c : NationalFormationProgramCase) (h : FormationProgramByCanon242p1Archive c) :
    ActualHolySeeProgramInterventionByCanon242p1 c .approval := h.2.2

structure IntegratedFormation where
  spiritualFormation : Prop
  doctrinalInstruction : Prop
  harmoniouslyArranged : Prop
  gospelSpiritAcquired : Prop
  closeRelationshipWithChrist : Prop
  humanMaturity : Prop
  pastoralFruitfulness : Prop
  missionarySpirit : Prop
  cooperationWithPopeBishopAndBrothers : Prop
  fraternityPreparation : Prop

def IntegratedFormationByCanon244 (c : IntegratedFormation) : Prop :=
  c.spiritualFormation ∧ c.doctrinalInstruction ∧ c.harmoniouslyArranged ∧
    c.gospelSpiritAcquired ∧ c.closeRelationshipWithChrist ∧ c.humanMaturity

theorem seminary_formation_integrates_doctrine_spiritual_life_and_maturity
    (c : IntegratedFormation) (h : IntegratedFormationByCanon244 c) :
    c.spiritualFormation ∧ c.doctrinalInstruction ∧ c.humanMaturity :=
  ⟨h.1, h.2.1, h.2.2.2.2.2⟩

def MissionaryFormationByCanon245p1 (c : IntegratedFormation) : Prop :=
  c.pastoralFruitfulness ∧ c.missionarySpirit

theorem seminarian_spiritual_formation_prepares_fruitful_mission
    (c : IntegratedFormation) (h : MissionaryFormationByCanon245p1 c) :
    c.pastoralFruitfulness ∧ c.missionarySpirit := h

def EcclesialFraternityByCanon245p2 (c : IntegratedFormation) : Prop :=
  c.cooperationWithPopeBishopAndBrothers ∧ c.fraternityPreparation

theorem clerical_formation_includes_mission_and_fraternal_service
    (c : IntegratedFormation) (mission : MissionaryFormationByCanon245p1 c)
    (fraternity : EcclesialFraternityByCanon245p2 c) :
    c.missionarySpirit ∧ c.fraternityPreparation := ⟨mission.2, fraternity.2⟩

structure SeminarySpiritualRhythm where
  eucharistDailyAndCentral : Prop
  liturgyOfHoursFormed : Prop
  marianAndOtherPietyFostered : Prop
  frequentPenanceApproach : Prop
  freelyChosenSpiritualDirectorRecommended : Prop
  annualRetreat : Prop

def SeminarySpiritualRhythmByCanon246 (c : SeminarySpiritualRhythm) : Prop :=
  c.eucharistDailyAndCentral ∧ c.liturgyOfHoursFormed ∧
    c.marianAndOtherPietyFostered ∧ c.frequentPenanceApproach ∧
    c.freelyChosenSpiritualDirectorRecommended ∧ c.annualRetreat

theorem yearly_seminary_prayer_and_sacramental_rhythm_is_complete
    (c : SeminarySpiritualRhythm) (h : SeminarySpiritualRhythmByCanon246 c) :
    c.eucharistDailyAndCentral ∧ c.frequentPenanceApproach ∧ c.annualRetreat :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

structure MinisterialCelibacyFormation where
  suitableEducationForCelibacy : Prop
  celibacyHonoredAsGift : Prop
  dutiesAndBurdensExplained : Prop
  noDifficultyOmitted : Prop

def CelibacyFormationByCanon247p1 (c : MinisterialCelibacyFormation) : Prop :=
  c.suitableEducationForCelibacy ∧ c.celibacyHonoredAsGift

theorem celibacy_is_formed_as_suitable_gift
    (c : MinisterialCelibacyFormation) (h : CelibacyFormationByCanon247p1 c) :
    c.suitableEducationForCelibacy ∧ c.celibacyHonoredAsGift := h

def ClericalLifeDisclosureByCanon247p2 (c : MinisterialCelibacyFormation) : Prop :=
  c.dutiesAndBurdensExplained ∧ c.noDifficultyOmitted

theorem seminary_discloses_ministerial_duties_and_burdens
    (c : MinisterialCelibacyFormation) (h : ClericalLifeDisclosureByCanon247p2 c) :
    c.dutiesAndBurdensExplained ∧ c.noDifficultyOmitted := h

structure CurriculumAndLanguages where
  sacredLearningExtensiveAndSolid : Prop
  generalCultureFitsPlaceAndTime : Prop
  instructionSupportsEvangelization : Prop
  nativeLanguageTaught : Prop
  latinUnderstood : Prop
  usefulForeignLanguagesTaught : Prop
  philosophyYears : Nat
  theologyYears : Nat
  studyYearsTotal : Nat
  studiesMayBeSequentialOrConjoint : Prop

def CurriculumByCanon248 (c : CurriculumAndLanguages) : Prop :=
  c.sacredLearningExtensiveAndSolid ∧ c.generalCultureFitsPlaceAndTime ∧
    c.instructionSupportsEvangelization

theorem seminary_doctrine_is_solid_and_apt_for_evangelization
    (c : CurriculumAndLanguages) (h : CurriculumByCanon248 c) :
    c.sacredLearningExtensiveAndSolid ∧ c.generalCultureFitsPlaceAndTime ∧
      c.instructionSupportsEvangelization := h

def LanguageFormationByCanon249 (c : CurriculumAndLanguages) : Prop :=
  c.nativeLanguageTaught ∧ c.latinUnderstood ∧ c.usefulForeignLanguagesTaught

theorem language_curriculum_includes_native_latin_and_relevant_languages
    (c : CurriculumAndLanguages) (h : LanguageFormationByCanon249 c) :
    c.nativeLanguageTaught ∧ c.latinUnderstood ∧ c.usefulForeignLanguagesTaught := h

def StudyDurationByCanon250 (c : CurriculumAndLanguages) : Prop :=
  c.studyYearsTotal ≥ 6 ∧ c.philosophyYears ≥ 2 ∧ c.theologyYears ≥ 4 ∧
    c.studyYearsTotal = c.philosophyYears + c.theologyYears

theorem seminary_study_minimum_is_six_years_with_two_plus_four
    (c : CurriculumAndLanguages) (h : StudyDurationByCanon250 c) :
    c.studyYearsTotal ≥ 6 ∧ c.philosophyYears ≥ 2 ∧ c.theologyYears ≥ 4 :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem minimum_study_year_arithmetic_is_consistent
    (c : CurriculumAndLanguages) (h : StudyDurationByCanon250 c) :
    c.studyYearsTotal = c.philosophyYears + c.theologyYears ∧
      c.studyYearsTotal ≥ 6 := ⟨h.2.2.2, h.1⟩

structure PhilosophicalAndTheologicalInstruction where
  perennialPhilosophicalHeritage : Prop
  historicalInvestigationConsidered : Prop
  humanDevelopmentAndReasoning : Prop
  theologyUnderFaithAndMagisterium : Prop
  doctrineGroundedInRevelation : Prop
  scriptureAndTradition : Prop
  dogmaticMoralPastoralTheology : Prop
  canonLawLiturgyHistoryAndAuxiliarySciences : Prop

def PhilosophyInstructionByCanon251 (c : PhilosophicalAndTheologicalInstruction) : Prop :=
  c.perennialPhilosophicalHeritage ∧ c.historicalInvestigationConsidered ∧
    c.humanDevelopmentAndReasoning

theorem philosophy_curriculum_retains_heritage_and_historical_inquiry
    (c : PhilosophicalAndTheologicalInstruction) (h : PhilosophyInstructionByCanon251 c) :
    c.perennialPhilosophicalHeritage ∧ c.historicalInvestigationConsidered ∧
      c.humanDevelopmentAndReasoning := h

def TheologyInstructionByCanon252 (c : PhilosophicalAndTheologicalInstruction) : Prop :=
  c.theologyUnderFaithAndMagisterium ∧ c.doctrineGroundedInRevelation ∧
    c.scriptureAndTradition ∧ c.dogmaticMoralPastoralTheology ∧
    c.canonLawLiturgyHistoryAndAuxiliarySciences

theorem theological_coursework_retains_revelation_and_named_disciplines
    (c : PhilosophicalAndTheologicalInstruction) (h : TheologyInstructionByCanon252 c) :
    c.doctrineGroundedInRevelation ∧ c.scriptureAndTradition ∧
      c.dogmaticMoralPastoralTheology ∧ c.canonLawLiturgyHistoryAndAuxiliarySciences :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem theological_formation_unites_scripture_tradition_and_all_disciplines
    (c : PhilosophicalAndTheologicalInstruction) (h : TheologyInstructionByCanon252 c) :
    c.theologyUnderFaithAndMagisterium ∧ c.doctrineGroundedInRevelation ∧
      c.scriptureAndTradition ∧ c.dogmaticMoralPastoralTheology ∧
      c.canonLawLiturgyHistoryAndAuxiliarySciences := h

structure SeminaryTeacherAppointment where
  bishopAppoints : Prop
  teacherVirtue : Prop
  recognizedDoctorateOrLicentiate : Prop
  disciplinesRequireDistinctTeachers : Prop
  eachDisciplineTaughtByProperMethod : Prop
  gravelyDeficientInFunction : Prop
  competentAuthorityRemovesTeacher : Prop

def SeminaryTeacherByCanon253p1 (c : SeminaryTeacherAppointment) : Prop :=
  (c.bishopAppoints ∧ c.teacherVirtue ∧ c.recognizedDoctorateOrLicentiate)

theorem seminary_teachers_require_virtue_and_recognized_degree
    (c : SeminaryTeacherAppointment) (h : SeminaryTeacherByCanon253p1 c) :
    c.bishopAppoints ∧ c.teacherVirtue ∧ c.recognizedDoctorateOrLicentiate := h

def DisciplineTeachersByCanon253p2 (c : SeminaryTeacherAppointment) : Prop :=
  c.disciplinesRequireDistinctTeachers ∧ c.eachDisciplineTaughtByProperMethod

theorem disciplines_receive_distinct_method_suitable_teachers
    (c : SeminaryTeacherAppointment) (h : DisciplineTeachersByCanon253p2 c) :
    c.disciplinesRequireDistinctTeachers ∧ c.eachDisciplineTaughtByProperMethod := h

def TeacherRemovalByCanon253p3 (c : SeminaryTeacherAppointment) : Prop :=
  (c.gravelyDeficientInFunction ∧ c.bishopAppoints) → c.competentAuthorityRemovesTeacher

theorem grave_deficiency_triggers_competent_removal_route
    (c : SeminaryTeacherAppointment) (h : TeacherRemovalByCanon253p3 c)
    (deficiency : c.gravelyDeficientInFunction) (authority : c.bishopAppoints) :
    c.competentAuthorityRemovesTeacher := h ⟨deficiency, authority⟩

structure StudyIntegration where
  entireDoctrineFaithUnified : Prop
  curriculumDirectorAppointed : Prop
  studentResearchMethod : Prop
  supervisedIndependentAssignments : Prop

def DoctrinalUnityByCanon254p1 (c : StudyIntegration) : Prop :=
  c.entireDoctrineFaithUnified ∧ c.curriculumDirectorAppointed

def ResearchFormationByCanon254p2 (c : StudyIntegration) : Prop :=
  c.studentResearchMethod ∧ c.supervisedIndependentAssignments

theorem seminary_curriculum_has_unity_director_and_research
    (c : StudyIntegration) (unity : DoctrinalUnityByCanon254p1 c)
    (research : ResearchFormationByCanon254p2 c) :
    c.entireDoctrineFaithUnified ∧ c.curriculumDirectorAppointed ∧
      c.studentResearchMethod ∧ c.supervisedIndependentAssignments :=
  ⟨unity.1, unity.2, research.1, research.2⟩

structure PastoralCurriculum where
  placeAndTimeNeeds : Prop
  teachingSanctifyingGoverningSkills : Prop
  pastoralInstructionOrganized : Prop
  practicalCatecheticalAndHomileticTraining : Prop
  liturgicalSacramentalAndParishTraining : Prop
  universalChurchAndMissionNeeds : Prop

def PastoralCurriculumByCanon255 (c : PastoralCurriculum) : Prop :=
  c.placeAndTimeNeeds ∧ c.teachingSanctifyingGoverningSkills ∧ c.pastoralInstructionOrganized

theorem seminary_pastoral_curriculum_adapts_to_place_and_ministry
    (c : PastoralCurriculum) (h : PastoralCurriculumByCanon255 c) :
    c.placeAndTimeNeeds ∧ c.teachingSanctifyingGoverningSkills ∧
      c.pastoralInstructionOrganized := h

def MinisterialSkillsByCanon256p1 (c : PastoralCurriculum) : Prop :=
  c.practicalCatecheticalAndHomileticTraining ∧ c.liturgicalSacramentalAndParishTraining

def UniversalChurchSolicitudeByCanon256p2 (c : PastoralCurriculum) : Prop :=
  c.universalChurchAndMissionNeeds

theorem ministerial_curriculum_teaches_universal_church_needs
    (c : PastoralCurriculum) (h : UniversalChurchSolicitudeByCanon256p2 c) :
    c.universalChurchAndMissionNeeds := h

theorem pastoral_formation_covers_named_ministerial_skills
    (c : PastoralCurriculum) (h : MinisterialSkillsByCanon256p1 c) :
    c.practicalCatecheticalAndHomileticTraining ∧
      c.liturgicalSacramentalAndParishTraining := h

structure ParticularChurchPreparation where
  universalChurchSolicitude : Prop
  ownIncardinatingChurchSolicitude : Prop
  preparedToServeChurchInGraveNeed : Prop
  bishopPreparesMigratingCleric : Prop
  learnsRegionalLanguage : Prop
  understandsRegionalInstitutionsAndCustoms : Prop

def UniversalAndParticularChurchByCanon257p1 (c : ParticularChurchPreparation) : Prop :=
  c.universalChurchSolicitude ∧ c.ownIncardinatingChurchSolicitude ∧
    c.preparedToServeChurchInGraveNeed

theorem seminarian_prepared_for_particular_church_and_universal_mission
    (c : ParticularChurchPreparation) (h : UniversalAndParticularChurchByCanon257p1 c) :
    c.universalChurchSolicitude ∧ c.ownIncardinatingChurchSolicitude ∧
      c.preparedToServeChurchInGraveNeed := h

def MigrantClericPreparationByCanon257p2 (c : ParticularChurchPreparation) : Prop :=
  c.bishopPreparesMigratingCleric →
    (c.learnsRegionalLanguage ∧ c.understandsRegionalInstitutionsAndCustoms)

theorem migrating_cleric_preparation_includes_language_and_local_context
    (c : ParticularChurchPreparation) (h : MigrantClericPreparationByCanon257p2 c)
    (bishopDuty : c.bishopPreparesMigratingCleric) :
    c.learnsRegionalLanguage ∧ c.understandsRegionalInstitutionsAndCustoms := h bishopDuty

structure PastoralPractice where
  ordinaryDeterminesActivity : Prop
  suitablePastoralActivity : Prop
  studentAgeConsidered : Prop
  localConditionsConsidered : Prop
  skilledPriestDirects : Prop

def PastoralPracticeByCanon258 (c : PastoralPractice) : Prop :=
  c.ordinaryDeterminesActivity ∧ c.suitablePastoralActivity ∧
    c.studentAgeConsidered ∧ c.localConditionsConsidered ∧ c.skilledPriestDirects

theorem pastoral_practice_is_ordinary_determined_age_and_place_adapted
    (c : PastoralPractice) (h : PastoralPracticeByCanon258 c) :
    c.ordinaryDeterminesActivity ∧ c.studentAgeConsidered ∧
      c.localConditionsConsidered ∧ c.skilledPriestDirects :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

structure SeminaryGovernance where
  diocesanBishopOrBishops : Prop
  competentInGovernanceAndAdministration : Prop
  visitsFrequently : Prop
  monitorsFormationAndTeaching : Prop
  informedOfStudentProgress : Prop
  allObserveRectorDirection : Prop
  rectorAndModeratorsEnforceFormationNorms : Prop
  rectorAndStudyDirectorSuperviseTeachers : Prop

def SeminaryGovernanceByCanon259p1 (c : SeminaryGovernance) : Prop :=
  c.diocesanBishopOrBishops → c.competentInGovernanceAndAdministration

theorem bishop_or_involved_bishops_govern_seminary
    (c : SeminaryGovernance) (h : SeminaryGovernanceByCanon259p1 c)
    (bishop : c.diocesanBishopOrBishops) : c.competentInGovernanceAndAdministration := h bishop

def EpiscopalVisitByCanon259p2 (c : SeminaryGovernance) : Prop :=
  c.diocesanBishopOrBishops ∧ c.visitsFrequently ∧
    c.monitorsFormationAndTeaching ∧ c.informedOfStudentProgress

def RectorAuthorityByCanon260 (c : SeminaryGovernance) : Prop :=
  c.allObserveRectorDirection

def FormationNormImplementationByCanon261p1 (c : SeminaryGovernance) : Prop :=
  c.rectorAndModeratorsEnforceFormationNorms

def TeacherSupervisionByCanon261p2 (c : SeminaryGovernance) : Prop :=
  c.rectorAndStudyDirectorSuperviseTeachers

theorem rector_and_study_director_supervise_formation_and_teachers
    (c : SeminaryGovernance) (norms : FormationNormImplementationByCanon261p1 c)
    (teachers : TeacherSupervisionByCanon261p2 c) :
    c.rectorAndModeratorsEnforceFormationNorms ∧
      c.rectorAndStudyDirectorSuperviseTeachers := ⟨norms, teachers⟩

theorem episcopal_oversight_tracks_formation_teaching_and_student_progress
    (c : SeminaryGovernance) (h : EpiscopalVisitByCanon259p2 c) :
    c.diocesanBishopOrBishops ∧ c.visitsFrequently ∧
      c.monitorsFormationAndTeaching ∧ c.informedOfStudentProgress := h

structure SeminaryPastoralJurisdiction where
  exemptFromParochialGovernance : Prop
  rectorOrDelegateExercisesPastorOffice : Prop
  matrimonialMatter : Prop
  canon985Exception : Prop

def SeminaryPastoralJurisdictionByCanon262 (c : SeminaryPastoralJurisdiction) : Prop :=
  c.exemptFromParochialGovernance ∧
    (¬ c.matrimonialMatter ∧ ¬ c.canon985Exception → c.rectorOrDelegateExercisesPastorOffice)

theorem seminary_rectors_pastoral_office_retains_named_exceptions
    (c : SeminaryPastoralJurisdiction)
    (h : SeminaryPastoralJurisdictionByCanon262 c)
    (notMarriage : ¬ c.matrimonialMatter) (not985 : ¬ c.canon985Exception) :
    c.rectorOrDelegateExercisesPastorOffice := h.2 ⟨notMarriage, not985⟩

structure SeminaryMaintenance where
  diocesanBishopOrBishops : Prop
  establishmentAndMaintenanceProvided : Prop
  studentSupportProvided : Prop
  teacherRemunerationProvided : Prop
  otherNeedsProvided : Prop
  diocesanBishop : Prop
  seminaryNeedsFunding : Prop
  bishopMayImposeDiocesanTax : Prop
  juridicPersonInDiocese : Prop
  sustainedByAlmsAlone : Prop
  hasChurchCommonGoodCollege : Prop
  subjectToTax : Prop
  taxGeneralAndRevenueProportionate : Prop
  taxMatchesSeminaryNeeds : Prop

def SeminaryMaintenanceDutyByCanon263 (c : SeminaryMaintenance) : Prop :=
  c.diocesanBishopOrBishops →
    (c.establishmentAndMaintenanceProvided ∧ c.studentSupportProvided ∧
      c.teacherRemunerationProvided ∧ c.otherNeedsProvided)

theorem bishop_provides_for_students_teachers_and_seminary_needs
    (c : SeminaryMaintenance) (h : SeminaryMaintenanceDutyByCanon263 c)
    (bishop : c.diocesanBishopOrBishops) :
    c.establishmentAndMaintenanceProvided ∧ c.studentSupportProvided ∧
      c.teacherRemunerationProvided ∧ c.otherNeedsProvided := h bishop

def SeminaryTaxAuthorityByCanon264p1 (c : SeminaryMaintenance) : Prop :=
  (c.diocesanBishop ∧ c.seminaryNeedsFunding) → c.bishopMayImposeDiocesanTax

theorem diocesan_bishop_may_impose_tax_for_seminary_needs
    (c : SeminaryMaintenance) (h : SeminaryTaxAuthorityByCanon264p1 c)
    (bishop : c.diocesanBishop) (need : c.seminaryNeedsFunding) :
    c.bishopMayImposeDiocesanTax := h ⟨bishop, need⟩

def SeminaryTaxLiabilityByCanon264p2 (c : SeminaryMaintenance) : Prop :=
  (c.juridicPersonInDiocese ∧ ¬ c.sustainedByAlmsAlone ∧
    ¬ c.hasChurchCommonGoodCollege) →
      (c.subjectToTax ∧ c.taxGeneralAndRevenueProportionate ∧ c.taxMatchesSeminaryNeeds)

theorem taxable_juridic_person_contributes_under_general_proportionate_tax
    (c : SeminaryMaintenance) (h : SeminaryTaxLiabilityByCanon264p2 c)
    (entity : c.juridicPersonInDiocese) (notAlms : ¬ c.sustainedByAlmsAlone)
    (noCollege : ¬ c.hasChurchCommonGoodCollege) :
    c.subjectToTax ∧ c.taxGeneralAndRevenueProportionate ∧ c.taxMatchesSeminaryNeeds :=
  h ⟨entity, notAlms, noCollege⟩

end CanonLaw.Stage4.SeminaryFormation
