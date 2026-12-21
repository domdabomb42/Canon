import CanonLaw.Stage4.OfficeNoticeAndEmeritus
import CanonLaw.Sources.Identity

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.192. Decree removal and removal by law are separate routes. Contractual
rights survive the decree route and are not treated as officeholding. -/
namespace CanonLaw.Stage4.OfficeRemoval

open CanonLaw.Ontology
open CanonLaw.Stage4.SimpleOfficeNorms

structure RemovalSubjectCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  officeTenure : ActId
  heldAt : Instant
  assessmentAt : Instant
  heldByAssessment : heldAt.tick ≤ assessmentAt.tick
  priorOfficeHeld : facts.facts.officeHeld person office heldAt
  heldTenureAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualTenure : heldTenureAt officeTenure person office heldAt

structure DecreeRemovalCase extends RemovalSubjectCase where
  act : Act
  event : Event
  actCoherentHere : actCoherent facts act
  eventCoherentHere : eventCoherent facts event
  actEvent : act.event = event.id
  heldBeforeDecree : heldAt.tick ≤ event.occurredAt.tick
  decreeByAssessment : event.occurredAt.tick ≤ assessmentAt.tick
  issuer : SubjectId
  actor : facts.facts.participant act.id issuer .actor
  decreeRemoves : ActId → ActId → PhysicalPersonId → OfficeId → Prop
  actualDecree : decreeRemoves act.id officeTenure person office
  competentForRemoval : SubjectId → ActId → OfficeId → Instant → Prop
  legitimatelyIssued : ActId → Prop
  acquiredContractRight : ActId → ActId → PhysicalPersonId → OfficeId → String → Prop
  preservesContractRight : ActId → ActId → ActId → PhysicalPersonId → OfficeId → String → Prop

/-- The actual legal routes under c.192. The decree's effective intimation
under c.193 §4, and possibly required declaration of removal by law under
c.194, are separate temporal-effect requirements. -/
inductive RemovalByCanon192 (subject : RemovalSubjectCase) : Prop where
  | legitimateDecree (case : DecreeRemovalCase) :
      case.toRemovalSubjectCase = subject →
      case.competentForRemoval case.issuer case.officeTenure case.office case.event.occurredAt →
      case.legitimatelyIssued case.act.id →
      RemovalByCanon192 subject
  | byLaw (automatic : RemovalCase) :
      automatic.person = subject.person → automatic.office = subject.office →
      automatic.facts = subject.facts → automatic.assessmentTime = subject.assessmentAt →
      RemovedByCanon194 automatic →
      automatic.tenure = subject.officeTenure →
      RemovalByCanon192 subject

def ContractRightRetainedUnderCanon192 (d : DecreeRemovalCase) (contract : ActId) (right : String) : Prop :=
  d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt ∧
  d.legitimatelyIssued d.act.id ∧
  d.acquiredContractRight contract d.officeTenure d.person d.office right

def ContractRightsPreservedByCanon192 (d : DecreeRemovalCase) : Prop :=
  ∀ contract right, ContractRightRetainedUnderCanon192 d contract right →
    d.preservesContractRight d.act.id contract d.officeTenure d.person d.office right

theorem competent_legitimate_decree_removes_by_canon192
    (d : DecreeRemovalCase)
    (competent : d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt)
    (legitimate : d.legitimatelyIssued d.act.id) :
    RemovalByCanon192 d.toRemovalSubjectCase :=
  .legitimateDecree d rfl competent legitimate

theorem canon194_removal_supplies_canon192_law_route
    (subject : RemovalSubjectCase) (automatic : RemovalCase)
    (person : automatic.person = subject.person) (office : automatic.office = subject.office)
    (facts : automatic.facts = subject.facts) (time : automatic.assessmentTime = subject.assessmentAt)
    (removed : RemovedByCanon194 automatic)
    (sameTenure : automatic.tenure = subject.officeTenure) :
    RemovalByCanon192 subject :=
  .byLaw automatic person office facts time removed sameTenure

theorem unsupported_decree_and_absent_canon194_ground_do_not_remove
    (subject : RemovalSubjectCase)
    (incompetent : ∀ case : DecreeRemovalCase, case.toRemovalSubjectCase = subject →
      ¬ case.competentForRemoval case.issuer case.officeTenure case.office case.event.occurredAt)
    (noLawRoute : ∀ automatic : RemovalCase, automatic.person = subject.person →
      automatic.office = subject.office → automatic.facts = subject.facts →
      automatic.assessmentTime = subject.assessmentAt → automatic.tenure = subject.officeTenure →
      ¬ RemovedByCanon194 automatic) :
    ¬ RemovalByCanon192 subject := by
  intro removal
  cases removal with
  | legitimateDecree case same competent _ => exact incompetent case same competent
  | byLaw automatic person office facts time removed sameTenure =>
      exact noLawRoute automatic person office facts time sameTenure removed

theorem decree_removal_does_not_erase_contract_right
    (d : DecreeRemovalCase) (contract : ActId)
    (competent : d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt)
    (legitimate : d.legitimatelyIssued d.act.id)
    (right : String) (acquired : d.acquiredContractRight contract d.officeTenure d.person d.office right) :
    RemovalByCanon192 d.toRemovalSubjectCase ∧ ContractRightRetainedUnderCanon192 d contract right :=
  ⟨.legitimateDecree d rfl competent legitimate,competent,legitimate,acquired⟩

/-- The intimation query must identify the same removal decree and
office tenure as the legitimate decree route. A notice of another removal
cannot satisfy the c.193 section 4 prerequisite for this decree. -/
structure RemovalDecreeIntimationCase where
  decree : DecreeRemovalCase
  intimation : OfficeNoticeAndEmeritus.OfficeActionNoticeCase
  sameFacts : intimation.facts = decree.facts
  sameDecree : intimation.action = decree.act.id
  removalKind : intimation.kind = .removal
  sameHolder : intimation.holder = decree.person
  sameOffice : intimation.office = decree.office
  sameTenure : intimation.tenure = decree.officeTenure
  sameAssessment : intimation.assessmentAt = decree.assessmentAt

def WrittenDecreeIntimationByCanon193p4 (c : RemovalDecreeIntimationCase) : Prop :=
  OfficeNoticeAndEmeritus.Canon193p4RemovalPrerequisite c.intimation

/-- These linked prerequisites preserve the difference between actual
legitimate decree issuance and its necessary written intimation. They do
not establish that every legally required condition for effect is met. -/
def DecreeRemovalPrerequisitesByCanon193p4 (c : RemovalDecreeIntimationCase) : Prop :=
  c.decree.competentForRemoval c.decree.issuer c.decree.officeTenure c.decree.office c.decree.event.occurredAt ∧
  c.decree.legitimatelyIssued c.decree.act.id ∧ WrittenDecreeIntimationByCanon193p4 c

/-- C.195 concerns actual effective removal by competent decree, not
automatic loss or mere decree issuance. Other provision may be made by
an applicable norm or a particular arrangement. -/
structure RemovedHolderSupportCase where
  removal : RemovalDecreeIntimationCase
  removalEffect : Event
  actualEffectEvent : eventCoherent removal.decree.facts removalEffect
  effectByAssessment : removalEffect.occurredAt.tick ≤ removal.decree.assessmentAt.tick
  legallyRemovedByDecree : EventId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  officeProvidedSupportUntilRemoval : ActId → PhysicalPersonId → OfficeId → EventId → Prop
  otherProvisionSurveyComplete : Prop
  supportOtherwiseProvided : Sum VersionId ActId → PhysicalPersonId → ActId → EventId → Instant → Prop
  suitableDuration : PhysicalPersonId → EventId → Duration → Prop
  supportArranged : ActId → SubjectId → PhysicalPersonId → EventId → Duration → Prop

def ActualDecreeRemovalByCanon195 (c : RemovedHolderSupportCase) : Prop :=
  c.removal.decree.competentForRemoval c.removal.decree.issuer c.removal.decree.officeTenure
    c.removal.decree.office c.removal.decree.event.occurredAt ∧
  c.removal.decree.legitimatelyIssued c.removal.decree.act.id ∧
  OfficeNoticeAndEmeritus.WrittenEffectPrerequisiteAt c.removal.intimation c.removalEffect.occurredAt ∧
  c.legallyRemovedByDecree c.removalEffect.id c.removal.decree.act.id c.removal.decree.officeTenure
    c.removal.decree.person c.removal.decree.office

def SupportingOfficeByCanon195 (c : RemovedHolderSupportCase) : Prop :=
  c.officeProvidedSupportUntilRemoval c.removal.decree.officeTenure c.removal.decree.person
    c.removal.decree.office c.removalEffect.id

def OtherSupportProvisionByCanon195 (c : RemovedHolderSupportCase) : Prop :=
  ∃ provision, c.supportOtherwiseProvided provision c.removal.decree.person
    c.removal.decree.officeTenure c.removalEffect.id c.removalEffect.occurredAt

def DutyToArrangeSupportByCanon195 (c : RemovedHolderSupportCase) : Prop :=
  ActualDecreeRemovalByCanon195 c ∧ SupportingOfficeByCanon195 c ∧
  c.otherProvisionSurveyComplete ∧ ¬ OtherSupportProvisionByCanon195 c

def SuitableSupportPlanByCanon195 (c : RemovedHolderSupportCase)
    (duration : Duration) : Prop :=
  DutyToArrangeSupportByCanon195 c ∧
  c.suitableDuration c.removal.decree.person c.removalEffect.id duration ∧
  ∃ arrangement event time, c.removal.decree.facts.actEvent arrangement = some event ∧
    c.removal.decree.facts.facts.eventOccurred event time ∧
    time.tick ≤ c.removal.decree.assessmentAt.tick ∧
    c.supportArranged arrangement c.removal.decree.issuer c.removal.decree.person c.removalEffect.id duration

theorem removal_from_supporting_office_creates_support_duty
    (c : RemovedHolderSupportCase)
    (actual : ActualDecreeRemovalByCanon195 c)
    (support : SupportingOfficeByCanon195 c)
    (survey : c.otherProvisionSurveyComplete)
    (noOtherProvision : ¬ OtherSupportProvisionByCanon195 c) :
    RemovalByCanon192 c.removal.decree.toRemovalSubjectCase ∧
      DutyToArrangeSupportByCanon195 c :=
  ⟨.legitimateDecree c.removal.decree rfl actual.1 actual.2.1,
    actual, support, survey, noOtherProvision⟩

theorem other_support_provision_blocks_default_canon195_route
    (c : RemovedHolderSupportCase) (other : OtherSupportProvisionByCanon195 c) :
    ¬ DutyToArrangeSupportByCanon195 c :=
  fun duty => duty.2.2.2 other

theorem non_supporting_office_has_no_canon195_support_duty
    (c : RemovedHolderSupportCase)
    (noSupport : ¬ SupportingOfficeByCanon195 c) :
    ¬ DutyToArrangeSupportByCanon195 c :=
  fun duty => noSupport duty.2.1

/-- C.193 distinguishes indefinite tenure, early removal from a fixed
term, and provision at the authority's prudent discretion. The c.624 §3
exception is an identified external legal premise, not invented here. -/
inductive OfficeTenure where
  | indefinite
  | fixed (endsAt : Instant)
  | atPrudentDiscretion

structure TenureRemovalCase where
  decree : DecreeRemovalCase
  tenure : OfficeTenure
  grantor : SubjectId
  grantEvent : EventId
  grantedAt : Instant
  grantEventLink : decree.facts.actEvent decree.officeTenure = some grantEvent
  grantOccurred : decree.facts.facts.eventOccurred grantEvent grantedAt
  grantBeforeDecree : grantedAt.tick ≤ decree.event.occurredAt.tick
  grantedBy : ActId → SubjectId → PhysicalPersonId → OfficeId → OfficeTenure → Prop
  actualGrantor : grantedBy decree.officeTenure grantor decree.person decree.office tenure
  graveCauseForRemoval : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  discretionAuthority : SubjectId
  grantorExercisedAuthority : ActId → SubjectId → SubjectId → OfficeId → Instant → Prop
  competentDiscretionaryAuthority : SubjectId → ActId → OfficeId → Instant → Prop
  lawAuthorizesDiscretionaryGrant : VersionId → ActId → SubjectId → PhysicalPersonId → OfficeId → Instant → Prop
  removalJudgmentOfAuthority : ActId → SubjectId → SubjectId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  justCauseForRemoval : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  applicableRemovalProcedure : VersionId → ActId → ActId → OfficeId → Instant → Prop
  procedureSurveyComplete : Prop
  procedureObservedBy : VersionId → ActId → SubjectId → Instant → Prop
  religiousSuperiorDuringTenure : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  applicableProperRemovalLaw : VersionId → ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  properLawRemovalCause : VersionId → ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop

def GraveCauseByCanon193p1 (c : TenureRemovalCase) : Prop :=
  c.graveCauseForRemoval c.decree.act.id c.decree.officeTenure c.decree.person c.decree.office c.decree.event.occurredAt

def PrescribedRemovalProcedureObservedByCanon193p1 (c : TenureRemovalCase) : Prop :=
  c.procedureSurveyComplete ∧
  ∀ law, c.applicableRemovalProcedure law c.decree.act.id c.decree.officeTenure c.decree.office c.decree.event.occurredAt →
    c.procedureObservedBy law c.decree.act.id c.decree.issuer c.decree.event.occurredAt

/-- The reserved c.624 §3 scope concerns a religious superior in the same
office tenure. Reasons must be set by the applicable proper law. This local
cross-reference does not itself establish the independent c.624 §3 model. -/
def Canon624p3AppliesToRemovalByCanon193p2 (c : TenureRemovalCase) : Prop :=
  c.religiousSuperiorDuringTenure c.decree.officeTenure c.decree.person
    c.decree.office c.decree.event.occurredAt

def Canon624p3AllowsRemovalByCanon193p2 (c : TenureRemovalCase) : Prop :=
  Canon624p3AppliesToRemovalByCanon193p2 c ∧
  ∃ law, c.applicableProperRemovalLaw law c.decree.act.id c.decree.officeTenure
    c.decree.person c.decree.office c.decree.event.occurredAt ∧
    c.properLawRemovalCause law c.decree.act.id c.decree.officeTenure
      c.decree.person c.decree.office c.decree.event.occurredAt

/-- The same competent legal authority judges removal as made the lawful
discretionary grant. Actual agents may exercise the same identified authority
at distinct times. The predicate records that identity, not an inference
from a shared office label or agent name. -/
def LawfulDiscretionaryGrantByCanon193p3 (c : TenureRemovalCase) : Prop :=
  c.grantorExercisedAuthority c.decree.officeTenure c.grantor c.discretionAuthority c.decree.office c.grantedAt ∧
  c.competentDiscretionaryAuthority c.discretionAuthority c.decree.officeTenure c.decree.office c.grantedAt ∧
  ∃ law, c.lawAuthorizesDiscretionaryGrant law c.decree.officeTenure c.discretionAuthority
    c.decree.person c.decree.office c.grantedAt

def SameAuthorityJudgmentByCanon193p3 (c : TenureRemovalCase) : Prop :=
  c.removalJudgmentOfAuthority c.decree.act.id c.decree.issuer c.discretionAuthority c.decree.officeTenure
    c.decree.person c.decree.office c.decree.event.occurredAt ∧
  c.decree.competentForRemoval c.decree.issuer c.decree.officeTenure c.decree.office c.decree.event.occurredAt

def JustCauseByCanon193p3 (c : TenureRemovalCase) : Prop :=
  c.justCauseForRemoval c.decree.act.id c.decree.officeTenure c.decree.person
    c.decree.office c.decree.event.occurredAt

inductive Canon193RemovalPrerequisite (c : TenureRemovalCase) : Prop where
  | indefinite : c.tenure = .indefinite →
      GraveCauseByCanon193p1 c → PrescribedRemovalProcedureObservedByCanon193p1 c →
      Canon193RemovalPrerequisite c
  | fixedEarly (endTime : Instant) :
      c.tenure = .fixed endTime →
      c.decree.event.occurredAt.tick < endTime.tick →
      GraveCauseByCanon193p1 c → PrescribedRemovalProcedureObservedByCanon193p1 c →
      Canon193RemovalPrerequisite c
  | fixedCanon624Exception (endTime : Instant) :
      c.tenure = .fixed endTime →
      c.decree.event.occurredAt.tick < endTime.tick →
      Canon624p3AllowsRemovalByCanon193p2 c →
      Canon193RemovalPrerequisite c
  | discretionary : c.tenure = .atPrudentDiscretion →
      LawfulDiscretionaryGrantByCanon193p3 c →
      SameAuthorityJudgmentByCanon193p3 c → JustCauseByCanon193p3 c →
      Canon193RemovalPrerequisite c

theorem indefinite_tenure_requires_grave_cause_and_procedure
    (c : TenureRemovalCase) (indefinite : c.tenure = .indefinite)
    (prerequisite : Canon193RemovalPrerequisite c) :
    GraveCauseByCanon193p1 c ∧ PrescribedRemovalProcedureObservedByCanon193p1 c := by
  cases prerequisite with
  | indefinite _ grave procedure => exact ⟨grave, procedure⟩
  | fixedEarly _ fixed _ _ _ => cases indefinite.symm.trans fixed
  | fixedCanon624Exception _ fixed _ _ =>
    cases indefinite.symm.trans fixed
  | discretionary discretionary _ _ _ =>
    cases indefinite.symm.trans discretionary

theorem fixed_term_early_removal_uses_grave_procedure_route
    (c : TenureRemovalCase) (endTime : Instant)
    (fixed : c.tenure = .fixed endTime)
    (early : c.decree.event.occurredAt.tick < endTime.tick)
    (grave : GraveCauseByCanon193p1 c)
    (procedure : PrescribedRemovalProcedureObservedByCanon193p1 c) :
    Canon193RemovalPrerequisite c :=
  .fixedEarly endTime fixed early grave procedure

theorem c624_exception_requires_its_own_permission
    (c : TenureRemovalCase) (endTime : Instant)
    (fixed : c.tenure = .fixed endTime)
    (early : c.decree.event.occurredAt.tick < endTime.tick)
    (allows : Canon624p3AllowsRemovalByCanon193p2 c) :
    Canon193RemovalPrerequisite c :=
  .fixedCanon624Exception endTime fixed early allows

theorem discretionary_removal_requires_same_grantor_just_cause_and_law
    (c : TenureRemovalCase)
    (discretionary : c.tenure = .atPrudentDiscretion)
    (prerequisite : Canon193RemovalPrerequisite c) :
    LawfulDiscretionaryGrantByCanon193p3 c ∧ SameAuthorityJudgmentByCanon193p3 c ∧ JustCauseByCanon193p3 c := by
  cases prerequisite with
  | indefinite indefinite _ _ =>
    cases discretionary.symm.trans indefinite
  | fixedEarly _ fixed _ _ _ =>
    cases discretionary.symm.trans fixed
  | fixedCanon624Exception _ fixed _ _ =>
    cases discretionary.symm.trans fixed
  | discretionary _ grant judgment cause => exact ⟨grant, judgment, cause⟩

end CanonLaw.Stage4.OfficeRemoval
