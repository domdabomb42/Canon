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
  lawRemovesTenureAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop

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
      subject.lawRemovesTenureAt subject.officeTenure subject.person subject.office subject.assessmentAt →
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
    (sameTenure : subject.lawRemovesTenureAt subject.officeTenure subject.person subject.office subject.assessmentAt) :
    RemovalByCanon192 subject :=
  .byLaw automatic person office facts time removed sameTenure

theorem unsupported_decree_and_absent_canon194_ground_do_not_remove
    (subject : RemovalSubjectCase)
    (incompetent : ∀ case : DecreeRemovalCase, case.toRemovalSubjectCase = subject →
      ¬ case.competentForRemoval case.issuer case.officeTenure case.office case.event.occurredAt)
    (noLawRoute : ¬ subject.lawRemovesTenureAt subject.officeTenure subject.person subject.office subject.assessmentAt) :
    ¬ RemovalByCanon192 subject := by
  intro removal
  cases removal with
  | legitimateDecree case same competent _ => exact incompetent case same competent
  | byLaw _ _ _ _ _ _ sameTenure => exact noLawRoute sameTenure

theorem decree_removal_does_not_erase_contract_right
    (d : DecreeRemovalCase) (contract : ActId)
    (competent : d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt)
    (legitimate : d.legitimatelyIssued d.act.id)
    (right : String) (acquired : d.acquiredContractRight contract d.officeTenure d.person d.office right) :
    RemovalByCanon192 d.toRemovalSubjectCase ∧ ContractRightRetainedUnderCanon192 d contract right :=
  ⟨.legitimateDecree d rfl competent legitimate,competent,legitimate,acquired⟩

/-- C.195 attaches a support duty only to the decree route and only when
the office actually supplied the removed person's support. Suitability of
a duration is a supplied contextual assessment, not a fixed number. -/
structure RemovedHolderSupportCase where
  decree : DecreeRemovalCase
  automatic : RemovalCase
  samePerson : decree.person = automatic.person
  sameOffice : decree.office = automatic.office
  officeProvidedSupport : OfficeId → PhysicalPersonId → Prop
  otherProvision : Option VersionId
  suitableDuration : Duration → Prop
  supportArranged : SubjectId → PhysicalPersonId → Duration → Prop

inductive DutyToArrangeSupportByCanon195
    (c : RemovedHolderSupportCase) : Prop where
  | afterDecree :
      c.decree.competentForRemoval c.decree.issuer c.decree.officeTenure c.decree.office c.decree.event.occurredAt →
      c.decree.legitimatelyIssued c.decree.act.id →
      c.officeProvidedSupport c.decree.office c.decree.person →
      c.otherProvision = none → DutyToArrangeSupportByCanon195 c

def SuitableSupportPlanByCanon195 (c : RemovedHolderSupportCase)
    (duration : Duration) : Prop :=
  DutyToArrangeSupportByCanon195 c ∧
  c.suitableDuration duration ∧
  c.supportArranged c.decree.issuer c.decree.person duration

theorem removal_from_supporting_office_creates_support_duty
    (c : RemovedHolderSupportCase)
    (competent : c.decree.competentForRemoval c.decree.issuer c.decree.officeTenure c.decree.office c.decree.event.occurredAt)
    (legitimate : c.decree.legitimatelyIssued c.decree.act.id)
    (support : c.officeProvidedSupport c.decree.office c.decree.person)
    (noOtherProvision : c.otherProvision = none) :
    RemovalByCanon192 c.decree.toRemovalSubjectCase ∧
      DutyToArrangeSupportByCanon195 c :=
  ⟨.legitimateDecree c.decree rfl competent legitimate,
    .afterDecree competent legitimate support noOtherProvision⟩

theorem other_support_provision_blocks_default_canon195_route
    (c : RemovedHolderSupportCase) (other : VersionId)
    (specified : c.otherProvision = some other) :
    ¬ DutyToArrangeSupportByCanon195 c := by
  intro duty
  cases duty with
  | afterDecree _ _ _ noOther =>
    rw [specified] at noOther
    cases noOther

theorem non_supporting_office_has_no_canon195_support_duty
    (c : RemovedHolderSupportCase)
    (noSupport : ¬ c.officeProvidedSupport c.decree.office c.decree.person) :
    ¬ DutyToArrangeSupportByCanon195 c := by
  intro duty
  cases duty with
  | afterDecree _ _ support _ => exact noSupport support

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
  justCause : Prop
  applicableRemovalProcedure : VersionId → ActId → ActId → OfficeId → Instant → Prop
  procedureSurveyComplete : Prop
  procedureObservedBy : VersionId → ActId → SubjectId → Instant → Prop
  accordingToLaw : Prop
  canon624p3Applies : Prop
  canon624p3AllowsRemoval : Prop

def GraveCauseByCanon193p1 (c : TenureRemovalCase) : Prop :=
  c.graveCauseForRemoval c.decree.act.id c.decree.officeTenure c.decree.person c.decree.office c.decree.event.occurredAt

def PrescribedRemovalProcedureObservedByCanon193p1 (c : TenureRemovalCase) : Prop :=
  c.procedureSurveyComplete ∧
  ∀ law, c.applicableRemovalProcedure law c.decree.act.id c.decree.officeTenure c.decree.office c.decree.event.occurredAt →
    c.procedureObservedBy law c.decree.act.id c.decree.issuer c.decree.event.occurredAt

inductive Canon193RemovalPrerequisite (c : TenureRemovalCase) : Prop where
  | indefinite : c.tenure = .indefinite →
      GraveCauseByCanon193p1 c → PrescribedRemovalProcedureObservedByCanon193p1 c →
      Canon193RemovalPrerequisite c
  | fixedEarly (endTime : Instant) :
      c.tenure = .fixed endTime →
      c.decree.event.occurredAt.tick < endTime.tick →
      ¬ c.canon624p3Applies →
      GraveCauseByCanon193p1 c → PrescribedRemovalProcedureObservedByCanon193p1 c →
      Canon193RemovalPrerequisite c
  | fixedCanon624Exception (endTime : Instant) :
      c.tenure = .fixed endTime →
      c.decree.event.occurredAt.tick < endTime.tick →
      c.canon624p3Applies → c.canon624p3AllowsRemoval →
      Canon193RemovalPrerequisite c
  | discretionary : c.tenure = .atPrudentDiscretion →
      c.decree.issuer = c.grantor →
      c.justCause → c.accordingToLaw →
      Canon193RemovalPrerequisite c

theorem indefinite_tenure_requires_grave_cause_and_procedure
    (c : TenureRemovalCase) (indefinite : c.tenure = .indefinite)
    (prerequisite : Canon193RemovalPrerequisite c) :
    GraveCauseByCanon193p1 c ∧ PrescribedRemovalProcedureObservedByCanon193p1 c := by
  cases prerequisite with
  | indefinite _ grave procedure => exact ⟨grave, procedure⟩
  | fixedEarly _ fixed _ _ _ _ => cases indefinite.symm.trans fixed
  | fixedCanon624Exception _ fixed _ _ _ =>
    cases indefinite.symm.trans fixed
  | discretionary discretionary _ _ _ =>
    cases indefinite.symm.trans discretionary

theorem fixed_term_early_removal_uses_grave_procedure_route
    (c : TenureRemovalCase) (endTime : Instant)
    (fixed : c.tenure = .fixed endTime)
    (early : c.decree.event.occurredAt.tick < endTime.tick)
    (noException : ¬ c.canon624p3Applies)
    (grave : GraveCauseByCanon193p1 c)
    (procedure : PrescribedRemovalProcedureObservedByCanon193p1 c) :
    Canon193RemovalPrerequisite c :=
  .fixedEarly endTime fixed early noException grave procedure

theorem c624_exception_requires_its_own_permission
    (c : TenureRemovalCase) (endTime : Instant)
    (fixed : c.tenure = .fixed endTime)
    (early : c.decree.event.occurredAt.tick < endTime.tick)
    (exception : c.canon624p3Applies)
    (allows : c.canon624p3AllowsRemoval) :
    Canon193RemovalPrerequisite c :=
  .fixedCanon624Exception endTime fixed early exception allows

theorem discretionary_removal_requires_same_grantor_just_cause_and_law
    (c : TenureRemovalCase)
    (discretionary : c.tenure = .atPrudentDiscretion)
    (prerequisite : Canon193RemovalPrerequisite c) :
    c.decree.issuer = c.grantor ∧ c.justCause ∧ c.accordingToLaw := by
  cases prerequisite with
  | indefinite indefinite _ _ =>
    cases discretionary.symm.trans indefinite
  | fixedEarly _ fixed _ _ _ _ =>
    cases discretionary.symm.trans fixed
  | fixedCanon624Exception _ fixed _ _ _ =>
    cases discretionary.symm.trans fixed
  | discretionary _ same just law => exact ⟨same, just, law⟩

end CanonLaw.Stage4.OfficeRemoval
