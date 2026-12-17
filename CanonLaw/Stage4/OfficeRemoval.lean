import CanonLaw.Stage4.OfficeNoticeAndEmeritus
import CanonLaw.Sources.Identity

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.192. Decree removal and removal by law are separate routes. Contractual
rights survive the decree route and are not treated as officeholding. -/
namespace CanonLaw.Stage4.OfficeRemoval

open CanonLaw.Ontology
open CanonLaw.Stage4.SimpleOfficeNorms

structure DecreeRemovalCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  act : Act
  event : Event
  actCoherentHere : actCoherent facts act
  eventCoherentHere : eventCoherent facts event
  actEvent : act.event = event.id
  issuer : SubjectId
  actor : facts.facts.participant act.id issuer .actor
  decreeRemoves : ActId → PhysicalPersonId → OfficeId → Prop
  actualDecree : decreeRemoves act.id person office
  competentForRemoval : SubjectId → OfficeId → Prop
  legitimatelyIssued : ActId → Prop
  contractRight : PhysicalPersonId → OfficeId → String → Prop

inductive RemovalByCanon192 (decree : Option DecreeRemovalCase)
    (automatic : RemovalCase) : Prop where
  | legitimateDecree (case : DecreeRemovalCase) :
      decree = some case →
      case.person = automatic.person →
      case.office = automatic.office →
      case.competentForRemoval case.issuer case.office →
      case.legitimatelyIssued case.act.id →
      RemovalByCanon192 decree automatic
  | byLaw : RemovedByCanon194 automatic →
      RemovalByCanon192 decree automatic

inductive ContractRightRetainedUnderCanon192 (d : DecreeRemovalCase)
    (right : String) : Prop where
  | despiteDecree :
      d.competentForRemoval d.issuer d.office →
      d.legitimatelyIssued d.act.id →
      d.contractRight d.person d.office right →
      ContractRightRetainedUnderCanon192 d right

theorem competent_legitimate_decree_removes_by_canon192
    (d : DecreeRemovalCase) (automatic : RemovalCase)
    (samePerson : d.person = automatic.person)
    (sameOffice : d.office = automatic.office)
    (competent : d.competentForRemoval d.issuer d.office)
    (legitimate : d.legitimatelyIssued d.act.id) :
    RemovalByCanon192 (some d) automatic :=
  .legitimateDecree d rfl samePerson sameOffice competent legitimate

theorem canon194_removal_supplies_canon192_law_route
    (d : Option DecreeRemovalCase) (automatic : RemovalCase)
    (removed : RemovedByCanon194 automatic) :
    RemovalByCanon192 d automatic :=
  .byLaw removed

theorem unsupported_decree_and_absent_canon194_ground_do_not_remove
    (d : Option DecreeRemovalCase) (automatic : RemovalCase)
    (incompetent : ∀ case, d = some case →
      ¬ case.competentForRemoval case.issuer case.office)
    (noLawRoute : ¬ RemovedByCanon194 automatic) :
    ¬ RemovalByCanon192 d automatic := by
  intro removal
  cases removal with
  | legitimateDecree case present _ _ competent _ =>
    exact incompetent case present competent
  | byLaw route => exact noLawRoute route

theorem decree_removal_does_not_erase_contract_right
    (d : DecreeRemovalCase) (automatic : RemovalCase)
    (samePerson : d.person = automatic.person)
    (sameOffice : d.office = automatic.office)
    (competent : d.competentForRemoval d.issuer d.office)
    (legitimate : d.legitimatelyIssued d.act.id)
    (right : String) (acquired : d.contractRight d.person d.office right) :
    RemovalByCanon192 (some d) automatic ∧
      ContractRightRetainedUnderCanon192 d right :=
  ⟨.legitimateDecree d rfl samePerson sameOffice competent legitimate,
    .despiteDecree competent legitimate acquired⟩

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
      c.decree.competentForRemoval c.decree.issuer c.decree.office →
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
    (competent : c.decree.competentForRemoval c.decree.issuer c.decree.office)
    (legitimate : c.decree.legitimatelyIssued c.decree.act.id)
    (support : c.officeProvidedSupport c.decree.office c.decree.person)
    (noOtherProvision : c.otherProvision = none) :
    RemovalByCanon192 (some c.decree) c.automatic ∧
      DutyToArrangeSupportByCanon195 c :=
  ⟨.legitimateDecree c.decree rfl c.samePerson c.sameOffice competent legitimate,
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
  grantedBy : SubjectId → PhysicalPersonId → OfficeId → Prop
  actualGrantor : grantedBy grantor decree.person decree.office
  graveCause : Prop
  justCause : Prop
  prescribedProcedureObserved : Prop
  accordingToLaw : Prop
  canon624p3Applies : Prop
  canon624p3AllowsRemoval : Prop

inductive Canon193RemovalPrerequisite (c : TenureRemovalCase) : Prop where
  | indefinite : c.tenure = .indefinite →
      c.graveCause → c.prescribedProcedureObserved →
      Canon193RemovalPrerequisite c
  | fixedEarly (endTime : Instant) :
      c.tenure = .fixed endTime →
      c.decree.event.occurredAt.tick < endTime.tick →
      ¬ c.canon624p3Applies →
      c.graveCause → c.prescribedProcedureObserved →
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
    c.graveCause ∧ c.prescribedProcedureObserved := by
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
    (grave : c.graveCause)
    (procedure : c.prescribedProcedureObserved) :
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
