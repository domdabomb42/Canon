import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.GovernancePowerKinds

/-! C.129 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Sacred orders and
lay cooperation are distinct routes concerning the same kind of governance
power. The divine-institution language is recorded as source attribution;
the kernel does not prove a theological origin. -/
namespace CanonLaw.Stage4.GovernanceSubjects

open CanonLaw.Ontology
open CanonLaw.Stage4.BaptismalPersonhood
open CanonLaw.Stage4.Governance

structure GovernanceSubjectCase where
  baptism : BaptismalPersonCase
  powerKind : PowerKind
  law : VersionId
  lawQualifiesOrdained : VersionId → PowerKind → Prop
  lawPermitsLayCooperation : VersionId → PowerKind → Prop
  actualCooperation : ActId → PhysicalPersonId → PowerKind → Prop

structure OrdainedGovernanceCase where
  base : GovernanceSubjectCase
  ordersEvent : Event
  ordersOccurred : eventCoherent base.baptism.facts ordersEvent
  ordinationFact : base.baptism.facts.facts.ordainedAt
    base.baptism.person ordersEvent.occurredAt
  ordersPersist : PhysicalPersonId → Instant → Instant → Prop

def QualifiedForGovernanceByCanon129p1
    (c : OrdainedGovernanceCase) : Prop :=
  c.ordersEvent.occurredAt.tick ≤ c.base.baptism.assessedAt.tick ∧
  c.ordersPersist c.base.baptism.person c.ordersEvent.occurredAt
    c.base.baptism.assessedAt ∧
  c.base.lawQualifiesOrdained c.base.law c.base.powerKind

def MayCooperateByCanon129p2 (c : GovernanceSubjectCase) : Prop :=
  ConstitutedPersonByCanon96 c.baptism ∧
  c.baptism.inCommunion c.baptism.person c.baptism.church
    c.baptism.assessedAt ∧
  c.baptism.facts.facts.hasStatus c.baptism.person .lay
    c.baptism.assessedAt ∧
    c.lawPermitsLayCooperation c.law c.powerKind

theorem ordained_person_needs_continuing_orders_and_law
    (c : OrdainedGovernanceCase)
    (qualified : QualifiedForGovernanceByCanon129p1 c) :
    c.ordersPersist c.base.baptism.person c.ordersEvent.occurredAt
      c.base.baptism.assessedAt ∧
      c.base.lawQualifiesOrdained c.base.law c.base.powerKind :=
  qualified.2

theorem lay_cooperation_needs_legal_permission
    (c : GovernanceSubjectCase)
    (noPermission : ¬ c.lawPermitsLayCooperation c.law c.powerKind) :
    ¬ MayCooperateByCanon129p2 c :=
  fun cooperation => noPermission cooperation.2.2.2

theorem baptized_lay_member_with_permission_may_cooperate
    (c : GovernanceSubjectCase)
    (communion : c.baptism.inCommunion c.baptism.person
      c.baptism.church c.baptism.assessedAt)
    (lay : c.baptism.facts.facts.hasStatus c.baptism.person .lay
      c.baptism.assessedAt)
    (permission : c.lawPermitsLayCooperation c.law c.powerKind) :
    MayCooperateByCanon129p2 c :=
  ⟨coherent_baptism_constitutes_person c.baptism, communion,
    lay, permission⟩

end CanonLaw.Stage4.GovernanceSubjects
