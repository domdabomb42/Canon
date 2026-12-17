import CanonLaw.Stage4.OfficeNoticeAndEmeritus

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.190–191. Provision rights for both offices, an unwilling holder's
protections, written notice, possession and remuneration are distinct. -/
namespace CanonLaw.Stage4.OfficeTransfer

open CanonLaw.Ontology
open CanonLaw.Stage4.OfficeNoticeAndEmeritus

structure TransferCase where
  facts : CoherentFacts
  transfer : Act
  occurrence : Event
  coherentAct : actCoherent facts transfer
  coherentEvent : eventCoherent facts occurrence
  transferEvent : transfer.event = occurrence.id
  issuer : SubjectId
  actor : facts.facts.participant transfer.id issuer .actor
  holder : PhysicalPersonId
  priorOffice : OfficeId
  newOffice : OfficeId
  distinctOffices : priorOffice ≠ newOffice
  heldPrior : facts.facts.officeHeld holder priorOffice occurrence.occurredAt
  transfers : ActId → PhysicalPersonId → OfficeId → OfficeId → Prop
  sameTransfer : transfers transfer.id holder priorOffice newOffice
  rightToProvide : SubjectId → OfficeId → Prop
  holderWilling : Prop
  graveCause : Prop
  procedureObserved : Prop
  objectionsPermitted : Prop
  notice : OfficeActionNoticeCase
  noticeAction : notice.action = transfer.id
  noticeKind : notice.kind = .transfer
  noticeHolder : notice.holder = holder

def Canon190IssuerHasBothProvisionRights (c : TransferCase) : Prop :=
  c.rightToProvide c.issuer c.priorOffice ∧
  c.rightToProvide c.issuer c.newOffice

def Canon190UnwillingHolderProtected (c : TransferCase) : Prop :=
  c.holderWilling ∨
    (c.graveCause ∧ c.procedureObserved ∧ c.objectionsPermitted)

inductive Canon190Prerequisites (c : TransferCase) : Prop where
  | authorized : Canon190IssuerHasBothProvisionRights c →
      Canon190UnwillingHolderProtected c →
      Canon190p3TransferPrerequisite c.notice →
      Canon190Prerequisites c

theorem both_office_provision_rights_are_necessary
    (c : TransferCase) (effective : Canon190Prerequisites c) :
    c.rightToProvide c.issuer c.priorOffice ∧
      c.rightToProvide c.issuer c.newOffice := by
  cases effective with
  | authorized rights _ _ => exact rights

theorem unwilling_transfer_needs_grave_cause_procedure_and_objections
    (c : TransferCase) (effective : Canon190Prerequisites c)
    (unwilling : ¬ c.holderWilling) :
    c.graveCause ∧ c.procedureObserved ∧ c.objectionsPermitted := by
  cases effective with
  | authorized _ protection _ =>
    cases protection with
    | inl willing => exact False.elim (unwilling willing)
    | inr requirements => exact requirements

theorem written_notice_is_necessary_for_effective_transfer
    (c : TransferCase) (effective : Canon190Prerequisites c) :
    WrittenEffectPrerequisite c.notice := by
  cases effective with
  | authorized _ _ notice => exact notice.2

theorem no_notice_prevents_canon190_prerequisites
    (c : TransferCase) (absent : c.notice.notice = none) :
    ¬ Canon190Prerequisites c := by
  intro effective
  exact no_notice_prevents_transfer_or_removal_effect_route c.notice absent
    (written_notice_is_necessary_for_effective_transfer c effective)

/-- C.191 §1 makes possession of the new office the default vacancy
trigger. A contrary law or competent authority direction is a separate
exception, not inferred from lack of a record. -/
structure TransferPossessionCase where
  transfer : TransferCase
  effectiveTransfer : ActId → Prop
  actualEffective : effectiveTransfer transfer.transfer.id
  legalPrerequisites : Canon190Prerequisites transfer
  possession : Event
  possessionOccurred : eventCoherent transfer.facts possession
  possessesOffice : EventId → PhysicalPersonId → OfficeId → Prop
  actualPossession : possessesOffice possession.id transfer.holder transfer.newOffice
  afterTransfer : transfer.occurrence.occurredAt.tick ≤ possession.occurredAt.tick
  contraryLaw : Prop
  contraryAuthorityDirection : Prop
  salaryAssignedToPrior : Nat

inductive PriorOfficeVacatedByCanon191 (c : TransferPossessionCase) : Prop where
  | onPossession : ¬ c.contraryLaw →
      ¬ c.contraryAuthorityDirection →
      PriorOfficeVacatedByCanon191 c

theorem canonical_possession_vacates_prior_office_by_default
    (c : TransferPossessionCase)
    (noContraryLaw : ¬ c.contraryLaw)
    (noDirection : ¬ c.contraryAuthorityDirection) :
    PriorOfficeVacatedByCanon191 c :=
  .onPossession noContraryLaw noDirection

theorem contrary_authority_direction_blocks_default_vacancy
    (c : TransferPossessionCase)
    (direction : c.contraryAuthorityDirection) :
    ¬ PriorOfficeVacatedByCanon191 c := by
  intro vacant
  cases vacant with
  | onPossession _ noDirection => exact noDirection direction

/-- The remuneration claim persists until canonical possession; this
relation does not assert that a payment has already been made. -/
def PriorOfficeRemunerationDueByCanon191 (c : TransferPossessionCase)
    (t : Instant) (amount : Nat) : Prop :=
  amount = c.salaryAssignedToPrior ∧
  c.transfer.occurrence.occurredAt.tick ≤ t.tick ∧
  t.tick < c.possession.occurredAt.tick

theorem prior_salary_is_due_between_transfer_and_possession
    (c : TransferPossessionCase) (t : Instant)
    (afterTransfer : c.transfer.occurrence.occurredAt.tick ≤ t.tick)
    (beforePossession : t.tick < c.possession.occurredAt.tick) :
    PriorOfficeRemunerationDueByCanon191 c t c.salaryAssignedToPrior :=
  ⟨rfl, afterTransfer, beforePossession⟩

theorem prior_salary_route_ends_at_possession
    (c : TransferPossessionCase) :
    ¬ PriorOfficeRemunerationDueByCanon191 c c.possession.occurredAt
      c.salaryAssignedToPrior := by
  intro due
  exact (Nat.lt_irrefl _) due.2.2

end CanonLaw.Stage4.OfficeTransfer
