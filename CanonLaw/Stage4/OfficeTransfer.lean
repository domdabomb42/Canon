import CanonLaw.Stage4.OfficeNoticeAndEmeritus

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.190–191. Provision rights for both offices, an unwilling holder's
protections, written notice, possession and remuneration are distinct. -/
namespace CanonLaw.Stage4.OfficeTransfer

open CanonLaw.Ontology
open CanonLaw.Stage4.OfficeNoticeAndEmeritus

structure TransferAuthorityCase where
  facts : CoherentFacts
  proposedTransfer : ActId
  proposedAt : Instant
  issuer : SubjectId
  holder : PhysicalPersonId
  priorOffice : OfficeId
  newOffice : OfficeId
  priorTenure : ActId
  distinctOffices : priorOffice ≠ newOffice
  heldPrior : facts.facts.officeHeld holder priorOffice proposedAt
  holdsTenureAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualPriorTenure : holdsTenureAt priorTenure holder priorOffice proposedAt
  rightToProvideAt : SubjectId → OfficeId → Instant → Prop

structure TransferCase extends TransferAuthorityCase where
  transfer : Act
  occurrence : Event
  coherentAct : actCoherent facts transfer
  coherentEvent : eventCoherent facts occurrence
  transferEvent : transfer.event = occurrence.id
  proposedActMatches : proposedTransfer = transfer.id
  proposedTimeMatches : proposedAt = occurrence.occurredAt
  actor : facts.facts.participant transfer.id issuer .actor
  transfers : ActId → ActId → PhysicalPersonId → OfficeId → OfficeId → Prop
  sameTransfer : transfers transfer.id priorTenure holder priorOffice newOffice
  willingToTransfer : PhysicalPersonId → ActId → ActId → OfficeId → OfficeId → Instant → Prop
  unwillingToTransfer : PhysicalPersonId → ActId → ActId → OfficeId → OfficeId → Instant → Prop
  willingnessExclusive : ∀ person act tenure prior new time,
    willingToTransfer person act tenure prior new time → ¬ unwillingToTransfer person act tenure prior new time
  graveCauseFor : ActId → ActId → PhysicalPersonId → OfficeId → OfficeId → Instant → Prop
  applicableProcedure : VersionId → ActId → OfficeId → OfficeId → Instant → Prop
  procedureSurveyComplete : Prop
  procedureObserved : VersionId → ActId → SubjectId → Instant → Prop
  rightToObjectPreserved : PhysicalPersonId → ActId → ActId → OfficeId → Instant → Prop
  notice : OfficeActionNoticeCase
  noticeAction : notice.action = transfer.id
  noticeKind : notice.kind = .transfer
  noticeHolder : notice.holder = holder
  noticeOffice : notice.office = priorOffice
  noticeTenure : notice.tenure = priorTenure
  noticeFacts : notice.facts = facts

def MayTransferByCanon190p1 (c : TransferAuthorityCase) : Prop :=
  c.rightToProvideAt c.issuer c.priorOffice c.proposedAt ∧
  c.rightToProvideAt c.issuer c.newOffice c.proposedAt

def Canon190IssuerHasBothProvisionRights (c : TransferCase) : Prop :=
  MayTransferByCanon190p1 c.toTransferAuthorityCase

def TransferWillingByCanon190p2 (c : TransferCase) : Prop :=
  c.willingToTransfer c.holder c.transfer.id c.priorTenure c.priorOffice c.newOffice c.proposedAt

def TransferUnwillingByCanon190p2 (c : TransferCase) : Prop :=
  c.unwillingToTransfer c.holder c.transfer.id c.priorTenure c.priorOffice c.newOffice c.proposedAt

def RightToPresentContraryArgumentsByCanon190p2 (c : TransferCase) : Prop :=
  TransferUnwillingByCanon190p2 c

def GraveTransferCauseByCanon190p2 (c : TransferCase) : Prop :=
  c.graveCauseFor c.transfer.id c.priorTenure c.holder c.priorOffice c.newOffice c.proposedAt

def PrescribedTransferProcedureObservedByCanon190p2 (c : TransferCase) : Prop :=
  c.procedureSurveyComplete ∧
  ∀ law, c.applicableProcedure law c.transfer.id c.priorOffice c.newOffice c.proposedAt →
    c.procedureObserved law c.transfer.id c.issuer c.proposedAt

def HolderObjectionRightPreservedByCanon190p2 (c : TransferCase) : Prop :=
  c.rightToObjectPreserved c.holder c.transfer.id c.priorTenure c.priorOffice c.proposedAt

def Canon190UnwillingHolderProtected (c : TransferCase) : Prop :=
  TransferWillingByCanon190p2 c ∨
    (TransferUnwillingByCanon190p2 c ∧ GraveTransferCauseByCanon190p2 c ∧
      PrescribedTransferProcedureObservedByCanon190p2 c ∧ HolderObjectionRightPreservedByCanon190p2 c)

inductive Canon190Prerequisites (c : TransferCase) : Prop where
  | authorized : Canon190IssuerHasBothProvisionRights c →
      Canon190UnwillingHolderProtected c →
      Canon190p3TransferPrerequisite c.notice →
      Canon190Prerequisites c

theorem both_office_provision_rights_are_necessary
    (c : TransferCase) (effective : Canon190Prerequisites c) :
    c.rightToProvideAt c.issuer c.priorOffice c.proposedAt ∧
      c.rightToProvideAt c.issuer c.newOffice c.proposedAt := by
  cases effective with
  | authorized rights _ _ => exact rights

theorem unwilling_transfer_needs_grave_cause_procedure_and_objections
    (c : TransferCase) (effective : Canon190Prerequisites c)
    (unwilling : TransferUnwillingByCanon190p2 c) :
    GraveTransferCauseByCanon190p2 c ∧ PrescribedTransferProcedureObservedByCanon190p2 c ∧
      HolderObjectionRightPreservedByCanon190p2 c := by
  cases effective with
  | authorized _ protection _ =>
    cases protection with
    | inl willing =>
      exact False.elim (c.willingnessExclusive c.holder c.transfer.id c.priorTenure c.priorOffice c.newOffice c.proposedAt willing unwilling)
    | inr requirements => exact requirements.2

theorem written_notice_is_necessary_for_effective_transfer
    (c : TransferCase) (effective : Canon190Prerequisites c) :
    WrittenEffectPrerequisite c.notice := by
  cases effective with
  | authorized _ _ notice => exact notice.2

theorem no_notice_prevents_canon190_prerequisites
    (c : TransferCase) (absent : ∀ notice, ¬ c.notice.recognizedNotice notice) :
    ¬ Canon190Prerequisites c := by
  intro effective
  exact no_notice_prevents_transfer_or_removal_effect_route c.notice absent
    (written_notice_is_necessary_for_effective_transfer c effective)

/-- Canonical possession is assessed separately from effective transfer.
It may not yet have happened. Both titles and the legally effective
transfer event are identified. -/
structure RemunerationId where
  key : String
  deriving DecidableEq, Repr

structure TransferPossessionCase where
  transfer : TransferCase
  effectiveEvent : Event
  effectiveEventOccurred : eventCoherent transfer.facts effectiveEvent
  effectiveTransfer : EventId → ActId → ActId → PhysicalPersonId → OfficeId → OfficeId → Prop
  actualEffective : effectiveTransfer effectiveEvent.id transfer.transfer.id transfer.priorTenure
    transfer.holder transfer.priorOffice transfer.newOffice
  transferBeforeEffect : transfer.occurrence.occurredAt.tick ≤ effectiveEvent.occurredAt.tick
  legalPrerequisites : Canon190Prerequisites transfer
  noticeBeforeEffect : WrittenEffectPrerequisiteAt transfer.notice effectiveEvent.occurredAt
  newTenure : ActId
  assessmentAt : Instant
  assessedAfterEffect : effectiveEvent.occurredAt.tick ≤ assessmentAt.tick
  canonicallyPossessesOffice : EventId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  possessionReviewComplete : Prop
  exceptionReviewComplete : Instant → Prop
  applicableContraryLaw : VersionId → ActId → ActId → OfficeId → OfficeId → Instant → Prop
  /-- Legally operative prescribed instant after applicable source/conflict review. -/
  lawPrescribesVacancyAt : VersionId → ActId → ActId → OfficeId → OfficeId → Instant → Prop
  contraryAuthorityDirection : ActId → SubjectId → ActId → ActId → OfficeId → OfficeId → Instant → Prop
  competentToDirectVacancyAt : SubjectId → OfficeId → OfficeId → Instant → Prop
  /-- Legally operative direction-specified instant after competence and source review. -/
  directionPrescribesVacancyAt : ActId → ActId → ActId → OfficeId → OfficeId → Instant → Prop
  remunerationAssignedToPriorAt : RemunerationId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  remunerationPaymentFor : EventId → RemunerationId → ActId → PhysicalPersonId → OfficeId → Instant → Prop

def ActualCanonicalPossessionByCanon191 (c : TransferPossessionCase) (event : EventId) (time : Instant) : Prop :=
  c.transfer.facts.facts.eventOccurred event time ∧
  c.canonicallyPossessesOffice event c.transfer.transfer.id c.newTenure c.transfer.holder c.transfer.newOffice ∧
  c.effectiveEvent.occurredAt.tick ≤ time.tick ∧ time.tick ≤ c.assessmentAt.tick

def FirstCanonicalPossessionByCanon191 (c : TransferPossessionCase) (event : EventId) (time : Instant) : Prop :=
  ActualCanonicalPossessionByCanon191 c event time ∧ c.possessionReviewComplete ∧
  ∀ other when, ActualCanonicalPossessionByCanon191 c other when → time.tick ≤ when.tick

def ApplicableContraryVacancyLawByCanon191p1 (c : TransferPossessionCase) (time : Instant) : Prop :=
  ∃ law, c.applicableContraryLaw law c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time

def ActualContraryAuthorityDirectionByCanon191p1 (c : TransferPossessionCase)
    (act : ActId) (time : Instant) : Prop :=
  ∃ event issuer directedAt,
    c.transfer.facts.actEvent act = some event ∧ c.transfer.facts.facts.eventOccurred event directedAt ∧
    c.transfer.facts.facts.participant act issuer .actor ∧
    c.competentToDirectVacancyAt issuer c.transfer.priorOffice c.transfer.newOffice directedAt ∧
    c.contraryAuthorityDirection act issuer c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time ∧
    directedAt.tick ≤ time.tick

def DefaultPriorOfficeVacancyByCanon191p1 (c : TransferPossessionCase) (time : Instant) : Prop :=
  (∃ event, FirstCanonicalPossessionByCanon191 c event time) ∧ c.exceptionReviewComplete time ∧
  ¬ ApplicableContraryVacancyLawByCanon191p1 c time ∧
  ¬ ∃ act, ActualContraryAuthorityDirectionByCanon191p1 c act time

inductive PriorOfficeVacatedAtByCanon191 (c : TransferPossessionCase) : Instant → Prop where
  | onPossession (time : Instant) : DefaultPriorOfficeVacancyByCanon191p1 c time →
      PriorOfficeVacatedAtByCanon191 c time
  | byContraryLaw (law : VersionId) (time : Instant) :
      c.exceptionReviewComplete time → c.applicableContraryLaw law c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time →
      c.lawPrescribesVacancyAt law c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time →
      c.effectiveEvent.occurredAt.tick ≤ time.tick → time.tick ≤ c.assessmentAt.tick →
      PriorOfficeVacatedAtByCanon191 c time
  | byAuthorityDirection (act : ActId) (time : Instant) :
      c.exceptionReviewComplete time → ActualContraryAuthorityDirectionByCanon191p1 c act time →
      c.directionPrescribesVacancyAt act c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time →
      c.effectiveEvent.occurredAt.tick ≤ time.tick → time.tick ≤ c.assessmentAt.tick →
      PriorOfficeVacatedAtByCanon191 c time

def PriorOfficeVacatedByCanon191 (c : TransferPossessionCase) : Prop :=
  ∃ time, PriorOfficeVacatedAtByCanon191 c time

theorem canonical_possession_vacates_prior_office_by_default
    (c : TransferPossessionCase) (time : Instant)
    (default : DefaultPriorOfficeVacancyByCanon191p1 c time) :
    PriorOfficeVacatedAtByCanon191 c time := .onPossession time default

theorem contrary_authority_direction_blocks_default_vacancy
    (c : TransferPossessionCase) (act : ActId) (time : Instant)
    (direction : ActualContraryAuthorityDirectionByCanon191p1 c act time) :
    ¬ DefaultPriorOfficeVacancyByCanon191p1 c time :=
  fun default => default.2.2.2 ⟨act,direction⟩

/-- Remuneration attached to the actual prior office title continues
after effective transfer until actual canonical possession of the new
title, even where a contrary vacancy direction altered §1's timing.
The right to remuneration is distinct from actual payment. -/
def PriorOfficeRemunerationDueByCanon191 (c : TransferPossessionCase) (t : Instant) (remuneration : RemunerationId) : Prop :=
  c.remunerationAssignedToPriorAt remuneration c.transfer.priorTenure c.transfer.holder c.transfer.priorOffice t ∧
  c.effectiveEvent.occurredAt.tick ≤ t.tick ∧ t.tick ≤ c.assessmentAt.tick ∧
  c.possessionReviewComplete ∧ ¬ ∃ event when, ActualCanonicalPossessionByCanon191 c event when ∧ when.tick ≤ t.tick

def ActualRemunerationPaymentByCanon191p2 (c : TransferPossessionCase) (t : Instant) (remuneration : RemunerationId) : Prop :=
  ∃ event, c.transfer.facts.facts.eventOccurred event t ∧
    c.remunerationPaymentFor event remuneration c.transfer.priorTenure c.transfer.holder c.transfer.priorOffice t

theorem prior_salary_is_due_between_transfer_and_possession
    (c : TransferPossessionCase) (t : Instant) (remuneration : RemunerationId)
    (assigned : c.remunerationAssignedToPriorAt remuneration c.transfer.priorTenure c.transfer.holder c.transfer.priorOffice t)
    (afterTransfer : c.effectiveEvent.occurredAt.tick ≤ t.tick) (assessed : t.tick ≤ c.assessmentAt.tick)
    (review : c.possessionReviewComplete)
    (beforePossession : ¬ ∃ event when, ActualCanonicalPossessionByCanon191 c event when ∧ when.tick ≤ t.tick) :
    PriorOfficeRemunerationDueByCanon191 c t remuneration :=
  ⟨assigned,afterTransfer,assessed,review,beforePossession⟩

theorem prior_salary_route_ends_at_possession
    (c : TransferPossessionCase) (event : EventId) (time : Instant) (remuneration : RemunerationId)
    (possession : ActualCanonicalPossessionByCanon191 c event time) :
    ¬ PriorOfficeRemunerationDueByCanon191 c time remuneration :=
  fun due => due.2.2.2.2 ⟨event,time,possession,Nat.le_refl _⟩

end CanonLaw.Stage4.OfficeTransfer
