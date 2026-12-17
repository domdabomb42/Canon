import CanonLaw.Stage4.SimpleOfficeNorms
import CanonLaw.Stage4.AgeAdapters

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.185, 190 §3 and 193 §4. Written communication is tied to the same
identified office action and recipient. Eligibility for an emeritus title is
separate from its actual conferral. -/
namespace CanonLaw.Stage4.OfficeNoticeAndEmeritus

open CanonLaw.Ontology

inductive OfficeActionKind where | transfer | removal

structure OfficeCommunication where
  facts : CoherentFacts
  action : Act
  occurrence : Event
  actionCoherent : actCoherent facts action
  eventCoherentHere : eventCoherent facts occurrence
  actionEvent : action.event = occurrence.id
  kind : OfficeActionKind
  holder : PhysicalPersonId
  office : OfficeId
  actionAffects : ActId → PhysicalPersonId → OfficeId → OfficeActionKind → Prop
  affected : actionAffects action.id holder office kind
  writtenNotice : Act
  noticeEvent : Event
  noticeCoherent : actCoherent facts writtenNotice
  noticeOccurred : eventCoherent facts noticeEvent
  noticeEventMatches : writtenNotice.event = noticeEvent.id
  noticeOf : ActId → ActId → Prop
  linkedNotice : noticeOf writtenNotice.id action.id
  recipient : facts.facts.participant writtenNotice.id (.physical holder) .recipient
  actionBeforeNotice : occurrence.occurredAt.tick ≤ noticeEvent.occurredAt.tick
  isWritten : ActId → Prop

def WrittenOfficeCommunication (c : OfficeCommunication) : Prop :=
  c.isWritten c.writtenNotice.id

/-- C.190 §3 states a necessary condition for effect, not that every
written communication makes an otherwise defective transfer effective. -/
inductive TransferEffectPrerequisite (c : OfficeCommunication) : Prop where
  | communicated : c.kind = .transfer →
      WrittenOfficeCommunication c → TransferEffectPrerequisite c

inductive RemovalEffectPrerequisite (c : OfficeCommunication) : Prop where
  | communicated : c.kind = .removal →
      WrittenOfficeCommunication c → RemovalEffectPrerequisite c

theorem written_transfer_notice_meets_canon190p3
    (c : OfficeCommunication) (transfer : c.kind = .transfer)
    (written : c.isWritten c.writtenNotice.id) :
    TransferEffectPrerequisite c :=
  .communicated transfer written

theorem oral_transfer_notice_cannot_meet_canon190p3
    (c : OfficeCommunication)
    (oral : ¬ c.isWritten c.writtenNotice.id) :
    ¬ TransferEffectPrerequisite c := by
  intro prerequisite
  cases prerequisite with
  | communicated _ written => exact oral written

theorem written_removal_notice_meets_canon193p4
    (c : OfficeCommunication) (removal : c.kind = .removal)
    (written : c.isWritten c.writtenNotice.id) :
    RemovalEffectPrerequisite c :=
  .communicated removal written

theorem oral_removal_notice_cannot_meet_canon193p4
    (c : OfficeCommunication)
    (oral : ¬ c.isWritten c.writtenNotice.id) :
    ¬ RemovalEffectPrerequisite c := by
  intro prerequisite
  cases prerequisite with
  | communicated _ written => exact oral written

theorem transfer_notice_does_not_meet_removal_prerequisite
    (c : OfficeCommunication) (transfer : c.kind = .transfer) :
    ¬ RemovalEffectPrerequisite c := by
  intro prerequisite
  cases prerequisite with
  | communicated removal _ => cases transfer.symm.trans removal

/-- The option records whether any communication was made. It prevents an
uncommunicated action from satisfying either effect prerequisite merely
because every represented notice is written. -/
structure OfficeActionNoticeCase where
  action : ActId
  kind : OfficeActionKind
  holder : PhysicalPersonId
  notice : Option OfficeCommunication
  noticeCoherent : ∀ c, notice = some c →
    c.action.id = action ∧ c.kind = kind ∧ c.holder = holder

inductive WrittenEffectPrerequisite (c : OfficeActionNoticeCase) : Prop where
  | communicated (notice : OfficeCommunication) :
      c.notice = some notice →
      notice.isWritten notice.writtenNotice.id →
      WrittenEffectPrerequisite c

def Canon190p3TransferPrerequisite (c : OfficeActionNoticeCase) : Prop :=
  c.kind = .transfer ∧ WrittenEffectPrerequisite c

def Canon193p4RemovalPrerequisite (c : OfficeActionNoticeCase) : Prop :=
  c.kind = .removal ∧ WrittenEffectPrerequisite c

theorem no_notice_prevents_transfer_or_removal_effect_route
    (c : OfficeActionNoticeCase) (absent : c.notice = none) :
    ¬ WrittenEffectPrerequisite c := by
  intro prerequisite
  cases prerequisite with
  | communicated notice present _ =>
    rw [absent] at present
    cases present

theorem no_notice_prevents_canon190_and_canon193_effect_prerequisites
    (c : OfficeActionNoticeCase) (absent : c.notice = none) :
    ¬ Canon190p3TransferPrerequisite c ∧
      ¬ Canon193p4RemovalPrerequisite c := by
  have noWritten := no_notice_prevents_transfer_or_removal_effect_route c absent
  exact ⟨fun h => noWritten h.2, fun h => noWritten h.2⟩

theorem written_effect_prerequisite_is_for_same_action_and_holder
    (c : OfficeActionNoticeCase)
    (prerequisite : WrittenEffectPrerequisite c) :
    ∃ notice : OfficeCommunication,
      notice.action.id = c.action ∧ notice.kind = c.kind ∧
      notice.holder = c.holder ∧
      notice.isWritten notice.writtenNotice.id := by
  cases prerequisite with
  | communicated notice present written =>
    rcases c.noticeCoherent notice present with ⟨action, kind, holder⟩
    exact ⟨notice, action, kind, holder, written⟩

/-- C.185 requires an actual loss of the identified office. The fact of
accepted resignation is attached to its act; title eligibility is not an
assumption that the title has been conferred. -/
structure EmeritusCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  loss : Event
  lossOccurred : eventCoherent facts loss
  lostOffice : EventId → PhysicalPersonId → OfficeId → Prop
  actualLoss : lostOffice loss.id person office
  dueToAge : EventId → PhysicalPersonId → Prop
  resignation : Option ActId
  resignationOf : ActId → PhysicalPersonId → OfficeId → Prop
  resignationAccepted : ActId → Prop
  resignationCausedLoss : ActId → EventId → Prop

inductive MayConferEmeritusByCanon185 (c : EmeritusCase) : Prop where
  | age : c.dueToAge c.loss.id c.person → MayConferEmeritusByCanon185 c
  | acceptedResignation (act : ActId) :
      c.resignation = some act →
      c.resignationOf act c.person c.office →
      c.resignationAccepted act →
      c.resignationCausedLoss act c.loss.id →
      MayConferEmeritusByCanon185 c

theorem age_related_office_loss_allows_emeritus_title
    (c : EmeritusCase) (age : c.dueToAge c.loss.id c.person) :
    MayConferEmeritusByCanon185 c :=
  .age age

theorem unaccepted_resignation_alone_does_not_allow_emeritus
    (c : EmeritusCase)
    (notAge : ¬ c.dueToAge c.loss.id c.person)
    (noAcceptedResignation : ∀ act, ¬ c.resignationAccepted act) :
    ¬ MayConferEmeritusByCanon185 c := by
  intro eligible
  cases eligible with
  | age age => exact notAge age
  | acceptedResignation act _ _ accepted _ =>
    exact noAcceptedResignation act accepted

/-- C.186 attaches effect of term or age loss to an actual written
communication by competent authority. The age threshold is supplied by the
identified office law; completed years come from the coherent age model. -/
inductive ExpiryReason where | term | age

structure OfficeExpiryCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  ageCase : CanonLaw.Stage4.Pilot97.Case
  sameFacts : ageCase.model = facts
  reason : ExpiryReason
  termEnd : Option Instant
  requiredAgeYears : Option Nat
  notice : Option Act
  noticeEvent : Event
  occurred : eventCoherent facts noticeEvent
  competentAuthority : SubjectId → OfficeId → Prop
  issuer : SubjectId
  issuerActor : ∀ act, notice = some act →
    facts.facts.participant act.id issuer .actor
  recipient : ∀ act, notice = some act →
    facts.facts.participant act.id (.physical person) .recipient
  noticeCoherent : ∀ act, notice = some act → actCoherent facts act
  noticeEventMatches : ∀ act, notice = some act →
    act.event = noticeEvent.id
  written : ActId → Prop

def Canon186ExpiryGround (c : OfficeExpiryCase) : Prop :=
  match c.reason with
  | .term => ∃ endTime, c.termEnd = some endTime ∧
      endTime.tick ≤ c.noticeEvent.occurredAt.tick
  | .age => ∃ threshold years,
      c.requiredAgeYears = some threshold ∧
      CanonLaw.Stage4.Pilot97.validatedCompletedYears
        c.ageCase c.person years ∧ threshold ≤ years ∧
      c.ageCase.instant = c.noticeEvent.occurredAt

inductive OfficeLossEffectiveAtByCanon186 (c : OfficeExpiryCase)
    (t : Instant) : Prop where
  | writtenCommunication (act : Act) :
      c.notice = some act →
      c.competentAuthority c.issuer c.office →
      c.written act.id →
      Canon186ExpiryGround c →
      t = c.noticeEvent.occurredAt →
      OfficeLossEffectiveAtByCanon186 c t

theorem no_notice_no_canon186_term_or_age_effect
    (c : OfficeExpiryCase) (absent : c.notice = none)
    (t : Instant) : ¬ OfficeLossEffectiveAtByCanon186 c t := by
  intro effective
  cases effective with
  | writtenCommunication act present _ _ _ _ =>
    rw [absent] at present
    cases present

theorem oral_notice_cannot_effect_canon186_loss
    (c : OfficeExpiryCase)
    (oral : ∀ act, c.notice = some act → ¬ c.written act.id)
    (t : Instant) : ¬ OfficeLossEffectiveAtByCanon186 c t := by
  intro effective
  cases effective with
  | writtenCommunication act present _ written _ _ =>
    exact oral act present written

theorem canon186_loss_takes_effect_at_notice_time
    (c : OfficeExpiryCase) (t : Instant)
    (effective : OfficeLossEffectiveAtByCanon186 c t) :
    t = c.noticeEvent.occurredAt := by
  cases effective with
  | writtenCommunication _ _ _ _ _ time => exact time

theorem compliant_notice_effects_term_or_age_loss
    (c : OfficeExpiryCase) (act : Act)
    (present : c.notice = some act)
    (competent : c.competentAuthority c.issuer c.office)
    (written : c.written act.id)
    (ground : Canon186ExpiryGround c) :
    OfficeLossEffectiveAtByCanon186 c c.noticeEvent.occurredAt :=
  .writtenCommunication act present competent written ground rfl

end CanonLaw.Stage4.OfficeNoticeAndEmeritus
