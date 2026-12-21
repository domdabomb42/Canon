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
  tenure : ActId
  actionAffects : ActId → ActId → PhysicalPersonId → OfficeId → OfficeActionKind → Prop
  affected : actionAffects action.id tenure holder office kind
  writtenNotice : Act
  noticeEvent : Event
  noticeCoherent : actCoherent facts writtenNotice
  noticeOccurred : eventCoherent facts noticeEvent
  noticeEventMatches : writtenNotice.event = noticeEvent.id
  noticeOf : ActId → ActId → ActId → PhysicalPersonId → OfficeId → OfficeActionKind → Prop
  linkedNotice : noticeOf writtenNotice.id action.id tenure holder office kind
  legallyIntimated : EventId → ActId → ActId → PhysicalPersonId → OfficeId → Prop
  actualIntimation : legallyIntimated noticeEvent.id writtenNotice.id action.id holder office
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

/-- A query about intimation is scoped to exactly the action, holder,
office and title. Actual communications are independently identified,
not reduced to a selected optional notice. -/
structure OfficeActionNoticeCase where
  facts : CoherentFacts
  action : ActId
  kind : OfficeActionKind
  holder : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  assessmentAt : Instant
  recognizedNotice : OfficeCommunication → Prop
  noticeCoherent : ∀ n, recognizedNotice n →
    n.action.id = action ∧ n.kind = kind ∧ n.holder = holder ∧
    n.office = office ∧ n.tenure = tenure ∧ n.facts = facts ∧
    n.noticeEvent.occurredAt.tick ≤ assessmentAt.tick

def WrittenEffectPrerequisiteAt (c : OfficeActionNoticeCase) (time : Instant) : Prop :=
  ∃ notice, c.recognizedNotice notice ∧ notice.isWritten notice.writtenNotice.id ∧
    notice.noticeEvent.occurredAt.tick ≤ time.tick

def WrittenEffectPrerequisite (c : OfficeActionNoticeCase) : Prop :=
  WrittenEffectPrerequisiteAt c c.assessmentAt

def Canon190p3TransferPrerequisite (c : OfficeActionNoticeCase) : Prop :=
  c.kind = .transfer ∧ WrittenEffectPrerequisite c

def Canon193p4RemovalPrerequisite (c : OfficeActionNoticeCase) : Prop :=
  c.kind = .removal ∧ WrittenEffectPrerequisite c

theorem no_notice_prevents_transfer_or_removal_effect_route
    (c : OfficeActionNoticeCase) (absent : ∀ notice, ¬ c.recognizedNotice notice) :
    ¬ WrittenEffectPrerequisite c := by
  rintro ⟨notice,present,_,_⟩
  exact absent notice present

theorem no_notice_prevents_canon190_and_canon193_effect_prerequisites
    (c : OfficeActionNoticeCase) (absent : ∀ notice, ¬ c.recognizedNotice notice) :
    ¬ Canon190p3TransferPrerequisite c ∧ ¬ Canon193p4RemovalPrerequisite c :=
  ⟨fun transfer => no_notice_prevents_transfer_or_removal_effect_route c absent transfer.2,
    fun removal => no_notice_prevents_transfer_or_removal_effect_route c absent removal.2⟩

theorem written_effect_prerequisite_is_for_same_action_and_holder
    (c : OfficeActionNoticeCase) (prerequisite : WrittenEffectPrerequisite c) :
    ∃ notice : OfficeCommunication,
      notice.action.id = c.action ∧ notice.kind = c.kind ∧ notice.holder = c.holder ∧
      notice.office = c.office ∧ notice.tenure = c.tenure ∧ notice.isWritten notice.writtenNotice.id := by
  obtain ⟨notice,present,written,_⟩ := prerequisite
  obtain ⟨action,kind,holder,office,tenure,_,_⟩ := c.noticeCoherent notice present
  exact ⟨notice,action,kind,holder,office,tenure,written⟩

/-- C.185 requires an actual loss of the identified office. The fact of
accepted resignation is attached to its act; title eligibility is not an
assumption that the title has been conferred. -/
structure EmeritusCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  loss : Event
  lossOccurred : eventCoherent facts loss
  lostOffice : EventId → ActId → PhysicalPersonId → OfficeId → Prop
  actualLoss : lostOffice loss.id tenure person office
  dueToAge : EventId → ActId → PhysicalPersonId → OfficeId → Prop
  resignationOf : ActId → ActId → PhysicalPersonId → OfficeId → Prop
  resignationAcceptedBy : ActId → ActId → SubjectId → Prop
  competentToAcceptAt : SubjectId → ActId → PhysicalPersonId → OfficeId → Instant → Prop
  resignationCausedLoss : ActId → ActId → EventId → Prop

def ActualAcceptedResignationCausingLossByCanon185 (c : EmeritusCase) (resignation acceptance : ActId) : Prop :=
  ∃ resignationEvent resignationTime acceptanceEvent acceptanceTime authority,
    c.facts.actEvent resignation = some resignationEvent ∧
    c.facts.facts.eventOccurred resignationEvent resignationTime ∧
    c.facts.facts.participant resignation (.physical c.person) .actor ∧
    c.resignationOf resignation c.tenure c.person c.office ∧
    c.facts.actEvent acceptance = some acceptanceEvent ∧
    c.facts.facts.eventOccurred acceptanceEvent acceptanceTime ∧
    c.facts.facts.participant acceptance authority .actor ∧
    c.competentToAcceptAt authority c.tenure c.person c.office acceptanceTime ∧
    c.resignationAcceptedBy acceptance resignation authority ∧
    c.resignationCausedLoss resignation acceptance c.loss.id ∧
    resignationTime.tick ≤ acceptanceTime.tick ∧ acceptanceTime.tick ≤ c.loss.occurredAt.tick

inductive MayConferEmeritusByCanon185 (c : EmeritusCase) : Prop where
  | age : c.dueToAge c.loss.id c.tenure c.person c.office → MayConferEmeritusByCanon185 c
  | acceptedResignation (resignation acceptance : ActId) :
      ActualAcceptedResignationCausingLossByCanon185 c resignation acceptance →
      MayConferEmeritusByCanon185 c

theorem age_related_office_loss_allows_emeritus_title
    (c : EmeritusCase) (age : c.dueToAge c.loss.id c.tenure c.person c.office) :
    MayConferEmeritusByCanon185 c := .age age

theorem unaccepted_resignation_alone_does_not_allow_emeritus
    (c : EmeritusCase) (notAge : ¬ c.dueToAge c.loss.id c.tenure c.person c.office)
    (noAcceptedResignation : ∀ resignation acceptance, ¬ ActualAcceptedResignationCausingLossByCanon185 c resignation acceptance) :
    ¬ MayConferEmeritusByCanon185 c := by
  intro eligible
  cases eligible with
  | age age => exact notAge age
  | acceptedResignation resignation acceptance actual => exact noAcceptedResignation resignation acceptance actual

/-- C.186 attaches effect of term or age loss to an actual written
communication by competent authority. The age threshold is supplied by the
identified office law; completed years come from the coherent age model. -/
inductive ExpiryReason where | term | age

structure OfficeExpiryCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  reason : ExpiryReason
  assessmentAt : Instant
  predeterminedTermEnd : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  legallyRequiredAge : VersionId → ActId → PhysicalPersonId → OfficeId → Instant → Nat → Prop
  ageAt : Instant → CanonLaw.Stage4.Pilot97.Case
  sameFacts : ∀ time, (ageAt time).model = facts
  ageTime : ∀ time, (ageAt time).instant = time
  previouslyHeldThisTenure : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  competentAuthority : SubjectId → ActId → OfficeId → Instant → Prop
  written : ActId → Prop
  communicatesExpiryLoss : ActId → ActId → PhysicalPersonId → OfficeId → ExpiryReason → Prop
  noticeReviewComplete : Prop

def Canon186ExpiryGround (c : OfficeExpiryCase) (t : Instant) : Prop :=
  match c.reason with
  | .term => ∃ endTime, c.predeterminedTermEnd c.tenure c.person c.office endTime ∧ endTime.tick ≤ t.tick
  | .age => ∃ source threshold years, c.legallyRequiredAge source c.tenure c.person c.office t threshold ∧
      CanonLaw.Stage4.Pilot97.validatedCompletedYears (c.ageAt t) c.person years ∧ threshold ≤ years

def ActualWrittenExpiryCommunicationByCanon186 (c : OfficeExpiryCase)
    (act : ActId) (event : EventId) (t : Instant) : Prop :=
  c.facts.actEvent act = some event ∧ c.facts.facts.eventOccurred event t ∧
  (∃ issuer, c.facts.facts.participant act issuer .actor ∧ c.competentAuthority issuer c.tenure c.office t) ∧
  c.facts.facts.participant act (.physical c.person) .recipient ∧
  c.written act ∧ c.communicatesExpiryLoss act c.tenure c.person c.office c.reason ∧
  Canon186ExpiryGround c t ∧
  (∃ prior, c.previouslyHeldThisTenure c.tenure c.person c.office prior ∧ prior.tick ≤ t.tick) ∧
  t.tick ≤ c.assessmentAt.tick

def FirstWrittenExpiryNoticeByCanon186 (c : OfficeExpiryCase) (act : ActId) (event : EventId) (t : Instant) : Prop :=
  ActualWrittenExpiryCommunicationByCanon186 c act event t ∧ c.noticeReviewComplete ∧
  ∀ other otherEvent when, ActualWrittenExpiryCommunicationByCanon186 c other otherEvent when →
    t.tick ≤ when.tick

def OfficeLossEffectiveAtByCanon186 (c : OfficeExpiryCase) (t : Instant) : Prop :=
  ∃ act event, FirstWrittenExpiryNoticeByCanon186 c act event t

theorem no_notice_no_canon186_term_or_age_effect
    (c : OfficeExpiryCase) (t : Instant)
    (absent : ∀ act event, ¬ ActualWrittenExpiryCommunicationByCanon186 c act event t) :
    ¬ OfficeLossEffectiveAtByCanon186 c t := by
  rintro ⟨act,event,first⟩
  exact absent act event first.1

theorem oral_notice_cannot_effect_canon186_loss
    (c : OfficeExpiryCase) (t : Instant)
    (oral : ∀ act, ¬ c.written act) :
    ¬ OfficeLossEffectiveAtByCanon186 c t := by
  rintro ⟨act,event,first⟩
  exact oral act first.1.2.2.2.2.1

theorem canon186_loss_takes_effect_at_notice_time
    (c : OfficeExpiryCase) (t : Instant)
    (effective : OfficeLossEffectiveAtByCanon186 c t) :
    ∃ act event, c.facts.actEvent act = some event ∧ c.facts.facts.eventOccurred event t := by
  obtain ⟨act,event,first⟩ := effective
  exact ⟨act,event,first.1.1,first.1.2.1⟩

theorem compliant_notice_effects_term_or_age_loss
    (c : OfficeExpiryCase) (act : ActId) (event : EventId) (time : Instant)
    (first : FirstWrittenExpiryNoticeByCanon186 c act event time) :
    OfficeLossEffectiveAtByCanon186 c time := ⟨act,event,first⟩

end CanonLaw.Stage4.OfficeNoticeAndEmeritus
