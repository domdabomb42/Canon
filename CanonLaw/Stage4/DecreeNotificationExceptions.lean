import CanonLaw.Stage4.DecreeEffectAndNotice

/-! Cc.55–56, local witness in
`data/processed/reconciled-candidate-inventory.json`. Deemed notification
does not waive the distinct writing duties of cc.37 and 51. -/
namespace CanonLaw.Stage4.DecreeNotificationExceptions

open CanonLaw.Ontology

inductive RequiredObservers (present isNotary isWitness : SubjectId → Prop) : Prop where
  | notary (person : SubjectId) :
      present person → isNotary person →
      RequiredObservers present isNotary isWitness
  | twoWitnesses (first second : SubjectId) :
      first ≠ second → present first → present second →
      isWitness first → isWitness second →
      RequiredObservers present isNotary isWitness

structure OralNotificationCase where
  decree : DecreeEffectAndNotice.DecreeNoticeCase
  noticeTime : Instant
  veryGraveReason : Prop
  writtenTextCannotBeHandedOver : Prop
  veryGraveReasonPreventsHandingOver : Prop
  readTo : ActId → SubjectId → Instant → Prop
  present : SubjectId → Prop
  isNotary : SubjectId → Prop
  isWitness : SubjectId → Prop
  observer : RequiredObservers (fun person => present person ∧ person ≠ decree.addressee)
    isNotary isWitness
  recordPreparedAt : String → Instant → Prop
  recordsNotification : String → ActId → Instant → Prop
  signedAt : SubjectId → String → Instant → Prop

/-- The c.55 substitute for handing the text to its addressee. The later
record-and-signature duty is stated separately below. -/
def DeemedKnownByCanon55 (c : OralNotificationCase) : Prop :=
  c.veryGraveReason ∧ c.writtenTextCannotBeHandedOver ∧
    c.veryGraveReasonPreventsHandingOver ∧ c.decree.decree.act.written ∧
    c.present c.decree.addressee ∧
    c.readTo c.decree.decree.act.identity c.decree.addressee c.noticeTime ∧
    c.decree.decree.act.issuedAt.tick ≤ c.noticeTime.tick

def Canon55RecordAndSignatures (c : OralNotificationCase) : Prop :=
  ∃ record preparedAt, c.recordPreparedAt record preparedAt ∧
    c.noticeTime.tick ≤ preparedAt.tick ∧
    c.recordsNotification record c.decree.decree.act.identity c.noticeTime ∧
    ∀ person, c.present person →
      ∃ signedAt, preparedAt.tick ≤ signedAt.tick ∧
        c.signedAt person record signedAt

theorem grave_reason_and_observed_reading_deems_decree_known
    (c : OralNotificationCase)
    (grave : c.veryGraveReason)
    (cannotHand : c.writtenTextCannotBeHandedOver)
    (prevents : c.veryGraveReasonPreventsHandingOver)
    (written : c.decree.decree.act.written)
    (recipientPresent : c.present c.decree.addressee)
    (read : c.readTo c.decree.decree.act.identity
      c.decree.addressee c.noticeTime)
    (issued : c.decree.decree.act.issuedAt.tick ≤ c.noticeTime.tick) :
    DeemedKnownByCanon55 c :=
  ⟨grave, cannotHand, prevents, written, recipientPresent, read, issued⟩

theorem no_grave_reason_blocks_canon55_route
    (c : OralNotificationCase) (noGrave : ¬ c.veryGraveReason) :
    ¬ DeemedKnownByCanon55 c := by
  intro known
  exact noGrave known.1

theorem unsigned_present_person_violates_canon55_record_duty
    (c : OralNotificationCase) (person : SubjectId)
    (present : c.present person)
    (unsigned : ∀ record time, ¬ c.signedAt person record time) :
    ¬ Canon55RecordAndSignatures c := by
  intro duty
  rcases duty with ⟨record, _, _, _, _, signatures⟩
  rcases signatures person present with ⟨time, _, signed⟩
  exact unsigned record time signed

/-- C.55 gives notification by reading, not an automatic legitimate-document
finding for enforcement under c.54 §2. -/
theorem canon55_notification_does_not_require_record_as_prior_event
    (c : OralNotificationCase)
    (known : DeemedKnownByCanon55 c) :
    c.readTo c.decree.decree.act.identity c.decree.addressee c.noticeTime :=
  known.2.2.2.2.2.1

structure SummonsNotificationCase where
  decree : DecreeEffectAndNotice.DecreeNoticeCase
  summonedAt : Instant
  appearanceDue : Instant
  summonsPrecedesAppearance : summonedAt.tick ≤ appearanceDue.tick
  decreeIssuedByAppearance : decree.decree.act.issuedAt.tick ≤ appearanceDue.tick
  properlySummonedToReceiveOrHear : ActId → SubjectId → Instant → Instant → Prop
  justCauseForNonappearanceOrRefusal : ActId → SubjectId → Instant → Prop
  /-- Appearance or refusal within the identified decree summons appointment. -/
  appeared : ActId → SubjectId → Instant → Prop
  refusedToSign : ActId → SubjectId → Instant → Prop
  refusalRequiresAppearance : ∀ act person time,
    refusedToSign act person time → appeared act person time

inductive DeemedKnownByCanon56 (c : SummonsNotificationCase) : Prop where
  | absent :
      c.properlySummonedToReceiveOrHear c.decree.decree.act.identity
        c.decree.addressee c.summonedAt c.appearanceDue →
      ¬ c.justCauseForNonappearanceOrRefusal c.decree.decree.act.identity c.decree.addressee c.appearanceDue →
      ¬ c.appeared c.decree.decree.act.identity c.decree.addressee c.appearanceDue →
      DeemedKnownByCanon56 c
  | refusedSignature :
      c.properlySummonedToReceiveOrHear c.decree.decree.act.identity
        c.decree.addressee c.summonedAt c.appearanceDue →
      ¬ c.justCauseForNonappearanceOrRefusal c.decree.decree.act.identity c.decree.addressee c.appearanceDue →
      c.refusedToSign c.decree.decree.act.identity c.decree.addressee c.appearanceDue →
      DeemedKnownByCanon56 c

theorem justified_nonappearance_does_not_trigger_canon56
    (c : SummonsNotificationCase)
    (just : c.justCauseForNonappearanceOrRefusal
      c.decree.decree.act.identity c.decree.addressee c.appearanceDue) :
    ¬ DeemedKnownByCanon56 c := by
  intro known
  cases known with
  | absent _ noJust _ => exact noJust just
  | refusedSignature _ noJust _ => exact noJust just

theorem no_proper_summons_does_not_trigger_canon56
    (c : SummonsNotificationCase)
    (improper : ¬ c.properlySummonedToReceiveOrHear
      c.decree.decree.act.identity c.decree.addressee c.summonedAt c.appearanceDue) :
    ¬ DeemedKnownByCanon56 c := by
  intro known
  cases known with
  | absent summons _ _ => exact improper summons
  | refusedSignature summons _ _ => exact improper summons

theorem refusal_route_requires_actual_appearance
    (c : SummonsNotificationCase)
    (refusal : c.refusedToSign c.decree.decree.act.identity c.decree.addressee c.appearanceDue) :
    c.appeared c.decree.decree.act.identity c.decree.addressee c.appearanceDue :=
  c.refusalRequiresAppearance _ _ _ refusal

end CanonLaw.Stage4.DecreeNotificationExceptions
