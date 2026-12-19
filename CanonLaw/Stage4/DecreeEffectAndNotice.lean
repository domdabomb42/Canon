import CanonLaw.Stage4.DecreesAndPrecepts

/-! C.54 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. A document and its
notification are identified separately from the decree's effect trigger. -/
namespace CanonLaw.Stage4.DecreeEffectAndNotice

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure DecreeNoticeCase where
  decree : DecreesAndPrecepts.DecreeCase
  addressee : SubjectId
  executionEntrusted : Prop
  executedAt : ActId → Instant → Prop
  madeKnownByIssuerAuthority : ActId → SubjectId → Instant → Prop
  legitimateDocument : String → Prop
  documentOf : String → ActId → Prop
  notifiedByDocument : String → SubjectId → Instant → Prop
  executorFlagCoherent : executionEntrusted ↔ decree.act.executorRequired = true

inductive EffectAtByCanon54p1 (c : DecreeNoticeCase) : Instant → Prop where
  | entrusted (t : Instant) :
      c.executionEntrusted →
      c.executedAt c.decree.act.identity t →
      EffectAtByCanon54p1 c t
  | directlyNotified (t : Instant) :
      ¬ c.executionEntrusted →
      c.madeKnownByIssuerAuthority c.decree.act.identity c.addressee t →
      EffectAtByCanon54p1 c t

def LegitimatelyDocumentedNotice (c : DecreeNoticeCase)
    (t : Instant) : Prop :=
  ∃ document, c.legitimateDocument document ∧
    c.documentOf document c.decree.act.identity ∧
    c.notifiedByDocument document c.addressee t

/-- C.54 §2 gives necessary conditions for enforcement. Actual lawful
enforcement may depend on other provisions and is not inferred here. -/
def Canon54EnforcementPrerequisites (c : DecreeNoticeCase)
    (enforcementTime : Instant) : Prop :=
  ∃ effectTime, EffectAtByCanon54p1 c effectTime ∧
    effectTime.tick ≤ enforcementTime.tick ∧
    ∃ noticeTime, LegitimatelyDocumentedNotice c noticeTime ∧
      noticeTime.tick ≤ enforcementTime.tick

theorem entrusted_decree_needs_execution_for_canon54_effect
    (c : DecreeNoticeCase) (t : Instant)
    (entrusted : c.executionEntrusted)
    (effect : EffectAtByCanon54p1 c t) :
    c.executedAt c.decree.act.identity t := by
  cases effect with
  | entrusted _ execution => exact execution
  | directlyNotified notEntrusted _ => exact False.elim (notEntrusted entrusted)

theorem direct_decree_needs_authorized_notice_for_canon54_effect
    (c : DecreeNoticeCase) (t : Instant)
    (direct : ¬ c.executionEntrusted)
    (effect : EffectAtByCanon54p1 c t) :
    c.madeKnownByIssuerAuthority c.decree.act.identity c.addressee t := by
  cases effect with
  | entrusted entrusted _ => exact False.elim (direct entrusted)
  | directlyNotified _ notice => exact notice

theorem executor_notification_alone_does_not_trigger_effect
    (c : DecreeNoticeCase) (t : Instant)
    (entrusted : c.executionEntrusted)
    (noExecution : ¬ c.executedAt c.decree.act.identity t) :
    ¬ EffectAtByCanon54p1 c t := by
  intro effect
  exact noExecution (entrusted_decree_needs_execution_for_canon54_effect
    c t entrusted effect)

theorem no_legitimate_document_prevents_canon54_enforcement
    (c : DecreeNoticeCase) (t : Instant)
    (none : ∀ document, ¬ c.legitimateDocument document) :
    ¬ Canon54EnforcementPrerequisites c t := by
  intro ready
  rcases ready with ⟨_, _, _, _, ⟨document, legitimate, _, _⟩, _⟩
  exact none document legitimate

theorem unrelated_document_does_not_satisfy_canon54
    (c : DecreeNoticeCase) (t : Instant)
    (noneForDecree : ∀ document, ¬ c.documentOf document c.decree.act.identity) :
    ¬ Canon54EnforcementPrerequisites c t := by
  intro ready
  rcases ready with ⟨_, _, _, _, ⟨document, _, related, _⟩, _⟩
  exact noneForDecree document related

inductive IdentifiedEnforcementWitnessByCanon54p2 (c : DecreeNoticeCase)
    (enforcementTime : Instant) : Prop where
  | documented (effectTime noticeTime : Instant) (document : String) :
      EffectAtByCanon54p1 c effectTime →
      effectTime.tick ≤ enforcementTime.tick →
      c.legitimateDocument document →
      c.documentOf document c.decree.act.identity →
      c.notifiedByDocument document c.addressee noticeTime →
      noticeTime.tick ≤ enforcementTime.tick →
      IdentifiedEnforcementWitnessByCanon54p2 c enforcementTime

theorem identified_effect_and_related_document_supply_canon54_enforcement_prerequisites
    (c : DecreeNoticeCase) (enforcementTime effectTime noticeTime : Instant)
    (document : String)
    (effect : EffectAtByCanon54p1 c effectTime)
    (effectBefore : effectTime.tick ≤ enforcementTime.tick)
    (legitimate : c.legitimateDocument document)
    (related : c.documentOf document c.decree.act.identity)
    (notified : c.notifiedByDocument document c.addressee noticeTime)
    (noticeBefore : noticeTime.tick ≤ enforcementTime.tick) :
    IdentifiedEnforcementWitnessByCanon54p2 c enforcementTime :=
  .documented effectTime noticeTime document effect effectBefore
    legitimate related notified noticeBefore

theorem identified_canon54_enforcement_witness_matches_existential_prerequisites
    (c : DecreeNoticeCase) (time : Instant) :
    IdentifiedEnforcementWitnessByCanon54p2 c time ↔
      Canon54EnforcementPrerequisites c time := by
  constructor
  · intro witness
    cases witness with
    | documented effectTime noticeTime document effect effectBefore legitimate related notified noticeBefore =>
        exact ⟨effectTime, effect, effectBefore, noticeTime,
          ⟨document, legitimate, related, notified⟩, noticeBefore⟩
  · rintro ⟨effectTime, effect, effectBefore, noticeTime,
      ⟨document, legitimate, related, notified⟩, noticeBefore⟩
    exact .documented effectTime noticeTime document effect effectBefore
      legitimate related notified noticeBefore

end CanonLaw.Stage4.DecreeEffectAndNotice
