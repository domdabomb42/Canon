import CanonLaw.Stage4.Governance

/-! C.142 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Each cessation route
is attached to the same mandate. The internal-forum exception concerns only
an inadvertent act after its time limit; it does not revive the delegation. -/
namespace CanonLaw.Stage4.DelegatedPowerCessation

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

structure DelegationCessationCase where
  mandate : Mandate
  grantAct : ActId
  grantEvent : EventId
  grantAt : Instant
  facts : FactualModel
  grantOccurred : facts.eventOccurred grantEvent grantAt
  grantActor : facts.participant grantAct mandate.grantor .actor
  grantEventLink : ActId → EventId → Prop
  identifiedGrantEvent : grantEventLink grantAct grantEvent
  actualGrant : facts.delegatedBy mandate.grantor mandate.delegate mandate.jurisdiction grantAt
  observedAt : Instant
  observedAfterGrant : grantAt.tick ≤ observedAt.tick
  mandateCompleted : ActId → Mandate → Instant → Prop
  authorizedTerm : Option Instant
  actualTerm : ActId → Mandate → Instant → Prop
  termCoherent : ∀ time, authorizedTerm = some time ↔ actualTerm grantAct mandate time
  termMatchesMandate : ∀ time, authorizedTerm = some time → mandate.finish = time
  authorizedCaseLimit : Option Nat
  actualCaseLimit : ActId → Mandate → Nat → Prop
  caseLimitCoherent : ∀ limit, authorizedCaseLimit = some limit ↔ actualCaseLimit grantAct mandate limit
  completedCases : List ActId
  completedCasesDistinct : completedCases.Nodup
  caseCompletedAt : ActId → ActId → Mandate → Instant → Prop
  completedCasesExactly : ∀ act, act ∈ completedCases ↔
    ∃ time, grantAt.tick ≤ time.tick ∧ time.tick ≤ observedAt.tick ∧ caseCompletedAt grantAct act mandate time
  finalPurposeCeased : ActId → Mandate → Instant → Prop
  revocation : ActId
  revokedBy : ActId → ActId → SubjectId → SubjectId → Prop
  revocationOccurred : ActId → EventId → Instant → Prop
  directlyNotified : EventId → ActId → ActId → SubjectId → SubjectId → Instant → Prop
  resignation : ActId
  resignedBy : ActId → ActId → SubjectId → Prop
  resignationOccurred : ActId → EventId → Instant → Prop
  notifiedGrantor : EventId → ActId → ActId → SubjectId → Instant → Prop
  acceptedByGrantor : ActId → EventId → ActId → ActId → SubjectId → Instant → Prop
  grantorAuthorityExpired : ActId → SubjectId → Instant → Prop
  attachedExpiryClause : ActId → Mandate → Prop

def CompletedByCanon142p1 (c : DelegationCessationCase) : Prop :=
  ∃ time, c.grantAt.tick ≤ time.tick ∧ time.tick ≤ c.observedAt.tick ∧
    c.mandateCompleted c.grantAct c.mandate time

def TermElapsedByCanon142p1 (c : DelegationCessationCase) : Prop :=
  ∃ term, c.actualTerm c.grantAct c.mandate term ∧ term.tick < c.observedAt.tick

def CasesExhaustedByCanon142p1 (c : DelegationCessationCase) : Prop :=
  ∃ limit, c.actualCaseLimit c.grantAct c.mandate limit ∧ limit ≤ c.completedCases.length

def PurposeCeasedByCanon142p1 (c : DelegationCessationCase) : Prop :=
  ∃ time, c.grantAt.tick ≤ time.tick ∧ time.tick ≤ c.observedAt.tick ∧
    c.finalPurposeCeased c.grantAct c.mandate time

def DirectRevocationByCanon142p1 (c : DelegationCessationCase) : Prop :=
  ∃ revocation event issued notice notified,
    c.revokedBy revocation c.grantAct c.mandate.grantor c.mandate.delegate ∧
    c.revocationOccurred revocation event issued ∧ c.facts.eventOccurred event issued ∧
    c.facts.participant revocation c.mandate.grantor .actor ∧
    c.facts.eventOccurred notice notified ∧
    c.directlyNotified notice revocation c.grantAct c.mandate.grantor c.mandate.delegate notified ∧
    c.grantAt.tick ≤ issued.tick ∧ issued.tick ≤ notified.tick ∧ notified.tick ≤ c.observedAt.tick

def AcceptedResignationByCanon142p1 (c : DelegationCessationCase) : Prop :=
  ∃ resignation event issued noticeEvent notice acceptanceAct acceptanceEvent accepted,
    c.resignedBy resignation c.grantAct c.mandate.delegate ∧
    c.resignationOccurred resignation event issued ∧ c.facts.eventOccurred event issued ∧
    c.facts.participant resignation c.mandate.delegate .actor ∧
    c.facts.eventOccurred noticeEvent notice ∧
    c.notifiedGrantor noticeEvent resignation c.grantAct c.mandate.grantor notice ∧
    c.facts.eventOccurred acceptanceEvent accepted ∧
    c.facts.participant acceptanceAct c.mandate.grantor .actor ∧
    c.acceptedByGrantor acceptanceAct acceptanceEvent resignation c.grantAct c.mandate.grantor accepted ∧
    c.grantAt.tick ≤ issued.tick ∧ issued.tick ≤ notice.tick ∧
    notice.tick ≤ accepted.tick ∧ accepted.tick ≤ c.observedAt.tick

def GrantorExpiryWithClauseByCanon142p1 (c : DelegationCessationCase) : Prop :=
  c.attachedExpiryClause c.grantAct c.mandate ∧
  ∃ time, c.grantAt.tick ≤ time.tick ∧ time.tick ≤ c.observedAt.tick ∧
    c.grantorAuthorityExpired c.grantAct c.mandate.grantor time

inductive CeasedByCanon142p1 (c : DelegationCessationCase) : Prop where
  | completed : CompletedByCanon142p1 c → CeasedByCanon142p1 c
  | elapsed : TermElapsedByCanon142p1 c → CeasedByCanon142p1 c
  | casesExhausted : CasesExhaustedByCanon142p1 c → CeasedByCanon142p1 c
  | finalPurpose : PurposeCeasedByCanon142p1 c → CeasedByCanon142p1 c
  | directRevocation : DirectRevocationByCanon142p1 c → CeasedByCanon142p1 c
  | acceptedResignation : AcceptedResignationByCanon142p1 c → CeasedByCanon142p1 c
  | grantorExpiryWithClause : GrantorExpiryWithClauseByCanon142p1 c → CeasedByCanon142p1 c

theorem grantor_expiry_alone_does_not_end_delegation
    (c : DelegationCessationCase)
    (notCompleted : ¬ CompletedByCanon142p1 c)
    (beforeEnd : ¬ TermElapsedByCanon142p1 c)
    (remaining : ¬ CasesExhaustedByCanon142p1 c)
    (purposeContinues : ¬ PurposeCeasedByCanon142p1 c)
    (noRevocation : ¬ DirectRevocationByCanon142p1 c)
    (noResignation : ¬ AcceptedResignationByCanon142p1 c)
    (noClause : ¬ c.attachedExpiryClause c.grantAct c.mandate) :
    ¬ CeasedByCanon142p1 c := by
  intro ceased
  cases ceased with
  | completed h => exact notCompleted h
  | elapsed h => exact beforeEnd h
  | casesExhausted h => exact remaining h
  | finalPurpose h => exact purposeContinues h
  | directRevocation h => exact noRevocation h
  | acceptedResignation h => exact noResignation h
  | grantorExpiryWithClause h => exact noClause h.1

structure LateInternalActCase where
  cessation : DelegationCessationCase
  action : ActId
  performedAct : Act
  event : Event
  actIdentity : performedAct.id = action
  actEvent : performedAct.event = event.id
  actOccurred : cessation.facts.eventOccurred event.id event.occurredAt
  actor : cessation.facts.participant action cessation.mandate.delegate .actor
  actTime : Instant
  eventTime : event.occurredAt = actTime
  sameAssessment : cessation.observedAt = actTime
  term : Instant
  actualTimeLimit : cessation.actualTerm cessation.grantAct cessation.mandate term
  afterTerm : term.tick < actTime.tick
  internalForumOnly : ActId → Prop
  inadvertentlyPlacedAfterTerm : ActId → SubjectId → Instant → Instant → Prop
  exercisedFrom : ActId → ActId → Mandate → Prop
  actuallyAffected : ActId → SubjectId → Prop
  affectedScopeReviewed : Prop
  otherCessationSurveyComplete : Prop

def LateInternalActCase.inadvertentlyPlaced (c : LateInternalActCase) (act : ActId) : Prop :=
  c.inadvertentlyPlacedAfterTerm act c.cessation.mandate.delegate c.term c.actTime

def OtherCessationExcludedByCanon142p2 (c : LateInternalActCase) : Prop :=
  c.otherCessationSurveyComplete ∧
    ¬ CompletedByCanon142p1 c.cessation ∧ ¬ CasesExhaustedByCanon142p1 c.cessation ∧
    ¬ PurposeCeasedByCanon142p1 c.cessation ∧ ¬ DirectRevocationByCanon142p1 c.cessation ∧
    ¬ AcceptedResignationByCanon142p1 c.cessation ∧ ¬ GrantorExpiryWithClauseByCanon142p1 c.cessation

/-- The internal-only exception cures inadvertent lateness as to the
delegation's term. Other independent cessation or scope defects do not
receive that cure, and the expired mandate is not revived. -/
def ValidByCanon142p2 (c : LateInternalActCase) : Prop :=
  c.internalForumOnly c.action ∧
  c.inadvertentlyPlaced c.action ∧
  c.exercisedFrom c.action c.cessation.grantAct c.cessation.mandate ∧
  c.cessation.mandate.coversMatter c.action ∧ c.affectedScopeReviewed ∧
  (∀ p, c.actuallyAffected c.action p → c.cessation.mandate.coversPerson p) ∧
  OtherCessationExcludedByCanon142p2 c

theorem inadvertent_internal_forum_act_remains_valid_after_expiry
    (c : LateInternalActCase)
    (internal : c.internalForumOnly c.action)
    (inadvertent : c.inadvertentlyPlaced c.action)
    (fromGrant : c.exercisedFrom c.action c.cessation.grantAct c.cessation.mandate)
    (matter : c.cessation.mandate.coversMatter c.action)
    (survey : c.affectedScopeReviewed)
    (persons : ∀ p, c.actuallyAffected c.action p → c.cessation.mandate.coversPerson p)
    (otherCausesAbsent : OtherCessationExcludedByCanon142p2 c) :
    ValidByCanon142p2 c :=
  ⟨internal, inadvertent, fromGrant,matter,survey,persons,otherCausesAbsent⟩

theorem knowingly_late_act_has_no_canon142_exception
    (c : LateInternalActCase)
    (deliberate : ¬ c.inadvertentlyPlaced c.action) :
    ¬ ValidByCanon142p2 c := fun h => deliberate h.2.1

end CanonLaw.Stage4.DelegatedPowerCessation
