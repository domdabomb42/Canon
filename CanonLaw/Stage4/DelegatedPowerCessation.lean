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
  facts : FactualModel
  observedAt : Instant
  mandateCompleted : Mandate → Instant → Prop
  authorizedCaseLimit : Option Nat
  casesCompleted : Nat
  finalPurposeCeased : Mandate → Instant → Prop
  revocation : ActId
  revokedBy : ActId → SubjectId → SubjectId → Prop
  directlyNotified : ActId → SubjectId → Prop
  resignation : ActId
  resignedBy : ActId → SubjectId → Prop
  notifiedGrantor : ActId → SubjectId → Prop
  acceptedByGrantor : ActId → SubjectId → Prop
  grantorAuthorityExpired : SubjectId → Instant → Prop
  attachedExpiryClause : Mandate → Prop

inductive CeasedByCanon142p1 (c : DelegationCessationCase) : Prop where
  | completed : c.mandateCompleted c.mandate c.observedAt →
      CeasedByCanon142p1 c
  | elapsed : c.mandate.finish.tick < c.observedAt.tick →
      CeasedByCanon142p1 c
  | casesExhausted (limit : Nat) :
      c.authorizedCaseLimit = some limit → limit ≤ c.casesCompleted →
      CeasedByCanon142p1 c
  | finalPurpose : c.finalPurposeCeased c.mandate c.observedAt →
      CeasedByCanon142p1 c
  | directRevocation :
      c.revokedBy c.revocation c.mandate.grantor c.mandate.delegate →
      c.directlyNotified c.revocation c.mandate.delegate →
      CeasedByCanon142p1 c
  | acceptedResignation :
      c.resignedBy c.resignation c.mandate.delegate →
      c.notifiedGrantor c.resignation c.mandate.grantor →
      c.acceptedByGrantor c.resignation c.mandate.grantor →
      CeasedByCanon142p1 c
  | grantorExpiryWithClause :
      c.grantorAuthorityExpired c.mandate.grantor c.observedAt →
      c.attachedExpiryClause c.mandate →
      CeasedByCanon142p1 c

theorem grantor_expiry_alone_does_not_end_delegation
    (c : DelegationCessationCase)
    (notCompleted : ¬ c.mandateCompleted c.mandate c.observedAt)
    (beforeEnd : c.observedAt.tick ≤ c.mandate.finish.tick)
    (noLimit : c.authorizedCaseLimit = none)
    (purposeContinues : ¬ c.finalPurposeCeased c.mandate c.observedAt)
    (noRevocation : ¬ c.revokedBy c.revocation
      c.mandate.grantor c.mandate.delegate)
    (noResignation : ¬ c.resignedBy c.resignation c.mandate.delegate)
    (noClause : ¬ c.attachedExpiryClause c.mandate)
    (_expired : c.grantorAuthorityExpired c.mandate.grantor c.observedAt) :
    ¬ CeasedByCanon142p1 c := by
  intro ceased
  cases ceased with
  | completed h => exact notCompleted h
  | elapsed h => exact (Nat.not_lt_of_ge beforeEnd) h
  | casesExhausted limit selected _ => rw [noLimit] at selected; cases selected
  | finalPurpose h => exact purposeContinues h
  | directRevocation h _ => exact noRevocation h
  | acceptedResignation h _ _ => exact noResignation h
  | grantorExpiryWithClause _ h => exact noClause h

structure LateInternalActCase where
  cessation : DelegationCessationCase
  action : ActId
  actor : cessation.facts.participant action cessation.mandate.delegate .actor
  actTime : Instant
  afterTerm : cessation.mandate.finish.tick < actTime.tick
  internalForumOnly : ActId → Prop
  inadvertentlyPlaced : ActId → Prop
  exercisedFrom : ActId → Mandate → Prop

def ValidByCanon142p2 (c : LateInternalActCase) : Prop :=
  c.internalForumOnly c.action ∧
  c.inadvertentlyPlaced c.action ∧
  c.exercisedFrom c.action c.cessation.mandate

theorem inadvertent_internal_forum_act_remains_valid_after_expiry
    (c : LateInternalActCase)
    (internal : c.internalForumOnly c.action)
    (inadvertent : c.inadvertentlyPlaced c.action)
    (fromGrant : c.exercisedFrom c.action c.cessation.mandate) :
    ValidByCanon142p2 c := ⟨internal, inadvertent, fromGrant⟩

theorem knowingly_late_act_has_no_canon142_exception
    (c : LateInternalActCase)
    (deliberate : ¬ c.inadvertentlyPlaced c.action) :
    ¬ ValidByCanon142p2 c := fun h => deliberate h.2.1

end CanonLaw.Stage4.DelegatedPowerCessation
