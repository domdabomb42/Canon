import CanonLaw.Stage4.ElectionBasics

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.178. Acceptance of the identified election is a coherent act; full office
and a right to the office remain distinct legal effects. -/
namespace CanonLaw.Stage4.ElectionAcceptance

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

structure AcceptedElectionCase where
  election : ElectionCase
  person : PhysicalPersonId
  office : OfficeId
  electedBy : EventId → PhysicalPersonId → OfficeId → Prop
  elected : electedBy election.event.id person office
  acceptance : Act
  acceptanceEvent : Event
  acceptanceCoherent : actCoherent election.facts acceptance
  eventCoherentHere : eventCoherent election.facts acceptanceEvent
  acceptanceEventMatches : acceptance.event = acceptanceEvent.id
  acceptor : election.facts.facts.participant acceptance.id
    (.physical person) .actor
  acceptsElection : ActId → EventId → Prop
  actualAcceptance : acceptsElection acceptance.id election.event.id
  acceptanceAfterElection :
    election.event.occurredAt.tick ≤ acceptanceEvent.occurredAt.tick
  confirmationRequired : Prop

inductive Canon178Outcome where | fullOffice | rightOnly

inductive Canon178Effect (c : AcceptedElectionCase)
    (t : Instant) : Canon178Outcome → Prop where
  | officeInFullRight : ¬ c.confirmationRequired →
      t = c.acceptanceEvent.occurredAt → Canon178Effect c t .fullOffice
  | rightToOfficeOnly : c.confirmationRequired →
      t = c.acceptanceEvent.occurredAt → Canon178Effect c t .rightOnly

def ObtainsOfficeInFullRightByCanon178 (c : AcceptedElectionCase)
    (t : Instant) : Prop :=
  Canon178Effect c t .fullOffice

def ObtainsOnlyRightToOfficeByCanon178 (c : AcceptedElectionCase)
    (t : Instant) : Prop :=
  Canon178Effect c t .rightOnly

theorem accepted_election_without_confirmation_gives_office_immediately
    (c : AcceptedElectionCase)
    (noConfirmation : ¬ c.confirmationRequired) :
    ObtainsOfficeInFullRightByCanon178 c c.acceptanceEvent.occurredAt :=
  .officeInFullRight noConfirmation rfl

theorem accepted_election_needing_confirmation_gives_only_right
    (c : AcceptedElectionCase)
    (confirmation : c.confirmationRequired) :
    ObtainsOnlyRightToOfficeByCanon178 c c.acceptanceEvent.occurredAt :=
  .rightToOfficeOnly confirmation rfl

theorem full_office_and_right_only_routes_are_disjoint
    (c : AcceptedElectionCase) (t : Instant) :
    ¬ (ObtainsOfficeInFullRightByCanon178 c t ∧
      ObtainsOnlyRightToOfficeByCanon178 c t) := by
  intro both
  cases both.1 with
  | officeInFullRight noConfirmation _ =>
    cases both.2 with
    | rightToOfficeOnly confirmation _ => exact noConfirmation confirmation

theorem no_canon178_effect_precedes_acceptance
    (c : AcceptedElectionCase) (t : Instant)
    (earlier : t.tick < c.acceptanceEvent.occurredAt.tick) :
    ¬ ∃ outcome, Canon178Effect c t outcome := by
  intro ⟨outcome, effect⟩
  cases effect with
  | officeInFullRight _ same =>
    rw [same] at earlier
    exact (Nat.lt_irrefl _) earlier
  | rightToOfficeOnly _ same =>
    rw [same] at earlier
    exact (Nat.lt_irrefl _) earlier

end CanonLaw.Stage4.ElectionAcceptance
