import CanonLaw.Stage4.ElectionResponse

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
  response : ElectionResponse.ElectionResponseCase
  sameElection : response.election = election
  samePerson : response.elected = person
  sameOffice : response.office = office
  acceptance : Act
  acceptanceEvent : Event
  acceptanceCoherent : actCoherent election.facts acceptance
  eventCoherentHere : eventCoherent election.facts acceptanceEvent
  acceptanceEventMatches : acceptance.event = acceptanceEvent.id
  acceptor : election.facts.facts.participant acceptance.id (.physical person) .actor
  timelyAcceptance : ElectionResponse.TimelyResponseActByCanon177p1
    response acceptance.id .accepts acceptanceEvent.occurredAt
  responseEventMatches : election.facts.actEvent acceptance.id = some acceptanceEvent.id
  /-- A lawful election for this office is external case evidence, distinct
  from mere election of a candidate to be presented under c.158 §2. -/
  canonicalOfficeElection : EventId → OfficeId → PhysicalPersonId → Prop
  applicableConfirmationRequirement : VersionId → EventId → OfficeId → Instant → Prop
  confirmationSurveyComplete : Prop

def AcceptedElectionCase.resultEvent (c : AcceptedElectionCase) : EventId :=
  c.response.resultEvent

def AcceptedElectionCase.confirmationRequired (c : AcceptedElectionCase) : Prop :=
  ∃ source, c.applicableConfirmationRequirement source c.resultEvent c.office c.acceptanceEvent.occurredAt

def AcceptedElectionTitleByCanon178 (c : AcceptedElectionCase) : Prop :=
  c.canonicalOfficeElection c.resultEvent c.office c.person ∧
  c.response.responseSurveyComplete ∧
  ¬ ∃ time, ElectionResponse.NonacceptanceAtByCanon177p2 c.response time ∧
    time.tick ≤ c.acceptanceEvent.occurredAt.tick

inductive Canon178Outcome where | fullOffice | rightOnly

inductive Canon178Effect (c : AcceptedElectionCase)
    (t : Instant) : Canon178Outcome → Prop where
  | officeInFullRight : AcceptedElectionTitleByCanon178 c →
      c.confirmationSurveyComplete → ¬ c.confirmationRequired →
      t = c.acceptanceEvent.occurredAt → Canon178Effect c t .fullOffice
  | rightToOfficeOnly : AcceptedElectionTitleByCanon178 c → c.confirmationRequired →
      t = c.acceptanceEvent.occurredAt → Canon178Effect c t .rightOnly

def ObtainsOfficeInFullRightByCanon178 (c : AcceptedElectionCase)
    (t : Instant) : Prop :=
  Canon178Effect c t .fullOffice

def ObtainsOnlyRightToOfficeByCanon178 (c : AcceptedElectionCase)
    (t : Instant) : Prop :=
  Canon178Effect c t .rightOnly

theorem accepted_election_without_confirmation_gives_office_immediately
    (c : AcceptedElectionCase)
    (title : AcceptedElectionTitleByCanon178 c)
    (review : c.confirmationSurveyComplete) (noConfirmation : ¬ c.confirmationRequired) :
    ObtainsOfficeInFullRightByCanon178 c c.acceptanceEvent.occurredAt :=
  .officeInFullRight title review noConfirmation rfl

theorem accepted_election_needing_confirmation_gives_only_right
    (c : AcceptedElectionCase)
    (title : AcceptedElectionTitleByCanon178 c) (confirmation : c.confirmationRequired) :
    ObtainsOnlyRightToOfficeByCanon178 c c.acceptanceEvent.occurredAt :=
  .rightToOfficeOnly title confirmation rfl

theorem full_office_and_right_only_routes_are_disjoint
    (c : AcceptedElectionCase) (t : Instant) :
    ¬ (ObtainsOfficeInFullRightByCanon178 c t ∧
      ObtainsOnlyRightToOfficeByCanon178 c t) := by
  intro both
  cases both.1 with
  | officeInFullRight _ _ noConfirmation _ =>
    cases both.2 with
    | rightToOfficeOnly _ confirmation _ => exact noConfirmation confirmation

theorem no_canon178_effect_precedes_acceptance
    (c : AcceptedElectionCase) (t : Instant)
    (earlier : t.tick < c.acceptanceEvent.occurredAt.tick) :
    ¬ ∃ outcome, Canon178Effect c t outcome := by
  intro ⟨outcome, effect⟩
  cases effect with
  | officeInFullRight _ _ _ same =>
    rw [same] at earlier
    exact (Nat.lt_irrefl _) earlier
  | rightToOfficeOnly _ _ same =>
    rw [same] at earlier
    exact (Nat.lt_irrefl _) earlier

end CanonLaw.Stage4.ElectionAcceptance
