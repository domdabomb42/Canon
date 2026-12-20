import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Sources.Identity

/-! C.94 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Statutory content,
the persons bound by it, and legislation enacted through a statute are
separate. Lawlike treatment does not certify current applicability. -/
namespace CanonLaw.Stage4.Statutes

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

inductive StatuteTopic where | purpose | constitution | government | operation
  deriving DecidableEq

structure ProperStatutesCase where
  entity : Entity
  ordinance : ActId
  establishedAccordingToLaw : ActId → JuridicPersonId → Prop
  lawfulEstablishment : establishedAccordingToLaw ordinance entity.identity
  defines : ActId → JuridicPersonId → StatuteTopic → Prop
  definesPurpose : defines ordinance entity.identity .purpose
  definesConstitution : defines ordinance entity.identity .constitution
  definesGovernment : defines ordinance entity.identity .government
  definesOperation : defines ordinance entity.identity .operation
  legitimateMember : SubjectId → JuridicPersonId → Prop
  physicalMemberCoherent : ∀ p,
    legitimateMember (.physical p) entity.identity → entity.members p
  directs : SubjectId → JuridicPersonId → Prop

def IsProperStatutesByCanon94p1 (c : ProperStatutesCase) : Prop :=
  c.establishedAccordingToLaw c.ordinance c.entity.identity ∧
    (∀ topic, c.defines c.ordinance c.entity.identity topic)

theorem four_required_topics_establish_statute_content
    (c : ProperStatutesCase) : IsProperStatutesByCanon94p1 c := by
  constructor
  · exact c.lawfulEstablishment
  · intro topic
    cases topic with
    | purpose => exact c.definesPurpose
    | constitution => exact c.definesConstitution
    | government => exact c.definesGovernment
    | operation => exact c.definesOperation

inductive BoundByCanon94p2 (c : ProperStatutesCase) : SubjectId → Prop where
  | personAggregate (p : SubjectId) :
      c.entity.kind = .persons →
      c.legitimateMember p c.entity.identity →
      BoundByCanon94p2 c p
  | thingAggregate (s : SubjectId) :
      c.entity.kind = .things →
      c.directs s c.entity.identity →
      BoundByCanon94p2 c s

theorem legitimate_member_bound_by_persons_statutes
    (c : ProperStatutesCase) (p : SubjectId)
    (persons : c.entity.kind = .persons)
    (member : c.legitimateMember p c.entity.identity) :
    BoundByCanon94p2 c p :=
  .personAggregate p persons member

theorem director_bound_by_things_statutes
    (c : ProperStatutesCase) (s : SubjectId)
    (things : c.entity.kind = .things)
    (director : c.directs s c.entity.identity) :
    BoundByCanon94p2 c s :=
  .thingAggregate s things director

theorem nonmember_cannot_be_bound_by_persons_route
    (c : ProperStatutesCase) (p : SubjectId)
    (persons : c.entity.kind = .persons)
    (notMember : ¬ c.legitimateMember p c.entity.identity) :
    ¬ BoundByCanon94p2 c p := by
  intro bound
  cases bound with
  | personAggregate _ member => exact notMember member
  | thingAggregate things director =>
      rw [persons] at things
      cases things

structure LegislativeStatutePrescript where
  statutes : ProperStatutesCase
  provision : VersionId
  containedIn : VersionId → ActId → Prop
  identifiedProvision : containedIn provision statutes.ordinance
  facts : CoherentFacts
  enactmentEvent : EventId
  enactedAt : Instant
  enactmentOccurred : facts.facts.eventOccurred enactmentEvent enactedAt
  promulgationEvent : EventId
  promulgatedAt : Instant
  enactmentBeforePromulgation : enactedAt.tick ≤ promulgatedAt.tick
  occurred : facts.facts.eventOccurred promulgationEvent promulgatedAt
  promulgates : EventId → VersionId → Prop
  identifiedPromulgation : promulgates promulgationEvent provision
  enactedByLegislativePower : EventId → VersionId → Prop
  promulgatedByLegislativePower : EventId → VersionId → Prop

inductive GovernedAsLawByCanon94p3
    (c : LegislativeStatutePrescript) : Prop where
  | legislativePrescript :
      c.enactedByLegislativePower c.enactmentEvent c.provision →
      c.promulgatedByLegislativePower c.promulgationEvent c.provision →
      GovernedAsLawByCanon94p3 c

theorem promulgated_legislative_statute_prescript_uses_law_rules
    (c : LegislativeStatutePrescript)
    (legislative : c.enactedByLegislativePower c.enactmentEvent c.provision)
    (promulgated : c.promulgatedByLegislativePower c.promulgationEvent c.provision) :
    GovernedAsLawByCanon94p3 c :=
  .legislativePrescript legislative promulgated

theorem nonlegislative_statute_has_no_canon94_lawlike_route
    (c : LegislativeStatutePrescript)
    (notLegislative : ¬ c.enactedByLegislativePower c.enactmentEvent c.provision) :
    ¬ GovernedAsLawByCanon94p3 c := by
  intro lawlike
  cases lawlike with
  | legislativePrescript legislative _ => exact notLegislative legislative

end CanonLaw.Stage4.Statutes
