import CanonLaw.Core.Coherence

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.110. Civil adoption is externally established under a named civil
jurisdiction; canonical considered-child status is derived for the actual
adopter or adopters. This does not assert biological parentage. -/
namespace CanonLaw.Stage4.Adoption

open CanonLaw.Ontology

structure AdoptionCase where
  facts : CoherentFacts
  adoption : Act
  occurrence : Event
  actCoherentHere : actCoherent facts adoption
  eventCoherentHere : eventCoherent facts occurrence
  eventMatchesAct : adoption.event = occurrence.id
  child : PhysicalPersonId
  childReceivesAct : facts.facts.participant adoption.id (.physical child) .recipient
  adopters : List PhysicalPersonId
  nonemptyAdopters : adopters ≠ []
  distinctAdopters : adopters.Nodup
  actors : ∀ p ∈ adopters,
    facts.facts.participant adoption.id (.physical p) .actor
  jurisdiction : JurisdictionId
  compliesWithCivilAdoptionLaw : ActId → JurisdictionId → Prop

inductive ConsideredChildOfByCanon110 (c : AdoptionCase)
    (p : PhysicalPersonId) : Prop where
  | civilAdoption :
      c.compliesWithCivilAdoptionLaw c.adoption.id c.jurisdiction →
      p ∈ c.adopters → ConsideredChildOfByCanon110 c p

theorem compliant_adoption_establishes_child_status_for_every_adopter
    (c : AdoptionCase)
    (civilCompliance : c.compliesWithCivilAdoptionLaw c.adoption.id
      c.jurisdiction) :
    ∀ p ∈ c.adopters, ConsideredChildOfByCanon110 c p := by
  intro p included
  exact .civilAdoption civilCompliance included

theorem adoption_without_civil_compliance_does_not_use_canon110
    (c : AdoptionCase)
    (noncompliant : ¬ c.compliesWithCivilAdoptionLaw c.adoption.id
      c.jurisdiction) (p : PhysicalPersonId) :
    ¬ ConsideredChildOfByCanon110 c p := by
  intro status
  cases status with
  | civilAdoption compliant _ => exact noncompliant compliant

theorem unlisted_person_is_not_canon110_adopter
    (c : AdoptionCase) (p : PhysicalPersonId)
    (unlisted : p ∉ c.adopters) :
    ¬ ConsideredChildOfByCanon110 c p := by
  intro status
  cases status with
  | civilAdoption _ included => exact unlisted included

theorem actual_adopter_participated_in_civil_act
    (c : AdoptionCase) (p : PhysicalPersonId)
    (status : ConsideredChildOfByCanon110 c p) :
    c.facts.facts.participant c.adoption.id (.physical p) .actor := by
  cases status with
  | civilAdoption _ included => exact c.actors p included

end CanonLaw.Stage4.Adoption
