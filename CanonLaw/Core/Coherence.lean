import CanonLaw.Core.Relations

namespace CanonLaw.Ontology

/-- A case model supplies one age per person and instant, or no classified age.
    It does not calculate completed years from a calendar date. -/
structure CoherentFacts where
  facts : FactualModel
  ageAt : PhysicalPersonId → Instant → Option Age
  eventAt : EventId → Option Instant
  actEvent : ActId → Option EventId
  relatedEvent : ActId → EventId → Prop
  occurrence_iff : ∀ e t, facts.eventOccurred e t ↔ eventAt e = some t

theorem age_unique (m : CoherentFacts) (p : PhysicalPersonId) (t : Instant)
    (a b : Age) (ha : m.ageAt p t = some a) (hb : m.ageAt p t = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

theorem event_unique (m : CoherentFacts) (e : EventId) (t u : Instant)
    (ht : m.facts.eventOccurred e t) (hu : m.facts.eventOccurred e u) : t = u := by
  have h1 := (m.occurrence_iff e t).mp ht
  have h2 := (m.occurrence_iff e u).mp hu
  rw [h1] at h2
  exact Option.some.inj h2

/-- An Event record is usable only if its id/time agrees with this model. -/
def eventCoherent (m : CoherentFacts) (e : Event) : Prop :=
  m.facts.eventOccurred e.id e.occurredAt

theorem coherent_event_records_agree (m : CoherentFacts) (e f : Event)
    (same : e.id = f.id) (he : eventCoherent m e) (hf : eventCoherent m f) :
    e.occurredAt = f.occurredAt := by
  unfold eventCoherent at he hf
  rw [same] at he
  exact event_unique m f.id e.occurredAt f.occurredAt he hf

/-- The act-to-event mapping is also supplied, rather than inferred from ids. -/
def actCoherent (m : CoherentFacts) (a : Act) : Prop :=
  m.actEvent a.id = some a.event

end CanonLaw.Ontology
